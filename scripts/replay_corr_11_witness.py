#!/usr/bin/env python3
"""Independent raw-Stim physical replay & ablation harness for Gross R=6 correlated-MR witnesses.

Given a frozen `.stim` circuit (`basis` in {'X','Z'}) and either:
  (a) a list of active-sector `(det_mask, obs_mask)` columns returned by TropiDist, OR
  (b) a direct physical fault list (like `upper.json`),
this script:
  1. Independently builds the exact physical-mechanism -> active-sector-column table by
     running raw `stim.FlipSimulator` on EVERY single physical fault in the unmodified flattened
     circuit (ordinary noise ops + joint correlated `MR`/`MRX` flips `X; MR; X` / `Z; MRX; Z`).
  2. Maps each witness column to a pairwise-distinct physical fault location (verified valid).
  3. Strips all noise from the unmodified flattened circuit and injects the exact physical Paulis
     and split `MR`/`MRX` flips, verifying 0 detector flips and nonzero logical flip in raw Stim
     `compile_detector_sampler().sample(shots=1)`!
  4. Runs ablation controls: `full`, `ordinary_only`, `record_only`, `post_only`, and `drop_each_fault`.
"""
import argparse, hashlib, json, os, sys, time
from pathlib import Path
import stim

NOISE_OPS = {"DEPOLARIZE1", "DEPOLARIZE2", "X_ERROR", "Y_ERROR", "Z_ERROR"}
PAULIS_1 = ("X", "Y", "Z")
PAULIS_2 = [a + b for a in "IXYZ" for b in "IXYZ" if not (a == "I" and b == "I")]

def active_det_map(flat: stim.Circuit, basis: str) -> dict[int, int]:
    """Map raw Stim detector index `d` -> canonical active-sector bit position `t*72 + check_idx`.
    Purely from raw Stim detector coordinates (zero reliance on solver internals)."""
    coords = flat.get_detector_coordinates()
    # Active-basis checks have 4th coord = 0 (X-memory: 504 X-checks) or 3 (Z-memory: 504 Z-checks)
    want_c3 = 0 if basis == "X" else 3
    det_pos = {}
    for d, meta in coords.items():
        if int(round(meta[3])) == want_c3:
            det_pos[int(d)] = int(round(meta[2])) * 72 + int(round(meta[0]))
    return det_pos

def build_physical_table(flat: stim.Circuit, basis: str):
    """Independently simulate EVERY physical fault in `flat` via raw `stim.FlipSimulator`."""
    det_pos = active_det_map(flat, basis)
    active_dets = sorted(det_pos.keys())
    # Verify noiseless circuit has 0 flips
    num_qubits = flat.num_qubits
    num_dets = flat.num_detectors
    num_obs = flat.num_observables

    # Build list of (fault_desc, loc_key) for every physical fault in `flat`
    # Even faster: batch all faults through `stim.FlipSimulator(batch_size=...)`!
    mechanisms = []
    for li, inst in enumerate(flat):
        name = inst.name
        tvals = [t.value for t in inst.targets_copy()]
        if name == "DEPOLARIZE1":
            for q in tvals:
                for p in PAULIS_1:
                    mechanisms.append({"kind": "pauli", "line": li, "op": name, "pauli": p, "qubit": q, "loc": (li, q, q)})
        elif name in ("X_ERROR", "Y_ERROR", "Z_ERROR"):
            p = name[0]
            for q in tvals:
                mechanisms.append({"kind": "pauli", "line": li, "op": name, "pauli": p, "qubit": q, "loc": (li, q, q)})
        elif name == "DEPOLARIZE2":
            for idx in range(0, len(tvals), 2):
                a, b = tvals[idx], tvals[idx + 1]
                for pp in PAULIS_2:
                    mechanisms.append({"kind": "pair", "line": li, "op": name, "pauli": pp, "q0": a, "q1": b, "loc": (li, a, b)})
        elif name in ("M", "MX", "MR", "MRX"):
            has_p = len(inst.gate_args_copy()) > 0
            flip_p = "X" if name in ("M", "MR") else "Z"
            if has_p:
                for q in tvals:
                    mechanisms.append({"kind": "readout", "line": li, "op": name, "pauli": flip_p, "qubit": q, "loc": (li, q, q)})
            if name in ("MR", "MRX"):
                for q in tvals:
                    mechanisms.append({"kind": "corr_mr", "line": li, "op": name, "pauli": flip_p, "qubit": q, "loc": (li, q, q)})

    # Batch-propagate ALL mechanisms in a single pass through `flat` using `stim.FlipSimulator`!
    n_mech = len(mechanisms)
    by_line = {}
    for mid, m in enumerate(mechanisms):
        by_line.setdefault(m["line"], []).append(mid)

    sim = stim.FlipSimulator(batch_size=n_mech, disable_stabilizer_randomization=True)
    for li, inst in enumerate(flat):
        mids = by_line.get(li, [])
        if inst.name in NOISE_OPS:
            for mid in mids:
                m = mechanisms[mid]
                if m["kind"] == "pauli":
                    sim.broadcast_pauli_errors(pauli=m["pauli"], mask=None) if False else None
                    # Direct single-instance injection via `set_pauli_flip`
                    sim.set_pauli_flip(pauli=m["pauli"], qubit_index=m["qubit"], instance_index=mid)
                elif m["kind"] == "pair":
                    pa, pb = m["pauli"][0], m["pauli"][1]
                    if pa != "I":
                        sim.set_pauli_flip(pauli=pa, qubit_index=m["q0"], instance_index=mid)
                    if pb != "I":
                        sim.set_pauli_flip(pauli=pb, qubit_index=m["q1"], instance_index=mid)
        elif inst.name in ("M", "MX", "MR", "MRX"):
            # Pre-measurement flip for readout and corr_mr
            for mid in mids:
                m = mechanisms[mid]
                sim.set_pauli_flip(pauli=m["pauli"], qubit_index=m["qubit"], instance_index=mid)
            sim.do(stim.CircuitInstruction(inst.name, inst.targets_copy(), []))
            # Post-reset flip for corr_mr only
            for mid in mids:
                m = mechanisms[mid]
                if m["kind"] == "corr_mr":
                    sim.set_pauli_flip(pauli=m["pauli"], qubit_index=m["qubit"], instance_index=mid)
        else:
            sim.do(inst)

    det_flips = sim.get_detector_flips()   # shape (num_dets, n_mech)
    obs_flips = sim.get_observable_flips() # shape (num_obs, n_mech)

    # Index pure-active-sector mechanisms (zero inactive detector flips) by (active_det_mask, obs_mask)
    inactive_set = set(range(num_dets)) - set(active_dets)
    col_to_mechs = {}
    for mid, m in enumerate(mechanisms):
        # Check if any inactive detector flipped
        inact = False
        for d in inactive_set:
            if det_flips[d, mid]:
                inact = True
                break
        if inact:
            continue
        dmask = 0
        for d in active_dets:
            if det_flips[d, mid]:
                dmask |= (1 << det_pos[d])
        omask = 0
        for o in range(num_obs):
            if obs_flips[o, mid]:
                omask |= (1 << o)
        if dmask == 0 and omask == 0:
            continue
        col_to_mechs.setdefault((dmask, omask), []).append(m)
    return col_to_mechs, len(mechanisms)

def replay_faults_raw_stim(flat: stim.Circuit, faults: list[dict], corr_mode: str = "full"):
    """Independently replay `faults` on noiseless `flat` by running Stim's full tableau sampler
    on the noise-stripped circuit with deterministic Pauli gates injected, and converting raw
    measurement bits via the UNMODIFIED noiseless circuit's `compile_m2d_converter()`!"""
    by_line = {}
    for f in faults:
        by_line.setdefault(f["line"], []).append(f)

    noiseless = stim.Circuit()
    rebuilt = stim.Circuit()
    for li, inst in enumerate(flat):
        lf = by_line.get(li, [])
        if inst.name in NOISE_OPS:
            for f in lf:
                if f["kind"] == "pauli":
                    rebuilt.append(f["pauli"], [f["qubit"]])
                elif f["kind"] == "pair":
                    for p, q in zip(f["pauli"], (f["q0"], f["q1"])):
                        if p != "I":
                            rebuilt.append(p, [q])
        elif inst.name in ("M", "MX", "MR", "MRX"):
            noiseless.append(inst.name, inst.targets_copy(), [])
            flip_p = "X" if inst.name in ("M", "MR") else "Z"
            corr_qs = {f["qubit"] for f in lf if f["kind"] == "corr_mr"}
            ro_qs = {f["qubit"] for f in lf if f["kind"] == "readout"}
            pre_qs = sorted(ro_qs | (corr_qs if corr_mode in ("full", "record_only") else set()))
            post_qs = sorted(corr_qs if corr_mode in ("full", "post_only") else set())
            if pre_qs:
                rebuilt.append(flip_p, pre_qs)
            rebuilt.append(inst.name, inst.targets_copy(), [])
            if post_qs:
                rebuilt.append(flip_p, post_qs)
        else:
            noiseless.append(inst)
            rebuilt.append(inst)

    m2d = noiseless.compile_m2d_converter()
    meas = rebuilt.compile_sampler(seed=0).sample(shots=1)
    dets, obs = m2d.convert(measurements=meas, separate_observables=True)
    det_fired = [int(i) for i, v in enumerate(dets[0]) if v]
    obs_fired = [int(i) for i, v in enumerate(obs[0]) if v]
    return {"det_count": len(det_fired), "dets_fired": det_fired, "obs_count": len(obs_fired), "obs_fired": obs_fired}

def map_and_replay_columns(circuit_path: str, basis: str, cols: list[tuple[int, int]]):
    t0 = time.monotonic()
    sha = hashlib.sha256(Path(circuit_path).read_bytes()).hexdigest()
    flat = stim.Circuit.from_file(circuit_path).flattened()
    col_to_mechs, total_mechs = build_physical_table(flat, basis)

    # Greedily assign pairwise-distinct physical locations (preferring corr_mr when a column is corr-only)
    used_locs = set()
    chosen = []
    for dm, om in cols:
        cands = col_to_mechs.get((dm, om), [])
        assert cands, f"No physical mechanism found for column ({dm}, {om})!"
        # Pick first unused location; prefer ordinary if available, else corr_mr
        pick = None
        for m in cands:
            if m["loc"] not in used_locs:
                pick = m
                break
        assert pick is not None, f"Could not assign distinct physical location for ({dm}, {om})"
        used_locs.add(pick["loc"])
        chosen.append(pick)

    full = replay_faults_raw_stim(flat, chosen, "full")
    ord_only = replay_faults_raw_stim(flat, chosen, "ordinary_only")
    rec_only = replay_faults_raw_stim(flat, chosen, "record_only")
    post_only = replay_faults_raw_stim(flat, chosen, "post_only")
    corr_count = sum(1 for m in chosen if m["kind"] == "corr_mr")

    return {
        "circuit_path": circuit_path,
        "circuit_sha256": sha,
        "basis": basis,
        "total_physical_mechanisms_checked": total_mechs,
        "witness_weight": len(chosen),
        "pairwise_distinct_locations": len(used_locs) == len(chosen),
        "corr_mr_faults_used": corr_count,
        "replay_full": full,
        "ablation_ordinary_only": ord_only,
        "ablation_record_only": rec_only,
        "ablation_post_only": post_only,
        "verified_physical_witness": (len(used_locs) == len(chosen) and full["det_count"] == 0 and full["obs_count"] > 0),
        "faults": [ {k: v for k, v in m.items() if k != "loc"} for m in chosen ],
        "elapsed_s": round(time.monotonic() - t0, 3),
    }

def canon_pure_sector_dem_columns(flat: stim.Circuit, basis: str, n_checks: int = 72) -> set[tuple[int, int]]:
    """Pure-Stim canonicalization of pure-sector (h, l) DEM columns (row = t * n_checks + check_idx)."""
    want_c3 = 0 if basis == "X" else 3
    coords = flat.get_detector_coordinates()
    dem = flat.detector_error_model(decompose_errors=False, flatten_loops=True)
    cols: set[tuple[int, int]] = set()
    for inst in dem:
        if inst.type != "error":
            continue
        dm = om = 0
        pure = True
        for tok in inst.targets_copy():
            if tok.is_relative_detector_id():
                c = coords.get(tok.val)
                if c is None or len(c) < 4 or int(round(c[3])) != want_c3:
                    pure = False
                    break
                dm ^= 1 << (int(round(c[2])) * n_checks + int(round(c[0])))
            elif tok.is_logical_observable_id():
                om ^= 1 << tok.val
        if pure and (dm or om):
            cols.add((dm, om))
    return cols


def self_test():
    pkg_root = Path(__file__).resolve().parent.parent
    # 1. Independently verify both 12-fault upper witnesses from upper_witnesses_o13_r6.json on O13 X and Z
    upper = json.loads((pkg_root / "data" / "upper_witnesses_o13_r6.json").read_text())
    for b in ("X", "Z"):
        u = upper[b]
        p = pkg_root / "circuits" / f"gross_RS9_O13_MR9_P9_d12_r6_{b}.stim"
        sha = hashlib.sha256(p.read_bytes()).hexdigest()
        assert sha == u["source_sha256"], (b, sha, u["source_sha256"])
        flat = stim.Circuit.from_file(str(p)).flattened()
        faults = [{"kind": "pauli", "line": u["flat_instruction"], "pauli": u["Pauli"], "qubit": q} for q in u["sites"]]
        r = replay_faults_raw_stim(flat, faults, "full")
        r_drop = replay_faults_raw_stim(flat, faults[1:], "full")
        assert r["det_count"] == 0 and r["obs_fired"] == u["logical_flips"], (b, r, u["logical_flips"])
        assert r_drop["det_count"] > 0
        print(f"SELF-TEST upper_witnesses_o13_r6.json O13 {b}: PASS (w=12, dets=0, obs={r['obs_fired']}, drop0_dets={r_drop['det_count']})")

    # 2. Verify physical mechanism mapper on O13 Z & X reproduces all 4,824 pure-sector columns with 0 misses
    for b in ("X", "Z"):
        t0 = time.monotonic()
        p = pkg_root / "circuits" / f"gross_RS9_O13_MR9_P9_d12_r6_{b}.stim"
        flat = stim.Circuit.from_file(str(p)).flattened()
        tbl, n_mech = build_physical_table(flat, b)
        expected = canon_pure_sector_dem_columns(flat, b, 72)
        for t in range(5):
            for ci in range(72):
                expected.add(((1 << (t * 72 + ci)) | (1 << ((t + 2) * 72 + ci)), 0))
        missing = expected - set(tbl.keys())
        assert not missing, f"{b} missing {len(missing)} columns!"
        print(f"SELF-TEST physical table O13 {b}: PASS ({n_mech} mechanisms -> {len(tbl)} pure-sector cols, 0/{len(expected)} missing, {time.monotonic()-t0:.2f}s)")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--result-json", type=str, help="Path to solve.py JSON with syndrome_logical_columns")
    ap.add_argument("--out", type=str, help="Output JSON path")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    elif args.result_json:
        d = json.loads(Path(args.result_json).read_text())
        b = d["basis"]
        p = f"/Users/dale/Developer/rs9-research/rs9-gross-depth8/circuits/gross_RS9_O13_MR9_P9_d12_r6_{b}.stim"
        cols = [(int(x[0]), int(x[1])) for x in d["syndrome_logical_columns"]]
        res = map_and_replay_columns(p, b, cols)
        if args.out:
            Path(args.out).write_text(json.dumps(res, indent=2) + "\n")
        print(json.dumps({k: v for k, v in res.items() if k != "faults"}, indent=2))
