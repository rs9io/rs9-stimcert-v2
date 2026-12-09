#!/usr/bin/env python3
"""Conditional all-round (forall R >= 1) correlated-MR distance-12 certifier for Gross O13_MR9 (Z & X)
with positive control Pan_g10-derived RS9_g10_MR9 (fails at w=11 under correlated MR in both Z and X).

Mathematical Reduction (Conservative Sufficient Window R_win = 14 under Δt = 2 Correlated-MR):
- Assuming for every R >= 1: (1) bulk+terminal round-translation template union for stock active-sector
  DEM projections, (2) exact sector-projection lifting (`sector_is_exact`, i.e., every nonzero stock
  active-sector projection has an equal-weight pure-sector representative in the full DEM, even though
  the full stock DEM contains mixed-sector error instructions), and (3) zero mixed-sector columns for
  the added joint MR/MRX faults yielding pure-sector Δt = 2 columns {(t_mr, c), (t_mr+2, c)} (verified
  computationally across R in {1, 2, 3, 6, 7, 14, 15} via Stim 1.16.0 FlipSimulator):
- Since d_ext = 10, any weight <= 11 undetected logical error F at any R >= 1 has |F_nz| >= 10, hence
  either (Case 1) |F_nz| = 10, |F_0| <= 1 (at most one readout Δt = 1 or corr-MR Δt = 2 bridge) or
  (Case 2) |F_nz| = 11, |F_0| = 0, and by minimality is connected in time with layer span
  t_max - t_min <= max(10*1 + 1*2, 11*1) = 12 (which fits in layers 0..12, i.e., R = 13 already suffices
  under the template and terminal-in-bulk assumptions).
- Therefore R_win = 14 is a conservative sufficient test window (adding a 1-round margin; not claimed
  minimal/necessary), with direct subset inclusion cols_corr(R) ⊆ cols_corr(14) for 1 <= R <= 13.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
import time
from collections import defaultdict
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

import stim

sys.path.insert(0, os.environ.get("GROSS_DEPTH8_SCRIPTS", "/Users/dale/Developer/rs9-research/rs9-gross-depth8/scripts"))
sys.path.insert(0, os.environ.get("QEC_DISCOVERY_ROOT", "/Users/dale/Developer/rs9-research/rs9-quantum-code-discovery"))
_tropidist = os.environ.get("TROPIDIST_ROOT", "/Users/dale/Developer/rs9-research/qec-bb90-stim-auditor/refs/tropidist")
sys.path.insert(0, _tropidist)
sys.path.insert(0, str(Path(_tropidist) / "papers"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import certify_mr_period_theorem as CM
import certify_orbit13_all_R_full as FULL
import periodic_circuits as PC
import replay_corr_11_witness as REPLAY
import sweep_gross_d8 as SG
import verify_orbit13_all_R as V13
from cdist import problem as CProb
from cdist import search as CSearch
from cdist import symmetry as CSym

OUT_DIR = Path(__file__).resolve().parent.parent / "data"


def verify_corr_mr_columns_at_R(c: stim.Circuit, basis: str, R: int) -> dict:
    """Independently verify via raw `stim.FlipSimulator` that every joint `MR`/`MRX` fault
    in `c` produces EITHER an inactive-sector column OR the exact pure-sector column
    `((1 << (t_mr*72 + ci)) | (1 << ((t_mr+2)*72 + ci)), 0)` for `0 <= t_mr <= R - 2`, `0 <= ci < 72`."""
    flat = c.flattened()
    det_pos = REPLAY.active_det_map(flat, basis)
    active_set = set(det_pos.keys())
    inactive_set = set(range(flat.num_detectors)) - active_set

    mechs = []
    for li, inst in enumerate(flat):
        if inst.name in ("MR", "MRX"):
            flip_p = "X" if inst.name == "MR" else "Z"
            for t in inst.targets_copy():
                mechs.append((li, inst.name, flip_p, t.value))

    n = len(mechs)
    by_line = defaultdict(list)
    for mid, m in enumerate(mechs):
        by_line[m[0]].append(mid)

    sim = stim.FlipSimulator(batch_size=n, disable_stabilizer_randomization=True)
    for li, inst in enumerate(flat):
        if inst.name in REPLAY.NOISE_OPS:
            continue
        elif inst.name in ("M", "MX", "MR", "MRX"):
            for mid in by_line.get(li, []):
                sim.set_pauli_flip(pauli=mechs[mid][2], qubit_index=mechs[mid][3], instance_index=mid)
            sim.do(stim.CircuitInstruction(inst.name, inst.targets_copy(), []))
            for mid in by_line.get(li, []):
                sim.set_pauli_flip(pauli=mechs[mid][2], qubit_index=mechs[mid][3], instance_index=mid)
        else:
            sim.do(inst)

    df = sim.get_detector_flips()
    of = sim.get_observable_flips()
    active_cols = set()
    mixed_cols = 0
    nonzero_obs = 0
    for mid in range(n):
        has_act = any(df[d, mid] for d in active_set)
        has_inact = any(df[d, mid] for d in inactive_set)
        has_obs = any(of[o, mid] for o in range(flat.num_observables))
        if has_obs:
            nonzero_obs += 1
        if has_act and has_inact:
            mixed_cols += 1
        elif has_act:
            dm = 0
            for d in active_set:
                if df[d, mid]:
                    dm |= (1 << det_pos[d])
            active_cols.add((dm, 0))

    expected = {((1 << (t * 72 + ci)) | (1 << ((t + 2) * 72 + ci)), 0)
                for t in range(max(0, R - 1)) for ci in range(72)}
    assert mixed_cols == 0, f"Mixed sector correlated MR fault at R={R} {basis}!"
    assert nonzero_obs == 0, f"Nonzero obs on correlated MR fault at R={R} {basis}!"
    assert active_cols == expected, f"Correlated MR column mismatch at R={R} {basis}: got {len(active_cols)} vs {len(expected)}"
    return {"R": R, "joint_locations": n, "active_corr_cols": len(active_cols), "mixed_cols": 0, "nonzero_obs": 0, "exact_match": True}


def certify_all_R_corr_mr(
    name: str,
    px: tuple[int, ...],
    pz: tuple[int, ...],
    xr: int,
    xm: int,
    zr: int,
    zm: int,
    basis: str,
    R_win: int = 14,
):
    t0 = time.monotonic()
    order = tuple(sorted(range(6), key=lambda k: (px if basis == "Z" else pz)[k]))
    prob_ext, ext_cols = V13.build_ext_problem(order, basis)

    # 1. Verify round-translation identity & raw FlipSimulator correlated-MR formula at R in {1,2,3,6,7,14,15}
    round_id_raw = FULL.check_round_translation_identity(
        px, pz, xr, xm, zr, zm, basis, rounds_list=(1, 2, 3, 6, 7, 14, 15)
    )
    round_id = {
        ("checked_rounds_exact_union_verified" if k == "all_rounds_exact_union_verified" else k): v
        for k, v in round_id_raw.items()
    }
    corr_checks = {}
    for R_chk in (1, 2, 3, 6, 7, 14, 15):
        c_chk = PC.build_periodic_bb_circuit("gross", basis, R_chk, 9, px, pz, xr, xm, zr, zm, p=0.001, merged_mr=True)
        corr_checks[str(R_chk)] = verify_corr_mr_columns_at_R(c_chk, basis, R_chk)

    # 2. Build R=R_win circuit and verify preconditions + add correlated-MR Δt=2 columns
    c_win = PC.build_periodic_bb_circuit("gross", basis, R_win, 9, px, pz, xr, xm, zr, zm, p=0.001, merged_mr=True)
    cols_stock, _, _ = CM.canon_dem_columns(c_win, basis, 72)
    pre = FULL.check_all_r13_preconditions(cols_stock, prob_ext, ext_cols)
    by_spat = pre.pop("by_spat")
    readout_by_check = pre.pop("readout_by_check")

    corr_by_check: dict[int, list[tuple[int, int]]] = defaultdict(list)
    cols_corr_all = set(cols_stock)
    for t_mr in range(R_win - 1):
        for ci in range(72):
            col = ((1 << (t_mr * 72 + ci)) | (1 << ((t_mr + 2) * 72 + ci)), 0)
            corr_by_check[ci].append(col)
            cols_corr_all.add(col)

    phys_lat_gen = FULL.verify_physical_dem_lattice_generators(cols_corr_all, R_win)

    # 3. Verify all 71 nonidentity lattice translations on prob_ext
    perms_lat = SG.TRANS_CELL[1:]
    sym = CSym.from_row_perms(prob_ext, perms_lat)
    assert sym.get("ok") and sym.get("n_symmetries_kept") == 71

    h_to_idx = {c[0]: i for i, c in enumerate(ext_cols)}
    col_perms = []
    for perm in SG.TRANS_CELL:
        cp = []
        for h, _ in ext_cols:
            nh = 0
            tmp = h
            while tmp:
                b = tmp & -tmp
                nh |= 1 << perm[b.bit_length() - 1]
                tmp ^= b
            cp.append(h_to_idx[nh])
        col_perms.append(cp)

    # Verify d_ext == 10
    r9 = CSearch.distance(prob_ext, k_table=3, kmax=9, labelfree=True, cover=True, anchors=sym["anchors"], time_limit=30.0)
    assert r9["distance"] is None and r9["lower_bound"] == 10

    # 4. Strict w=10 and w=11 canonical orbits
    raw_le10 = FULL.enum_anchored_le_weight(prob_ext, 10, sym["anchors"])
    assert all(len(s) == 10 for s in raw_le10)
    tot_w10, orbits_w10 = FULL.expand_strict_translation_orbits(raw_le10, col_perms)

    raw_le11 = FULL.enum_anchored_le_weight(prob_ext, 11, sym["anchors"])
    strict_w11 = [s for s in raw_le11 if len(s) == 11]
    tot_w11, orbits_w11 = FULL.expand_strict_translation_orbits(strict_w11, col_perms)

    def test_lift(sol_indices: tuple[int, ...], allow_zero_img: int, include_corr_mr: bool):
        sub_cols = set()
        touched_checks = set()
        for idx in sol_indices:
            ec = ext_cols[idx]
            for col in by_spat[ec]:
                sub_cols.add(col)
            hs = ec[0]
            while hs:
                b = hs & -hs
                touched_checks.add(b.bit_length() - 1)
                hs ^= b
        if allow_zero_img > 0:
            for ci in touched_checks:
                for col in readout_by_check[ci]:
                    sub_cols.add(col)
                if include_corr_mr:
                    for col in corr_by_check[ci]:
                        sub_cols.add(col)
        active_rows = set()
        for h, _ in sub_cols:
            tmp = h
            while tmp:
                b = tmp & -tmp
                active_rows.add(b.bit_length() - 1)
                tmp ^= b
        row_list = sorted(active_rows)
        rmap = {r: i for i, r in enumerate(row_list)}
        col_list = sorted(sub_cols)
        ch, cl = [], []
        for h, l in col_list:
            nh = 0
            tmp = h
            while tmp:
                b = tmp & -tmp
                nh |= 1 << rmap[b.bit_length() - 1]
                tmp ^= b
            ch.append(nh)
            cl.append(l)
        sub_p = CProb.Problem("sub", len(row_list), 12, ch, cl, list(range(len(row_list))), list(range(len(col_list))))
        kmax = len(sol_indices) + allow_zero_img
        res = CSearch.distance(sub_p, k_table=2, kmax=kmax, labelfree=True, cover=True, time_limit=20.0)
        if res["distance"] is not None:
            return res["distance"], [col_list[j] for j in res["solutions"][0]]
        assert res["lower_bound"] > kmax, f"Subproblem timeout: {res}"
        return None, None

    # 5. Exhaustive test of ALL w=10 orbits WITH correlated-MR Δt=2 columns (+ readout Δt=1)
    t2 = time.monotonic()
    w10_lifts_corr = []
    for si, sol in enumerate(orbits_w10, 1):
        dh, wit = test_lift(sol, 1, include_corr_mr=True)
        if dh is not None:
            # Compute time span of the lifted witness!
            layers = set()
            for h, _ in wit:
                tmp = h
                while tmp:
                    b = tmp & -tmp
                    layers.add((b.bit_length() - 1) // 72)
                    tmp ^= b
            w10_lifts_corr.append({
                "orbit_idx": si, "weight": dh,
                "layer_min": min(layers), "layer_max": max(layers),
                "round_span": max(layers) - min(layers),
                "wit_cols": [[int(h), int(l)] for h, l in wit],
            })
    t_w10 = round(time.monotonic() - t2, 2)

    # 6. Exhaustive test of ALL w=11 orbits (0 zero-image columns)
    t3 = time.monotonic()
    w11_lifts = []
    for si, sol in enumerate(orbits_w11, 1):
        dh, wit = test_lift(sol, 0, include_corr_mr=False)
        if dh is not None:
            w11_lifts.append({"orbit_idx": si, "weight": dh, "wit_cols": [[int(h), int(l)] for h, l in wit]})
    t_w11 = round(time.monotonic() - t3, 2)

    # 7. If a correlated-MR lift was found (positive control g10!), independently replay it in raw Stim!
    first_replay = None
    if w10_lifts_corr:
        tmp_stim = OUT_DIR / f"_tmp_{name}_{basis}_R{R_win}.stim"
        tmp_stim.write_text(str(c_win) + "\n")
        try:
            wcols = [(int(h), int(l)) for h, l in w10_lifts_corr[0]["wit_cols"]]
            rep = REPLAY.map_and_replay_columns(str(tmp_stim), basis, wcols)
            first_replay = {k: v for k, v in rep.items() if k != "faults"}
            first_replay["circuit_path"] = f"{name}_{basis}_R{R_win}.stim"
        finally:
            tmp_stim.unlink(missing_ok=True)

    elapsed = round(time.monotonic() - t0, 2)
    certified = (len(w10_lifts_corr) == 0 and len(w11_lifts) == 0)
    print(
        f"[{name} {basis}] R_win={R_win}: w10_lifts_corr={len(w10_lifts_corr)}/{len(orbits_w10)} ({t_w10}s) | "
        f"w11_lifts={len(w11_lifts)}/{len(orbits_w11)} ({t_w11}s) | CONDITIONAL_ALL_R_d12={certified} | total={elapsed}s",
        flush=True,
    )
    if first_replay:
        print(f"  -> POSITIVE CONTROL REPLAY: verified={first_replay['verified_physical_witness']} corr_used={first_replay['corr_mr_faults_used']} full_dets={first_replay['replay_full']['det_count']} ord_dets={first_replay['ablation_ordinary_only']['det_count']} rec_dets={first_replay['ablation_record_only']['det_count']} post_dets={first_replay['ablation_post_only']['det_count']}", flush=True)

    return {
        "schedule": name,
        "basis": basis,
        "R_window": R_win,
        "window_proof_bound": "Conservative sufficient window R_win = 14: connected w<=11 span <= max(10*1 + 1*2, 11*1) = 12 fits in layers 0..12 (R=13 suffices under bulk+terminal-in-bulk invariance; R_win=14 adds 1-round margin, not claimed minimal/necessary; covers 1 <= R <= 13 via cols_corr(R) ⊆ cols_corr(14))",
        "conditional_premise": "All-R generalization is conditional on bulk+terminal template invariance, exact active-sector lifting for stock DEM projections (sector_is_exact: every nonzero active-sector projection has an equal-weight pure representative despite mixed-sector instructions in the full stock DEM), and zero mixed-sector columns / exact Δt=2 formula for added joint MR/MRX faults holding for every R >= 1 (verified directly via Stim 1.16.0 at R in {1, 2, 3, 6, 7, 14, 15}).",
        "d_ext": 10,
        "round_translation_identity": round_id,
        "corr_mr_flipsim_checks": corr_checks,
        "r_win_preconditions": pre,
        "r_win_corr_cols_total": len(cols_corr_all),
        "physical_dem_lattice_generators": phys_lat_gen,
        "strict_w10_supports": tot_w10,
        "strict_w10_orbits": len(orbits_w10),
        "strict_w11_supports": tot_w11,
        "strict_w11_orbits": len(orbits_w11),
        "w10_corr_mr_lifts_at_R_win": len(w10_lifts_corr),
        "w10_corr_mr_lift_details": w10_lifts_corr[:3],
        "w11_lifts_at_R_win": len(w11_lifts),
        "first_lift_raw_stim_replay": first_replay,
        "certified_conditional_all_R_corr_mr_d12": certified,
        "elapsed_s": elapsed,
    }


if __name__ == "__main__":
    results = {}
    for name, px, pz, xr, xm, zr, zm in [
        ("Orbit13_RS9_O13_MR9", (1, 0, 3, 7, 4, 2), (-1, 2, 4, 5, 6, 3), -1, 8, -2, 7),
        ("Orbit8_Pan_g10_MR9_PositiveControl", (0, 1, 3, 2, 4, 7), (4, 2, -1, 6, 5, 3), -1, 8, -2, 7),
    ]:
        results[name] = {}
        for basis in ("Z", "X"):
            results[name][basis] = certify_all_R_corr_mr(name, px, pz, xr, xm, zr, zm, basis, R_win=14)
    out_path = OUT_DIR / "o13_all_R_corr_mr_certificate.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"SAVED {out_path}", flush=True)
