#!/usr/bin/env python3
"""Honest cold end-to-end StimCert v2 (Signature-BST + chunked all_append) benchmark
starting from raw `.stim` + `claim.json`.

Measures every stage from scratch with zero pre-proved distance-lemma reuse:
  1. Raw `.stim` + `claim.json` -> full StimCert Python pipeline (parse, flows, DEM, hints, witness)
     + balanced BST `Signature.Tree` + chunked `List.all_append` distance proof generation.
  2. Cold `lean -j1` compilation of `Signature.lean` + `CertV2.lean` (proving exact `Certified lines claim`
     and `Tight lines claim`).
  3. Cold `leanchecker --fresh -v CertV2` independent kernel replay.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PKG_ROOT = Path(__file__).resolve().parent.parent
STIMCERT_ROOT = Path(os.environ.get("STIMCERT_ROOT", "/Users/dale/Developer/rs9-research/rs9-qec-stimcert-generalise"))
BLIND_DIR = Path(os.environ.get("STIMCERT_BLIND_DIR", "/Users/dale/Developer/rs9-research/rs9-second-opinions/stimcert/generalise-test/blind"))
SIG_SRC = PKG_ROOT / "lean" / "Signature.lean"
LEAN_BIN = Path(os.environ.get("LEAN_BIN", "/Users/dale/.elan/toolchains/leanprover--lean4---v4.36.0/bin"))


def build_bst_lean(items: list[tuple[int, int]]) -> str:
    """Build a balanced `Signature.Tree` term from sorted unique `(detMask, obsMask)` pairs."""
    if not items:
        return ".empty"
    mid = len(items) // 2
    k, v = items[mid]
    left = build_bst_lean(items[:mid])
    right = build_bst_lean(items[mid + 1:])
    return f"(.node {k} {v} {left} {right})"


def build_chunked_ok_proofs(cert_txt: str) -> str:
    """Emit per-chunk `decide +kernel` proofs and `List.all_append` combinators matching `demCols`."""
    lines = ["def sigValid (c : ColData) := c.obsMask == sigTree.lookup c.detMask"]
    seen_chunks = False
    for m in re.finditer(r"^def (demCols(?:_\w+)?) : List ColData := (.+)$", cert_txt, flags=re.M):
        name, rhs = m.group(1), m.group(2).strip()
        if re.fullmatch(r"demCols_c\d+", name):
            seen_chunks = True
            lines.append(f"theorem ok_{name} : {name}.all sigValid = true := by decide +kernel")
        elif "++" in rhs:
            seen_chunks = True
            parts = [p.strip() for p in rhs.split("++")]
            ok_parts = ", ".join(f"ok_{p}" for p in parts)
            lines.append(
                f"theorem ok_{name} : {name}.all sigValid = true := by "
                f"simp only [{name}, List.all_append, {ok_parts}, Bool.and_self]"
            )
        elif name == "demCols":
            if seen_chunks and re.fullmatch(r"demCols_\w+", rhs):
                lines.append(f"theorem ok_demCols : demCols.all sigValid = true := ok_{rhs}")
            else:
                lines.append("theorem ok_demCols : demCols.all sigValid = true := by decide +kernel")
    return "\n".join(lines) + "\n"


def run_timed(cmd: list[str], cwd: Path, env: dict) -> dict:
    t0 = time.monotonic()
    p = subprocess.run(["/usr/bin/time", "-l"] + cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    elapsed = round(time.monotonic() - t0, 3)
    rss = None
    m = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
    if m:
        rss = int(m.group(1))
    return {"rc": p.returncode, "wall_s": elapsed, "max_rss_bytes": rss, "stdout": p.stdout, "stderr": p.stderr}


def run_cold_case(name: str, circuit: Path, claim: Path, out_root: Path) -> dict:
    work = out_root / name
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)

    circ_sha = hashlib.sha256(circuit.read_bytes()).hexdigest()
    claim_sha = hashlib.sha256(claim.read_bytes()).hexdigest()

    t_gen0 = time.monotonic()
    gen_script = work / "_run_gen.py"
    gen_script.write_text(f"""
import sys
sys.path.insert(0, {str(STIMCERT_ROOT / "tool")!r})
import certify as C
def _stop_before_v1_build(out, mod, cores):
    raise SystemExit(0)
C.run_lean = _stop_before_v1_build
sys.argv = ["certify.py", {str(circuit)!r}, {str(claim)!r}, "--out", {str(work / "raw_out")!r}]
C.main()
""")
    env = os.environ.copy()
    env["PATH"] = f"{LEAN_BIN}:{env.get('PATH', '')}"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    p_gen = run_timed(["nice", "-n", "19", sys.executable, str(gen_script)], work, env)
    assert p_gen["rc"] == 0, f"certify.py gen failed: {p_gen['stdout']}\n{p_gen['stderr']}"

    t_bst0 = time.monotonic()
    dem_json = json.loads((work / "raw_out" / "dem_columns.json").read_text())
    cols = [(int(dm), int(om)) for dm, om in dem_json["columns"]]
    lookup = {}
    for dm, om in cols:
        if dm == 0:
            assert om == 0, "Weight-1 undetected logical error!"
        if dm in lookup:
            assert lookup[dm] == om, f"Weight-2 undetected logical error on detMask {dm}!"
        else:
            lookup[dm] = om
    nonzero_sorted = sorted((dm, om) for dm, om in lookup.items() if om != 0)
    bst_term = build_bst_lean(nonzero_sorted)

    shutil.copy(SIG_SRC, work / "Signature.lean")

    cert_txt = (work / "raw_out" / "Cert.lean").read_text()
    chunked_ok = build_chunked_ok_proofs(cert_txt)
    cert_v2 = "import Signature\n" + cert_txt
    cert_v2 = re.sub(r"^def node\d+ : CertNode := .*\n", "", cert_v2, flags=re.M)
    pat = re.compile(
        r"theorem h_obsBnd :.*?theorem h_dist : dem\.HasDistanceAtLeast claim\.d := by.*?(?=theorem h_t3 :)",
        re.S,
    )
    replacement = (
        f"def sigTree : Signature.Tree := {bst_term}\n"
        f"{chunked_ok}"
        f"theorem h_dist : dem.HasDistanceAtLeast claim.d :=\n"
        f"  Signature.distance_three dem sigTree.lookup (by decide +kernel) ok_demCols\n"
    )
    cert_v2_new, nsub = pat.subn(replacement, cert_v2)
    assert nsub == 1, f"Failed to patch distance block (nsub={nsub})"
    (work / "CertV2.lean").write_text(cert_v2_new)
    bst_s = round(time.monotonic() - t_bst0, 4)
    total_gen_s = round(time.monotonic() - t_gen0, 3)

    env["LEAN_PATH"] = f"{work}:{STIMCERT_ROOT / '.lake/build/lib/lean'}"
    p_sig = run_timed(["nice", "-n", "19", str(LEAN_BIN / "lean"), "-j1", "-o", str(work / "Signature.olean"), str(work / "Signature.lean")], work, env)
    assert p_sig["rc"] == 0, f"Signature.lean failed: {p_sig['stdout']}\n{p_sig['stderr']}"

    p_cert = run_timed(["nice", "-n", "19", str(LEAN_BIN / "lean"), "-j1", "-o", str(work / "CertV2.olean"), str(work / "CertV2.lean")], work, env)
    assert p_cert["rc"] == 0, f"CertV2.lean failed: {p_cert['stdout']}\n{p_cert['stderr']}"

    p_fresh = run_timed(["nice", "-n", "19", str(LEAN_BIN / "leanchecker"), "--fresh", "-v", "CertV2"], work, env)
    assert p_fresh["rc"] == 0, f"leanchecker --fresh failed: {p_fresh['stdout']}\n{p_fresh['stderr']}"

    axioms_lines = [l.strip() for l in p_cert["stdout"].splitlines() if "depends on axioms:" in l]
    total_e2e_s = round(total_gen_s + p_sig["wall_s"] + p_cert["wall_s"] + p_fresh["wall_s"], 3)
    res = {
        "case": name,
        "circuit": circuit.name,
        "circuit_sha256": circ_sha,
        "claim": claim.name,
        "claim_sha256": claim_sha,
        "num_detectors": dem_json["num_detectors"],
        "num_protected_bits": dem_json["num_protected_bits"],
        "num_columns": len(cols),
        "bst_nonzero_entries": len(nonzero_sorted),
        "stage1_certify_py_s": p_gen["wall_s"],
        "stage1_bst_emit_s": bst_s,
        "stage1_total_gen_s": total_gen_s,
        "stage2_signature_lean_s": p_sig["wall_s"],
        "stage2_cert_v2_lean_s": p_cert["wall_s"],
        "stage2_cert_v2_max_rss_bytes": p_cert["max_rss_bytes"],
        "stage3_fresh_check_s": p_fresh["wall_s"],
        "stage3_fresh_max_rss_bytes": p_fresh["max_rss_bytes"],
        "total_cold_e2e_s": total_e2e_s,
        "axioms": axioms_lines,
        "cert_v2_sha256": hashlib.sha256((work / "CertV2.lean").read_bytes()).hexdigest(),
        "cert_v2_olean_sha256": hashlib.sha256((work / "CertV2.olean").read_bytes()).hexdigest(),
    }
    print(
        f"COLD E2E {name}: gen={total_gen_s}s (py={p_gen['wall_s']}s + bst={bst_s}s) | "
        f"sig={p_sig['wall_s']}s | cert={p_cert['wall_s']}s | fresh={p_fresh['wall_s']}s | "
        f"TOTAL={total_e2e_s}s | axioms={axioms_lines}",
        flush=True,
    )
    for f in work.glob("*.olean"):
        f.unlink()
    return res


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Cold per-case StimCert v2 benchmark from raw .stim + claim.json (never overwrites archived data/e2e_benchmark.json by default)."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=PKG_ROOT / "data" / "e2e_benchmark_rerun.json",
        help="Output JSON path for fresh rerun results (default: data/e2e_benchmark_rerun.json; preserves archived data/e2e_benchmark.json)",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate configured input circuits/claims and write a dry-run report to --out without running Lean",
    )
    args = parser.parse_args()

    cases = [
        (
            "gadget_feedback_xx_d3",
            STIMCERT_ROOT / "dev/circuits/gadget_feedback_xx_d3.stim",
            STIMCERT_ROOT / "dev/claims/gadget_feedback_xx_d3.json",
        ),
        (
            "zz-b",
            BLIND_DIR / "case-zz.stim",
            BLIND_DIR / "case-zz.claim-b.json",
        ),
    ]

    if args.dry_run:
        report = {
            "dry_run": True,
            "archived_benchmark_untouched": str(PKG_ROOT / "data" / "e2e_benchmark.json"),
            "signature_lean_exists": SIG_SRC.exists(),
            "signature_lean_sha256": hashlib.sha256(SIG_SRC.read_bytes()).hexdigest(),
            "cases": [
                {
                    "case": name,
                    "circuit": circ.name,
                    "circuit_exists": circ.exists(),
                    "circuit_sha256": hashlib.sha256(circ.read_bytes()).hexdigest() if circ.exists() else None,
                    "claim": cl.name,
                    "claim_exists": cl.exists(),
                    "claim_sha256": hashlib.sha256(cl.read_bytes()).hexdigest() if cl.exists() else None,
                }
                for name, circ, cl in cases
            ],
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")
        print(f"DRY-RUN OK -> {args.out}", flush=True)
        sys.exit(0)

    with tempfile.TemporaryDirectory(prefix="stimcert_e2e_") as tmp:
        out_root = Path(tmp)
        payload = {
            "benchmark_scope": "Fresh rerun of cold per-case generation, Lean 4.36.0 compilation, and leanchecker --fresh replay over a prebuilt StimCert library.",
            "cases": [run_cold_case(name, circ, cl, out_root) for name, circ, cl in cases],
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(payload, indent=2) + "\n")
        print(f"Wrote {args.out}", flush=True)
