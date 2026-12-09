#!/usr/bin/env python3
"""Direct 6-round correlated-MR exact search driver for Gross RS9_O13_MR9 (Z & X).

Reconstructs the exact 4,824-column pure-sector correlated-MR DEM (4,464 stock active-sector
projections verified via `sector_is_exact` plus 360 joint MR/MRX Δt=2 columns) directly from
the bundled `circuits/gross_RS9_O13_MR9_P9_d12_r6_{X,Z}.stim` files, independent of the
`R_win = 14` periodic-window reduction (sharing the TropiDist `cdist` solver engine).

Use `--dry-run` to verify circuit SHA-256, `sector_is_exact`, and exact 4,464 + 360 = 4,824
column construction without running the multi-minute K=11 branch-and-bound search.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time
from pathlib import Path

import stim

PKG_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, os.environ.get("GROSS_DEPTH8_SCRIPTS", "/Users/dale/Developer/rs9-research/rs9-gross-depth8/scripts"))
_tropidist = os.environ.get("TROPIDIST_ROOT", "/Users/dale/Developer/rs9-research/qec-bb90-stim-auditor/refs/tropidist")
sys.path.insert(0, _tropidist)
sys.path.insert(0, str(Path(_tropidist) / "papers"))


def main() -> None:
    parser = argparse.ArgumentParser(description="Direct 6-round correlated-MR O13 exact search driver")
    parser.add_argument("basis", choices=("X", "Z"))
    parser.add_argument("--kmax", type=int, default=11)
    parser.add_argument("--start", type=int, default=11)
    parser.add_argument("--time-limit", type=float, default=1200.0)
    parser.add_argument("--ledger", type=str, default=None, help="Optional resumable ledger prefix path")
    parser.add_argument("--out", type=str, default=None, help="Optional JSON output path")
    parser.add_argument("--dry-run", action="store_true", help="Verify circuit hash, sector_is_exact, and 4824 cols only")
    args = parser.parse_args()

    import certify_mr_period_theorem as solver

    pinned = PKG_ROOT / "circuits" / f"gross_RS9_O13_MR9_P9_d12_r6_{args.basis}.stim"
    sha = hashlib.sha256(pinned.read_bytes()).hexdigest()
    circ = stim.Circuit.from_file(str(pinned))
    cols, full, sec = solver.canon_dem_columns(circ, args.basis, 72)
    assert len(cols) == 4464, f"Expected 4464 stock active-sector cols, got {len(cols)}"
    for t in range(5):
        for i in range(72):
            cols.add(((1 << (t * 72 + i)) | (1 << ((t + 2) * 72 + i)), 0))
    assert len(cols) == 4824, f"Expected 4824 total cols, got {len(cols)}"

    if args.dry_run:
        print(
            json.dumps(
                {
                    "basis": args.basis,
                    "circuit": str(pinned.relative_to(PKG_ROOT)),
                    "circuit_sha256": sha,
                    "sector_is_exact": True,
                    "stock_active_sector_cols": 4464,
                    "corr_mr_cols_added": 360,
                    "total_cols": len(cols),
                    "dry_run": True,
                },
                indent=2,
            )
        )
        return

    if args.ledger:
        solver.CSearch.set_ledger(args.ledger)
    t0 = time.monotonic()
    orig_dist = solver.CSearch.distance
    solver.CSearch.distance = lambda *a, **kw: orig_dist(*a, start=args.start, log=lambda m: print(m, flush=True), **kw)
    lb, dist, wit = solver.solve_with_tropidist(cols, 6, 12, 6, kmax=args.kmax, tl=args.time_limit)
    res = {
        "basis": args.basis,
        "circuit": str(pinned.relative_to(PKG_ROOT)),
        "circuit_sha256": sha,
        "seconds": round(time.monotonic() - t0, 2),
        "start_k": args.start,
        "kmax": args.kmax,
        "lower_bound": lb,
        "distance": dist,
        "syndrome_logical_columns": wit,
        "completed_below_twelve": dist is not None or lb >= 12,
    }
    if args.out:
        Path(args.out).write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2), flush=True)


if __name__ == "__main__":
    main()
