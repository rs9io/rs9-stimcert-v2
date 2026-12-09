# StimCert v2: Verified Quantum State Semantics, Balanced-BST Fault-Distance Certification, and Correlated-Reset Separation on the IBM Gross Code

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)

## Overview

This submission package bundles three mechanically verified components:

1. **Refactored StimCert Distance Certification (`lean/Signature.lean`, `scripts/benchmark_e2e_v2.py`, `data/three_case_refactored_summary.json`, `data/e2e_benchmark.json`):**
   Replaces StimCert v1's low-10-bit bucket `b2Leaf` distance-three checker (quadratic worst-case complexity; `1,128,369` static bucket visits on `zz-b`) with an `O(C log C)` balanced binary search tree (`Signature.Tree`) dictionary proof (`Signature.distance_three`) plus chunked `List.all_append` verification. Independently verified via `leanchecker --fresh` across three blind circuit/claim workloads derived from the TQEC gallery lattice-surgery CNOT circuit (`github.com/tqec/tqec` commit `05afa375`, Apache-2.0: `be-a` protects `obs 0` and `be-b` protects `obs 1` on `cnot/circuit.stim` after tick 7, and `zz-b` protects `obs 1` after tick 7 with one `DETECTOR` deleted), all eight negative controls, and a cold per-case end-to-end benchmark starting from raw `.stim` and `.json` inputs over a prebuilt `StimCert` library (including Python generation, BST/chunk synthesis, single-core Lean compilation, and independent `leanchecker --fresh` replay).
2. **Exact Quantum State Semantics Bridge in Lean 4 (`lean/XFeedbackControl.lean`, `lean/StateBridge.lean`, `lean/HeldBackGadgetFeedbackCert.lean`, `lean/InstantiateHeldBack.lean`):**
   Extends StimCert's Heisenberg stabilizer-flow checker (`StimCert.Gen.Flow`) to exact arbitrary-qubit quantum statevector and Kraus-branch equations over the cyclotomic field `Q[omega]` (`omega^4 = -1`, `i = omega^2`, `1/sqrt(2) = (omega - omega^3)/2`). Covers arbitrary passive qubits, Clifford gates (`H`, `S`, `CX`, `CZ`), projective measurements (`M`, `MX`), resets (`R`, `RX`), measure-and-reset (`MR`, `MRX`), classically controlled Pauli feedback (`CX`/`CY`/`CZ rec[-k] q`), and sequential composition, with uniform record-independent detector determinism (`forall e, exists b, forall rec psi psi', ...`), explicit negative controls (flipped sign, dropped record, post-only), and an end-to-end instantiation on the 41-qubit surface-code feedback circuit `gadget_feedback_xx_d3` (`leanchecker --fresh` exit `0`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).
3. **Correlated-MR Distance-12 Separation on IBM Gross `[[144, 12, 12]]` (`scripts/certify_o13_all_R_corr_mr.py`, `scripts/solve_o13_r6_corr.py`, `scripts/replay_corr_11_witness.py`, `circuits/gross_RS9_O13_MR9_P9_d12_r6_{X,Z}.stim`, `data/o13_all_R_corr_mr_certificate.json`, `data/o13_r6_exact_{z,x}.json`, `data/upper_witnesses_o13_r6.json`, `data/mr9_transfer_72_translations.json`):**
   Extends the periodic-window extended-code reduction (`d_ext = 10`) to simultaneous readout-and-reset `MR`/`MRX` faults (`Delta t = 2`, columns `{(t_mr, c), (t_mr + 2, c)}`), using the conservative sufficient test window `R_win = 14` (connected weight-`<= 11` span `<= max(10*1 + 1*2, 11*1) = 12` fits in layers `0..12`, so `R = 13` already suffices under bulk+terminal-in-bulk invariance, and `R_win = 14` adds a 1-round margin). Exhausting all `31` strict weight-10 orbits (`<= 1` readout or correlated-MR bridge) and all `1,320` strict weight-11 orbits proves `d_Z(R) = d_X(R) = 12` for all `R >= 1` on `RS9_O13_MR9` conditionally on all-round bulk+terminal template invariance, exact active-sector lifting for stock DEM projections (`sector_is_exact`, despite mixed-sector instructions in the full stock DEM), and zero mixed-sector columns for the added joint `MR`/`MRX` faults (verified directly via Stim `1.16.0` at `R in {1, 2, 3, 6, 7, 14, 15}`), with an unconditional `R`-independent 12-site terminal data-readout upper bound and direct `R = 6` full-DEM `K = 11` exhaustion (`136,550` Z tasks, `130,931` X tasks; raw multi-megabyte task ledgers tracked by SHA-256 digest in `data/o13_r6_exact_{z,x}.json`). The same `R_win = 14` certifier catches and physically replays weight-11 correlated-MR failures (`layers 0..3`, `round_span = 3`, `2/46` orbits in both Z and X) on the `Pan_g10`-derived period-9 schedule `RS9_g10_MR9` with `ordinary_only`, `record_only`, and `post_only` ablations.

## Package Layout

- `paper/manuscript.tex` and `paper/manuscript.pdf`: Submission manuscript.
- `lean/`: Self-contained Lean `4.36.0` source modules (`Signature.lean`, `XFeedbackControl.lean`, `StateBridge.lean`, `HeldBackGadgetFeedbackCert.lean`, `InstantiateHeldBack.lean`).
- `circuits/`: Bundled 6-round `RS9_O13_MR9` `.stim` circuits (`gross_RS9_O13_MR9_P9_d12_r6_{X,Z}.stim`) for standalone witness and mechanism-table verification.
- `scripts/`: Standalone and configurable verification scripts (`replay_corr_11_witness.py`, `solve_o13_r6_corr.py`, `certify_o13_all_R_corr_mr.py`, `benchmark_e2e_v2.py`).
- `data/`: Verified JSON certificates, multi-pass `R = 6` ledger summaries, benchmark receipts (including dated v1 comparators), and `MANIFEST.sha256`.

## Reproducing the Mechanical Checks

### 1. Standalone Raw-Stim Replay & Physical Table Verification (Requires Only `stim >= 1.16.0`)
Runs entirely inside this package directory with zero external repository dependencies:
```sh
python3 scripts/replay_corr_11_witness.py --self-test
```

### 2. Lean 4.36.0 Kernel Build & Independent `leanchecker --fresh` Replay
Requires Lean `4.36.0` on `PATH` and `LEAN_PATH` containing `lean/` plus a prebuilt `StimCert` library (`.lake/build/lib/lean` from `rs9-qec-stimcert-generalise`):
```sh
export LEAN_PATH="$PWD/lean:/path/to/StimCert/.lake/build/lib/lean"

lean -j1 -o lean/Signature.olean lean/Signature.lean
lean -j1 -o lean/XFeedbackControl.olean lean/XFeedbackControl.lean
leanchecker --fresh -v XFeedbackControl

lean -j1 -o lean/StateBridge.olean lean/StateBridge.lean
leanchecker --fresh -v StateBridge

lean -j1 -o lean/HeldBackGadgetFeedbackCert.olean lean/HeldBackGadgetFeedbackCert.lean
lean -j1 -o lean/InstantiateHeldBack.olean lean/InstantiateHeldBack.lean
leanchecker --fresh -v InstantiateHeldBack
```

### 3. External-Solver Scripts (Configurable Prerequisites)
- **Periodic-Window Correlated-MR Certifier:** Requires `stim`, the `TropiDist` (`cdist`) solver (`arXiv:2611.08247`), and the Gross periodic circuit generator (`periodic_circuits.py`, `certify_mr_period_theorem.py`, `verify_orbit13_all_R.py`, `certify_orbit13_all_R_full.py`), configurable via `GROSS_DEPTH8_SCRIPTS`, `QEC_DISCOVERY_ROOT`, and `TROPIDIST_ROOT`:
  ```sh
  python3 scripts/certify_o13_all_R_corr_mr.py
  ```
- **Direct Six-Round Correlated-MR Exhaustion Driver:** Reconstructs the 4,824-column pure-sector correlated-MR DEM (`4,464` stock projections verified via `sector_is_exact` plus `360` joint MR columns) directly from bundled `circuits/gross_RS9_O13_MR9_P9_d12_r6_{X,Z}.stim` (requires `TropiDist` / `GROSS_DEPTH8_SCRIPTS`); use `--dry-run` for fast column-construction check:
  ```sh
  python3 scripts/solve_o13_r6_corr.py Z --dry-run
  python3 scripts/solve_o13_r6_corr.py X --dry-run
  ```
- **Cold End-to-End Benchmark from Raw `.stim` + `claim.json`:** Requires `StimCert` (`STIMCERT_ROOT`), the TQEC gallery blind inputs (`STIMCERT_BLIND_DIR`), and Lean `4.36.0` (`LEAN_BIN`). Reruns write to a separate path (`--out`, default `data/e2e_benchmark_rerun.json`) so the archived `data/e2e_benchmark.json` (with dated v1 comparators) and `data/MANIFEST.sha256` are never overwritten:
  ```sh
  python3 scripts/benchmark_e2e_v2.py --out /tmp/e2e_benchmark_rerun.json
  ```

## AI-Tooling Disclosure

Generative AI tools assisted with developing the Lean formalization, reviewing the implementation, and drafting and revising the manuscript. All scientific claims are independently established by the Lean `4.36.0` proof kernel (`leanchecker --fresh` with standard axioms only), exhaustive combinatorial search with verifiable task ledgers, and standalone Stim `1.16.0` circuit replays.
