/-
Exact small Kraus-matrix and statevector control for X-basis measurement/reset (`MX`, `MRX`)
and record-conditioned Pauli feedback (`CX/CY/CZ rec[-1] q`), linked directly to the frozen
StimCert frontend (`StimCert.Gen.Flow.backprop`).

Covers:
  1. 1-qubit `MX` and `MRX` exact Kraus adjoints across all commuting Paulis, signs, and record bits.
  2. 2-qubit `MRX 0; <CX|CY|CZ> rec[-1] 1` exact 4×4 Kraus adjoints across all feedback Paulis
     `p ∈ {X, Y, Z}`, all commuting output Paulis, signs, and record bits.
  3. Three explicit negative controls:
     - Flipped sign (wrong sign on pulled-back operator fails both `backprop` and exact Kraus adjoint).
     - Dropped record (omitting record dependence fails both `backprop` and exact Kraus adjoint).
     - Post-only (anticommuting post-reset operator yields `backprop = none` and zero adjoint;
       and a concrete 2-qubit input state `|-, 0⟩` violating the input `X_0` precondition yields
       post-feedback branch state `|+, 1⟩` with wrong `Z_1` eigenvalue `-1` despite post-reset `|+⟩`).

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/
import StimCert.Gen.Flow

namespace XFeedbackControl

open StimCert.Gen StimCert.Frontend

/-! ### Exact Gaussian integers `ℤ[i]` for small-system Kraus verification -/

structure Zi where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace Zi
def zero : Zi := ⟨0, 0⟩
def one : Zi := ⟨1, 0⟩
def iUnit : Zi := ⟨0, 1⟩
def neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def conj (a : Zi) : Zi := ⟨a.re, -a.im⟩
def add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def scale (k : Int) (a : Zi) : Zi := ⟨k * a.re, k * a.im⟩
def ofInt (k : Int) : Zi := ⟨k, 0⟩
end Zi

def signInt (b : Bool) : Int := if b then -1 else 1

/-! ### Part 1: 1-qubit `MX` and `MRX` exact Kraus adjoints (scaled by 2 so entries ∈ ℤ) -/

abbrev M2 := Bool → Bool → Int

def mulM2 (a b : M2) : M2 :=
  fun i j => a i false * b false j + a i true * b true j

def trM2 (a : M2) : M2 := fun i j => a j i

/-- `2 * |+⟩⟨±_b|`: exact Kraus operator for `MRX` outcome `b` scaled by 2. -/
def kraus2MRX (b : Bool) : M2 :=
  fun _ j => if j then signInt b else 1

/-- `2 * |±_b⟩⟨±_b|`: exact projective Kraus operator for `MX` outcome `b` scaled by 2. -/
def kraus2MX (b : Bool) : M2 :=
  fun i j => if i != j then signInt b else 1

def encodeX1 (x negative : Bool) : SPauli :=
  { x := x.toNat, z := 0, neg := negative }

/-- Matrix of `(-1)^neg * X^x` in computational basis `{|0⟩, |1⟩}`. -/
def matX1 (op : SPauli) : M2 :=
  fun i j =>
    let target := if op.x.testBit 0 then !i else i
    if j == target then signInt op.neg else 0

def branch2MRX (op : M2) (b : Bool) : M2 :=
  let k := kraus2MRX b
  mulM2 (trM2 k) (mulM2 op k)

def branch2MX (op : M2) (b : Bool) : M2 :=
  let k := kraus2MX b
  mulM2 (trM2 k) (mulM2 op k)

/-- Exact 1-qubit `MRX` adjoint: `backprop` matches `∑_b (-1)^{inc·b} K_b† O K_b` (×4). -/
theorem mrxAdjoint1 (x negative includeRecord : Bool) :
    let op := encodeX1 x negative
    let pulled := encodeX1 includeRecord negative
    backprop [.mrx none [0]] 0 op includeRecord.toNat = some (pulled, 0) ∧
      ∀ i j, 4 * matX1 pulled i j =
        branch2MRX (matX1 op) false i j + signInt includeRecord * branch2MRX (matX1 op) true i j := by
  cases x <;> cases negative <;> cases includeRecord <;> decide

/-- Exact 1-qubit `MX` adjoint: `backprop` matches `∑_b (-1)^{inc·b} Π_b† O Π_b` (×4). -/
theorem mxAdjoint1 (x negative includeRecord : Bool) :
    let op := encodeX1 x negative
    let pulled := encodeX1 (xor x includeRecord) negative
    backprop [.mx none [0]] 0 op includeRecord.toNat = some (pulled, 0) ∧
      ∀ i j, 4 * matX1 pulled i j =
        branch2MX (matX1 op) false i j + signInt includeRecord * branch2MX (matX1 op) true i j := by
  cases x <;> cases negative <;> cases includeRecord <;> decide

/-! ### Part 2: 2-qubit `MRX 0; <CX|CY|CZ> rec[-1] 1` exact 4×4 Kraus adjoints over `ℤ[i]` -/

abbrev Idx2 := Bool × Bool
abbrev M4 := Idx2 → Idx2 → Zi

def allIdx2 : List Idx2 := [(false, false), (false, true), (true, false), (true, true)]

def mulM4 (a b : M4) : M4 :=
  fun i j => allIdx2.foldl (fun acc k => Zi.add acc (Zi.mul (a i k) (b k j))) Zi.zero

def dagM4 (a : M4) : M4 := fun i j => Zi.conj (a j i)

/-- Single-qubit Pauli matrix over `ℤ[i]` indexed by `(xBit, zBit)`. -/
def pauliMat1 (xb zb : Bool) (i j : Bool) : Zi :=
  match xb, zb with
  | false, false => if i == j then Zi.one else Zi.zero
  | true,  false => if i != j then Zi.one else Zi.zero
  | false, true  => if i == j then Zi.ofInt (signInt i) else Zi.zero
  | true,  true  =>
    if i != j then (if i then Zi.iUnit else Zi.neg Zi.iUnit) else Zi.zero

/-- Exact 4×4 matrix of a 2-qubit `SPauli` operator (qubits 0 and 1). -/
def mat2 (P : SPauli) : M4 :=
  fun (i0, i1) (j0, j1) =>
    Zi.scale (signInt P.neg)
      (Zi.mul (pauliMat1 (P.x.testBit 0) (P.z.testBit 0) i0 j0)
              (pauliMat1 (P.x.testBit 1) (P.z.testBit 1) i1 j1))

/-- `2 * (K^{MRX}_{0,b} ⊗ I_1)` on 2 qubits. -/
def kraus2MRX_q0 (b : Bool) : M4 :=
  fun (i0, i1) (j0, j1) =>
    if i1 == j1 then Zi.ofInt (kraus2MRX b i0 j0) else Zi.zero

/-- Record-conditioned feedback unitary on qubit 1: `I` when `b = false`, `p` when `b = true`. -/
def feedbackU_q1 (p : Pauli) (b : Bool) : M4 :=
  fun (i0, i1) (j0, j1) =>
    if i0 != j0 then Zi.zero
    else if b then pauliMat1 p.xBit p.zBit i1 j1
    else if i1 == j1 then Zi.one else Zi.zero

/-- Combined 2-qubit Kraus operator `2 * (F_{p,b} · K^{MRX}_{0,b})`. -/
def kraus2MRXFeedback (p : Pauli) (b : Bool) : M4 :=
  mulM4 (feedbackU_q1 p b) (kraus2MRX_q0 b)

def branch2MRXFeedback (p : Pauli) (op : M4) (b : Bool) : M4 :=
  let k := kraus2MRXFeedback p b
  mulM4 (dagM4 k) (mulM4 op k)

def encode2CommX0 (x0 x1 z1 negative : Bool) : SPauli :=
  { x := x0.toNat + 2 * x1.toNat
    z := 2 * z1.toNat
    neg := negative }

/-- Exact 2-qubit `MRX 0; feedback p [(1, 1)]` adjoint for all feedback Paulis `p ∈ {X, Y, Z}`
    (and `I`), all output Paulis commuting with `X_0`, all signs, and both record-inclusion bits. -/
theorem mrxFeedbackAdjoint2 (p : Pauli) (x0 x1 z1 negative includeRecord : Bool) :
    let Q := encode2CommX0 x0 x1 z1 negative
    let anti := xor (p.xBit && z1) (p.zBit && x1)
    let pulled := encode2CommX0 (xor includeRecord anti) x1 z1 negative
    backprop [.mrx none [0], .feedback p [(1, 1)]] 0 Q includeRecord.toNat = some (pulled, 0) ∧
      ∀ i j, Zi.scale 4 (mat2 pulled i j) =
        Zi.add (branch2MRXFeedback p (mat2 Q) false i j)
               (Zi.scale (signInt includeRecord) (branch2MRXFeedback p (mat2 Q) true i j)) := by
  cases p <;> cases x0 <;> cases x1 <;> cases z1 <;> cases negative <;> cases includeRecord <;>
    exact ⟨by decide, fun ⟨i0, i1⟩ ⟨j0, j1⟩ => by cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;> decide⟩

/-! ### Part 3: Required Negative Controls (flipped sign, dropped record, post-only) -/

/-- **Control 1 (Flipped sign):** On `MRX 0; CX rec[-1] 1` with `Q = +Z_1`, the true pulled-back
    operator is `+X_0 Z_1`. Claiming flipped sign `-X_0 Z_1` fails BOTH `backprop` AND the exact
    Kraus branch matrix equation. -/
theorem neg_flipped_sign :
    let Q := encode2CommX0 false false true false       -- +Z_1
    let wrong := encode2CommX0 true false true true     -- -X_0 Z_1 (flipped sign)
    backprop [.mrx none [0], .feedback .X [(1, 1)]] 0 Q 0 ≠ some (wrong, 0) ∧
      ∃ i j, Zi.scale 4 (mat2 wrong i j) ≠
        Zi.add (branch2MRXFeedback .X (mat2 Q) false i j)
               (branch2MRXFeedback .X (mat2 Q) true i j) := by
  refine ⟨by decide, (false, false), (true, false), by decide⟩

/-- **Control 2a (Dropped record on `MRX`):** Asking for `rec[0]` (`R = 1`) on `MRX 0` with `Q = +I`
    while claiming input `+I` (dropping `X_0`) fails BOTH `backprop` and the exact Kraus adjoint. -/
theorem neg_dropped_record_mrx :
    backprop [.mrx none [0]] 0 (encodeX1 false false) 1 ≠ some (encodeX1 false false, 0) ∧
      ∃ i j, 4 * matX1 (encodeX1 false false) i j ≠
        branch2MRX (matX1 (encodeX1 false false)) false i j +
          signInt true * branch2MRX (matX1 (encodeX1 false false)) true i j := by
  refine ⟨by decide, false, false, by decide⟩

/-- **Control 2b (Dropped record on feedback):** On `MRX 0; CX rec[-1] 1` with `Q = +Z_1`,
    dropping the record feedback (claiming `+Z_1` pulls back to `+Z_1` instead of `+X_0 Z_1`)
    fails BOTH `backprop` and the exact Kraus adjoint. -/
theorem neg_dropped_record_feedback :
    let Q := encode2CommX0 false false true false       -- +Z_1
    backprop [.mrx none [0], .feedback .X [(1, 1)]] 0 Q 0 ≠ some (Q, 0) ∧
      ∃ i j, Zi.scale 4 (mat2 Q i j) ≠
        Zi.add (branch2MRXFeedback .X (mat2 Q) false i j)
               (branch2MRXFeedback .X (mat2 Q) true i j) := by
  refine ⟨by decide, (false, false), (false, false), by decide⟩

/-- **Control 3a (Post-only anticommuting operator on `MRX`):** `Z_0` anticommutes with the
    post-reset `|+⟩` state, so `backprop [.mrx none [0]] 0 Z_0 0 = none` and its exact Kraus
    adjoint is identically zero (matching no Pauli). -/
theorem neg_post_only_anticomm :
    let Z0 : SPauli := ⟨0, 1, false⟩
    let matZ0 : M2 := fun i j => if i == j then signInt i else 0
    backprop [.mrx none [0]] 0 Z0 0 = none ∧
      ∀ i j, branch2MRX matZ0 false i j + branch2MRX matZ0 true i j = 0 := by
  decide

/-- Exact 2-qubit statevector action `M · |ψ⟩` over `ℤ[i]`. -/
def applyM4 (A : M4) (ψ : Idx2 → Zi) : Idx2 → Zi :=
  fun i => allIdx2.foldl (fun acc j => Zi.add acc (Zi.mul (A i j) (ψ j))) Zi.zero

/-- **Control 3b (Post-only statevector counterexample):** Input `|-, 0⟩` satisfies `Z_1 = +1`
    and after `MRX 0` qubit 0 IS in the post-reset `|+⟩` state (`X_0 = +1`), yet because the
    input violates `X_0 = +1`, the `b = true` Kraus branch (`|+, 1⟩`) is nonzero AND has
    `Z_1` eigenvalue `-1 ≠ +1` after `CX rec[-1] 1`. -/
theorem neg_post_only_statevector :
    let psiMinus0 : Idx2 → Zi := fun (q0, q1) =>
      if q1 then Zi.zero else if q0 then Zi.ofInt (-1) else Zi.one
    let outFalse := applyM4 (kraus2MRXFeedback .X false) psiMinus0
    let outTrue  := applyM4 (kraus2MRXFeedback .X true) psiMinus0
    let X0 := mat2 ⟨1, 0, false⟩
    let Z1 := mat2 ⟨0, 2, false⟩
    -- Branch b=false has zero amplitude, branch b=true is nonzero
    (∀ i, outFalse i = Zi.zero) ∧
    (∃ i, outTrue i ≠ Zi.zero) ∧
    -- Post-reset qubit 0 IS stabilized by +X_0 on the output branch
    (∀ i, applyM4 X0 outTrue i = outTrue i) ∧
    -- Yet +Z_1 FAILS on the output branch (it has eigenvalue -1 instead of +1)
    (∀ i, applyM4 Z1 outTrue i = Zi.neg (outTrue i)) ∧
    (∃ i, applyM4 Z1 outTrue i ≠ outTrue i) := by
  refine ⟨fun ⟨i0, i1⟩ => by cases i0 <;> cases i1 <;> decide,
    ⟨(false, true), by decide⟩,
    fun ⟨i0, i1⟩ => by cases i0 <;> cases i1 <;> decide,
    fun ⟨i0, i1⟩ => by cases i0 <;> cases i1 <;> decide,
    ⟨(false, true), by decide⟩⟩

#print axioms mrxAdjoint1
#print axioms mxAdjoint1
#print axioms mrxFeedbackAdjoint2
#print axioms neg_flipped_sign
#print axioms neg_dropped_record_mrx
#print axioms neg_dropped_record_feedback
#print axioms neg_post_only_anticomm
#print axioms neg_post_only_statevector

end XFeedbackControl
