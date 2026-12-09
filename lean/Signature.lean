import StimCert.Types

namespace Signature
open StimCert

inductive Tree where
  | empty
  | node (key value : Nat) (left right : Tree)

def Tree.lookup : Tree → Nat → Nat
  | .empty, _ => 0
  | .node key value left right, d =>
    if d < key then left.lookup d else if d = key then value else right.lookup d

theorem mask_eq {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have h' := congrArg (fun n : Nat => n ^^^ b) h
  simpa [Nat.xor_assoc] using h'

theorem distance_three (P : DemProblem) (f : Nat → Nat) (zero : f 0 = 0)
    (labels : P.cols.all (fun c => c.obsMask == f c.detMask) = true) :
    P.HasDistanceAtLeast 3 := by
  have label (i : Nat) (hi : i < P.cols.length) :
      (P.colAt i).obsMask = f (P.colAt i).detMask := by
    have hv := (List.all_eq_true.mp labels) P.cols[i] (List.getElem_mem hi)
    simpa [DemProblem.colAt, List.getElem?_eq_getElem hi] using hv
  intro xs bound bad
  obtain ⟨valid, detects, logical⟩ := bad
  cases xs with
  | nil => exact logical rfl
  | cons i rest =>
    have hi := label i (valid i (by simp))
    cases rest with
    | nil =>
      simp [DemProblem.evalList, ColData.xor_zero] at detects logical
      exact logical (hi.trans (by rw [detects, zero]))
    | cons j more =>
      have hj := label j (valid j (by simp))
      cases more with
      | nil =>
        simp [DemProblem.evalList, ColData.xor, ColData.zero] at detects logical
        have equal := mask_eq detects
        exact logical (by rw [hi, hj, equal, Nat.xor_self])
      | cons k rem => simp at bound; omega

end Signature
