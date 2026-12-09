/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems (rs9.com.au, lab@rs9.com.au).
Instantiation of `StimCert.StateBridge` on the held-back 41-qubit surface-code lattice-surgery
feedback circuit (`gadget_feedback_xx_d3`, SHA-256 `a5e0ada1bbb6be4c2ba1e420f6d9a676f087bc6566d766ef20a499d6d87be8bd`).

Lifts the flow-level T1, T2, and detector-determinism certificates of `HeldBackGadgetFeedbackCert`
to exact arbitrary-qubit quantum statevector / Kraus-branch theorems covering all 41 qubits,
including `MR`, `M`, `R`, `H`, `CX`, and classically controlled Pauli feedback
`CX rec[-3] 4 rec[-3] 11 rec[-3] 18`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import StateBridge
import HeldBackGadgetFeedbackCert

namespace StimCert.InstantiateHeldBack

open StimCert.Frontend StimCert.Gen StimCert.StateBridge StimCertOut

theorem h_progWF : ProgWF (suffixOf prog claim) (mcAtCut prog claim) :=
  checkProgWF_sound _ _ (by decide +kernel)

theorem h_allDetsWF : ∀ e ∈ detList prog, ProgWF (prog.take e.1) 0 := by
  have hall : (detList prog).all (fun e => checkProgWF (prog.take e.1) 0) = true := by
    decide +kernel
  intro e he
  exact checkProgWF_sound _ _ (List.all_eq_true.mp hall e he)

theorem h_t1_flow : T1 prog claim := checkFlow_sound h_t1

theorem h_t2_flow : T2 prog claim := t2_of_check h_t2

theorem h_dets_flow : DetectorsDeterministic prog claim.startStabs := checkDets_sound h_dets

/-- Witness that the held-back 41-qubit circuit actively contains classically controlled Pauli feedback. -/
theorem gadget_feedback_has_feedback_inst :
    StimInst.feedback .X [(3, 4), (3, 11), (3, 18)] ∈ prog := by
  have h : prog.any (fun i => decide (i = StimInst.feedback .X [(3, 4), (3, 11), (3, 18)])) = true := by
    decide +kernel
  obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h
  exact (of_decide_eq_true heq) ▸ hi

/-- **State-level T1 on 41-qubit `gadget_feedback_xx_d3`:**
    For any input quantum statevector `ψ` in the 39-generator input code space
    with logical `+X2*X4*X9*X11*X16*X18` eigenvalue `(-1)^m`, every nonzero Kraus branch
    of the full circuit deterministically reports `recParity (recMask [7, 9, 10, 12]) rec = m`. -/
theorem gadget_feedback_T1_state {m : Bool} {rec : Nat → Bool} {ψ ψ' : State}
    (hcode : InCodeSpace claim.inStabs claim.inStabRecs rec ψ)
    (hmeas : IsEigenstate (SPauli.ps "+X2*X4*X9*X11*X16*X18") m ψ)
    (hexec : ExecProg prog 0 ψ rec ψ')
    (hnz : ∃ x, ψ' x ≠ C8.zero) :
    recParity (recMask [7, 9, 10, 12]) rec = m := by
  have hmeas' : IsEigenstate claim.measured m ψ := by
    rw [binding_measured.1]; exact hmeas
  have hres := T1_state_sound h_progWF h_code h_t1_flow hcode hmeas' hexec hnz
  rw [binding_measured.2.1, binding_measured.2.2, Bool.xor_false] at hres
  exact hres

/-- **State-level T2 on 41-qubit `gadget_feedback_xx_d3`:**
    On every Kraus branch from any input code state `ψ`:
    - All 16 output stabilizers hold on `ψ'` with their exact record-parity signs `[63]..[78]`;
    - All 3 surviving logicals (`+X2*X9*X16`, `+X4*X11*X18`, `+Z0*Z1*Z2*Z4*Z5*Z6`) preserve their
      exact eigenvalues `(-1)^m`;
    - The post-measurement stabilizer `+X2*X4*X9*X11*X16*X18` stabilizes `ψ'` with the reported
      measurement outcome sign `(-1)^(recParity (recMask [7, 9, 10, 12]) rec)`. -/
theorem gadget_feedback_T2_state {rec : Nat → Bool} {ψ ψ' : State}
    (hcode : InCodeSpace claim.inStabs claim.inStabRecs rec ψ)
    (hexec : ExecProg prog 0 ψ rec ψ') :
    (∀ o ∈ claim.outStabs, IsEigenstate o.outOp (recParity (recMask o.recs) rec) ψ') ∧
    (∀ r ∈ claim.residuals, ∀ m : Bool, IsEigenstate r.inOp m ψ →
      IsEigenstate r.outOp (xor m (recParity (recMask r.recs) rec)) ψ') ∧
    IsEigenstate (SPauli.ps "+X2*X4*X9*X11*X16*X18") (recParity (recMask [7, 9, 10, 12]) rec) ψ' := by
  obtain ⟨hOut, hRes, hPost⟩ := T2_state_sound h_progWF h_code h_t2_flow hcode hexec
  refine ⟨hOut, hRes, ?_⟩
  have hmem : SPauli.ps "+X2*X4*X9*X11*X16*X18" ∈ claim.postMeas := by
    rw [binding_post_measurement]; exact List.mem_cons_self ..
  have hp := hPost _ hmem
  rw [binding_measured.2.1, binding_measured.2.2, Bool.xor_false] at hp
  exact hp

/-- **Combined T1+T2 Projection Theorem on 41-qubit `gadget_feedback_xx_d3`:**
    On every nonzero Kraus branch from an input code state `ψ` with logical `+X2*X4*X9*X11*X16*X18`
    eigenvalue `(-1)^m`, the output state `ψ'` is an exact `(-1)^m` eigenstate of
    `+X2*X4*X9*X11*X16*X18`. -/
theorem gadget_feedback_post_matches_input {m : Bool} {rec : Nat → Bool} {ψ ψ' : State}
    (hcode : InCodeSpace claim.inStabs claim.inStabRecs rec ψ)
    (hmeas : IsEigenstate (SPauli.ps "+X2*X4*X9*X11*X16*X18") m ψ)
    (hexec : ExecProg prog 0 ψ rec ψ')
    (hnz : ∃ x, ψ' x ≠ C8.zero) :
    IsEigenstate (SPauli.ps "+X2*X4*X9*X11*X16*X18") m ψ' := by
  have hout := gadget_feedback_T1_state hcode hmeas hexec hnz
  have hpost := (gadget_feedback_T2_state hcode hexec).2.2
  rw [hout] at hpost
  exact hpost

/-- **State-level Detector Determinism on 41-qubit `gadget_feedback_xx_d3`:**
    For every one of the 72 detectors in `detList prog`, there exists a uniform bit `b : Bool`
    (independent of `rec`, `ψ`, and `ψ'`) equal to its record parity on every nonzero Kraus
    branch starting from any state in `InCodeSpace claim.startStabs`. -/
theorem gadget_feedback_detectors_state :
    ∀ e ∈ detList prog, ∃ b : Bool, ∀ (rec : Nat → Bool) (ψ ψ' : State),
      InCodeSpace claim.startStabs (claim.startStabs.map (fun _ => [])) rec ψ →
      ExecProg (prog.take e.1) 0 ψ rec ψ' →
      (∃ x, ψ' x ≠ C8.zero) →
      recParity (recMask e.2) rec = b := by
  intro e he
  exact detectors_state_sound h_start_comm h_dets_flow e he (h_allDetsWF e he)

#print axioms gadget_feedback_has_feedback_inst
#print axioms gadget_feedback_T1_state
#print axioms gadget_feedback_T2_state
#print axioms gadget_feedback_post_matches_input
#print axioms gadget_feedback_detectors_state

end StimCert.InstantiateHeldBack
