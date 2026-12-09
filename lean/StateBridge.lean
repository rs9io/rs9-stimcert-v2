/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems (rs9.com.au, lab@rs9.com.au).
Exact quantum statevector and Kraus-branch soundness bridge for StimCert.Gen.Flow.

Proves that StimCert's Heisenberg stabilizer-flow checker (`backprop`, `Flow`, `T1`, `T2`,
`DetectorsDeterministic`) implies exact eigenstate and measurement-outcome equations on
arbitrary-qubit quantum statevectors over the exact cyclotomic field `ℚ[ω]` (`ω = e^{iπ/4}`,
`ω⁴ = -1`), covering arbitrary passive qubits, Clifford gates (`H`, `S`, `CX`, `CZ`),
projective measurements (`M`, `MX`), resets (`R`, `RX`), measure-and-reset (`MR`, `MRX`),
record-conditioned Pauli feedback (`CX`/`CY`/`CZ rec[-k] q`), and sequential composition.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import StimCert.Gen.Claim

namespace StimCert.StateBridge

open StimCert.Frontend StimCert.Gen

/-! ### Part 1: Exact Cyclotomic Scalars `ℚ[ω]` (`ω⁴ = -1`, `i = ω²`, `1/√2 = (ω - ω³)/2`) -/

structure C8 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq, Repr

namespace C8

def zero : C8 := ⟨0, 0, 0, 0⟩
def one : C8 := ⟨1, 0, 0, 0⟩
def negOne : C8 := ⟨-1, 0, 0, 0⟩
def imag : C8 := ⟨0, 0, 1, 0⟩
def half : C8 := ⟨1/2, 0, 0, 0⟩
def invSqrt2 : C8 := ⟨0, 1/2, 0, -1/2⟩

def add (x y : C8) : C8 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : C8) : C8 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def neg (x : C8) : C8 := ⟨-x.a, -x.b, -x.c, -x.d⟩

def mul (x y : C8) : C8 :=
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

def conj (x : C8) : C8 := ⟨x.a, -x.d, -x.c, -x.b⟩

def sign (b : Bool) : C8 := if b then negOne else one

def powI (k : Nat) : C8 :=
  match k % 4 with
  | 0 => one
  | 1 => imag
  | 2 => negOne
  | _ => neg imag

theorem ext {x y : C8} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

theorem add_comm (x y : C8) : add x y = add y x := by
  cases x; cases y; apply ext <;> simp [add] <;> grind

theorem add_assoc (x y z : C8) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; apply ext <;> simp [add] <;> grind

theorem mul_comm (x y : C8) : mul x y = mul y x := by
  cases x; cases y; apply ext <;> simp [mul] <;> grind

theorem mul_assoc (x y z : C8) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z; apply ext <;> simp [mul] <;> grind

theorem one_mul (x : C8) : mul one x = x := by
  cases x; apply ext <;> simp [mul, one] <;> grind

theorem mul_one (x : C8) : mul x one = x := by
  cases x; apply ext <;> simp [mul, one] <;> grind

theorem zero_mul (x : C8) : mul zero x = zero := by
  cases x; apply ext <;> simp [mul, zero] <;> grind

theorem mul_zero (x : C8) : mul x zero = zero := by
  cases x; apply ext <;> simp [mul, zero] <;> grind

theorem negOne_mul (x : C8) : mul negOne x = neg x := by
  cases x; apply ext <;> simp [mul, negOne, neg] <;> grind

theorem neg_mul (x y : C8) : mul (neg x) y = neg (mul x y) := by
  cases x; cases y; apply ext <;> simp [mul, neg] <;> grind

theorem mul_neg (x y : C8) : mul x (neg y) = neg (mul x y) := by
  cases x; cases y; apply ext <;> simp [mul, neg] <;> grind

theorem left_distrib (x y z : C8) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z; apply ext <;> simp [mul, add] <;> grind

theorem left_distrib_sub (x y z : C8) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  cases x; cases y; cases z; apply ext <;> simp [mul, sub] <;> grind

theorem invSqrt2_sq : mul invSqrt2 invSqrt2 = half := by
  apply ext <;> simp [mul, invSqrt2, half] <;> grind

theorem imag_sq : mul imag imag = negOne := by
  apply ext <;> simp [mul, imag, negOne] <;> grind

theorem neg_eq_self_imp_zero {x : C8} (h : neg x = x) : x = zero := by
  cases x with | mk a b c d =>
  simp only [neg, C8.mk.injEq] at h
  apply ext <;> simp [zero] <;> grind

theorem sign_eq_of_nonzero {b : Bool} {x : C8} (hx : x ≠ zero) (h : mul (sign b) x = x) :
    b = false := by
  cases b with
  | false => rfl
  | true =>
    simp only [sign, ↓reduceIte, negOne_mul] at h
    exact absurd (neg_eq_self_imp_zero h) hx

theorem sign_xor (a b : Bool) : sign (xor a b) = mul (sign a) (sign b) := by
  cases a <;> cases b <;> apply ext <;> simp [sign, mul, one, negOne] <;> grind

theorem sign_as_powI (b : Bool) : sign b = powI (if b then 2 else 0) := by
  cases b <;> rfl

theorem powI_mod4 (k : Nat) : powI (k % 4) = powI k := by
  unfold powI
  simp

theorem powI_add (j k : Nat) : powI (j + k) = mul (powI j) (powI k) := by
  have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hj with hj | hj | hj | hj <;> rcases hk with hk | hk | hk | hk <;>
    (have hjk : (j + k) % 4 = (j % 4 + k % 4) % 4 := Nat.add_mod j k 4;
     unfold powI; rw [hjk, hj, hk];
     apply ext <;> simp [mul, one, imag, negOne, neg] <;> grind)

theorem powI_two_mul (k : Nat) : powI (2 * k) = sign (k % 2 == 1) := by
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h | h
  · have h4 : (2 * k) % 4 = 0 := by omega
    unfold powI; rw [h4, h]; rfl
  · have h4 : (2 * k) % 4 = 2 := by omega
    unfold powI; rw [h4, h]; rfl

theorem powI_congr {j k : Nat} (h : j % 4 = k % 4) : powI j = powI k := by
  unfold powI; rw [h]

theorem half_add_half_eq_one (x : C8) : add (mul half x) (mul half x) = x := by
  cases x; apply ext <;> simp [add, mul, half] <;> grind

theorem half_add_sub_cancel (x y : C8) :
    add (mul half (add x y)) (mul half (sub x y)) = x := by
  cases x; cases y; apply ext <;> simp [add, sub, mul, half] <;> grind

theorem half_idemp_add (x y : C8) :
    mul half (add (mul half (add x y)) (mul half (add y x))) = mul half (add x y) := by
  cases x; cases y; apply ext <;> simp [add, mul, half] <;> grind

theorem add_neg_eq_sub (x y : C8) : add x (neg y) = sub x y := by
  cases x; cases y; apply ext <;> simp [add, neg, sub] <;> grind

theorem sub_neg_eq_add (x y : C8) : sub x (neg y) = add x y := by
  cases x; cases y; apply ext <;> simp [add, neg, sub] <;> grind

theorem neg_add (x y : C8) : neg (add x y) = sub (neg x) y := by
  cases x; cases y; apply ext <;> simp [add, neg, sub] <;> grind

theorem neg_sub (x y : C8) : neg (sub x y) = sub y x := by
  cases x; cases y; apply ext <;> simp [neg, sub] <;> grind

theorem add_neg_left (x y : C8) : add (neg x) y = sub y x := by
  cases x; cases y; apply ext <;> simp [add, neg, sub] <;> grind

theorem sub_neg_left (x y : C8) : sub (neg x) (neg y) = sub y x := by
  cases x; cases y; apply ext <;> simp [neg, sub] <;> grind

theorem neg_neg (x : C8) : neg (neg x) = x := by
  cases x; apply ext <;> simp [neg]

theorem half_idemp_sub (x y : C8) :
    mul half (sub (mul half (sub x y)) (mul half (sub y x))) = mul half (sub x y) := by
  cases x; cases y; apply ext <;> simp [sub, mul, half] <;> grind

end C8

/-! ### Part 2: Bitwise, Popcount, and Record-Parity Lemmas -/

abbrev maxIdx : Nat := 1048576

theorem flipBit_invol (n q : Nat) : flipBit (flipBit n q) q = n := by
  unfold flipBit
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem flipBit_comm (n q1 q2 : Nat) : flipBit (flipBit n q1) q2 = flipBit (flipBit n q2) q1 := by
  unfold flipBit
  rw [Nat.xor_assoc, Nat.xor_comm (1 <<< q1), ← Nat.xor_assoc]

theorem testBit_one_shiftLeft (q i : Nat) : (1 <<< q).testBit i = (q == i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : q = i
  · subst h; simp
  · simp [h, beq_false_of_ne h]

theorem testBit_flipBit (n q i : Nat) :
    (flipBit n q).testBit i = if i == q then !(n.testBit i) else n.testBit i := by
  unfold flipBit
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases h : i = q
  · subst h; simp
  · have h1 : (q == i) = false := beq_false_of_ne (Ne.symm h)
    have h2 : (i == q) = false := beq_false_of_ne h
    simp [h1, h2]

theorem testBit_flipBit_self (n q : Nat) : (flipBit n q).testBit q = !(n.testBit q) := by
  simp [testBit_flipBit]

theorem testBit_flipBit_ne (n q i : Nat) (h : i ≠ q) : (flipBit n q).testBit i = n.testBit i := by
  have h1 : (i == q) = false := beq_false_of_ne h
  simp [testBit_flipBit, h1]

theorem testBit_setBitTo (n q : Nat) (b : Bool) (i : Nat) :
    (setBitTo n q b).testBit i = if i == q then b else n.testBit i := by
  unfold setBitTo
  split
  · rename_i heq
    by_cases h : i = q
    · subst h; simp_all
    · have h1 : (i == q) = false := beq_false_of_ne h
      simp [h1]
  · rename_i hne
    rw [testBit_flipBit]
    by_cases h : i = q
    · subst h
      have : n.testBit i ≠ b := by simpa using hne
      cases hb : n.testBit i <;> cases b <;> simp_all
    · have h1 : (i == q) = false := beq_false_of_ne h
      simp [h1]

theorem setBitTo_eq_self {n q : Nat} {b : Bool} (h : n.testBit q = b) :
    setBitTo n q b = n := by
  unfold setBitTo; simp [h]

theorem setBitTo_eq_flipBit {n q : Nat} {b : Bool} (h : n.testBit q = !b) :
    setBitTo n q b = flipBit n q := by
  unfold setBitTo
  cases b <;> simp [h]

theorem setBitTo_flipBit_self (n q : Nat) (b : Bool) :
    setBitTo (flipBit n q) q b = setBitTo n q b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_setBitTo, testBit_setBitTo]
  by_cases h : i = q
  · subst h; simp
  · have h1 : (i == q) = false := beq_false_of_ne h
    simp [h1, testBit_flipBit_ne n q i h]

theorem setBitTo_xor_comm (x m q : Nat) (b : Bool) (hm : m.testBit q = false) :
    setBitTo (x ^^^ m) q b = (setBitTo x q b) ^^^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_setBitTo, Nat.testBit_xor, Nat.testBit_xor, testBit_setBitTo]
  by_cases h : i = q
  · subst h; simp [hm]
  · have h1 : (i == q) = false := beq_false_of_ne h
    simp [h1]

theorem popcountF_flipBit : ∀ (f n q : Nat), q < f →
    if n.testBit q then popcountF f (flipBit n q) + 1 = popcountF f n
    else popcountF f (flipBit n q) = popcountF f n + 1
  | 0, _, _, hq => by omega
  | f + 1, n, 0, _ => by
    rw [popcountF_succ, popcountF_succ]
    have hdiv : flipBit n 0 / 2 = n / 2 := by
      unfold flipBit
      have h1 : (1 <<< 0) = 1 := rfl
      rw [h1, Nat.xor_div_two]
      simp
    have hmod : (flipBit n 0) % 2 = (n % 2 + 1) % 2 := by
      unfold flipBit
      have hs0 : (1 <<< 0) = 1 := rfl
      rw [hs0, xor_mod_two]
    rw [hdiv, hmod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0] <;> omega
  | f + 1, n, q + 1, hq => by
    rw [popcountF_succ, popcountF_succ]
    have hshift : 1 <<< (q + 1) = (1 <<< q) * 2 := by
      rw [Nat.shiftLeft_succ, Nat.mul_comm]
    have hmod : (flipBit n (q + 1)) % 2 = n % 2 := by
      unfold flipBit
      rw [xor_mod_two, hshift]
      omega
    have hdiv : (flipBit n (q + 1)) / 2 = flipBit (n / 2) q := by
      unfold flipBit
      rw [Nat.xor_div_two, hshift, Nat.mul_div_cancel _ (by omega)]
    have htb : n.testBit (q + 1) = (n / 2).testBit q := by
      rw [Nat.testBit_succ]
    rw [hmod, hdiv, htb]
    have ih := popcountF_flipBit f (n / 2) q (by omega)
    cases hbit : (n / 2).testBit q <;> simp_all <;> omega

theorem popcount_flipBit_mod4 (n q : Nat) (hq : q < maxIdx) :
    popcount (flipBit n q) % 4 =
      (if n.testBit q then (popcount n + 3) % 4 else (popcount n + 1) % 4) := by
  have h := popcountF_flipBit 1048576 n q hq
  unfold popcount
  cases hbit : n.testBit q <;> simp_all <;> omega

theorem popcount_setBitTo_false_mod4 (n q : Nat) (hq : q < maxIdx) :
    popcount (setBitTo n q false) % 4 =
      (if n.testBit q then (popcount n + 3) % 4 else popcount n % 4) := by
  cases h : n.testBit q
  · rw [setBitTo_eq_self h]; simp
  · rw [setBitTo_eq_flipBit (by simp [h]), popcount_flipBit_mod4 n q hq, h]; simp

theorem popcount_and_flipBit_mod4 (a b q : Nat) (hq : q < maxIdx) :
    popcount (a &&& flipBit b q) % 4 =
      if a.testBit q then
        (if b.testBit q then (popcount (a &&& b) + 3) % 4 else (popcount (a &&& b) + 1) % 4)
      else popcount (a &&& b) % 4 := by
  cases ha : a.testBit q
  · have heq : a &&& flipBit b q = a &&& b := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and, testBit_flipBit]
      by_cases hi : i = q
      · subst hi; simp [ha]
      · have hne : (i == q) = false := beq_false_of_ne hi
        simp [hne]
    simp [heq]
  · have heq : a &&& flipBit b q = flipBit (a &&& b) q := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, testBit_flipBit, testBit_flipBit, Nat.testBit_and]
      by_cases hi : i = q
      · subst hi; simp [ha]
      · have hne : (i == q) = false := beq_false_of_ne hi
        simp [hne]
    rw [heq, popcount_flipBit_mod4 (a &&& b) q hq, Nat.testBit_and, ha]
    simp

theorem popcount_and_flipBit_mod2 (a b q : Nat) (hq : q < maxIdx) :
    popcount (a &&& flipBit b q) % 2 =
      if a.testBit q then (popcount (a &&& b) + 1) % 2 else popcount (a &&& b) % 2 := by
  have h := popcount_and_flipBit_mod4 a b q hq
  cases ha : a.testBit q <;> cases hb : b.testBit q <;> simp_all <;> omega

theorem mod_two_and (a b : Nat) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have h := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc | hc <;>
  simp_all

theorem popcountF_pauli_parity : ∀ (f px pz qx qz : Nat),
    (popcountF f (px &&& pz) + popcountF f (qx &&& qz) + popcountF f ((px ^^^ qx) &&& (pz ^^^ qz))) % 2 =
      popcountF f ((px &&& qz) ^^^ (pz &&& qx)) % 2
  | 0, _, _, _, _ => rfl
  | f + 1, px, pz, qx, qz => by
    rw [popcountF_succ, popcountF_succ, popcountF_succ, popcountF_succ]
    simp only [Nat.and_div_two, Nat.xor_div_two]
    have ih := popcountF_pauli_parity f (px / 2) (pz / 2) (qx / 2) (qz / 2)
    have hbit : ((px &&& pz) % 2 + (qx &&& qz) % 2 + ((px ^^^ qx) &&& (pz ^^^ qz)) % 2) % 2 =
        ((px &&& qz) ^^^ (pz &&& qx)) % 2 := by
      rw [mod_two_and, mod_two_and, mod_two_and, xor_mod_two, xor_mod_two, xor_mod_two,
        mod_two_and, mod_two_and]
      rcases Nat.mod_two_eq_zero_or_one px with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one pz with h2 | h2 <;>
      rcases Nat.mod_two_eq_zero_or_one qx with h3 | h3 <;>
      rcases Nat.mod_two_eq_zero_or_one qz with h4 | h4 <;>
      simp [h1, h2, h3, h4]
    omega

/-- Parity of classical measurement outcomes `rec` selected by bitmask `mask`. -/
def recParityF : Nat → Nat → (Nat → Bool) → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, mask, rec, idx =>
    if mask == 0 then false
    else xor (if mask % 2 == 1 then rec idx else false) (recParityF f (mask / 2) rec (idx + 1))

def recParity (mask : Nat) (rec : Nat → Bool) : Bool :=
  recParityF maxIdx mask rec 0

theorem recParityF_zero_mask : ∀ f rec idx, recParityF f 0 rec idx = false
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem recParityF_succ (f mask : Nat) (rec : Nat → Bool) (idx : Nat) :
    recParityF (f + 1) mask rec idx =
      xor (if mask % 2 == 1 then rec idx else false) (recParityF f (mask / 2) rec (idx + 1)) := by
  rw [recParityF]
  by_cases h : mask = 0
  · subst h; simp [recParityF_zero_mask]
  · simp [h]

theorem recParityF_xor : ∀ (f a b : Nat) (rec : Nat → Bool) (idx : Nat),
    recParityF f (a ^^^ b) rec idx = xor (recParityF f a rec idx) (recParityF f b rec idx)
  | 0, _, _, _, _ => rfl
  | f + 1, a, b, rec, idx => by
    rw [recParityF_succ, recParityF_succ, recParityF_succ, Nat.xor_div_two]
    have ih := recParityF_xor f (a / 2) (b / 2) rec (idx + 1)
    have hmod := xor_mod_two a b
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    cases rec idx <;> cases recParityF f (a / 2) rec (idx + 1) <;>
    cases recParityF f (b / 2) rec (idx + 1) <;> simp_all

theorem recParity_zero (rec : Nat → Bool) : recParity 0 rec = false := rfl

theorem recParity_xor (a b : Nat) (rec : Nat → Bool) :
    recParity (a ^^^ b) rec = xor (recParity a rec) (recParity b rec) :=
  recParityF_xor maxIdx a b rec 0

theorem recParityF_one_shiftLeft : ∀ (f r : Nat) (rec : Nat → Bool) (idx : Nat), r < f →
    recParityF f (1 <<< r) rec idx = rec (idx + r)
  | 0, _, _, _, hr => by omega
  | f + 1, 0, rec, idx, _ => by
    rw [recParityF_succ]
    have h1 : (1 <<< 0) = 1 := rfl
    rw [h1]
    simp [recParityF_zero_mask]
  | f + 1, r + 1, rec, idx, hr => by
    rw [recParityF_succ]
    have hshift : 1 <<< (r + 1) = (1 <<< r) * 2 := by rw [Nat.shiftLeft_succ, Nat.mul_comm]
    have hmod : (1 <<< (r + 1)) % 2 = 0 := by rw [hshift]; omega
    have hdiv : (1 <<< (r + 1)) / 2 = 1 <<< r := by rw [hshift, Nat.mul_div_cancel _ (by omega)]
    rw [hmod, hdiv]
    change xor false (recParityF f (1 <<< r) rec (idx + 1)) = rec (idx + (r + 1))
    rw [Bool.false_xor, recParityF_one_shiftLeft f r rec (idx + 1) (by omega)]
    congr 1; omega

theorem recParity_flipBit (mask r : Nat) (rec : Nat → Bool) (hr : r < maxIdx) :
    recParity (flipBit mask r) rec = xor (recParity mask rec) (rec r) := by
  unfold flipBit recParity
  rw [recParityF_xor, recParityF_one_shiftLeft maxIdx r rec 0 hr]
  simp

/-! ### Part 3: Arbitrary-Qubit Quantum Statevectors, Paulis, Clifford Gates, and Kraus Operators -/

/-- Arbitrary-qubit quantum statevector over `ℚ[ω]`, indexed by computational basis bitstrings `x : Nat`. -/
abbrev State := Nat → C8

def scaleState (c : C8) (ψ : State) : State := fun x => C8.mul c (ψ x)

/-- Exact action of `SPauli` `P = (-1)^neg · i^(popcount(x ∧ z)) · X^x · Z^z` on `ψ`. -/
def pauliPhase (P : SPauli) (k : Nat) : C8 :=
  C8.powI (popcount (P.x &&& P.z) + 2 * (P.neg.toNat + popcount (P.z &&& k)))

def applyPauli (P : SPauli) (ψ : State) : State := fun y =>
  C8.mul (pauliPhase P (y ^^^ P.x)) (ψ (y ^^^ P.x))

/-- `ψ` is a `(-1)^m` eigenstate of `P` (exact vector equality on every computational basis component). -/
def IsEigenstate (P : SPauli) (m : Bool) (ψ : State) : Prop :=
  applyPauli P ψ = scaleState (C8.sign m) ψ

theorem applyPauli_scale (P : SPauli) (c : C8) (ψ : State) :
    applyPauli P (scaleState c ψ) = scaleState c (applyPauli P ψ) := by
  funext y
  simp only [applyPauli, scaleState]
  rw [← C8.mul_assoc, C8.mul_comm (pauliPhase P _) c, C8.mul_assoc]

theorem applyPauli_one (ψ : State) : applyPauli SPauli.one ψ = ψ := by
  funext y
  simp only [applyPauli, SPauli.one, pauliPhase, Nat.and_zero, Nat.zero_and, Nat.xor_zero,
    Bool.toNat_false, popcount, popcountF_zero_arg]
  exact C8.one_mul (ψ y)

theorem applyPauli_signedOne (b : Bool) (ψ : State) :
    applyPauli (SPauli.signedOne b) ψ = scaleState (C8.sign b) ψ := by
  funext y
  simp only [applyPauli, SPauli.signedOne, pauliPhase, scaleState, Nat.and_zero, Nat.zero_and,
    Nat.xor_zero, popcount, popcountF_zero_arg, Nat.zero_add, Nat.add_zero]
  cases b <;> rfl

theorem applyPauli_withFlip (P : SPauli) (b : Bool) (ψ : State) :
    applyPauli (P.withFlip b) ψ = scaleState (C8.sign b) (applyPauli P ψ) := by
  funext y
  simp only [applyPauli, SPauli.withFlip, pauliPhase, scaleState]
  rw [← C8.mul_assoc, C8.sign_as_powI, ← C8.powI_add]
  congr 1
  apply C8.powI_congr
  cases P.neg <;> cases b <;> simp <;> omega

theorem isEigenstate_one (ψ : State) : IsEigenstate SPauli.one false ψ := by
  unfold IsEigenstate
  rw [applyPauli_one]
  funext y; simp [scaleState, C8.sign, C8.one_mul]

theorem isEigenstate_signedOne (b : Bool) (ψ : State) :
    IsEigenstate (SPauli.signedOne b) b ψ := by
  unfold IsEigenstate
  exact applyPauli_signedOne b ψ

theorem isEigenstate_withFlip {P : SPauli} {m b : Bool} {ψ : State}
    (h : IsEigenstate P m ψ) : IsEigenstate (P.withFlip b) (xor m b) ψ := by
  unfold IsEigenstate at h ⊢
  rw [applyPauli_withFlip, h]
  funext y
  simp only [scaleState]
  rw [← C8.mul_assoc, C8.mul_comm (C8.sign b) (C8.sign m), ← C8.sign_xor]

theorem eigen_one_forces_false {m : Bool} {ψ : State}
    (h : IsEigenstate SPauli.one m ψ) (hnz : ∃ x, ψ x ≠ C8.zero) : m = false := by
  obtain ⟨x, hx⟩ := hnz
  unfold IsEigenstate at h
  rw [applyPauli_one] at h
  have h1 := congrFun h x
  simp only [scaleState] at h1
  exact C8.sign_eq_of_nonzero hx h1.symm

/-- Exact composition of commuting Pauli operators: `applyPauli (P.mul Q) = applyPauli P ∘ applyPauli Q`. -/
theorem applyPauli_mul_comm (P Q : SPauli) (hcomm : P.anticomm Q = false) (ψ : State) :
    applyPauli (P.mul Q) ψ = applyPauli P (applyPauli Q ψ) := by
  funext y
  simp only [applyPauli, SPauli.mul]
  rw [← C8.mul_assoc]
  have hxor : y ^^^ (P.x ^^^ Q.x) = (y ^^^ P.x) ^^^ Q.x := (Nat.xor_assoc y P.x Q.x).symm
  rw [hxor]
  congr 1
  unfold pauliPhase
  rw [← C8.powI_add]
  apply C8.powI_congr
  let k := (y ^^^ P.x) ^^^ Q.x
  have hkx : y ^^^ P.x = k ^^^ Q.x := by
    simp only [k]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h_pz_kx : popcount (P.z &&& (y ^^^ P.x)) % 2 =
      (popcount (P.z &&& k) + popcount (P.z &&& Q.x)) % 2 := by
    rw [hkx, Nat.and_xor_distrib_left]
    exact popcountF_xor 1048576 (P.z &&& k) (P.z &&& Q.x)
  have h_z3_k : popcount ((P.z ^^^ Q.z) &&& k) % 2 =
      (popcount (P.z &&& k) + popcount (Q.z &&& k)) % 2 := by
    rw [Nat.and_xor_distrib_right]
    exact popcountF_xor 1048576 (P.z &&& k) (Q.z &&& k)
  have h_even : (popcount (P.x &&& P.z) + popcount (Q.x &&& Q.z) +
      popcount ((P.x ^^^ Q.x) &&& (P.z ^^^ Q.z))) % 2 = 0 := by
    have hp := popcountF_pauli_parity 1048576 P.x P.z Q.x Q.z
    unfold SPauli.anticomm parityBit popcount at hcomm
    have hc : popcountF 1048576 ((P.x &&& Q.z) ^^^ (P.z &&& Q.x)) % 2 = 0 := by
      have h01 := Nat.mod_two_eq_zero_or_one (popcountF 1048576 ((P.x &&& Q.z) ^^^ (P.z &&& Q.x)))
      rcases h01 with h0 | h1
      · exact h0
      · simp [h1] at hcomm
    unfold popcount
    omega
  let e := popcount (P.x &&& P.z) + popcount (Q.x &&& Q.z)
            + 2 * ((if P.neg then 1 else 0) + (if Q.neg then 1 else 0) + popcount (P.z &&& Q.x))
            + 3 * popcount ((P.x ^^^ Q.x) &&& (P.z ^^^ Q.z))
  have he_even : e % 2 = 0 := by dsimp only [e]; omega
  have hneg : (decide (e % 4 ≥ 2)).toNat * 2 = e % 4 := by
    have h4 : e % 4 = 0 ∨ e % 4 = 2 := by omega
    rcases h4 with h0 | h0 <;> simp [h0]
  have hpn : P.neg.toNat = if P.neg then 1 else 0 := by cases P.neg <;> rfl
  have hqn : Q.neg.toNat = if Q.neg then 1 else 0 := by cases Q.neg <;> rfl
  dsimp only [e, k] at hneg he_even h_pz_kx h_z3_k ⊢
  omega

theorem isEigenstate_mul_comm {P Q : SPauli} {mp mq : Bool} {ψ : State}
    (hcomm : P.anticomm Q = false) (hP : IsEigenstate P mp ψ) (hQ : IsEigenstate Q mq ψ) :
    IsEigenstate (P.mul Q) (xor mp mq) ψ := by
  unfold IsEigenstate at hP hQ ⊢
  rw [applyPauli_mul_comm P Q hcomm, hQ, applyPauli_scale, hP]
  funext y
  simp only [scaleState]
  rw [← C8.mul_assoc, C8.mul_comm (C8.sign mq) (C8.sign mp), ← C8.sign_xor]

/-! ### Part 4: Exact Quantum Gates & Kraus Operators on Arbitrary-Qubit States -/

/-- Hadamard `H` on qubit `q`. -/
def applyH (q : Nat) (ψ : State) : State := fun x =>
  if x.testBit q then
    C8.mul C8.invSqrt2 (C8.sub (ψ (flipBit x q)) (ψ x))
  else
    C8.mul C8.invSqrt2 (C8.add (ψ x) (ψ (flipBit x q)))

/-- Phase gate `S` on qubit `q`. -/
def applyS (q : Nat) (ψ : State) : State := fun x =>
  if x.testBit q then C8.mul C8.imag (ψ x) else ψ x

/-- CNOT `CX c t` on control `c`, target `t`. -/
def applyCX (c t : Nat) (ψ : State) : State := fun x =>
  if x.testBit c then ψ (flipBit x t) else ψ x

/-- Controlled-Z `CZ a b` on qubits `a, b`. -/
def applyCZ (a b : Nat) (ψ : State) : State := fun x =>
  if x.testBit a && x.testBit b then C8.neg (ψ x) else ψ x

/-- Single-qubit Pauli gate `p` on qubit `q` (used for classically controlled feedback). -/
def applyPauli1 (p : Pauli) (q : Nat) (ψ : State) : State :=
  match p with
  | .I => ψ
  | .X => fun x => ψ (flipBit x q)
  | .Z => fun x => if x.testBit q then C8.neg (ψ x) else ψ x
  | .Y => fun x =>
      if x.testBit q then C8.mul C8.imag (ψ (flipBit x q))
      else C8.mul (C8.neg C8.imag) (ψ (flipBit x q))

/-- Z-basis projective measurement Kraus operator `|b⟩⟨b|_q`. -/
def krausMeasZ (q : Nat) (b : Bool) (ψ : State) : State := fun x =>
  if x.testBit q == b then ψ x else C8.zero

/-- X-basis projective measurement Kraus operator `|+⟩⟨+|_q` (`b=false`) / `|-⟩⟨-|_q` (`b=true`). -/
def krausMeasX (q : Nat) (b : Bool) (ψ : State) : State := fun x =>
  C8.mul C8.half (if b then C8.sub (ψ x) (ψ (flipBit x q)) else C8.add (ψ x) (ψ (flipBit x q)))

/-- Z-basis reset Kraus operator `|0⟩⟨k|_q` (`k ∈ {false, true}`). -/
def krausResetZ (q : Nat) (k : Bool) (ψ : State) : State := fun x =>
  if x.testBit q then C8.zero
  else if k then ψ (flipBit x q) else ψ x

/-- X-basis reset Kraus operator `|+⟩⟨+|_q` (`k=false`) / `|+⟩⟨-|_q` (`k=true`). -/
def krausResetX (q : Nat) (k : Bool) (ψ : State) : State := fun x =>
  let x0 := setBitTo x q false
  let x1 := setBitTo x q true
  C8.mul C8.half (if k then C8.sub (ψ x0) (ψ x1) else C8.add (ψ x0) (ψ x1))

/-! #### Sanity identities (unitarity, projector completeness, basis conjugacy) -/

theorem applyH_invol (q : Nat) (ψ : State) : applyH q (applyH q ψ) = ψ := by
  funext x
  simp only [applyH, testBit_flipBit_self, flipBit_invol]
  cases h : x.testBit q <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← C8.left_distrib, ← C8.mul_assoc, C8.invSqrt2_sq, C8.left_distrib]
    exact C8.half_add_sub_cancel (ψ x) (ψ (flipBit x q))
  · rw [← C8.left_distrib_sub, ← C8.mul_assoc, C8.invSqrt2_sq]
    cases hx : ψ x; cases hf : ψ (flipBit x q)
    apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.half] <;> grind

theorem krausMeasZ_complete (q : Nat) (ψ : State) (x : Nat) :
    C8.add (krausMeasZ q false ψ x) (krausMeasZ q true ψ x) = ψ x := by
  simp only [krausMeasZ]
  cases x.testBit q <;> cases ψ x <;> apply C8.ext <;> simp [C8.add, C8.zero] <;> grind

theorem krausMeasX_complete (q : Nat) (ψ : State) (x : Nat) :
    C8.add (krausMeasX q false ψ x) (krausMeasX q true ψ x) = ψ x := by
  simp only [krausMeasX]
  exact C8.half_add_sub_cancel (ψ x) (ψ (flipBit x q))

theorem krausMeasX_eq_H_measZ_H (q : Nat) (b : Bool) (ψ : State) :
    krausMeasX q b ψ = applyH q (krausMeasZ q b (applyH q ψ)) := by
  funext x
  simp only [krausMeasX, applyH, krausMeasZ, testBit_flipBit_self, flipBit_invol]
  cases hx : x.testBit q <;> cases b <;>
    simp only [Bool.not_false, Bool.not_true, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] <;>
    (cases ψ x; cases ψ (flipBit x q);
     apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.half, C8.invSqrt2, C8.zero] <;> grind)

theorem krausResetX_eq_H_resetZ_H (q : Nat) (k : Bool) (ψ : State) :
    krausResetX q k ψ = applyH q (krausResetZ q k (applyH q ψ)) := by
  funext x
  simp only [krausResetX, applyH, krausResetZ, testBit_flipBit_self, flipBit_invol]
  cases hx : x.testBit q
  · rw [setBitTo_eq_self hx, setBitTo_eq_flipBit (by simp [hx])]
    cases k <;> simp only [Bool.not_false, ↓reduceIte] <;>
      (cases ψ x; cases ψ (flipBit x q);
       apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.half, C8.invSqrt2, C8.zero] <;> grind)
  · rw [setBitTo_eq_flipBit (by simp [hx]), setBitTo_eq_self hx]
    cases k <;> simp only [Bool.not_true, ↓reduceIte] <;>
      (cases ψ x; cases ψ (flipBit x q);
       apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.half, C8.invSqrt2, C8.zero] <;> grind)

/-! #### Linearity lemmas -/

theorem applyH_scale (q : Nat) (c : C8) (ψ : State) :
    applyH q (scaleState c ψ) = scaleState c (applyH q ψ) := by
  funext x; simp only [applyH, scaleState]
  cases x.testBit q <;>
    (cases c; cases ψ x; cases ψ (flipBit x q);
     apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.invSqrt2] <;> grind)

theorem applyS_scale (q : Nat) (c : C8) (ψ : State) :
    applyS q (scaleState c ψ) = scaleState c (applyS q ψ) := by
  funext x; simp only [applyS, scaleState]
  cases x.testBit q <;>
    (cases c; cases ψ x; apply C8.ext <;> simp [C8.mul, C8.imag] <;> grind)

theorem applyCX_scale (c t : Nat) (s : C8) (ψ : State) :
    applyCX c t (scaleState s ψ) = scaleState s (applyCX c t ψ) := by
  funext x; simp only [applyCX, scaleState]; split <;> rfl

theorem applyCZ_scale (a b : Nat) (s : C8) (ψ : State) :
    applyCZ a b (scaleState s ψ) = scaleState s (applyCZ a b ψ) := by
  funext x; simp only [applyCZ, scaleState]
  cases (x.testBit a && x.testBit b)
  · rfl
  · simp [C8.mul_neg]

theorem applyPauli1_scale (p : Pauli) (q : Nat) (c : C8) (ψ : State) :
    applyPauli1 p q (scaleState c ψ) = scaleState c (applyPauli1 p q ψ) := by
  funext x
  cases p with
  | I => rfl
  | X => rfl
  | Z => simp only [applyPauli1, scaleState]; cases x.testBit q <;> simp [C8.mul_neg]
  | Y =>
    simp only [applyPauli1, scaleState]
    cases x.testBit q <;>
      (cases c; cases ψ (flipBit x q); apply C8.ext <;> simp [C8.mul, C8.imag, C8.neg] <;> grind)

theorem krausMeasZ_scale (q : Nat) (b : Bool) (c : C8) (ψ : State) :
    krausMeasZ q b (scaleState c ψ) = scaleState c (krausMeasZ q b ψ) := by
  funext x; simp only [krausMeasZ, scaleState]
  cases (x.testBit q == b) <;> simp [C8.mul_zero]

theorem krausMeasX_scale (q : Nat) (b : Bool) (c : C8) (ψ : State) :
    krausMeasX q b (scaleState c ψ) = scaleState c (krausMeasX q b ψ) := by
  funext x; simp only [krausMeasX, scaleState]
  cases b <;>
    (cases c; cases ψ x; cases ψ (flipBit x q);
     apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.half] <;> grind)

theorem krausResetZ_scale (q : Nat) (k : Bool) (c : C8) (ψ : State) :
    krausResetZ q k (scaleState c ψ) = scaleState c (krausResetZ q k ψ) := by
  funext x; simp only [krausResetZ, scaleState]
  cases x.testBit q
  · cases k <;> rfl
  · simp [C8.mul_zero]

theorem krausResetX_scale (q : Nat) (k : Bool) (c : C8) (ψ : State) :
    krausResetX q k (scaleState c ψ) = scaleState c (krausResetX q k ψ) := by
  funext x; simp only [krausResetX, scaleState]
  cases k <;>
    (cases c; cases ψ (setBitTo x q false); cases ψ (setBitTo x q true);
     apply C8.ext <;> simp [C8.mul, C8.add, C8.sub, C8.half] <;> grind)

/-! ### Part 5: Single-Gate Heisenberg-to-Schrödinger Commutation Theorems -/

/-- Helper: `pauliPhase` when changing `k` at bit `q` only shifts phase by `(-1)^(P.z.testBit q)`. -/
theorem pauliPhase_flipBit (P : SPauli) (k q : Nat) (hq : q < maxIdx) :
    pauliPhase P (flipBit k q) = C8.mul (C8.sign (P.z.testBit q)) (pauliPhase P k) := by
  unfold pauliPhase
  rw [C8.sign_as_powI, ← C8.powI_add]
  apply C8.powI_congr
  have h := popcount_and_flipBit_mod2 P.z k q hq
  cases hz : P.z.testBit q <;> simp_all <;> omega

/-- Exact commutation of `SPauli` with Hadamard `H q`: `P (H_q ψ) = H_q ((conjH P q) ψ)`. -/
theorem applyPauli_applyH (P : SPauli) (q : Nat) (hq : q < maxIdx) (ψ : State) :
    applyPauli P (applyH q ψ) = applyH q (applyPauli (P.conjH q) ψ) := by
  funext y
  simp only [applyPauli, applyH, SPauli.conjH]
  let P' : SPauli := ⟨setBitTo P.x q (P.z.testBit q), setBitTo P.z q (P.x.testBit q),
    xor P.neg (P.x.testBit q && P.z.testBit q)⟩
  have hxz_eq : P'.x &&& P'.z = P.x &&& P.z := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [P', Nat.testBit_and, testBit_setBitTo]
    by_cases hi : i = q
    · subst hi; simp [Bool.and_comm]
    · have hne : (i == q) = false := beq_false_of_ne hi; simp [hne]
  have h_other : ∀ (k : Nat) (b1 b2 : Bool),
      popcount (P'.z &&& setBitTo k q b1) % 2 =
        (popcount (P.z &&& setBitTo k q b2) +
          (if P.x.testBit q && b1 then 1 else 0) +
          (if P.z.testBit q && b2 then 1 else 0)) % 2 := by
    intro k b1 b2
    have hdiff : (P'.z &&& setBitTo k q b1) ^^^ (P.z &&& setBitTo k q b2) =
        if xor (P.x.testBit q && b1) (P.z.testBit q && b2) then (1 <<< q) else 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and]
      simp only [P', testBit_setBitTo]
      by_cases hi : i = q
      · rw [hi]
        cases hpx : P.x.testBit q <;> cases hpz : P.z.testBit q <;> cases b1 <;> cases b2 <;>
          simp [testBit_one_shiftLeft]
      · have hne : (i == q) = false := beq_false_of_ne hi
        have hne2 : (q == i) = false := beq_false_of_ne (Ne.symm hi)
        cases hx : xor (P.x.testBit q && b1) (P.z.testBit q && b2)
        · simp [hne]
        · simp only [↓reduceIte, testBit_one_shiftLeft, hne, hne2, Bool.false_eq_true, Bool.xor_self]
    have hpc := popcountF_xor 1048576 (P'.z &&& setBitTo k q b1) (P.z &&& setBitTo k q b2)
    rw [hdiff] at hpc
    have hshift : popcountF 1048576 (1 <<< q) = 1 := by
      have h0 := popcountF_flipBit 1048576 0 q hq
      unfold flipBit at h0; simp [popcountF_zero_arg] at h0; exact h0
    unfold popcount
    cases hpx : P.x.testBit q <;> cases hpz : P.z.testBit q <;> cases b1 <;> cases b2 <;>
      simp [hpx, hpz, popcountF_zero_arg, hshift] at hpc ⊢ <;> omega
  -- Case split on the 3 bits `(P.x.testBit q, P.z.testBit q, y.testBit q)`
  have hphase : ∀ (b1 b2 : Bool) (k : Nat),
      pauliPhase P' (setBitTo k q b1) =
        C8.mul (C8.sign (xor (xor (P.x.testBit q && P.z.testBit q)
          (P.x.testBit q && b1)) (P.z.testBit q && b2)))
          (pauliPhase P (setBitTo k q b2)) := by
    intro b1 b2 k
    unfold pauliPhase
    rw [C8.sign_as_powI, ← C8.powI_add]
    apply C8.powI_congr
    rw [hxz_eq]
    have hm := h_other k b1 b2
    have hneg' : P'.neg = xor P.neg (P.x.testBit q && P.z.testBit q) := rfl
    rw [hneg']
    cases hpn : P.neg <;> cases hpx : P.x.testBit q <;> cases hpz : P.z.testBit q <;> cases b1 <;> cases b2 <;>
      simp [hpn, hpx, hpz] at hm ⊢ <;> omega
  -- Rewrite the basis-index expressions cleanly using `setBitTo (y ^^^ P.x) q false / true`
  let k0 := setBitTo (y ^^^ P.x) q false
  let k1 := setBitTo (y ^^^ P.x) q true
  have hk_eq : ∀ (a : Nat) (b : Bool),
      (∀ i, i ≠ q → a.testBit i = (y ^^^ P.x).testBit i) → a.testBit q = b →
      a = setBitTo (y ^^^ P.x) q b := by
    intro a b hall hq'
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_setBitTo]
    by_cases hi : i = q
    · subst hi; simp [hq']
    · have hne : (i == q) = false := beq_false_of_ne hi; simp [hne, hall i hi]
  have h1 : ∀ i, i ≠ q → (y ^^^ P.x).testBit i = (y ^^^ P.x).testBit i := fun _ _ => rfl
  have h2 : ∀ i, i ≠ q → (flipBit (y ^^^ P.x) q).testBit i = (y ^^^ P.x).testBit i :=
    fun i hi => testBit_flipBit_ne _ q i hi
  have h3 : ∀ i, i ≠ q → (y ^^^ P'.x).testBit i = (y ^^^ P.x).testBit i := by
    intro i hi; simp [P', Nat.testBit_xor, testBit_setBitTo, beq_false_of_ne hi]
  have h4 : ∀ i, i ≠ q → (flipBit y q ^^^ P'.x).testBit i = (y ^^^ P.x).testBit i := by
    intro i hi; simp [P', Nat.testBit_xor, testBit_flipBit_ne _ q i hi, testBit_setBitTo, beq_false_of_ne hi]
  cases hpx : P.x.testBit q <;> cases hpz : P.z.testBit q <;> cases hy : y.testBit q
  all_goals
    have hyx : (y ^^^ P.x).testBit q = xor (y.testBit q) (P.x.testBit q) := Nat.testBit_xor y P.x q
    have hyx' : (y ^^^ P'.x).testBit q = xor (y.testBit q) (P.z.testBit q) := by
      simp [P', Nat.testBit_xor, testBit_setBitTo]
    have hfyx' : (flipBit y q ^^^ P'.x).testBit q = xor (!(y.testBit q)) (P.z.testBit q) := by
      simp [P', Nat.testBit_xor, testBit_flipBit_self, testBit_setBitTo]
    have hfyx : (flipBit (y ^^^ P.x) q).testBit q = !((y ^^^ P.x).testBit q) := testBit_flipBit_self _ q
    simp only [hpx, hpz, hy, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hyx hyx' hfyx' hfyx
    rw [hyx] at hfyx
    simp only [Bool.not_false, Bool.not_true] at hfyx
    have ea := hk_eq (y ^^^ P.x) _ h1 hyx
    have eb := hk_eq (flipBit (y ^^^ P.x) q) _ h2 hfyx
    have ec := hk_eq (y ^^^ P'.x) _ h3 hyx'
    have ed := hk_eq (flipBit y q ^^^ P'.x) _ h4 hfyx'
    have hp1 := hphase false false (y ^^^ P.x)
    have hp2 := hphase true false (y ^^^ P.x)
    have hp3 := hphase false true (y ^^^ P.x)
    have hp4 := hphase true true (y ^^^ P.x)
    simp only [hpx, hpz, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      C8.sign, Bool.false_eq_true, ↓reduceIte, C8.one_mul, C8.negOne_mul] at hp1 hp2 hp3 hp4
    have hk1_flip : k1 = flipBit k0 q := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [k0, k1, testBit_setBitTo, testBit_flipBit]
      by_cases hi : i = q
      · subst hi; simp
      · simp [beq_false_of_ne hi]
    have hpk1 : pauliPhase P k1 = C8.mul (C8.sign (P.z.testBit q)) (pauliPhase P k0) := by
      rw [hk1_flip, pauliPhase_flipBit P k0 q hq]
    simp only [hpz, C8.sign, Bool.false_eq_true, ↓reduceIte, C8.one_mul, C8.negOne_mul] at hpk1
    dsimp only [P'] at ec ed hp1 hp2 hp3 hp4
    dsimp only [k0, k1] at hpk1
    simp only [hpx, hpz] at ec ed hp1 hp2 hp3 hp4
    generalize h_k0 : setBitTo (y ^^^ P.x) q false = a0 at ea eb ec ed hp1 hp2 hp3 hp4 hpk1
    generalize h_k1 : setBitTo (y ^^^ P.x) q true = a1 at ea eb ec ed hp1 hp2 hp3 hp4 hpk1
    rw [hyx, eb, ea, ed, ec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    try rw [hp1]
    try rw [hp2]
    try rw [hp3]
    try rw [hp4]
    try rw [hpk1]
    rw [← C8.mul_assoc, C8.mul_comm _ C8.invSqrt2, C8.mul_assoc]
    congr 1
    simp only [C8.left_distrib, C8.left_distrib_sub, C8.neg_mul, C8.mul_neg, C8.neg_neg,
      C8.add_neg_eq_sub, C8.sub_neg_eq_add, C8.neg_add, C8.neg_sub, C8.add_neg_left, C8.sub_neg_left]
    try rw [C8.add_comm]

/-- Exact commutation of `SPauli` with `S q`: `P (S_q ψ) = S_q ((conjSdag P q) ψ)`. -/
theorem applyPauli_applyS (P : SPauli) (q : Nat) (hq : q < maxIdx) (ψ : State) :
    applyPauli P (applyS q ψ) = applyS q (applyPauli (P.conjSdag q) ψ) := by
  funext y
  simp only [applyPauli, applyS, SPauli.conjSdag]
  have hyx : (y ^^^ P.x).testBit q = xor (y.testBit q) (P.x.testBit q) := Nat.testBit_xor y P.x q
  cases hpx : P.x.testBit q
  · -- `P.x.testBit q = false`: `conjSdag` leaves `P` unchanged and `(y ^^^ P.x).testBit q = y.testBit q`
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
    rw [hyx, hpx, Bool.xor_false]
    cases y.testBit q
    · rfl
    · simp only [↓reduceIte]
      rw [← C8.mul_assoc, C8.mul_comm (pauliPhase P _) C8.imag, C8.mul_assoc]
  · -- `P.x.testBit q = true`: `conjSdag` flips `P.z` at `q`, and flips `P.neg` iff `!P.z.testBit q`
    simp only [↓reduceIte, Bool.true_and]
    let P' : SPauli := ⟨P.x, flipBit P.z q, xor P.neg (!(P.z.testBit q))⟩
    have hxz : popcount (P'.x &&& P'.z) % 4 =
        if P.z.testBit q then (popcount (P.x &&& P.z) + 3) % 4
        else (popcount (P.x &&& P.z) + 1) % 4 := by
      simpa [P', hpx] using popcount_and_flipBit_mod4 P.x P.z q hq
    have hzk : popcount (P'.z &&& (y ^^^ P.x)) % 2 =
        if (y ^^^ P.x).testBit q then (popcount (P.z &&& (y ^^^ P.x)) + 1) % 2
        else popcount (P.z &&& (y ^^^ P.x)) % 2 := by
      have hcomm : P'.z &&& (y ^^^ P.x) = (y ^^^ P.x) &&& flipBit P.z q := Nat.and_comm _ _
      have hcomm2 : P.z &&& (y ^^^ P.x) = (y ^^^ P.x) &&& P.z := Nat.and_comm _ _
      rw [hcomm, hcomm2]
      exact popcount_and_flipBit_mod2 (y ^^^ P.x) P.z q hq
    rw [hyx, hpx, Bool.xor_true] at hzk ⊢
    cases hy : y.testBit q
    · -- `y.testBit q = false`, `(y ^^^ P.x).testBit q = true`
      simp only [hy, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hzk ⊢
      rw [← C8.mul_assoc]
      congr 1
      unfold pauliPhase
      rw [show C8.imag = C8.powI 1 from rfl, ← C8.powI_add]
      apply C8.powI_congr
      simp only [P'] at hxz hzk ⊢
      cases hpn : P.neg <;> cases hpz : P.z.testBit q <;> simp [hpn, hpz] at hxz hzk ⊢ <;> omega
    · -- `y.testBit q = true`, `(y ^^^ P.x).testBit q = false`
      simp only [hy, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hzk ⊢
      rw [← C8.mul_assoc]
      congr 1
      unfold pauliPhase
      rw [show C8.imag = C8.powI 1 from rfl, ← C8.powI_add]
      apply C8.powI_congr
      simp only [P'] at hxz hzk ⊢
      cases hpn : P.neg <;> cases hpz : P.z.testBit q <;> simp [hpn, hpz] at hxz hzk ⊢ <;> omega

/-- Exact commutation of `SPauli` with `CX c t` (`c ≠ t`): `P (CX ψ) = CX ((conjCX P c t) ψ)`. -/
theorem applyPauli_applyCX (P : SPauli) (c t : Nat)
    (hc : c < maxIdx) (ht : t < maxIdx) (hne : c ≠ t) (ψ : State) :
    applyPauli P (applyCX c t ψ) = applyCX c t (applyPauli (P.conjCX c t) ψ) := by
  funext y
  simp only [applyPauli, applyCX, SPauli.conjCX]
  let xc := P.x.testBit c
  let zc := P.z.testBit c
  let xt := P.x.testBit t
  let zt := P.z.testBit t
  let x' := if xc then flipBit P.x t else P.x
  let z' := if zt then flipBit P.z c else P.z
  let P' : SPauli := ⟨x', z', xor P.neg (xc && zt && (xt == zc))⟩
  -- Key bitstring identity: `CX(y ^^^ P.x) = CX(y) ^^^ P'.x`
  have hk_eq : (if (y ^^^ P.x).testBit c then flipBit (y ^^^ P.x) t else y ^^^ P.x) =
      (if y.testBit c then flipBit y t else y) ^^^ x' := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hic : i = c
    · rw [hic, Nat.testBit_xor _ x']
      have hct : (c == t) = false := beq_false_of_ne hne
      have hx'c : x'.testBit c = xc := by
        simp only [x']; split <;> simp [testBit_flipBit, hct, xc]
      rw [hx'c]
      cases hyc : y.testBit c <;> cases hxc : P.x.testBit c <;>
        simp [Nat.testBit_xor, testBit_flipBit, hct, hyc, hxc, xc]
    · by_cases hit : i = t
      · rw [hit, Nat.testBit_xor _ x']
        have hx't : x'.testBit t = xor xt xc := by
          simp only [x']; cases hxc : xc <;> simp [testBit_flipBit_self, xt]
        rw [hx't]
        cases hyc : y.testBit c <;> cases hxc : P.x.testBit c <;> cases hyt : y.testBit t <;> cases hxt : P.x.testBit t <;>
          simp [Nat.testBit_xor, testBit_flipBit_self, hyc, hxc, hyt, hxt, xc, xt]
      · have h1 : (i == t) = false := beq_false_of_ne hit
        have hx'i : x'.testBit i = P.x.testBit i := by
          simp only [x']; split <;> simp [testBit_flipBit, h1]
        rw [Nat.testBit_xor _ x', hx'i]
        cases hyc : y.testBit c <;> cases hpxc : P.x.testBit c <;>
          simp [Nat.testBit_xor, testBit_flipBit, h1, hyc, hpxc]
  have hpsi : (if (y ^^^ P.x).testBit c then ψ (flipBit (y ^^^ P.x) t) else ψ (y ^^^ P.x)) =
      ψ ((if y.testBit c then flipBit y t else y) ^^^ x') := by
    rw [← hk_eq]; split <;> rfl
  -- Now pull out the `if y.testBit c` on RHS and compare phases
  have hrhs : (if y.testBit c then C8.mul (pauliPhase P' (flipBit y t ^^^ P'.x)) (ψ (flipBit y t ^^^ P'.x))
               else C8.mul (pauliPhase P' (y ^^^ P'.x)) (ψ (y ^^^ P'.x))) =
      C8.mul (pauliPhase P' ((if y.testBit c then flipBit y t else y) ^^^ x'))
             (ψ ((if y.testBit c then flipBit y t else y) ^^^ x')) := by
    split <;> rfl
  rw [hpsi, hrhs]
  congr 1
  -- Compare `pauliPhase P (y ^^^ P.x)` and `pauliPhase P' (CX(y) ^^^ x')`
  unfold pauliPhase
  apply C8.powI_congr
  -- 1. `popcount (x' &&& z') % 4` vs `popcount (P.x &&& P.z) % 4`
  have hxz1 : popcount (x' &&& P.z) % 4 =
      if xc then
        (if zt then (if xt then (popcount (P.x &&& P.z) + 3) % 4 else (popcount (P.x &&& P.z) + 1) % 4)
         else popcount (P.x &&& P.z) % 4)
      else popcount (P.x &&& P.z) % 4 := by
    simp only [x']
    cases hxc : xc
    · simp
    · simp only [↓reduceIte]
      rw [Nat.and_comm, Nat.and_comm P.x P.z]
      simpa [zt, xt] using popcount_and_flipBit_mod4 P.z P.x t ht
  have hxz2 : popcount (x' &&& z') % 4 =
      if zt then
        (if xc then (if zc then (popcount (x' &&& P.z) + 3) % 4 else (popcount (x' &&& P.z) + 1) % 4)
         else popcount (x' &&& P.z) % 4)
      else popcount (x' &&& P.z) % 4 := by
    simp only [z']
    cases hzt : zt
    · simp
    · simp only [↓reduceIte]
      have hx'c : x'.testBit c = xc := by
        simp only [x']; split <;> simp [testBit_flipBit_ne _ t c hne, xc]
      simpa [hx'c, zc] using popcount_and_flipBit_mod4 x' P.z c hc
  -- 2. `popcount (z' &&& k') % 2` vs `popcount (P.z &&& (y ^^^ P.x)) % 2`
  -- Remember `k' = CX(y) ^^^ x' = if (y ^^^ P.x).testBit c then flipBit (y ^^^ P.x) t else y ^^^ P.x`!
  rw [← hk_eq]
  let k := y ^^^ P.x
  have hzk1 : popcount (P.z &&& (if k.testBit c then flipBit k t else k)) % 2 =
      if k.testBit c && zt then (popcount (P.z &&& k) + 1) % 2 else popcount (P.z &&& k) % 2 := by
    cases hkc : k.testBit c
    · simp
    · simpa [zt] using popcount_and_flipBit_mod2 P.z k t ht
  have hzk2 : popcount (z' &&& (if k.testBit c then flipBit k t else k)) % 2 =
      if zt && k.testBit c then
        (popcount (P.z &&& (if k.testBit c then flipBit k t else k)) + 1) % 2
      else popcount (P.z &&& (if k.testBit c then flipBit k t else k)) % 2 := by
    simp only [z']
    cases hzt : zt
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      have hk'c : (if k.testBit c then flipBit k t else k).testBit c = k.testBit c := by
        split <;> simp [testBit_flipBit_ne _ t c hne]
      rw [Nat.and_comm, Nat.and_comm P.z]
      simpa [hk'c] using popcount_and_flipBit_mod2 (if k.testBit c then flipBit k t else k) P.z c hc
  -- Notice `hzk1` and `hzk2` CANCEL completely modulo 2!
  have hzk_cancel : popcount (z' &&& (if k.testBit c then flipBit k t else k)) % 2 =
      popcount (P.z &&& k) % 2 := by
    cases hkc : k.testBit c <;> cases hzt : zt <;> simp [hkc, hzt] at hzk1 hzk2 ⊢ <;> omega
  simp only [P']
  dsimp only [xc, zc, xt, zt, k] at hxz1 hxz2 hzk_cancel ⊢
  cases hpn : P.neg <;> cases hxc : P.x.testBit c <;> cases hzc : P.z.testBit c <;>
    cases hxt : P.x.testBit t <;> cases hzt : P.z.testBit t <;>
    simp [hpn, hxc, hzc, hxt, hzt] at hxz1 hxz2 hzk_cancel ⊢ <;> omega

/-- Exact commutation of `SPauli` with `CZ a b` (`a ≠ b`): `P (CZ ψ) = CZ ((conjCZ P a b) ψ)`. -/
theorem applyPauli_applyCZ (P : SPauli) (a b : Nat)
    (ha : a < maxIdx) (hb : b < maxIdx) (hne : a ≠ b) (ψ : State) :
    applyPauli P (applyCZ a b ψ) = applyCZ a b (applyPauli (P.conjCZ a b) ψ) := by
  funext y
  simp only [applyPauli, applyCZ, SPauli.conjCZ]
  let xa := P.x.testBit a
  let za := P.z.testBit a
  let xb := P.x.testBit b
  let zb := P.z.testBit b
  let z1 := if xb then flipBit P.z a else P.z
  let z2 := if xa then flipBit z1 b else z1
  let P' : SPauli := ⟨P.x, z2, xor P.neg (xa && xb && (za != zb))⟩
  have hxz1 : popcount (P.x &&& z1) % 4 =
      if xb && xa then
        (if za then (popcount (P.x &&& P.z) + 3) % 4 else (popcount (P.x &&& P.z) + 1) % 4)
      else popcount (P.x &&& P.z) % 4 := by
    simp only [z1]
    cases hxb : xb
    · simp
    · simpa [xa, za] using popcount_and_flipBit_mod4 P.x P.z a ha
  have hz1b : z1.testBit b = zb := by
    simp only [z1]; split <;> simp [testBit_flipBit_ne _ a b (Ne.symm hne), zb]
  have hxz2 : popcount (P.x &&& z2) % 4 =
      if xa && xb then
        (if zb then (popcount (P.x &&& z1) + 3) % 4 else (popcount (P.x &&& z1) + 1) % 4)
      else popcount (P.x &&& z1) % 4 := by
    simp only [z2]
    cases hxa : xa
    · simp
    · simpa [xb, hz1b] using popcount_and_flipBit_mod4 P.x z1 b hb
  let k := y ^^^ P.x
  have hzk1 : popcount (z1 &&& k) % 2 =
      if xb && k.testBit a then (popcount (P.z &&& k) + 1) % 2 else popcount (P.z &&& k) % 2 := by
    simp only [z1]
    cases hxb : xb
    · simp
    · rw [Nat.and_comm, Nat.and_comm P.z]
      simpa using popcount_and_flipBit_mod2 k P.z a ha
  have hzk2 : popcount (z2 &&& k) % 2 =
      if xa && k.testBit b then (popcount (z1 &&& k) + 1) % 2 else popcount (z1 &&& k) % 2 := by
    simp only [z2]
    cases hxa : xa
    · simp
    · rw [Nat.and_comm, Nat.and_comm z1]
      simpa using popcount_and_flipBit_mod2 k z1 b hb
  have hka : k.testBit a = xor (y.testBit a) xa := Nat.testBit_xor y P.x a
  have hkb : k.testBit b = xor (y.testBit b) xb := Nat.testBit_xor y P.x b
  have hpull : ∀ (s : Bool) (c v : C8),
      (if s then C8.neg (C8.mul c v) else C8.mul c v) =
        C8.mul (C8.mul (C8.sign s) c) v := by
    intro s c v; cases s <;> simp [C8.sign, C8.one_mul, C8.negOne_mul, C8.neg_mul]
  have hpull2 : ∀ (s : Bool) (c v : C8),
      C8.mul c (if s then C8.neg v else v) =
        C8.mul (C8.mul (C8.sign s) c) v := by
    intro s c v; cases s <;> simp [C8.sign, C8.one_mul, C8.negOne_mul, C8.mul_neg, C8.neg_mul]
  rw [hpull2, hpull]
  congr 1
  unfold pauliPhase
  rw [C8.sign_as_powI, C8.sign_as_powI, ← C8.powI_add, ← C8.powI_add]
  apply C8.powI_congr
  simp only [P']
  rw [hka] at hzk1
  rw [hkb] at hzk2
  dsimp only [z2, z1, xa, za, xb, zb, k] at hxz1 hxz2 hzk1 hzk2 ⊢
  cases hpn : P.neg <;> cases hxa : P.x.testBit a <;> cases hza : P.z.testBit a <;>
    cases hxb : P.x.testBit b <;> cases hzb : P.z.testBit b <;>
    cases hya : y.testBit a <;> cases hyb : y.testBit b <;>
    simp [hpn, hxa, hza, hxb, hzb, hya, hyb] at hxz1 hxz2 hzk1 hzk2 ⊢ <;> omega

/-- Exact commutation of `SPauli` with single-qubit Pauli `applyPauli1 p q`. -/
theorem applyPauli_applyPauli1 (P : SPauli) (p : Pauli) (q : Nat) (hq : q < maxIdx) (ψ : State) :
    applyPauli P (applyPauli1 p q ψ) =
      scaleState (C8.sign (fbAnti p P q)) (applyPauli1 p q (applyPauli P ψ)) := by
  funext y
  cases p
  · -- I
    simp [applyPauli1, fbAnti, Pauli.xBit, Pauli.zBit, scaleState, C8.sign, C8.one_mul]
  · -- X
    simp only [applyPauli, applyPauli1, fbAnti, Pauli.xBit, Pauli.zBit, scaleState,
      Bool.true_and, Bool.false_and, Bool.xor_false]
    have hflip : flipBit (y ^^^ P.x) q = flipBit y q ^^^ P.x := by
      unfold flipBit; ac_rfl
    rw [← hflip, pauliPhase_flipBit P (y ^^^ P.x) q hq]
    rw [← C8.mul_assoc, ← C8.mul_assoc]
    have hsq : C8.mul (C8.sign (P.z.testBit q)) (C8.sign (P.z.testBit q)) = C8.one := by
      rw [← C8.sign_xor, Bool.xor_self]; rfl
    rw [hsq, C8.one_mul]
  · -- Z
    simp only [applyPauli, applyPauli1, fbAnti, Pauli.xBit, Pauli.zBit, scaleState,
      Bool.true_and, Bool.false_and, Bool.false_xor]
    have hyx : (y ^^^ P.x).testBit q = xor (y.testBit q) (P.x.testBit q) := Nat.testBit_xor y P.x q
    rw [hyx]
    cases y.testBit q <;> cases P.x.testBit q <;>
      simp [C8.sign, C8.one_mul, C8.negOne_mul, C8.mul_neg, C8.neg_mul, C8.neg_neg]
  · -- Y
    simp only [applyPauli, applyPauli1, fbAnti, Pauli.xBit, Pauli.zBit, scaleState, Bool.true_and]
    have hflip : flipBit (y ^^^ P.x) q = flipBit y q ^^^ P.x := by
      unfold flipBit; ac_rfl
    have hyx : (y ^^^ P.x).testBit q = xor (y.testBit q) (P.x.testBit q) := Nat.testBit_xor y P.x q
    rw [← hflip, hyx, pauliPhase_flipBit P (y ^^^ P.x) q hq]
    cases hy : y.testBit q <;> cases hpx : P.x.testBit q <;> cases hpz : P.z.testBit q <;>
      simp only [C8.sign, C8.one_mul, C8.negOne_mul, C8.mul_neg, C8.neg_mul, C8.neg_neg,
        Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      (rw [← C8.mul_assoc, ← C8.mul_assoc, C8.mul_comm (pauliPhase P _) C8.imag] <;>
       simp only [C8.mul_assoc, C8.mul_neg, C8.neg_mul, C8.neg_neg])

/-! ### Part 6: Measurement & Reset Soundness Lemmas -/

theorem bMeasZ_sound {q r : Nat} {P P' : SPauli} {R R' : Nat} {m : Bool}
    {rec : Nat → Bool} {ψ : State}
    (hq : q < maxIdx) (hr : r < maxIdx)
    (hb : bMeasZ q r (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) (krausMeasZ q (rec r) ψ) := by
  unfold bMeasZ at hb
  cases hpx : P.x.testBit q
  · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hb
    cases hrr : R.testBit r
    · simp only [hrr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold IsEigenstate at heig ⊢
      funext y
      simp only [applyPauli, krausMeasZ, scaleState]
      have hyx : (y ^^^ P.x).testBit q = y.testBit q := by
        rw [Nat.testBit_xor, hpx, Bool.xor_false]
      rw [hyx]
      cases hyb : (y.testBit q == rec r)
      · simp [C8.mul_zero]
      · simp only [↓reduceIte]
        exact congrFun heig y
    · simp only [hrr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold IsEigenstate at heig ⊢
      funext y
      simp only [applyPauli, krausMeasZ, scaleState]
      have hyx : (y ^^^ P.x).testBit q = y.testBit q := by
        rw [Nat.testBit_xor, hpx, Bool.xor_false]
      rw [hyx]
      cases hyb : (y.testBit q == rec r)
      · simp [C8.mul_zero]
      · simp only [↓reduceIte]
        have hyq : y.testBit q = rec r := of_decide_eq_true hyb
        have h1 := congrFun heig y
        simp only [applyPauli, scaleState] at h1
        rw [recParity_flipBit R r rec hr] at h1
        -- Relate `pauliPhase {P with z := flipBit P.z q} (y ^^^ P.x)` to `pauliPhase P (y ^^^ P.x)`
        have hxz : P.x &&& flipBit P.z q = P.x &&& P.z := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_and, testBit_flipBit]
          by_cases hi : i = q
          · subst hi; simp [hpx]
          · simp [beq_false_of_ne hi]
        have hzk : popcount (flipBit P.z q &&& (y ^^^ P.x)) % 2 =
            if rec r then (popcount (P.z &&& (y ^^^ P.x)) + 1) % 2
            else popcount (P.z &&& (y ^^^ P.x)) % 2 := by
          rw [Nat.and_comm, Nat.and_comm P.z]
          simpa [hyx, hyq] using popcount_and_flipBit_mod2 (y ^^^ P.x) P.z q hq
        have hph : pauliPhase { P with z := flipBit P.z q } (y ^^^ P.x) =
            C8.mul (C8.sign (rec r)) (pauliPhase P (y ^^^ P.x)) := by
          unfold pauliPhase
          rw [C8.sign_as_powI, ← C8.powI_add]
          apply C8.powI_congr
          simp only [hxz]
          cases hr' : rec r <;> simp_all <;> omega
        rw [hph, C8.mul_assoc] at h1
        have h2 : C8.mul (C8.sign (rec r)) (C8.mul (C8.sign (rec r)) (C8.mul (pauliPhase P (y ^^^ P.x)) (ψ (y ^^^ P.x)))) =
            C8.mul (C8.sign (rec r)) (C8.mul (C8.sign (xor m (xor (recParity R rec) (rec r)))) (ψ y)) :=
          congrArg (C8.mul (C8.sign (rec r))) h1
        rw [← C8.mul_assoc, ← C8.sign_xor, Bool.xor_self, show C8.sign false = C8.one from rfl, C8.one_mul] at h2
        rw [h2, ← C8.mul_assoc, ← C8.sign_xor]
        congr 2
        cases m <;> cases recParity R rec <;> cases rec r <;> rfl
  · simp [hpx] at hb

theorem bMeasX_sound {q r : Nat} {P P' : SPauli} {R R' : Nat} {m : Bool}
    {rec : Nat → Bool} {ψ : State}
    (hq : q < maxIdx) (hr : r < maxIdx)
    (hb : bMeasX q r (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) (krausMeasX q (rec r) ψ) := by
  -- Use `krausMeasX q b ψ = applyH q (krausMeasZ q b (applyH q ψ))` and `applyPauli_applyH`!
  rw [krausMeasX_eq_H_measZ_H]
  unfold IsEigenstate at heig ⊢
  rw [applyPauli_applyH P q hq, ← applyH_scale]
  congr 1
  -- Reduce to `bMeasZ` on `P.conjH q` and `applyH q ψ`!
  unfold bMeasX at hb
  cases hpz : P.z.testBit q
  · simp only [hpz, Bool.false_eq_true, ↓reduceIte] at hb
    have hconj_x : (P.conjH q).x.testBit q = false := by
      simp [SPauli.conjH, testBit_setBitTo, hpz]
    have hconj_z : (P.conjH q).z.testBit q = P.x.testBit q := by
      simp [SPauli.conjH, testBit_setBitTo]
    have hconj_neg : (P.conjH q).neg = P.neg := by
      simp [SPauli.conjH, hpz]
    have hH_eig : IsEigenstate (P'.conjH q) (xor m (recParity R' rec)) (applyH q ψ) := by
      unfold IsEigenstate
      have hinv : (P'.conjH q).conjH q = P' := by
        cases P' with | mk px pz pn =>
        simp only [SPauli.conjH, testBit_setBitTo, beq_self_eq_true, ↓reduceIte,
          SPauli.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_setBitTo, testBit_setBitTo]
          by_cases hi : i = q
          · subst hi; simp
          · simp [beq_false_of_ne hi]
        · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_setBitTo, testBit_setBitTo]
          by_cases hi : i = q
          · subst hi; simp
          · simp [beq_false_of_ne hi]
        · cases px.testBit q <;> cases pz.testBit q <;> cases pn <;> rfl
      rw [applyPauli_applyH (P'.conjH q) q hq, hinv, heig, applyH_scale]
    -- Show `bMeasZ q r (P.conjH q, R) = some (P'.conjH q, R')`!
    have hbz : bMeasZ q r (P.conjH q, R) = some (P'.conjH q, R') := by
      unfold bMeasZ
      rw [hconj_x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrr : R.testBit r
      · simp only [hrr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb ⊢
        obtain ⟨rfl, rfl⟩ := hb; exact ⟨rfl, rfl⟩
      · simp only [hrr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb ⊢
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨?_, rfl⟩
        simp only [SPauli.conjH, testBit_flipBit_self, hpz, Bool.and_false, Bool.xor_false,
          SPauli.mk.injEq, and_true]
        refine ⟨?_, ?_⟩
        · apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_setBitTo, testBit_setBitTo]
          by_cases hi : i = q
          · subst hi; simp
          · simp [beq_false_of_ne hi, testBit_flipBit_ne _ q i hi]
        · apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_flipBit, testBit_setBitTo, testBit_setBitTo]
          by_cases hi : i = q
          · subst hi; simp
          · simp [beq_false_of_ne hi]
    exact bMeasZ_sound hq hr hbz hH_eig
  · simp [hpz] at hb

theorem bResetZ_sound {q : Nat} {P P' : SPauli} {R R' : Nat} {m : Bool} {k : Bool}
    {rec : Nat → Bool} {ψ : State}
    (hb : bResetZ q (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) (krausResetZ q k ψ) := by
  unfold bResetZ at hb
  cases hpx : P.x.testBit q
  · simp only [hpx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold IsEigenstate at heig ⊢
    funext y
    simp only [applyPauli, krausResetZ, scaleState]
    have hyx : (y ^^^ P.x).testBit q = y.testBit q := by
      rw [Nat.testBit_xor, hpx, Bool.xor_false]
    rw [hyx]
    cases hy : y.testBit q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let w := if k then flipBit y q else y
      have hwx : w ^^^ P.x = if k then flipBit (y ^^^ P.x) q else y ^^^ P.x := by
        cases k
        · rfl
        · simp only [w, ↓reduceIte]; unfold flipBit; ac_rfl
      have h1 := congrFun heig w
      simp only [applyPauli, scaleState] at h1
      rw [hwx] at h1
      have hxz : P.x &&& setBitTo P.z q false = P.x &&& P.z := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_and, testBit_setBitTo]
        by_cases hi : i = q
        · subst hi; simp [hpx]
        · simp [beq_false_of_ne hi]
      have hzk : setBitTo P.z q false &&& (if k then flipBit (y ^^^ P.x) q else y ^^^ P.x) =
          P.z &&& (y ^^^ P.x) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_and, testBit_setBitTo]
        by_cases hi : i = q
        · subst hi; simp [hyx, hy]
        · have hne : (i == q) = false := beq_false_of_ne hi
          cases k <;> simp [hne, testBit_flipBit_ne _ q i hi]
      have hph : pauliPhase { P with z := setBitTo P.z q false }
            (if k then flipBit (y ^^^ P.x) q else y ^^^ P.x) =
          pauliPhase P (y ^^^ P.x) := by
        unfold pauliPhase; simp only [hxz, hzk]
      rw [hph] at h1
      cases k <;> simpa [w] using h1
    · simp [C8.mul_zero]
  · simp [hpx] at hb

theorem bResetX_sound {q : Nat} {P P' : SPauli} {R R' : Nat} {m : Bool} {k : Bool}
    {rec : Nat → Bool} {ψ : State}
    (hq : q < maxIdx)
    (hb : bResetX q (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) (krausResetX q k ψ) := by
  rw [krausResetX_eq_H_resetZ_H]
  unfold IsEigenstate at heig ⊢
  rw [applyPauli_applyH P q hq, ← applyH_scale]
  congr 1
  unfold bResetX at hb
  cases hpz : P.z.testBit q
  · simp only [hpz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hH_eig : IsEigenstate (({ P with x := setBitTo P.x q false }).conjH q)
        (xor m (recParity R rec)) (applyH q ψ) := by
      unfold IsEigenstate
      have hinv : (({ P with x := setBitTo P.x q false }).conjH q).conjH q =
          { P with x := setBitTo P.x q false } := by
        simp only [SPauli.conjH, testBit_setBitTo, beq_self_eq_true, ↓reduceIte,
          Bool.false_and, Bool.xor_false, SPauli.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_setBitTo, testBit_setBitTo]
          by_cases hi : i = q
          · subst hi; simp [testBit_setBitTo]
          · simp [beq_false_of_ne hi]
        · apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_setBitTo, testBit_setBitTo]
          by_cases hi : i = q
          · subst hi; simp [hpz]
          · simp [beq_false_of_ne hi]
        · simp [hpz]
      rw [applyPauli_applyH _ q hq, hinv, heig, applyH_scale]
    have hbz : bResetZ q (P.conjH q, R) =
        some (({ P with x := setBitTo P.x q false }).conjH q, R) := by
      unfold bResetZ
      have hcx : (P.conjH q).x.testBit q = false := by
        simp [SPauli.conjH, testBit_setBitTo, hpz]
      rw [hcx]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      simp only [SPauli.conjH, testBit_setBitTo, beq_self_eq_true, ↓reduceIte,
        hpz, Bool.and_false, Bool.xor_false, SPauli.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · apply Nat.eq_of_testBit_eq; intro i
        rw [testBit_setBitTo, testBit_setBitTo]
        by_cases hi : i = q
        · subst hi; simp [hpz]
        · simp [beq_false_of_ne hi, testBit_setBitTo]
      · apply Nat.eq_of_testBit_eq; intro i
        rw [testBit_setBitTo, testBit_setBitTo]
        by_cases hi : i = q
        · subst hi; simp [testBit_setBitTo]
        · simp [beq_false_of_ne hi, testBit_setBitTo]
    exact bResetZ_sound hbz hH_eig
  · simp [hpz] at hb

/-! ### Part 7: List-Level Commutation & Forward Kraus-Branch Semantics for Full `.stim` Programs -/

/-- Commutativity of `bMeasZ` on distinct qubits and distinct record indices. -/
theorem bMeasZ_comm (q1 r1 q2 r2 : Nat) (st : FState) (hq : q1 ≠ q2) (hr : r1 ≠ r2) :
    (bMeasZ q1 r1 st).bind (bMeasZ q2 r2) = (bMeasZ q2 r2 st).bind (bMeasZ q1 r1) := by
  rcases st with ⟨P, R⟩
  unfold bMeasZ
  cases h1 : P.x.testBit q1 <;> cases h2 : P.x.testBit q2 <;>
    cases hr1 : R.testBit r1 <;> cases hr2 : R.testBit r2 <;>
    simp only [h1, h2, hr1, hr2, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.bind_some,
      testBit_flipBit_ne _ _ _ hr, testBit_flipBit_ne _ _ _ (Ne.symm hr),
      Option.some.injEq, Prod.mk.injEq, SPauli.mk.injEq, true_and, and_true]
  exact ⟨flipBit_comm P.z q1 q2, flipBit_comm R r1 r2⟩

/-- Commutativity of `bMeasX` on distinct qubits and distinct record indices. -/
theorem bMeasX_comm (q1 r1 q2 r2 : Nat) (st : FState) (hq : q1 ≠ q2) (hr : r1 ≠ r2) :
    (bMeasX q1 r1 st).bind (bMeasX q2 r2) = (bMeasX q2 r2 st).bind (bMeasX q1 r1) := by
  rcases st with ⟨P, R⟩
  unfold bMeasX
  cases h1 : P.z.testBit q1 <;> cases h2 : P.z.testBit q2 <;>
    cases hr1 : R.testBit r1 <;> cases hr2 : R.testBit r2 <;>
    simp only [h1, h2, hr1, hr2, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.bind_some,
      testBit_flipBit_ne _ _ _ hr, testBit_flipBit_ne _ _ _ (Ne.symm hr),
      Option.some.injEq, Prod.mk.injEq, SPauli.mk.injEq, true_and, and_true]
  exact ⟨flipBit_comm P.x q1 q2, flipBit_comm R r1 r2⟩

theorem bMeasList_eq_bind {f : Nat → Nat → FState → Option FState}
    (hcomm : ∀ q1 r1 q2 r2 st, q1 ≠ q2 → r1 ≠ r2 → (f q1 r1 st).bind (f q2 r2) = (f q2 r2 st).bind (f q1 r1))
    (q : Nat) (qs : List Nat) (r : Nat) (st : FState)
    (hnotmem : q ∉ qs) (r0 : Nat) (hr0 : r0 < r) :
    (f q r0 st).bind (bMeasList f qs r) = (bMeasList f qs r st).bind (f q r0) := by
  induction qs generalizing r st with
  | nil => simp [bMeasList]
  | cons q' rest ih =>
    have hqne : q ≠ q' := fun h => hnotmem (by simp [h])
    have hnotmem' : q ∉ rest := fun h => hnotmem (by simp [h])
    have hrne : r0 ≠ r := by omega
    have hstep1 : bMeasList f (q' :: rest) r st = (f q' r st).bind (bMeasList f rest (r + 1)) := by
      simp only [bMeasList]; cases f q' r st <;> rfl
    have hstep2 : ∀ st', bMeasList f (q' :: rest) r st' = (f q' r st').bind (bMeasList f rest (r + 1)) := by
      intro st'; simp only [bMeasList]; cases f q' r st' <;> rfl
    rw [hstep1]
    have hlhs : (f q r0 st).bind (bMeasList f (q' :: rest) r) =
        ((f q r0 st).bind (f q' r)).bind (bMeasList f rest (r + 1)) := by
      cases hfq : f q r0 st
      · rfl
      · simp [hstep2]
    rw [hlhs, hcomm q r0 q' r st hqne hrne]
    cases hfq' : f q' r st
    · rfl
    · simp only [Option.bind_some]
      exact ih (r + 1) _ hnotmem' (by omega)

/-- Commutativity of `bResetZ` on ANY pair of qubits (including `q1 = q2`). -/
theorem bResetZ_comm (q1 q2 : Nat) (st : FState) :
    (bResetZ q1 st).bind (bResetZ q2) = (bResetZ q2 st).bind (bResetZ q1) := by
  rcases st with ⟨P, R⟩
  unfold bResetZ
  cases h1 : P.x.testBit q1 <;> cases h2 : P.x.testBit q2 <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq, SPauli.mk.injEq, and_true, true_and]
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_setBitTo, testBit_setBitTo, testBit_setBitTo, testBit_setBitTo]
  by_cases hi1 : i = q1 <;> by_cases hi2 : i = q2 <;>
    simp [hi1, hi2, beq_false_of_ne]

/-- Commutativity of `bResetX` on ANY pair of qubits (including `q1 = q2`). -/
theorem bResetX_comm (q1 q2 : Nat) (st : FState) :
    (bResetX q1 st).bind (bResetX q2) = (bResetX q2 st).bind (bResetX q1) := by
  rcases st with ⟨P, R⟩
  unfold bResetX
  cases h1 : P.z.testBit q1 <;> cases h2 : P.z.testBit q2 <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq, SPauli.mk.injEq, and_true, true_and]
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_setBitTo, testBit_setBitTo, testBit_setBitTo, testBit_setBitTo]
  by_cases hi1 : i = q1 <;> by_cases hi2 : i = q2 <;>
    simp [hi1, hi2, beq_false_of_ne]

theorem bResetList_eq_bind {f : Nat → FState → Option FState}
    (hcomm : ∀ q1 q2 st, (f q1 st).bind (f q2) = (f q2 st).bind (f q1))
    (q : Nat) (qs : List Nat) (st : FState) :
    (f q st).bind (bResetList f qs) = (bResetList f qs st).bind (f q) := by
  induction qs generalizing st with
  | nil => simp [bResetList]
  | cons q' rest ih =>
    have hstep : ∀ st', bResetList f (q' :: rest) st' = (f q' st').bind (bResetList f rest) := by
      intro st'; simp only [bResetList]; cases f q' st' <;> rfl
    rw [hstep]
    have hlhs : (f q st).bind (bResetList f (q' :: rest)) =
        ((f q st).bind (f q')).bind (bResetList f rest) := by
      cases hfq : f q st
      · rfl
      · simp [hstep]
    rw [hlhs, hcomm q q' st]
    cases hfq' : f q' st
    · rfl
    · simp only [Option.bind_some]
      exact ih _

/-- Forward execution of a measurement list `qs` starting at record index `mc`. -/
def execMeasList (k : Nat → Bool → State → State) : List Nat → Nat → (Nat → Bool) → State → State
  | [], _, _, ψ => ψ
  | q :: qs, mc, rec, ψ => execMeasList k qs (mc + 1) rec (k q (rec mc) ψ)

/-- Forward Kraus-branch relation for a reset list `qs` (each qubit picks a Kraus branch `k ∈ {false, true}`). -/
inductive ExecResetList (k : Nat → Bool → State → State) : List Nat → State → State → Prop where
  | nil (ψ : State) : ExecResetList k [] ψ ψ
  | cons (q : Nat) (qs : List Nat) (b : Bool) (ψ ψ' : State) :
      ExecResetList k qs (k q b ψ) ψ' →
      ExecResetList k (q :: qs) ψ ψ'

/-- Forward Kraus-branch relation for a single flat `.stim` instruction (noiseless semantics). -/
def ExecInst (inst : StimInst) (mc : Nat) (ψ : State) (rec : Nat → Bool) (ψ' : State) : Prop :=
  match inst with
  | .h qs => ψ' = qs.foldl (fun st q => applyH q st) ψ
  | .s qs => ψ' = qs.foldl (fun st q => applyS q st) ψ
  | .cx ps => ψ' = ps.foldl (fun st p => applyCX p.1 p.2 st) ψ
  | .cz ps => ψ' = ps.foldl (fun st p => applyCZ p.1 p.2 st) ψ
  | .rz qs => ExecResetList krausResetZ qs ψ ψ'
  | .rx qs => ExecResetList krausResetX qs ψ ψ'
  | .m _ qs => ψ' = execMeasList krausMeasZ qs mc rec ψ
  | .mx _ qs => ψ' = execMeasList krausMeasX qs mc rec ψ
  | .mr _ qs => ExecResetList krausResetZ qs (execMeasList krausMeasZ qs mc rec ψ) ψ'
  | .mrx _ qs => ExecResetList krausResetX qs (execMeasList krausMeasX qs mc rec ψ) ψ'
  | .feedback p ps => ψ' = ps.foldl (fun st e => if rec (mc - e.1) then applyPauli1 p e.2 st else st) ψ
  | _ => ψ' = ψ

/-- Forward Kraus-branch execution of a flattened `.stim` program starting at measurement counter `mc`. -/
inductive ExecProg : List StimInst → Nat → State → (Nat → Bool) → State → Prop where
  | nil (mc : Nat) (ψ : State) (rec : Nat → Bool) :
      ExecProg [] mc ψ rec ψ
  | cons (inst : StimInst) (rest : List StimInst) (mc : Nat) (ψ ψ1 ψ2 : State) (rec : Nat → Bool) :
      ExecInst inst mc ψ rec ψ1 →
      ExecProg rest (stepMc inst mc) ψ1 rec ψ2 →
      ExecProg (inst :: rest) mc ψ rec ψ2

/-- Well-formedness conditions (bounded indices `< 1048576`, distinct 2q operands, distinct measured qubits)
    implied by `validateFlatProgram` for any circuit with `nQubits ≤ 1048576` and `numMeas ≤ 1048576`. -/
def InstWF (inst : StimInst) (mc : Nat) : Prop :=
  match inst with
  | .h qs | .s qs | .rz qs | .rx qs => ∀ q ∈ qs, q < maxIdx
  | .cx ps | .cz ps => ∀ p ∈ ps, p.1 < maxIdx ∧ p.2 < maxIdx ∧ p.1 ≠ p.2
  | .m _ qs | .mx _ qs | .mr _ qs | .mrx _ qs =>
      (∀ q ∈ qs, q < maxIdx) ∧ qs.Nodup ∧ mc + qs.length ≤ maxIdx
  | .feedback _ ps => ∀ e ∈ ps, e.2 < maxIdx ∧ mc - e.1 < maxIdx
  | _ => True

def ProgWF : List StimInst → Nat → Prop
  | [], _ => True
  | i :: rest, mc => InstWF i mc ∧ ProgWF rest (stepMc i mc)

/-! #### List-level soundness lemmas -/

theorem foldl_h_sound (qs : List Nat) (hq : ∀ q ∈ qs, q < maxIdx)
    (P : SPauli) (m : Bool) (ψ : State)
    (heig : IsEigenstate (qs.foldr (fun q Q => Q.conjH q) P) m ψ) :
    IsEigenstate P m (qs.foldl (fun st q => applyH q st) ψ) := by
  induction qs generalizing ψ with
  | nil => exact heig
  | cons q rest ih =>
    simp only [List.foldl_cons, List.foldr_cons] at heig ⊢
    apply ih (fun x hx => hq x (List.mem_cons_of_mem q hx))
    unfold IsEigenstate at heig ⊢
    rw [applyPauli_applyH _ q (hq q (List.mem_cons_self ..)), heig, applyH_scale]

theorem foldl_s_sound (qs : List Nat) (hq : ∀ q ∈ qs, q < maxIdx)
    (P : SPauli) (m : Bool) (ψ : State)
    (heig : IsEigenstate (qs.foldr (fun q Q => Q.conjSdag q) P) m ψ) :
    IsEigenstate P m (qs.foldl (fun st q => applyS q st) ψ) := by
  induction qs generalizing ψ with
  | nil => exact heig
  | cons q rest ih =>
    simp only [List.foldl_cons, List.foldr_cons] at heig ⊢
    apply ih (fun x hx => hq x (List.mem_cons_of_mem q hx))
    unfold IsEigenstate at heig ⊢
    rw [applyPauli_applyS _ q (hq q (List.mem_cons_self ..)), heig, applyS_scale]

theorem foldl_cx_sound (ps : List (Nat × Nat))
    (hp : ∀ p ∈ ps, p.1 < maxIdx ∧ p.2 < maxIdx ∧ p.1 ≠ p.2)
    (P : SPauli) (m : Bool) (ψ : State)
    (heig : IsEigenstate (ps.foldr (fun p Q => Q.conjCX p.1 p.2) P) m ψ) :
    IsEigenstate P m (ps.foldl (fun st p => applyCX p.1 p.2 st) ψ) := by
  induction ps generalizing ψ with
  | nil => exact heig
  | cons p rest ih =>
    simp only [List.foldl_cons, List.foldr_cons] at heig ⊢
    obtain ⟨h1, h2, hne⟩ := hp p (List.mem_cons_self ..)
    apply ih (fun x hx => hp x (List.mem_cons_of_mem p hx))
    unfold IsEigenstate at heig ⊢
    rw [applyPauli_applyCX _ p.1 p.2 h1 h2 hne, heig, applyCX_scale]

theorem foldl_cz_sound (ps : List (Nat × Nat))
    (hp : ∀ p ∈ ps, p.1 < maxIdx ∧ p.2 < maxIdx ∧ p.1 ≠ p.2)
    (P : SPauli) (m : Bool) (ψ : State)
    (heig : IsEigenstate (ps.foldr (fun p Q => Q.conjCZ p.1 p.2) P) m ψ) :
    IsEigenstate P m (ps.foldl (fun st p => applyCZ p.1 p.2 st) ψ) := by
  induction ps generalizing ψ with
  | nil => exact heig
  | cons p rest ih =>
    simp only [List.foldl_cons, List.foldr_cons] at heig ⊢
    obtain ⟨h1, h2, hne⟩ := hp p (List.mem_cons_self ..)
    apply ih (fun x hx => hp x (List.mem_cons_of_mem p hx))
    unfold IsEigenstate at heig ⊢
    rw [applyPauli_applyCZ _ p.1 p.2 h1 h2 hne, heig, applyCZ_scale]

theorem feedback_list_sound (p : Pauli) (mc : Nat) (ps : List (Nat × Nat))
    (hp : ∀ e ∈ ps, e.2 < maxIdx ∧ mc - e.1 < maxIdx)
    (P : SPauli) (R : Nat) (m : Bool) (rec : Nat → Bool) (ψ : State)
    (heig : IsEigenstate P (xor m (recParity
      (ps.foldl (fun acc e => if fbAnti p P e.2 then flipBit acc (mc - e.1) else acc) R) rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec))
      (ps.foldl (fun st e => if rec (mc - e.1) then applyPauli1 p e.2 st else st) ψ) := by
  induction ps generalizing R ψ with
  | nil => exact heig
  | cons e rest ih =>
    simp only [List.foldl_cons] at heig ⊢
    obtain ⟨hq, hr⟩ := hp e (List.mem_cons_self ..)
    let R1 := if fbAnti p P e.2 then flipBit R (mc - e.1) else R
    let ψ1 := if rec (mc - e.1) then applyPauli1 p e.2 ψ else ψ
    -- First show `ψ1` has eigenvalue `xor m (recParity R1 rec)`? Wait: `heig` is on `ψ` with `foldl ... R1`,
    -- and we want `foldl ... ψ1` with `R`!
    -- Notice: `recParity (foldl ... R1) rec = xor (recParity (foldl ... R) rec) (if fbAnti p P e.2 then rec (mc - e.1) else false)`!
    -- Even simpler: let `R_rest := rest.foldl ... R`, and commute `R1` through `rest`!
    have hfold_xor : ∀ (xs : List (Nat × Nat)) (acc : Nat),
        recParity (xs.foldl (fun a x => if fbAnti p P x.2 then flipBit a (mc - x.1) else a) acc) rec =
          xor (recParity acc rec)
            (recParity (xs.foldl (fun a x => if fbAnti p P x.2 then flipBit a (mc - x.1) else a) 0) rec) := by
      intro xs
      induction xs with
      | nil => intro acc; simp [recParity_zero]
      | cons x xs' ihx =>
        intro acc
        simp only [List.foldl_cons]
        rw [ihx, ihx (if fbAnti p P x.2 then flipBit 0 (mc - x.1) else 0)]
        cases hfb : fbAnti p P x.2
        · simp [recParity_zero]
        · simp only [↓reduceIte, flipBit, Nat.zero_xor, recParity_xor]
          rw [Bool.xor_assoc]
    have hpar : recParity (rest.foldl (fun a x => if fbAnti p P x.2 then flipBit a (mc - x.1) else a) R1) rec =
        xor (recParity (rest.foldl (fun a x => if fbAnti p P x.2 then flipBit a (mc - x.1) else a) R) rec)
          (if fbAnti p P e.2 then rec (mc - e.1) else false) := by
      rw [hfold_xor rest R1, hfold_xor rest R]
      simp only [R1]
      cases hfb : fbAnti p P e.2
      · simp
      · simp only [↓reduceIte, recParity_flipBit R (mc - e.1) rec hr]
        cases recParity R rec <;> cases rec (mc - e.1) <;>
          cases recParity (rest.foldl (fun a x => if fbAnti p P x.2 then flipBit a (mc - x.1) else a) 0) rec <;> rfl
    apply ih (fun x hx => hp x (List.mem_cons_of_mem e hx)) R ψ1
    -- Show `IsEigenstate P (xor m (recParity (rest.foldl ... R) rec)) ψ1` from `heig`!
    rw [hpar] at heig
    simp only [ψ1]
    cases hrec : rec (mc - e.1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (if fbAnti p P e.2 then false else false) = false := by cases fbAnti p P e.2 <;> rfl
      rw [hrec, this, Bool.xor_false] at heig
      exact heig
    · simp only [↓reduceIte]
      unfold IsEigenstate at heig ⊢
      rw [applyPauli_applyPauli1 P p e.2 hq ψ, heig, applyPauli1_scale]
      funext y
      simp only [scaleState]
      rw [← C8.mul_assoc, ← C8.sign_xor]
      congr 2
      rw [hrec]
      cases m <;> cases recParity (rest.foldl (fun a x => if fbAnti p P x.2 then flipBit a (mc - x.1) else a) R) rec <;>
        cases fbAnti p P e.2 <;> rfl

theorem bMeasListZ_sound (qs : List Nat) (mc : Nat)
    (hq : ∀ q ∈ qs, q < maxIdx) (hnodup : qs.Nodup) (hmc : mc + qs.length ≤ maxIdx)
    {P P' : SPauli} {R R' : Nat} {m : Bool} {rec : Nat → Bool} {ψ : State}
    (hb : bMeasList bMeasZ qs mc (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) (execMeasList krausMeasZ qs mc rec ψ) := by
  induction qs generalizing mc P R P' R' ψ with
  | nil =>
    simp only [bMeasList, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact heig
  | cons q rest ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    have hstep : bMeasList bMeasZ (q :: rest) mc (P, R) =
        (bMeasZ q mc (P, R)).bind (bMeasList bMeasZ rest (mc + 1)) := by
      simp only [bMeasList]; cases bMeasZ q mc (P, R) <;> rfl
    rw [hstep, bMeasList_eq_bind bMeasZ_comm q rest (mc + 1) (P, R) hnotmem mc (by omega)] at hb
    cases hrest : bMeasList bMeasZ rest (mc + 1) (P, R) with
    | none => simp [hrest] at hb
    | some st1 =>
      simp only [hrest, Option.bind_some] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 : IsEigenstate P1 (xor m (recParity R1 rec)) (krausMeasZ q (rec mc) ψ) :=
        bMeasZ_sound (hq q (List.mem_cons_self ..)) (by simp at hmc; omega) hb heig
      exact ih (mc + 1)
        (fun x hx => hq x (List.mem_cons_of_mem q hx)) hnodup'
        (by simp at hmc; omega) hrest h1

theorem bMeasListX_sound (qs : List Nat) (mc : Nat)
    (hq : ∀ q ∈ qs, q < maxIdx) (hnodup : qs.Nodup) (hmc : mc + qs.length ≤ maxIdx)
    {P P' : SPauli} {R R' : Nat} {m : Bool} {rec : Nat → Bool} {ψ : State}
    (hb : bMeasList bMeasX qs mc (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) (execMeasList krausMeasX qs mc rec ψ) := by
  induction qs generalizing mc P R P' R' ψ with
  | nil =>
    simp only [bMeasList, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact heig
  | cons q rest ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    have hstep : bMeasList bMeasX (q :: rest) mc (P, R) =
        (bMeasX q mc (P, R)).bind (bMeasList bMeasX rest (mc + 1)) := by
      simp only [bMeasList]; cases bMeasX q mc (P, R) <;> rfl
    rw [hstep, bMeasList_eq_bind bMeasX_comm q rest (mc + 1) (P, R) hnotmem mc (by omega)] at hb
    cases hrest : bMeasList bMeasX rest (mc + 1) (P, R) with
    | none => simp [hrest] at hb
    | some st1 =>
      simp only [hrest, Option.bind_some] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 : IsEigenstate P1 (xor m (recParity R1 rec)) (krausMeasX q (rec mc) ψ) :=
        bMeasX_sound (hq q (List.mem_cons_self ..)) (by simp at hmc; omega) hb heig
      exact ih (mc + 1)
        (fun x hx => hq x (List.mem_cons_of_mem q hx)) hnodup'
        (by simp at hmc; omega) hrest h1

theorem bResetListZ_sound {qs : List Nat} {ψ ψ' : State}
    (hexec : ExecResetList krausResetZ qs ψ ψ')
    {P P' : SPauli} {R R' : Nat} {m : Bool} {rec : Nat → Bool}
    (hb : bResetList bResetZ qs (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) ψ' := by
  induction hexec generalizing P R P' R' with
  | nil ψ =>
    simp only [bResetList, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact heig
  | cons q rest b ψ ψ' hexec' ih =>
    have hstep : bResetList bResetZ (q :: rest) (P, R) =
        (bResetZ q (P, R)).bind (bResetList bResetZ rest) := by
      simp only [bResetList]; cases bResetZ q (P, R) <;> rfl
    rw [hstep, bResetList_eq_bind bResetZ_comm q rest (P, R)] at hb
    cases hrest : bResetList bResetZ rest (P, R) with
    | none => simp [hrest] at hb
    | some st1 =>
      simp only [hrest, Option.bind_some] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 : IsEigenstate P1 (xor m (recParity R1 rec)) (krausResetZ q b ψ) :=
        bResetZ_sound hb heig
      exact ih hrest h1

theorem bResetListX_sound {qs : List Nat} {ψ ψ' : State}
    (hq : ∀ q ∈ qs, q < maxIdx)
    (hexec : ExecResetList krausResetX qs ψ ψ')
    {P P' : SPauli} {R R' : Nat} {m : Bool} {rec : Nat → Bool}
    (hb : bResetList bResetX qs (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) ψ' := by
  induction hexec generalizing P R P' R' with
  | nil ψ =>
    simp only [bResetList, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact heig
  | cons q rest b ψ ψ' hexec' ih =>
    have hstep : bResetList bResetX (q :: rest) (P, R) =
        (bResetX q (P, R)).bind (bResetList bResetX rest) := by
      simp only [bResetList]; cases bResetX q (P, R) <;> rfl
    rw [hstep, bResetList_eq_bind bResetX_comm q rest (P, R)] at hb
    cases hrest : bResetList bResetX rest (P, R) with
    | none => simp [hrest] at hb
    | some st1 =>
      simp only [hrest, Option.bind_some] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 : IsEigenstate P1 (xor m (recParity R1 rec)) (krausResetX q b ψ) :=
        bResetX_sound (hq q (List.mem_cons_self ..)) hb heig
      exact ih (fun x hx => hq x (List.mem_cons_of_mem q hx)) hrest h1

/-! ### Part 8: Master Soundness Theorems (`backInst`, `backprop`, `Flow`, `T1`, `T2`, `Detectors`) -/

theorem backInst_sound {inst : StimInst} {mc : Nat} {ψ ψ' : State} {rec : Nat → Bool}
    {P P' : SPauli} {R R' : Nat} {m : Bool}
    (hwf : InstWF inst mc)
    (hexec : ExecInst inst mc ψ rec ψ')
    (hb : backInst inst mc (P, R) = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate P (xor m (recParity R rec)) ψ' := by
  cases inst with
  | h qs =>
    simp only [backInst, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [ExecInst] at hexec; subst hexec
    exact foldl_h_sound qs hwf P _ ψ heig
  | s qs =>
    simp only [backInst, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [ExecInst] at hexec; subst hexec
    exact foldl_s_sound qs hwf P _ ψ heig
  | cx ps =>
    simp only [backInst, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [ExecInst] at hexec; subst hexec
    exact foldl_cx_sound ps hwf P _ ψ heig
  | cz ps =>
    simp only [backInst, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [ExecInst] at hexec; subst hexec
    exact foldl_cz_sound ps hwf P _ ψ heig
  | rz qs =>
    exact bResetListZ_sound hexec hb heig
  | rx qs =>
    exact bResetListX_sound hwf hexec hb heig
  | m _ qs =>
    rw [ExecInst] at hexec; subst hexec
    exact bMeasListZ_sound qs mc hwf.1 hwf.2.1 hwf.2.2 hb heig
  | mx _ qs =>
    rw [ExecInst] at hexec; subst hexec
    exact bMeasListX_sound qs mc hwf.1 hwf.2.1 hwf.2.2 hb heig
  | mr _ qs =>
    simp only [backInst] at hb
    cases hr : bResetList bResetZ qs (P, R) with
    | none => simp [hr] at hb
    | some st1 =>
      simp only [hr] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 := bMeasListZ_sound qs mc hwf.1 hwf.2.1 hwf.2.2 hb heig
      exact bResetListZ_sound hexec hr h1
  | mrx _ qs =>
    simp only [backInst] at hb
    cases hr : bResetList bResetX qs (P, R) with
    | none => simp [hr] at hb
    | some st1 =>
      simp only [hr] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 := bMeasListX_sound qs mc hwf.1 hwf.2.1 hwf.2.2 hb heig
      exact bResetListX_sound hwf.1 hexec hr h1
  | feedback p ps =>
    simp only [backInst, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [ExecInst] at hexec; subst hexec
    exact feedback_list_sound p mc ps hwf P R m rec ψ heig
  | tick | dep1 _ _ | dep2 _ _ | xErr _ _ | yErr _ _ | zErr _ _
  | detector _ _ | observableInclude _ _ | qubitCoords _ _ | shiftCoords _
  | repeatStart _ | repeatEnd =>
    simp only [backInst, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [ExecInst] at hexec; subst hexec
    exact heig

theorem backLoop_annotRev_append (prog : List StimInst) (mc : Nat)
    (acc : List (StimInst × Nat)) (st : FState) :
    backLoop (annotRev prog mc acc) st = (backLoop (annotRev prog mc []) st).bind (backLoop acc) := by
  induction prog generalizing mc acc st with
  | nil => simp [annotRev, backLoop]
  | cons i rest ih =>
    simp only [annotRev]
    rw [ih (stepMc i mc) ((i, mc) :: acc) st, ih (stepMc i mc) [(i, mc)] st]
    cases backLoop (annotRev rest (stepMc i mc) []) st with
    | none => rfl
    | some st1 =>
      simp only [Option.bind_some, backLoop]
      cases backInst i mc st1 <;> rfl

theorem backprop_cons (i : StimInst) (rest : List StimInst) (mc : Nat) (Q : SPauli) (R : Nat) :
    backprop (i :: rest) mc Q R = (backprop rest (stepMc i mc) Q R).bind (backInst i mc) := by
  unfold backprop
  simp only [annotRev]
  rw [backLoop_annotRev_append rest (stepMc i mc) [(i, mc)] (Q, R)]
  cases backLoop (annotRev rest (stepMc i mc) []) (Q, R) with
  | none => rfl
  | some st1 =>
    simp only [Option.bind_some, backLoop]
    cases backInst i mc st1 <;> rfl

/-- **Master Backward-Propagation Statevector Soundness:**
    For any well-formed program `prog`, any Kraus branch `ExecProg prog mc0 ψ rec ψ'`, and any sign `m`:
    if `backprop prog mc0 Q R = some (P', R')` and `ψ` is a `(-1)^(m ⊕ recParity R' rec)` eigenstate of `P'`,
    then `ψ'` is a `(-1)^(m ⊕ recParity R rec)` eigenstate of `Q`. -/
theorem backprop_state_sound {prog : List StimInst} {mc0 : Nat} {ψ ψ' : State} {rec : Nat → Bool}
    {Q P' : SPauli} {R R' : Nat} {m : Bool}
    (hwf : ProgWF prog mc0)
    (hexec : ExecProg prog mc0 ψ rec ψ')
    (hb : backprop prog mc0 Q R = some (P', R'))
    (heig : IsEigenstate P' (xor m (recParity R' rec)) ψ) :
    IsEigenstate Q (xor m (recParity R rec)) ψ' := by
  induction hexec generalizing P' R' with
  | nil mc ψ rec =>
    simp only [backprop, annotRev, backLoop, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact heig
  | cons inst rest mc ψ ψ1 ψ2 rec hinst hrest ih =>
    rw [backprop_cons] at hb
    cases hbr : backprop rest (stepMc inst mc) Q R with
    | none => simp [hbr] at hb
    | some st1 =>
      simp only [hbr, Option.bind_some] at hb
      rcases st1 with ⟨P1, R1⟩
      have h1 : IsEigenstate P1 (xor m (recParity R1 rec)) ψ1 :=
        backInst_sound hwf.1 hinst hb heig
      exact ih hwf.2 hbr h1

/-- `ψ` lies in the code space of stabilizers `S` with record-parity signs `SR` under `rec`. -/
def InCodeSpace (S : List SPauli) (SR : List (List Nat)) (rec : Nat → Bool) (ψ : State) : Prop :=
  ∀ i, i < S.length →
    IsEigenstate (S.getD i SPauli.one) (recParity (recMask (SR.getD i [])) rec) ψ

theorem inCodeSpace_prodSel {S : List SPauli} {SR : List (List Nat)} {rec : Nat → Bool} {ψ : State}
    (hcomm : allPairs S (fun a b => !a.anticomm b) = true)
    (hSRlen : SR.length = S.length)
    (hcode : InCodeSpace S SR rec ψ) (sel : List Nat) :
    IsEigenstate (prodSel S sel) (recParity (recSel SR sel) rec) ψ := by
  have hall : ∀ s ∈ S, ∀ t ∈ S, s.anticomm t = false := by
    unfold allPairs at hcomm
    intro s hs t ht
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcomm s hs) t ht
    simpa using h1
  unfold prodSel recSel
  suffices h : ∀ (accP : SPauli) (accR : Nat),
      (∀ t ∈ S, accP.anticomm t = false) →
      IsEigenstate accP (recParity accR rec) ψ →
      IsEigenstate
        (sel.foldl (fun acc i => acc.mul (S.getD i SPauli.one)) accP)
        (recParity (sel.foldl (fun acc i => acc ^^^ recMask (SR.getD i [])) accR) rec) ψ by
    apply h SPauli.one 0
    · intro t _; exact by
        unfold SPauli.anticomm SPauli.one parityBit popcount
        simp [popcountF_zero_arg]
    · rw [recParity_zero]; exact isEigenstate_one ψ
  induction sel with
  | nil => intro accP accR _ hacc; exact hacc
  | cons i rest ih =>
    intro accP accR haccC haccE
    simp only [List.foldl_cons]
    have hgi : accP.anticomm (S.getD i SPauli.one) = false := by
      rw [List.getD_eq_getElem?_getD]
      cases hg : S[i]? with
      | none => exact SPauli.anticomm_one_right accP
      | some s => exact haccC s (List.mem_of_getElem? hg)
    have hgi_eig : IsEigenstate (S.getD i SPauli.one) (recParity (recMask (SR.getD i [])) rec) ψ := by
      by_cases hi : i < S.length
      · exact hcode i hi
      · have hSnone : S.getD i SPauli.one = SPauli.one := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have hSRnone : SR.getD i [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hSnone, hSRnone]
        simp only [recMask, List.foldl_nil, recParity_zero]
        exact isEigenstate_one ψ
    apply ih
    · intro t ht
      have hsym : (accP.mul (S.getD i SPauli.one)).anticomm t =
          t.anticomm (accP.mul (S.getD i SPauli.one)) := by
        unfold SPauli.anticomm; congr 1; rw [Nat.xor_comm, Nat.and_comm t.x, Nat.and_comm t.z]
      rw [hsym, SPauli.anticomm_mul_right]
      have ht1 : t.anticomm accP = false := by
        have hsym2 : t.anticomm accP = accP.anticomm t := by
          unfold SPauli.anticomm; congr 1; rw [Nat.xor_comm, Nat.and_comm t.x, Nat.and_comm t.z]
        rw [hsym2]; exact haccC t ht
      have ht2 : t.anticomm (S.getD i SPauli.one) = false := by
        rw [List.getD_eq_getElem?_getD]
        cases hg : S[i]? with
        | none => exact SPauli.anticomm_one_right t
        | some s => exact hall t ht s (List.mem_of_getElem? hg)
      rw [ht1, ht2]; rfl
    · rw [recParity_xor]
      exact isEigenstate_mul_comm hgi haccE hgi_eig

/-- **Master `Flow` Statevector Soundness:**
    Any accepted `Flow prog mc0 S SR P Q R` maps any input code state `ψ` with `P`-eigenvalue `(-1)^m`
    to an output state `ψ'` with `Q`-eigenvalue `(-1)^(m ⊕ recParity (recMask R) rec)` on every Kraus branch. -/
theorem flow_state_sound {prog : List StimInst} {mc0 : Nat}
    {S : List SPauli} {SR : List (List Nat)} {P Q : SPauli} {R : List Nat}
    {m : Bool} {rec : Nat → Bool} {ψ ψ' : State}
    (hwf : ProgWF prog mc0)
    (hScomm : allPairs S (fun a b => !a.anticomm b) = true)
    (hSRlen : SR.length = S.length)
    (hPcomm : commutesAll P S = true)
    (hflow : Flow prog mc0 S SR P Q R)
    (hcode : InCodeSpace S SR rec ψ)
    (hP : IsEigenstate P m ψ)
    (hexec : ExecProg prog mc0 ψ rec ψ') :
    IsEigenstate Q (xor m (recParity (recMask R) rec)) ψ' := by
  obtain ⟨sel, hbp⟩ := hflow
  have hS : ∀ s ∈ S, P.anticomm s = false := by
    intro s hs
    have h1 := List.all_eq_true.mp hPcomm s hs
    simpa using h1
  have hPprod : P.anticomm (prodSel S sel) = false :=
    anticomm_prodSel_of_commute S P hS sel
  have hsel : IsEigenstate (prodSel S sel) (recParity (recSel SR sel) rec) ψ :=
    inCodeSpace_prodSel hScomm hSRlen hcode sel
  have hmul : IsEigenstate (P.mul (prodSel S sel)) (xor m (recParity (recSel SR sel) rec)) ψ :=
    isEigenstate_mul_comm hPprod hP hsel
  exact backprop_state_sound hwf hexec hbp hmul

/-! ### Part 9: Corollaries for `T1`, `T2`, `DetectorsDeterministic`, and `validateFlatProgram` -/

/-- **State-level T1 (Logical Measurement Outcome Soundness):**
    On EVERY nonzero Kraus branch of `suffixOf prog c`, an input code state in `InCodeSpace c.inStabs c.inStabRecs`
    with eigenvalue `(-1)^m` for `c.measured` deterministically produces reported outcome
    `recParity (recMask c.outcomeRecs) rec ⊕ c.outcomeFlip = m`. -/
theorem T1_state_sound {prog : List StimInst} {c : Claim}
    {m : Bool} {rec : Nat → Bool} {ψ ψ' : State}
    (hwf : ProgWF (suffixOf prog c) (mcAtCut prog c))
    (hcodeOK : CodeOK c)
    (ht1 : T1 prog c)
    (hcode : InCodeSpace c.inStabs c.inStabRecs rec ψ)
    (hmeas : IsEigenstate c.measured m ψ)
    (hexec : ExecProg (suffixOf prog c) (mcAtCut prog c) ψ rec ψ')
    (hnz : ∃ x, ψ' x ≠ C8.zero) :
    xor (recParity (recMask c.outcomeRecs) rec) c.outcomeFlip = m := by
  obtain ⟨_, hInStabOK, hSRlen, _, hMeasComm, _⟩ := hcodeOK
  have hFlipComm : commutesAll (c.measured.withFlip c.outcomeFlip) c.inStabs = true := by
    simpa [commutesAll, SPauli.anticomm, SPauli.withFlip] using hMeasComm
  have hFlipEig : IsEigenstate (c.measured.withFlip c.outcomeFlip) (xor m c.outcomeFlip) ψ :=
    isEigenstate_withFlip hmeas
  have hout := flow_state_sound hwf hInStabOK.1 hSRlen hFlipComm ht1 hcode hFlipEig hexec
  have hfalse := eigen_one_forces_false hout hnz
  cases hm : m <;> cases hf : c.outcomeFlip <;> cases hr : recParity (recMask c.outcomeRecs) rec <;> simp_all

/-- **State-level T2 (Output Stabilizers, Residual Logicals, and Post-Measurement Stabilizers):**
    On every Kraus branch of `suffixOf prog c` from an input code state:
    1. Every output stabilizer `o ∈ c.outStabs` holds with sign `(-1)^(recParity o.recs)`.
    2. Every residual logical `r ∈ c.residuals` maps `(-1)^m` eigenstates of `r.inOp` to
       `(-1)^(m ⊕ recParity r.recs)` eigenstates of `r.outOp`.
    3. Every post-measurement stabilizer `p ∈ c.postMeas` holds with the reported outcome sign
       `(-1)^(recParity c.outcomeRecs ⊕ c.outcomeFlip)`. -/
theorem T2_state_sound {prog : List StimInst} {c : Claim}
    {rec : Nat → Bool} {ψ ψ' : State}
    (hwf : ProgWF (suffixOf prog c) (mcAtCut prog c))
    (hcodeOK : CodeOK c)
    (ht2 : T2 prog c)
    (hcode : InCodeSpace c.inStabs c.inStabRecs rec ψ)
    (hexec : ExecProg (suffixOf prog c) (mcAtCut prog c) ψ rec ψ') :
    (∀ o ∈ c.outStabs, IsEigenstate o.outOp (recParity (recMask o.recs) rec) ψ') ∧
    (∀ r ∈ c.residuals, ∀ m : Bool, IsEigenstate r.inOp m ψ →
      IsEigenstate r.outOp (xor m (recParity (recMask r.recs) rec)) ψ') ∧
    (∀ p ∈ c.postMeas,
      IsEigenstate p (xor (recParity (recMask c.outcomeRecs) rec) c.outcomeFlip) ψ') := by
  obtain ⟨_, hInStabOK, hSRlen, _, _, hResComm, _⟩ := hcodeOK
  obtain ⟨hOut, hRes, hPost⟩ := ht2
  have hOneComm : commutesAll SPauli.one c.inStabs = true := by
    unfold commutesAll
    apply List.all_eq_true.mpr
    intro s _
    have : SPauli.one.anticomm s = false := by
      unfold SPauli.anticomm SPauli.one parityBit popcount
      simp [popcountF_zero_arg]
    simp [this]
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    have h := flow_state_sound hwf hInStabOK.1 hSRlen hOneComm (hOut o ho) hcode (isEigenstate_one ψ) hexec
    simpa using h
  · intro r hr m hm
    have hrc : commutesAll r.inOp c.inStabs = true := by
      have h1 := List.all_eq_true.mp hResComm r hr
      exact (Bool.and_eq_true _ _ |>.mp h1).1
    exact flow_state_sound hwf hInStabOK.1 hSRlen hrc (hRes r hr) hcode hm hexec
  · intro p hp
    have h := flow_state_sound hwf hInStabOK.1 hSRlen hOneComm (hPost p hp) hcode (isEigenstate_one ψ) hexec
    have h2 := isEigenstate_withFlip (b := c.outcomeFlip) h
    have hcancel : (p.withFlip c.outcomeFlip).withFlip c.outcomeFlip = p := by
      cases p with | mk x z neg =>
      simp only [SPauli.withFlip, SPauli.mk.injEq, true_and]
      cases neg <;> cases c.outcomeFlip <;> rfl
    rw [hcancel] at h2
    simpa using h2

/-- **State-level Detector Determinism:**
    For every detector `e ∈ detList prog`, there exists a single uniform bit `b : Bool`
    (independent of the measurement record `rec`, input state `ψ`, and output branch `ψ'`)
    such that on every nonzero Kraus branch of `prog.take e.1` starting from any state in
    `InCodeSpace S (S.map (fun _ => []))`, its record parity equals `b`. -/
theorem detectors_state_sound {prog : List StimInst} {S : List SPauli}
    (hScomm : allPairs S (fun a b => !a.anticomm b) = true)
    (hdets : DetectorsDeterministic prog S) :
    ∀ e ∈ detList prog, ProgWF (prog.take e.1) 0 →
      ∃ b : Bool, ∀ (rec : Nat → Bool) (ψ ψ' : State),
        InCodeSpace S (S.map (fun _ => [])) rec ψ →
        ExecProg (prog.take e.1) 0 ψ rec ψ' →
        (∃ x, ψ' x ≠ C8.zero) →
        recParity (recMask e.2) rec = b := by
  intro e he hwf
  obtain ⟨b, hflow⟩ := hdets e he
  refine ⟨b, ?_⟩
  intro rec ψ ψ' hcode hexec hnz
  have hSignedComm : commutesAll (SPauli.signedOne b) S = true := by
    unfold commutesAll
    apply List.all_eq_true.mpr
    intro s _
    have : (SPauli.signedOne b).anticomm s = false := by
      unfold SPauli.anticomm SPauli.signedOne parityBit popcount
      simp [popcountF_zero_arg]
    simp [this]
  have hlen : (S.map (fun _ => ([] : List Nat))).length = S.length := List.length_map ..
  have hout := flow_state_sound hwf hScomm hlen hSignedComm hflow hcode (isEigenstate_signedOne b ψ) hexec
  have hfalse := eigen_one_forces_false hout hnz
  cases hb : b <;> cases hr : recParity (recMask e.2) rec <;> simp_all

/-! #### Bridge from `validateFlatProgram` to `ProgWF` (for any circuit with `nQubits, numMeas ≤ 1048576`) -/

def checkProgWF : List StimInst → Nat → Bool
  | [], _ => true
  | i :: rest, mc =>
    let instOk : Bool :=
      match i with
      | .h qs | .s qs | .rz qs | .rx qs => qs.all (fun q => Nat.blt q maxIdx)
      | .cx ps | .cz ps => ps.all (fun p => Nat.blt p.1 maxIdx && Nat.blt p.2 maxIdx && p.1 != p.2)
      | .m _ qs | .mx _ qs | .mr _ qs | .mrx _ qs =>
          qs.all (fun q => Nat.blt q maxIdx) && checkNodupNat qs && Nat.ble (mc + qs.length) maxIdx
      | .feedback _ ps => ps.all (fun e => Nat.blt e.2 maxIdx && Nat.blt (mc - e.1) maxIdx)
      | _ => true
    instOk && checkProgWF rest (stepMc i mc)

theorem lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem checkProgWF_sound : ∀ (prog : List StimInst) (mc : Nat),
    checkProgWF prog mc = true → ProgWF prog mc
  | [], _, _ => trivial
  | i :: rest, mc, h => by
    unfold checkProgWF at h
    simp only [Bool.and_eq_true] at h
    refine ⟨?_, checkProgWF_sound rest (stepMc i mc) h.2⟩
    have hi := h.1
    cases i with
    | h qs | s qs | rz qs | rx qs =>
      intro q hq
      have h1 := List.all_eq_true.mp hi q hq
      exact lt_of_blt_eq_true h1
    | cx ps | cz ps =>
      intro p hp
      have h1 := List.all_eq_true.mp hi p hp
      simp only [Bool.and_eq_true, bne_iff_ne] at h1
      exact ⟨lt_of_blt_eq_true h1.1.1, lt_of_blt_eq_true h1.1.2, h1.2⟩
    | m _ qs | mx _ qs | mr _ qs | mrx _ qs =>
      simp only [Bool.and_eq_true] at hi
      refine ⟨?_, checkNodupNat_sound qs hi.1.2, Nat.le_of_ble_eq_true hi.2⟩
      intro q hq
      exact lt_of_blt_eq_true (List.all_eq_true.mp hi.1.1 q hq)
    | feedback _ ps =>
      intro e he
      have h1 := List.all_eq_true.mp hi e he
      simp only [Bool.and_eq_true] at h1
      exact ⟨lt_of_blt_eq_true h1.1, lt_of_blt_eq_true h1.2⟩
    | tick | dep1 _ _ | dep2 _ _ | xErr _ _ | yErr _ _ | zErr _ _
    | detector _ _ | observableInclude _ _ | qubitCoords _ _ | shiftCoords _
    | repeatStart _ | repeatEnd =>
      trivial

#print axioms applyPauli_mul_comm
#print axioms applyPauli_applyH
#print axioms applyPauli_applyS
#print axioms applyPauli_applyCX
#print axioms applyPauli_applyCZ
#print axioms applyPauli_applyPauli1
#print axioms backprop_state_sound
#print axioms flow_state_sound
#print axioms T1_state_sound
#print axioms T2_state_sound
#print axioms detectors_state_sound
#print axioms checkProgWF_sound

end StimCert.StateBridge

