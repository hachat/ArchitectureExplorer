/-
  Part 30: finite sums and causal series over ANY commutative ring.

  The earlier linear theorems (convolution, FIR, FFA) are stated over ℤ, the fast-convolution ones over ℚ. Chapter 9
  needs more: DCT coefficients are cosines, and hardware words are integers mod 2^W. Everything in Parts 30–33 is
  stated over an arbitrary commutative ring R (`Lean.Grind.CommRing`), so it holds for ℤ, ℚ, ℤ/2^W (`BitVec W`),
  the reals, and the exact cosine rings of DCT.lean.

  * `gsum n f = f 0 + … + f (n − 1)` and its lemmas.
  * `Ser R`: causal sequences (h(0), h(1), …) = power series in z⁻¹, with + pointwise and × = convolution. `Ser R` is
    itself a commutative ring (instance below), so z-domain derivations such as (9.5) or (9.24) are ring identities.
  * `Ser.z` is the unit delay z⁻¹: `z_mul_c`.
-/
import DspKb.Convolution

namespace DSP

open Lean.Grind (CommRing CommSemiring)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

section Sums
variable {R : Type} [CommSemiring R]

/-- Σ_{i<n} f(i) over any commutative semiring. -/
def gsum (n : Nat) (f : Nat → R) : R := match n with
  | 0 => 0
  | n + 1 => gsum n f + f n

@[simp] theorem gsum_zero (f : Nat → R) : gsum 0 f = 0 := rfl
theorem gsum_succ (n : Nat) (f : Nat → R) : gsum (n + 1) f = gsum n f + f n := rfl

theorem gsum_congr (n : Nat) (f g : Nat → R) (h : ∀ k, k < n → f k = g k) : gsum n f = gsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gsum_succ, gsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem gsum_add (n : Nat) (f g : Nat → R) : gsum n (fun k => f k + g k) = gsum n f + gsum n g := by
  induction n with
  | zero => simp only [gsum_zero]; grind
  | succ n ih => simp only [gsum_succ, ih]; grind

theorem gsum_mul_left (n : Nat) (c : R) (f : Nat → R) : gsum n (fun k => c * f k) = c * gsum n f := by
  induction n with
  | zero => simp only [gsum_zero]; grind
  | succ n ih => simp only [gsum_succ, ih]; grind

theorem gsum_mul_right (n : Nat) (c : R) (f : Nat → R) : gsum n (fun k => f k * c) = gsum n f * c := by
  induction n with
  | zero => simp only [gsum_zero]; grind
  | succ n ih => simp only [gsum_succ, ih]; grind

theorem gsum_eq_zero (n : Nat) (f : Nat → R) (h : ∀ k, k < n → f k = 0) : gsum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]; grind

theorem gsum_swap (a b : Nat) (f : Nat → Nat → R) :
    gsum a (fun i => gsum b (fun j => f i j)) = gsum b (fun j => gsum a (fun i => f i j)) := by
  induction a with
  | zero => exact (gsum_eq_zero b _ (fun _ _ => rfl)).symm
  | succ a ih => rw [gsum_succ, ih, ← gsum_add]; rfl

theorem gsum_single (n k : Nat) (f : Nat → R) (hk : k < n) (h : ∀ i, i < n → i ≠ k → f i = 0) : gsum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gsum_succ]
    by_cases hkn : k = n
    · subst hkn; rw [gsum_eq_zero k f (fun i hi => h i (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun i hi hik => h i (by omega) hik), h n (by omega) (fun e => hkn e.symm)]; grind

theorem gsum_split (a b : Nat) (f : Nat → R) : gsum (a + b) f = gsum a f + gsum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, gsum_zero]; grind
  | succ b ih => rw [← Nat.add_assoc, gsum_succ, ih, gsum_succ]; grind

theorem gsum_succ_front (n : Nat) (f : Nat → R) : gsum (n + 1) f = f 0 + gsum n (fun i => f (i + 1)) := by
  rw [Nat.add_comm, gsum_split 1 n]; simp only [gsum_succ, gsum_zero, Nat.add_comm 1]; grind

theorem gsum_extend (a b : Nat) (f : Nat → R) (hab : a ≤ b) (h : ∀ k, a ≤ k → k < b → f k = 0) : gsum b f = gsum a f := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [gsum_split, gsum_eq_zero d _ (fun i hi => h (a + i) (by omega) (by omega))]; grind

theorem gsum_reverse (n : Nat) (f : Nat → R) : gsum n (fun k => f (n - 1 - k)) = gsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gsum_succ_front, gsum_succ, ← ih, show n + 1 - 1 - 0 = n by omega,
      gsum_congr n (fun i => f (n + 1 - 1 - (i + 1))) (fun k => f (n - 1 - k)) (fun k _ => by
        show f _ = f _; congr 1; omega)]
    grind

/-- Even and odd terms. -/
theorem gsum_even_odd (n : Nat) (f : Nat → R) :
    gsum (2 * n) f = gsum n (fun k => f (2 * k)) + gsum n (fun k => f (2 * k + 1)) := by
  induction n with
  | zero => simp only [Nat.mul_zero, gsum_zero]; grind
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, gsum_succ, gsum_succ, ih, gsum_succ, gsum_succ]; grind

/-- First half and mirrored second half: Σ_{i<2n} f(i) = Σ_{i<n} (f(i) + f(2n − 1 − i)). -/
theorem gsum_mirror (n : Nat) (f : Nat → R) :
    gsum (2 * n) f = gsum n (fun k => f k + f (2 * n - 1 - k)) := by
  rw [show 2 * n = n + n by omega, gsum_split, gsum_add]; congr 1
  rw [← gsum_reverse]; apply gsum_congr; intro k hk; congr 1; omega

/-- A sum over L·M indices, grouped by residue: a = L·m + i. -/
theorem gsum_block (L M : Nat) (f : Nat → R) :
    gsum (L * M) f = gsum L (fun i => gsum M (fun m => f (L * m + i))) := by
  induction M with
  | zero => simp only [Nat.mul_zero, gsum_zero]; exact (gsum_eq_zero _ _ (fun _ _ => rfl)).symm
  | succ M ih => rw [Nat.mul_succ, gsum_split, ih, ← gsum_add]; rfl

theorem gsum_mul_gsum (a b : Nat) (f g : Nat → R) :
    gsum a f * gsum b g = gsum a (fun i => gsum b (fun l => f i * g l)) := by
  rw [← gsum_mul_right]; apply gsum_congr; intro i _; rw [gsum_mul_left]

end Sums

theorem gsum_sub {R : Type} [CommRing R] (n : Nat) (f g : Nat → R) :
    gsum n (fun k => f k - g k) = gsum n f - gsum n g := by
  induction n with
  | zero => simp only [gsum_zero]; grind
  | succ n ih => simp only [gsum_succ, ih]; grind

theorem gsum_neg {R : Type} [CommRing R] (n : Nat) (f : Nat → R) : gsum n (fun k => - f k) = - gsum n f := by
  induction n with
  | zero => simp only [gsum_zero]; grind
  | succ n ih => simp only [gsum_succ, ih]; grind

/-! ## Causal series: the ring of transfer functions -/

/-- A causal sequence, read as the power series Σ c(n)·z⁻ⁿ. Signals and impulse responses alike (finite or infinite). -/
@[ext] structure Ser (R : Type) where
  c : Nat → R

namespace Ser
variable {R : Type} [CommRing R]

instance : Add (Ser R) := ⟨fun f g => ⟨fun k => f.c k + g.c k⟩⟩
instance : Neg (Ser R) := ⟨fun f => ⟨fun k => - f.c k⟩⟩
instance : Sub (Ser R) := ⟨fun f g => ⟨fun k => f.c k - g.c k⟩⟩
/-- Product = convolution (eq. 9.1 = eq. 9.2). -/
instance : Mul (Ser R) := ⟨fun f g => ⟨fun k => gsum (k + 1) (fun i => f.c i * g.c (k - i))⟩⟩
/-- A constant (gain) as a series. -/
def const (a : R) : Ser R := ⟨fun k => if k = 0 then a else 0⟩
instance (n : Nat) : OfNat (Ser R) n := ⟨const (OfNat.ofNat n)⟩
instance : NatCast (Ser R) := ⟨fun n => const (n : R)⟩
instance : IntCast (Ser R) := ⟨fun n => const (n : R)⟩
instance : SMul Nat (Ser R) := ⟨fun n f => ⟨fun k => (n : R) * f.c k⟩⟩
instance : SMul Int (Ser R) := ⟨fun n f => ⟨fun k => (n : R) * f.c k⟩⟩
def npow : Nat → Ser R → Ser R
  | 0, _ => 1
  | n + 1, f => npow n f * f
instance : HPow (Ser R) Nat (Ser R) := ⟨fun f n => npow n f⟩

theorem add_c (f g : Ser R) (k : Nat) : (f + g).c k = f.c k + g.c k := rfl
theorem neg_c (f : Ser R) (k : Nat) : (-f).c k = - f.c k := rfl
theorem sub_c (f g : Ser R) (k : Nat) : (f - g).c k = f.c k - g.c k := rfl
theorem mul_c (f g : Ser R) (k : Nat) : (f * g).c k = gsum (k + 1) (fun i => f.c i * g.c (k - i)) := rfl
theorem const_c (a : R) (k : Nat) : (const a).c k = if k = 0 then a else 0 := rfl
theorem ofNat_c (n k : Nat) : (OfNat.ofNat n : Ser R).c k = if k = 0 then OfNat.ofNat n else 0 := rfl
theorem zero_c (k : Nat) : (0 : Ser R).c k = 0 := by rw [ofNat_c]; split <;> rfl
theorem one_c (k : Nat) : (1 : Ser R).c k = if k = 0 then 1 else 0 := rfl

theorem mul_comm' (f g : Ser R) : f * g = g * f := by
  ext k; rw [mul_c, mul_c, ← gsum_reverse]
  apply gsum_congr; intro i hi; rw [show k - (k + 1 - 1 - i) = i by omega, show k + 1 - 1 - i = k - i by omega]
  grind

theorem gsum_prefix (n i : Nat) (F : Nat → R) (hi : i < n) :
    gsum n (fun j => if j ≤ i then F j else 0) = gsum (i + 1) F := by
  rw [gsum_extend (i + 1) n _ (by omega) (fun k h _ => if_neg (by omega))]
  apply gsum_congr; intro k hk; exact if_pos (by omega)

theorem gsum_from (n j : Nat) (G : Nat → R) (hj : j ≤ n) :
    gsum n (fun i => if j ≤ i then G i else 0) = gsum (n - j) (fun l => G (j + l)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
  rw [gsum_split, gsum_eq_zero j _ (fun i hi => if_neg (by omega)), show j + d - j = d by omega,
    gsum_congr d _ (fun l => G (j + l)) (fun l _ => if_pos (by omega))]; grind

theorem mul_assoc' (f g h : Ser R) : f * g * h = f * (g * h) := by
  ext k
  simp only [mul_c]
  have lhs : gsum (k + 1) (fun i => gsum (i + 1) (fun j => f.c j * g.c (i - j)) * h.c (k - i)) =
      gsum (k + 1) (fun i => gsum (k + 1) (fun j => if j ≤ i then f.c j * g.c (i - j) * h.c (k - i) else 0)) := by
    apply gsum_congr; intro i hi
    rw [← gsum_mul_right, gsum_prefix (k + 1) i _ hi]
  rw [lhs, gsum_swap]
  apply gsum_congr; intro j hj
  rw [gsum_from _ _ _ (by omega), ← gsum_mul_left, show k - j + 1 = k + 1 - j by omega]
  apply gsum_congr; intro l _
  rw [show j + l - j = l by omega, show k - (j + l) = k - j - l by omega]; grind

theorem mul_add' (f g h : Ser R) : f * (g + h) = f * g + f * h := by
  ext k; simp only [mul_c, add_c]; rw [← gsum_add]; apply gsum_congr; intro i _; grind

theorem const_mul_c (a : R) (f : Ser R) (k : Nat) : (const a * f).c k = a * f.c k := by
  rw [mul_c, gsum_single (k + 1) 0 _ (by omega) (fun i _ hi => by rw [const_c, if_neg hi]; grind)]
  simp [const_c]

theorem one_mul' (f : Ser R) : 1 * f = f := by
  ext k; show (const 1 * f).c k = _; rw [const_mul_c]; grind

instance : CommRing (Ser R) where
  add_zero f := by ext k; rw [add_c, zero_c]; grind
  add_comm f g := by ext k; simp only [add_c]; grind
  add_assoc f g h := by ext k; simp only [add_c]; grind
  mul_assoc := mul_assoc'
  mul_one f := by rw [mul_comm', one_mul']
  one_mul := one_mul'
  left_distrib := mul_add'
  right_distrib f g h := by rw [mul_comm', mul_add', mul_comm' h, mul_comm' h]
  zero_mul f := by ext k; show (const 0 * f).c k = _; rw [const_mul_c, zero_c]; grind
  mul_zero f := by rw [mul_comm']; ext k; show (const 0 * f).c k = _; rw [const_mul_c, zero_c]; grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    ext k; rw [add_c, ofNat_c, ofNat_c, one_c]
    split
    · exact Lean.Grind.Semiring.ofNat_succ n
    · grind
  ofNat_eq_natCast n := by
    ext k; show (if k = 0 then OfNat.ofNat n else 0) = (if k = 0 then (n : R) else 0)
    rw [Lean.Grind.Semiring.ofNat_eq_natCast (α := R) n]
  nsmul_eq_natCast_mul n f := by ext k; show _ = (const (n : R) * f).c k; rw [const_mul_c]; rfl
  neg_add_cancel f := by ext k; rw [add_c, neg_c, zero_c]; grind
  sub_eq_add_neg f g := by ext k; rw [sub_c, add_c, neg_c]; grind
  neg_zsmul i f := by
    ext k; show ((-i : Int) : R) * f.c k = - ((i : R) * f.c k)
    rw [Lean.Grind.Ring.intCast_neg]; grind
  zsmul_natCast_eq_nsmul n f := by
    ext k; show ((n : Int) : R) * f.c k = (n : R) * f.c k; rw [Lean.Grind.Ring.intCast_natCast]
  intCast_ofNat n := by
    ext k; show (if k = 0 then ((OfNat.ofNat n : Int) : R) else 0) = (if k = 0 then OfNat.ofNat n else 0)
    rw [Lean.Grind.Ring.intCast_ofNat]
  intCast_neg i := by
    ext k; show (if k = 0 then ((-i : Int) : R) else 0) = - (if k = 0 then (i : R) else 0)
    rw [Lean.Grind.Ring.intCast_neg]; split <;> grind
  mul_comm := mul_comm'

theorem const_add (a b : R) : const (a + b) = const a + const b := by
  ext k; simp only [add_c, const_c]; split <;> grind
theorem const_mul (a b : R) : const (a * b) = const a * const b := by
  ext k; rw [const_mul_c]; simp only [const_c]; split <;> grind
theorem const_zero : const (0 : R) = 0 := rfl
theorem const_one : const (1 : R) = 1 := rfl

theorem gsum_c (n : Nat) (F : Nat → Ser R) (k : Nat) : (gsum n F).c k = gsum n (fun i => (F i).c k) := by
  induction n with
  | zero => exact zero_c k
  | succ n ih => rw [gsum_succ, add_c, ih, gsum_succ]

theorem const_gsum (n : Nat) (f : Nat → R) : const (gsum n f) = gsum n (fun i => const (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gsum_succ, const_add, ih, gsum_succ]

/-- The unit delay z⁻¹. -/
def z : Ser R := ⟨fun k => if k = 1 then 1 else 0⟩

/-- Multiplying by z⁻¹ delays by one sample. -/
theorem z_mul_c (f : Ser R) (k : Nat) : (z * f).c k = if 1 ≤ k then f.c (k - 1) else 0 := by
  rw [mul_c]; split
  · rw [gsum_single (k + 1) 1 _ (by omega) (fun i _ hi => by simp only [z, if_neg hi]; grind)]
    simp only [z, if_true]; grind
  · apply gsum_eq_zero; intro i hi; simp only [z]; rw [if_neg (by omega)]; grind

/-- z⁻¹ is the unit delay operator of Signal.lean. -/
theorem z_mul_eq_delay (f : Ser R) : (z * f).c = delay 1 f.c := by
  funext k; rw [z_mul_c]; rfl

/-- Over ℤ the product is the convolution system `conv` of Convolution.lean. -/
theorem mul_eq_conv (h x : Ser Int) : (h * x).c = conv h.c x.c := by
  funext n; rw [mul_c]; simp only [conv]
  generalize n + 1 = m
  induction m with
  | zero => rfl
  | succ m ih => rw [gsum_succ, sumTo_succ, ih]

end Ser
end DSP
