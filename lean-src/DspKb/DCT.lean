/-
  Part 33: the discrete cosine transform and its architectures. Parhi §9.3 (p. 275–286 [289–300]).

  Problem (9.46): X(k) = e(k) Σ_{n<N} x(n) cos((2n+1)kπ/2N), e(0) = 1/√2, e(k) = 1 otherwise.
  Inverse (9.47): x(n) = (2/N) Σ_{k<N} e(k) X(k) cos((2n+1)kπ/2N).

  The cosines enter only through what the derivations use. `CosSeq R N` is a sequence c(i) = cos(iπ/2N) in any commutative
  ring R: c(0) = 1, 2c(a)c(b) = c(a+b) + c(a−b), c(N) = 0. The reals satisfy this for every N. `CosSeq.exists_pow_two`
  builds an exact, nonzero model for every N = 2^k (square-root towers over ℚ), so no statement here is vacuous, and
  coefficients are compared exactly, never in floating point.

  * `dct_orth`: the DCT is an orthogonal transform with weights 2/N, for every N; so `OrthTransform.inv_fwd` is (9.47).
  * The architectures are in DCTArch.lean.
-/
import DspKb.ArchMap

set_option linter.unusedSectionVars false

namespace DSP

open Lean.Grind (CommRing)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem gsum_two {R : Type} [Lean.Grind.CommSemiring R] (n a b : Nat) (f : Nat → R) (hab : a < b) (hb : b < n)
    (h : ∀ i, i < n → i ≠ a → i ≠ b → f i = 0) : gsum n f = f a + f b := by
  obtain ⟨d, rfl⟩ : ∃ d, n = b + d := ⟨n - b, by omega⟩
  rw [gsum_split, gsum_single b a f hab (fun i hi hne => h i (by omega) hne (by omega)),
    gsum_single d 0 _ (by omega) (fun i hi hne => h (b + i) (by omega) (by omega) (by omega))]; rfl

theorem gsum_telescope {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    gsum n (fun k => f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp only [gsum_zero]; grind
  | succ n ih => rw [gsum_succ, ih]; grind

/-- The cosines c(i) = cos(iπ/2N), by their algebra. -/
structure CosSeq (R : Type) [CommRing R] (N : Nat) where
  c : Int → R
  zero : c 0 = 1
  prod : ∀ a b, 2 * c a * c b = c (a + b) + c (a - b)
  quarter : c N = 0

namespace CosSeq
variable {R : Type} [CommRing R] {N : Nat} (C : CosSeq R N)

theorem even (a : Int) : C.c (-a) = C.c a := by
  have h := C.prod 0 a
  rw [C.zero, Int.zero_add, Int.zero_sub] at h; grind

/-- cos(π − θ) = −cos θ. -/
theorem half (a : Int) : C.c (2 * N + a) = - C.c a := by
  have h := C.prod N (N + a)
  rw [C.quarter, show (N : Int) + (N + a) = 2 * N + a by omega, show (N : Int) - (N + a) = -a by omega, C.even] at h
  grind

theorem half_sub (a : Int) : C.c (2 * N - a) = - C.c a := by
  rw [Int.sub_eq_add_neg, C.half, C.even]

theorem period (k : Nat) (a : Int) : C.c (4 * N * k + a) = C.c a := by
  induction k with
  | zero => congr 1; simp
  | succ k ih =>
    rw [show 4 * (N : Int) * ((k + 1 : Nat) : Int) + a = 2 * N + (2 * N + (4 * N * k + a)) by push_cast; grind,
      C.half, C.half, ih]; grind

/-- sin(iπ/2N). -/
def s (i : Int) : R := C.c (N - i)

theorem s_zero : C.s 0 = 0 := by simp only [s, Int.sub_zero]; exact C.quarter
theorem s_neg (a : Int) : C.s (-a) = - C.s a := by
  simp only [s]; have := C.half (-(N - a)); rw [C.even] at this; rw [← this]; congr 1; omega
/-- 2 sin(m)cos(a) = sin(a+m) − sin(a−m). -/
theorem two_s_c (m a : Int) : 2 * C.s m * C.c a = C.s (a + m) - C.s (a - m) := by
  have h := C.prod (N - m) a
  have h2 := C.s_neg (a - m)
  simp only [s] at *
  rw [h, show (N : Int) - m + a = N - -(a - m) by omega, h2, show (N : Int) - m - a = N - (a + m) by omega]; grind
/-- sin(2a) = 2 sin(a)cos(a). -/
theorem s_double (a : Int) : C.s (2 * a) = 2 * C.s a * C.c a := by
  have h := C.two_s_c a a
  rw [show a - a = 0 by omega, C.s_zero, show a + a = 2 * a by omega] at h; grind

/-- What division by sines and by 2 is needed for: sin(mπ/2N) ≠ 0 for 0 < m < 2N, as a cancellation law.
    True over the reals; `regular_pow_two` proves it in every ring when N = 2^k. -/
def Regular : Prop := ∀ m : Nat, 0 < m → m < 2 * N → ∀ x : R, 2 * C.s m * x = 0 → x = 0

/-- Σ_{n<N} cos((2n+1)mπ/2N) = 0 for 0 < m < 2N. -/
theorem sum_rows (hR : C.Regular) (m : Nat) (h0 : 0 < m) (h1 : m < 2 * N) :
    gsum N (fun n => C.c ((2 * n + 1) * m)) = 0 := by
  apply hR m h0 h1
  rw [← gsum_mul_left, gsum_congr N _ (fun n => C.s (2 * ((n + 1 : Nat) : Int) * m) - C.s (2 * (n : Int) * m)) (fun n _ => by
    rw [C.two_s_c]; congr 2 <;> (push_cast; grind)), gsum_telescope N (fun n => C.s (2 * (n : Int) * m))]
  have e : C.s (2 * ((0 : Nat) : Int) * m) = 0 := by rw [show 2 * ((0 : Nat) : Int) * m = 0 by simp]; exact C.s_zero
  rw [e]
  have : ∀ m : Nat, C.s (2 * (N : Int) * m) = 0 := by
    intro m; induction m with
    | zero => simp only [Int.natCast_zero, Int.mul_zero]; exact C.s_zero
    | succ m ih =>
      have := C.half (- (N - 2 * (N : Int) * m)); rw [C.even] at this
      simp only [s] at *
      rw [show (N : Int) - 2 * N * ((m + 1 : Nat) : Int) = -(2 * N + -(N - 2 * (N : Int) * m)) by push_cast; grind, C.even, this, ih]; grind
  rw [this]; grind

/-- cos(2Np + a) = (−1)^p cos(a), by the parity of p. -/
theorem shift_even (q : Nat) (a : Int) : C.c (2 * N * ((2 * q : Nat) : Int) + a) = C.c a := by
  rw [← C.period q a]; congr 1; push_cast; grind
theorem shift_odd (q : Nat) (a : Int) : C.c (2 * N * ((2 * q + 1 : Nat) : Int) + a) = - C.c a := by
  rw [← C.half, ← C.period q (2 * N + a)]; congr 1; push_cast; grind

theorem sum_cols_aux (p : Nat) :
    2 * C.s p * gsum N (fun k => C.c (2 * p * k)) = C.s (2 * N * p + -p) + C.s p := by
  rw [← gsum_mul_left, gsum_congr N _ (fun k => C.s (2 * p * ((k + 1 : Nat) : Int) - p) - C.s (2 * (p : Int) * k - p)) (fun k _ => by
    rw [C.two_s_c]; congr 2; push_cast; grind), gsum_telescope N (fun k => C.s (2 * (p : Int) * k - p))]
  rw [show 2 * (p : Int) * ((0 : Nat) : Int) - p = -p by simp, C.s_neg,
    show 2 * (p : Int) * (N : Int) - p = 2 * N * p + -p by grind]; grind

/-- Σ_{k<N} cos(2pkπ/2N) = 0 for even p, 0 < p < 2N. -/
theorem sum_cols_even (hR : C.Regular) (q : Nat) (h0 : 0 < 2 * q) (h1 : 2 * q < 2 * N) :
    gsum N (fun k => C.c (2 * ((2 * q : Nat) : Int) * k)) = 0 := by
  apply hR (2 * q) h0 h1; rw [C.sum_cols_aux]
  have e : C.s (2 * N * ((2 * q : Nat) : Int) + -((2 * q : Nat) : Int)) = - C.s ((2 * q : Nat) : Int) := by
    have := C.shift_even q (-(N - -((2 * q : Nat) : Int))); rw [C.even] at this
    rw [← C.s_neg]; simp only [s]; rw [← this, ← C.even]; congr 1; omega
  rw [e]; grind

/-- Σ_{k<N} cos(2pkπ/2N) = 1 for odd p < 2N. -/
theorem sum_cols_odd (hR : C.Regular) (q : Nat) (h1 : 2 * q + 1 < 2 * N) :
    gsum N (fun k => C.c (2 * ((2 * q + 1 : Nat) : Int) * k)) = 1 := by
  have key := C.sum_cols_aux (2 * q + 1)
  have e : C.s (2 * N * ((2 * q + 1 : Nat) : Int) + -((2 * q + 1 : Nat) : Int)) = C.s ((2 * q + 1 : Nat) : Int) := by
    have := C.shift_odd q (-(N - -((2 * q + 1 : Nat) : Int))); rw [C.even] at this
    have h2 := C.s_neg ((2 * q + 1 : Nat) : Int)
    simp only [s] at *; rw [h2] at this
    rw [show C.c ((N : Int) - ((2 * q + 1 : Nat) : Int)) = - - C.c ((N : Int) - ((2 * q + 1 : Nat) : Int)) by grind, ← this, ← C.even]
    congr 1; omega
  rw [e] at key
  have : gsum N (fun k => C.c (2 * ((2 * q + 1 : Nat) : Int) * k)) - 1 = 0 := by
    apply hR (2 * q + 1) (by omega) h1; grind
  grind

/-! ### Powers of two: sines are units, so nothing has to be assumed -/

/-- x has an inverse. -/
def Unit (x : R) : Prop := ∃ y, x * y = 1

theorem s_unit_pow (k : Nat) (hN : N = 2 ^ k) (e : Nat) (he : e ≤ k) (o : Nat) (ho : ¬ 2 ^ (e + 1) ∣ o) :
    Unit (C.s ((2 ^ (k - e) * o : Nat) : Int)) := by
  have base : ∀ q : Nat, Unit (C.s ((2 ^ k * (2 * q + 1) : Nat) : Int)) := by
    intro q; rw [← hN]; simp only [s]
    have hz := C.zero
    have h : C.c (2 * N * (q : Nat)) = 1 ∨ C.c (2 * N * (q : Nat)) = -1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h | h
      · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
        left; have := C.shift_even r 0; rw [Int.add_zero] at this; rw [this, hz]
      · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
        right; have := C.shift_odd r 0; rw [Int.add_zero] at this; rw [this, hz]
    have e : (N : Int) - ((N * (2 * q + 1) : Nat) : Int) = -(2 * N * (q : Nat)) := by push_cast; grind
    rw [e, C.even]
    rcases h with h | h
    · exact ⟨1, by rw [h]; grind⟩
    · exact ⟨-1, by rw [h]; grind⟩
  induction e generalizing o with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q, o = 2 * q + 1 := ⟨o / 2, by have : ¬ 2 ∣ o := ho; omega⟩
    exact base q
  | succ e ih =>
    by_cases hd : 2 ^ (e + 1) ∣ o
    · obtain ⟨q, rfl⟩ := hd
      have hq : ¬ 2 ∣ q := fun ⟨r, hr⟩ => ho ⟨r, by rw [hr, Nat.pow_succ 2 (e + 1), Nat.mul_assoc]⟩
      obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
      rw [← Nat.mul_assoc, ← Nat.pow_add, show k - (e + 1) + (e + 1) = k by omega]; exact base r
    · obtain ⟨y, hy⟩ := ih (by omega) o hd
      refine ⟨2 * C.c ((2 ^ (k - (e + 1)) * o : Nat) : Int) * y, ?_⟩
      rw [show ((2 ^ (k - e) * o : Nat) : Int) = 2 * ((2 ^ (k - (e + 1)) * o : Nat) : Int) by
        rw [show k - e = k - (e + 1) + 1 by omega, Nat.pow_succ]; push_cast; grind, C.s_double] at hy
      grind

/-- For N = 2^k every sin(mπ/2N), 0 < m < 2N, is a unit, in every ring. -/
theorem s_unit (k : Nat) (hN : N = 2 ^ k) (m : Nat) (h0 : 0 < m) (h1 : m < 2 * N) : Unit (C.s m) := by
  have := C.s_unit_pow k hN k (Nat.le_refl _) m (fun h => by have := Nat.le_of_dvd h0 h; rw [Nat.pow_succ] at this; omega)
  simpa using this

/-- **N = 2^k, 2 invertible: the cancellation law holds.** -/
theorem regular_pow_two (k : Nat) (hN : N = 2 ^ k) (h2 : Unit (2 : R)) : C.Regular := by
  intro m h0 h1 x hx
  obtain ⟨y, hy⟩ := C.s_unit k hN m h0 h1
  obtain ⟨h, hh⟩ := h2
  have : (2 * h) * (C.s m * y) * x = 0 := by
    have : (2 * h) * (C.s m * y) * x = (2 * C.s m * x) * (h * y) := by grind
    rw [this, hx]; grind
  rw [hy, hh] at this; grind

/-- Secants: σ(i) = 1/(2 cos(iπ/2N)) for 0 < i < N. -/
def Secants (σ : Nat → R) : Prop := ∀ i, 0 < i → i < N → 2 * C.c i * σ i = 1

theorem exists_secants (k : Nat) (hN : N = 2 ^ k) (h2 : Unit (2 : R)) : ∃ σ, C.Secants σ := by
  have : ∀ i : Nat, ∃ y, (0 < i ∧ i < N) → 2 * C.c i * y = 1 := by
    intro i
    by_cases hi : 0 < i ∧ i < N
    · obtain ⟨y, hy⟩ := C.s_unit k hN (N - i) (by omega) (by omega)
      obtain ⟨h, hh⟩ := h2
      refine ⟨h * y, fun _ => ?_⟩
      simp only [s] at hy
      rw [show (N : Int) - ((N - i : Nat) : Int) = i by omega] at hy; grind
    · exact ⟨0, fun h => absurd h hi⟩
  exact ⟨fun i => (this i).choose, fun i h0 h1 => (this i).choose_spec ⟨h0, h1⟩⟩

/-- Every other cosine: the N/2-point cosines. -/
def halve {M : Nat} (C : CosSeq R (2 * M)) : CosSeq R M where
  c i := C.c (2 * i)
  zero := by simpa using C.zero
  prod a b := by rw [C.prod]; congr 2 <;> omega
  quarter := by have := C.quarter; rw [← this]; congr 1

theorem Secants.halve {M : Nat} {C : CosSeq R (2 * M)} {σ : Nat → R} (h : C.Secants σ) :
    C.halve.Secants (fun i => σ (2 * i)) := fun i h0 h1 => by
  have := h (2 * i) (by omega) (by omega)
  simp only [CosSeq.halve]; rw [← this]; congr 3

/-! ### Building models: one element is enough -/

/-- Chebyshev recurrence: T₀ = 1, T₁ = t, T_{i+2} = 2t·T_{i+1} − T_i. -/
def cheb (t : R) : Nat → R
  | 0 => 1 | 1 => t | n + 2 => 2 * t * cheb t (n + 1) - cheb t n

theorem cheb_prod (t : R) (b : Nat) : ∀ d, 2 * cheb t (b + d) * cheb t b = cheb t (2 * b + d) + cheb t d := by
  have key : ∀ b, (∀ d, 2 * cheb t (b + d) * cheb t b = cheb t (2 * b + d) + cheb t d) ∧
      (∀ d, 2 * cheb t (b + 1 + d) * cheb t (b + 1) = cheb t (2 * b + 2 + d) + cheb t d) := by
    intro b; induction b with
    | zero =>
      refine ⟨fun d => ?_, fun d => ?_⟩
      · simp only [Nat.zero_add, Nat.mul_zero]; rw [show cheb t 0 = 1 from rfl]; grind
      · rw [show 0 + 1 + d = d + 1 by omega, show 2 * 0 + 2 + d = d + 2 by omega,
          show cheb t (d + 2) = 2 * t * cheb t (d + 1) - cheb t d from rfl, show cheb t (0 + 1) = t from rfl]; grind
    | succ b ih =>
      refine ⟨fun d => by have := ih.2 d; rw [show 2 * (b + 1) + d = 2 * b + 2 + d by omega]; exact this, fun d => ?_⟩
      have h1 := ih.2 (d + 1); have h2 := ih.1 (d + 2)
      rw [show b + 1 + (d + 1) = b + 2 + d by omega, show 2 * b + 2 + (d + 1) = 2 * b + 3 + d by omega] at h1
      rw [show b + (d + 2) = b + 2 + d by omega, show 2 * b + (d + 2) = 2 * b + 2 + d by omega] at h2
      have e1 : cheb t (b + 1 + 1) = 2 * t * cheb t (b + 1) - cheb t b := rfl
      have e2 : cheb t (2 * (b + 1) + 2 + d) = 2 * t * cheb t (2 * b + 3 + d) - cheb t (2 * b + 2 + d) := by
        rw [show 2 * (b + 1) + 2 + d = (2 * b + 2 + d) + 2 by omega, show 2 * b + 3 + d = (2 * b + 2 + d) + 1 by omega]; rfl
      have e3 : cheb t (d + 2) = 2 * t * cheb t (d + 1) - cheb t d := rfl
      rw [show b + 1 + 1 + d = b + 2 + d by omega, e1, e2]; grind
  exact (key b).1

/-- **A cosine sequence is one element t = cos(π/2N) with T_N(t) = 0**, in any commutative ring. -/
def ofRoot (t : R) (h : cheb t N = 0) : CosSeq R N where
  c i := cheb t i.natAbs
  zero := rfl
  prod a b := by
    have main : ∀ m n : Nat, n ≤ m → 2 * cheb t m * cheb t n = cheb t (m + n) + cheb t (m - n) := by
      intro m n hmn
      have := cheb_prod t n (m - n)
      rw [show n + (m - n) = m by omega, show 2 * n + (m - n) = m + n by omega] at this; exact this
    have sym : ∀ m n : Nat, 2 * cheb t m * cheb t n = cheb t (m + n) + cheb t (max m n - min m n) := by
      intro m n; rcases Nat.le_total n m with h | h
      · rw [main m n h, Nat.max_eq_left h, Nat.min_eq_right h]
      · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.add_comm m n, ← main n m h]; grind
    rw [sym]
    by_cases hs : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)
    · congr 2 <;> omega
    · rw [show (a + b).natAbs = max a.natAbs b.natAbs - min a.natAbs b.natAbs by omega,
        show (a - b).natAbs = a.natAbs + b.natAbs by omega]; grind
  quarter := by simpa using h

end CosSeq

/-- R(√d): pairs a + b·√d. -/
@[ext] structure Quad (R : Type) (d : R) where
  a : R
  b : R

namespace Quad
variable {R : Type} [CommRing R] {d : R}
instance : Add (Quad R d) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul (Quad R d) := ⟨fun x y => ⟨x.a * y.a + d * (x.b * y.b), x.a * y.b + x.b * y.a⟩⟩
instance : Neg (Quad R d) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (Quad R d) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
def cst (r : R) : Quad R d := ⟨r, 0⟩
instance (n : Nat) : OfNat (Quad R d) n := ⟨cst (OfNat.ofNat n)⟩
instance : NatCast (Quad R d) := ⟨fun n => cst (n : R)⟩
instance : IntCast (Quad R d) := ⟨fun n => cst (n : R)⟩
instance : SMul Nat (Quad R d) := ⟨fun n x => ⟨(n : R) * x.a, (n : R) * x.b⟩⟩
instance : SMul Int (Quad R d) := ⟨fun n x => ⟨(n : R) * x.a, (n : R) * x.b⟩⟩
def npow (x : Quad R d) : Nat → Quad R d | 0 => 1 | n + 1 => npow x n * x
instance : HPow (Quad R d) Nat (Quad R d) := ⟨npow⟩

theorem add_def (x y : Quad R d) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem mul_def (x y : Quad R d) : x * y = ⟨x.a * y.a + d * (x.b * y.b), x.a * y.b + x.b * y.a⟩ := rfl
theorem neg_def (x : Quad R d) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem sub_def (x y : Quad R d) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : Quad R d) = ⟨OfNat.ofNat n, 0⟩ := rfl
theorem natCast_def (n : Nat) : (n : Quad R d) = ⟨(n : R), 0⟩ := rfl
theorem intCast_def (n : Int) : (n : Quad R d) = ⟨(n : R), 0⟩ := rfl
theorem nsmul_def (n : Nat) (x : Quad R d) : n • x = ⟨(n : R) * x.a, (n : R) * x.b⟩ := rfl
theorem zsmul_def (n : Int) (x : Quad R d) : n • x = ⟨(n : R) * x.a, (n : R) * x.b⟩ := rfl

instance : CommRing (Quad R d) where
  add_zero x := by simp only [ofNat_def, add_def]; ext <;> dsimp only <;> grind
  add_comm x y := by simp only [add_def]; ext <;> dsimp only <;> grind
  add_assoc x y z := by simp only [add_def]; ext <;> dsimp only <;> grind
  mul_assoc x y z := by simp only [mul_def]; ext <;> dsimp only <;> grind
  mul_one x := by simp only [ofNat_def, mul_def]; ext <;> dsimp only <;> grind
  one_mul x := by simp only [ofNat_def, mul_def]; ext <;> dsimp only <;> grind
  left_distrib x y z := by simp only [mul_def, add_def]; ext <;> dsimp only <;> grind
  right_distrib x y z := by simp only [mul_def, add_def]; ext <;> dsimp only <;> grind
  zero_mul x := by simp only [ofNat_def, mul_def]; ext <;> dsimp only <;> grind
  mul_zero x := by simp only [ofNat_def, mul_def]; ext <;> dsimp only <;> grind
  mul_comm x y := by simp only [mul_def]; ext <;> dsimp only <;> grind
  neg_add_cancel x := by simp only [ofNat_def, neg_def, add_def]; ext <;> dsimp only <;> grind
  sub_eq_add_neg x y := by simp only [neg_def, add_def, sub_def]; ext <;> dsimp only <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by simp only [ofNat_def, add_def]; ext <;> dsimp only <;> grind [Lean.Grind.Semiring.ofNat_succ]
  ofNat_eq_natCast n := by simp only [ofNat_def, natCast_def]; ext <;> dsimp only <;> grind [Lean.Grind.Semiring.ofNat_eq_natCast]
  nsmul_eq_natCast_mul n x := by simp only [nsmul_def, natCast_def, mul_def]; ext <;> dsimp only <;> grind
  zsmul_natCast_eq_nsmul n x := by
    simp only [nsmul_def, zsmul_def]; ext <;> dsimp only <;> rw [Lean.Grind.Ring.intCast_natCast]
  neg_zsmul i x := by simp only [zsmul_def, neg_def]; ext <;> dsimp only <;> grind
  intCast_ofNat n := by simp only [intCast_def, ofNat_def]; ext <;> dsimp only; exact Lean.Grind.Ring.intCast_ofNat n
  intCast_neg i := by simp only [intCast_def, neg_def]; ext <;> dsimp only <;> grind

end Quad

namespace CosSeq

/-- Doubling the angle in the recurrence: T_{2i}(t) = T_i(2t² − 1). -/
theorem cheb_double {R : Type} [CommRing R] (t u : R) (h : 2 * (t * t) - 1 = u) (n : Nat) :
    cheb t (2 * n) = cheb u n ∧ cheb t (2 * n + 2) = cheb u (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, by rw [show cheb t (2 * 0 + 2) = 2 * t * t - 1 from rfl, show cheb u (0 + 1) = u from rfl]; grind⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : cheb t (2 * (n + 1) + 2) = 2 * t * cheb t (2 * n + 3) - cheb t (2 * n + 2) := rfl
    have e2 : cheb t (2 * n + 3) = 2 * t * cheb t (2 * n + 2) - cheb t (2 * n + 1) := rfl
    have e3 : cheb t (2 * n + 2) = 2 * t * cheb t (2 * n + 1) - cheb t (2 * n) := rfl
    have e4 : cheb u (n + 1 + 1) = 2 * u * cheb u (n + 1) - cheb u n := rfl
    rw [e1, e4, ← ih.1, ← ih.2]; grind

/-- **Exact cosines exist for every N = 2^k**, in a nonzero ring where 2 is invertible: start with cos(π/2) = 0 in ℚ and
    adjoin cos(θ/2) = √((1 + cos θ)/2) again and again. -/
theorem exists_pow_two (k : Nat) : ∃ (R : Type) (_ : CommRing R) (_ : CosSeq R (2 ^ k)), (1 : R) ≠ 0 ∧ Unit (2 : R) := by
  have : ∃ (R : Type) (_ : CommRing R) (t : R), cheb t (2 ^ k) = 0 ∧ (1 : R) ≠ 0 ∧ Unit (2 : R) := by
    induction k with
    | zero => exact ⟨Rat, inferInstance, 0, rfl, by decide +kernel, 1 / 2, by decide +kernel⟩
    | succ k ih =>
      obtain ⟨R, _, u, hu, h1, h, hh⟩ := ih
      refine ⟨Quad R (h * (1 + u)), inferInstance, ⟨0, 1⟩, ?_, fun e => h1 (congrArg Quad.a e), Quad.cst h, ?_⟩
      · have hd := (cheb_double (⟨0, 1⟩ : Quad R (h * (1 + u))) (Quad.cst u) (by
          simp only [Quad.mul_def, Quad.sub_def, Quad.ofNat_def, Quad.cst]; ext <;> dsimp only <;> grind) (2 ^ k)).1
        rw [Nat.pow_succ, Nat.mul_comm, hd]
        have cc : ∀ n, cheb (Quad.cst u : Quad R (h * (1 + u))) n = Quad.cst (cheb u n) ∧
            cheb (Quad.cst u : Quad R (h * (1 + u))) (n + 1) = Quad.cst (cheb u (n + 1)) := by
          intro n; induction n with
          | zero => exact ⟨rfl, rfl⟩
          | succ n ih =>
            refine ⟨ih.2, ?_⟩
            simp only [cheb] at ih ⊢; rw [ih.1, ih.2]
            simp only [Quad.mul_def, Quad.sub_def, Quad.ofNat_def, Quad.cst]; ext <;> dsimp only <;> grind
        rw [(cc _).1, hu]; rfl
      · simp only [Quad.mul_def, Quad.ofNat_def, Quad.cst]; ext <;> dsimp only <;> grind
  obtain ⟨R, i, t, ht, h1, h2⟩ := this
  exact ⟨R, i, ofRoot t ht, h1, h2⟩

end CosSeq

namespace DCT

variable {R : Type} [CommRing R] {N : Nat}

/-- The N-point DCT matrix (9.46); r = 1/√2. -/
def D (C : CosSeq R N) (r : R) (k n : Nat) : R := if k = 0 then r else C.c ((2 * n + 1) * k)

/-- **The DCT is an orthogonal transform** with weights 2/N, for every N (ν = 1/N, r = 1/√2). -/
def orth (C : CosSeq R N) (r ν : R) (hr : 2 * (r * r) = 1) (hν : gsum N (fun _ => (1 : R)) * ν = 1) (hR : C.Regular) :
    OrthTransform R where
  n := N
  T := D C r
  w _ := 2 * ν
  cols i hi j hj := by
    -- 2 Σ_k T(k,i)T(k,j) = Σ_k (cos(2(i+j+1)k) + cos(2(i−j)k)) − 1
    have wlog : ∀ i j, j ≤ i → i < N → gsum N (fun k => D C r k i * (2 * ν * D C r k j)) = if i = j then 1 else 0 := by
      intro i j hji hi
      have term : ∀ k, D C r k i * (2 * ν * D C r k j) =
          ν * (C.c (2 * ((i + j + 1 : Nat) : Int) * k) + C.c (2 * ((i - j : Nat) : Int) * k)) - (if k = 0 then ν else 0) := by
        intro k; simp only [D]; split
        · next h => subst h; simp only [Int.natCast_zero, Int.mul_zero, C.zero]; grind
        · have h := C.prod ((2 * (i : Int) + 1) * k) ((2 * (j : Int) + 1) * k)
          rw [show (2 * (i : Int) + 1) * k + (2 * j + 1) * k = 2 * ((i + j + 1 : Nat) : Int) * k by push_cast; grind,
            show (2 * (i : Int) + 1) * k - (2 * j + 1) * k = 2 * ((i - j : Nat) : Int) * k by
              rw [Int.ofNat_sub hji]; grind] at h
          grind
      rw [gsum_congr N _ _ (fun k _ => term k), gsum_sub, gsum_mul_left, gsum_add,
        gsum_single N 0 (fun k => if k = 0 then ν else 0) (by omega) (fun k _ hk => if_neg hk), if_pos rfl]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, show i + i + 1 = 2 * i + 1 by omega, C.sum_cols_odd hR i (by omega),
          gsum_congr N (fun k => C.c (2 * ((i - i : Nat) : Int) * k)) (fun _ => 1) (fun k _ => by
            show C.c _ = 1; rw [← C.zero]; congr 1; simp)]
        grind
      · rw [if_neg hij]
        rcases Nat.mod_two_eq_zero_or_one (i - j) with h | h
        · obtain ⟨q, hq⟩ : ∃ q, i - j = 2 * q := ⟨(i - j) / 2, by omega⟩
          rw [show i + j + 1 = 2 * (j + q) + 1 by omega, hq, C.sum_cols_odd hR _ (by omega), C.sum_cols_even hR q (by omega) (by omega)]
          grind
        · obtain ⟨q, hq⟩ : ∃ q, i - j = 2 * q + 1 := ⟨(i - j) / 2, by omega⟩
          rw [show i + j + 1 = 2 * (j + q + 1) by omega, hq, C.sum_cols_odd hR _ (by omega), C.sum_cols_even hR _ (by omega) (by omega)]
          grind
    rcases Nat.le_total j i with h | h
    · exact wlog i j h hi
    · have := wlog j i h hj
      rw [show (if i = j then (1 : R) else 0) = if j = i then 1 else 0 by by_cases h : i = j <;> simp [h, eq_comm], ← this]
      apply gsum_congr; intro k _; grind
  rows k hk l hl := by
    have wlog : ∀ k l, l ≤ k → k < N → gsum N (fun i => D C r k i * (D C r l i * (2 * ν))) = if k = l then 1 else 0 := by
      intro k l hlk hk
      by_cases hl0 : l = 0
      · subst hl0
        by_cases hk0 : k = 0
        · subst hk0; simp only [D, if_true]
          rw [gsum_congr N _ (fun _ => 1 * ν) (fun _ _ => by grind), gsum_mul_right, hν]
        · rw [if_neg hk0, gsum_congr N _ (fun i => C.c ((2 * i + 1) * k) * (r * (2 * ν))) (fun i _ => by simp only [D, if_neg hk0, if_true]),
            gsum_mul_right, C.sum_rows hR k (by omega) (by omega)]; grind
      · have hk0 : k ≠ 0 := by omega
        rw [gsum_congr N _ (fun i => (C.c ((2 * i + 1) * ((k + l : Nat) : Int)) + C.c ((2 * i + 1) * ((k - l : Nat) : Int))) * ν) (fun i _ => by
          simp only [D, if_neg hl0, if_neg hk0]
          have h := C.prod ((2 * (i : Int) + 1) * k) ((2 * (i : Int) + 1) * l)
          rw [show (2 * (i : Int) + 1) * k + (2 * i + 1) * l = (2 * i + 1) * ((k + l : Nat) : Int) by push_cast; grind,
            show (2 * (i : Int) + 1) * k - (2 * i + 1) * l = (2 * i + 1) * ((k - l : Nat) : Int) by rw [Int.ofNat_sub hlk]; grind] at h
          grind), gsum_mul_right, gsum_add, C.sum_rows hR (k + l) (by omega) (by omega)]
        by_cases hkl : k = l
        · subst hkl
          rw [if_pos rfl, gsum_congr N _ (fun _ => 1) (fun i _ => by show C.c _ = 1; rw [← C.zero]; congr 1; simp)]; grind
        · rw [if_neg hkl, C.sum_rows hR (k - l) (by omega) (by omega)]; grind
    rcases Nat.le_total l k with h | h
    · exact wlog k l h hk
    · have := wlog l k h hl
      rw [show (if k = l then (1 : R) else 0) = if l = k then 1 else 0 by by_cases h : k = l <;> simp [h, eq_comm], ← this]
      apply gsum_congr; intro k _; grind

/-- **Inverse DCT (9.47)**: x(n) = (2/N) Σ_k e(k)·X(k)·cos((2n+1)kπ/2N) recovers the input, for every N. -/
theorem idct_dct (C : CosSeq R N) (r ν : R) (hr : 2 * (r * r) = 1) (hν : gsum N (fun _ => (1 : R)) * ν = 1) (hR : C.Regular)
    (x : Nat → R) (n : Nat) (hn : n < N) :
    2 * ν * gsum N (fun k => D C r k n * gsum N (fun i => D C r k i * x i)) = x n := by
  have := (orth C r ν hr hν hR).inv_fwd x n hn
  rw [← this, ← gsum_mul_left]; simp only [OrthTransform.inv, OrthTransform.fwd, orth]
  apply gsum_congr; intro k _; grind

/-- For even N, r = cos(π/4) is one of the cosines. -/
theorem quarter_sq {M : Nat} (C : CosSeq R (2 * M)) : 2 * (C.c M * C.c M) = 1 := by
  have h := C.prod M M
  rw [show (M : Int) - M = 0 by omega, C.zero, show (M : Int) + M = ((2 * M : Nat) : Int) by omega, C.quarter] at h; grind

end DCT
end DSP
