/-
  Part 31: polyphase decomposition, sub-filters and fast parallel filters in full generality.
  Parhi §9.2 (printed p. 256–275 [pdf 270–289]).

  Book: "An N-tap FIR filter can be expressed … in z-domain as Y(z) = H(z)X(z) (9.2). … X(z) = X₀(z²) + z⁻¹X₁(z²) (9.3)
  … H(z) = H₀(z²) + z⁻¹H₁(z²) (9.4), where H₀(z²) and H₁(z²) are of length N/2 and are referred to as even subfilter and
  odd subfilter" (p. 256–257). "Generally, the polyphase decomposition can be used to derive L-parallel FIR filters by
  decomposing X(z), H(z), and Y(z) into L subsequences" (p. 258), giving (9.15) and Y = HX with H a pseudocirculant
  matrix (9.16).

  Everything here holds for every commutative ring R, every block size L ≥ 1 and every causal h and x. So h may be an
  FIR filter of any length N (not only N = L·N′) or an infinite impulse response.

  * `polyphase_decomp`: f(z) = Σ_{i<L} z⁻ⁱ·f_i(z^L).
  * `polyphase_mul` (9.14)/(9.15): Y_j = Σ_{i≤j} H_i X_{j−i} + z⁻¹ Σ_{i>j} H_i X_{L+j−i}.
  * `polyphase_matrix` (9.16): Y = H·X with the pseudocirculant matrix `pseudoCirc`; `pseudoCirc_flip`: transposing it
    and flipping rows and columns gives it back (why (9.27) works).
  * Sub-filters: `subLen N L i` = ⌈(N − i)/L⌉ taps, `phase_support`, and `subLen_sum`: the L sub-filters have N taps in total.
  * `PFA`: a parallel filtering algorithm Y = Q·diag(A·H)·P·X: post-processing Q, pre-processing P (both may contain
    delays), m sub-filters. `PFA.correct`: if the finite identity `Valid` holds, it computes the filter.
  * New algorithms from old ones, proved for every valid algorithm:
    `PFA.transpose_valid` (§9.2.2.2, transposition), `PFA.ofConv_valid` (§9.2.2.3, from any linear convolution algorithm,
    fractional ones included), `PFA.implS_correct` (§9.2.2.4, cascading any list of algorithms), `PFA.ofFFA_valid` (every
    FFA table of FastFIR.lean, now over any commutative ring).
  * `ffa2d` (Problem 1 / p. 262): the 2-parallel filter from H₀, H₀ − H₁, H₁, for narrow-band low-pass filters.
-/
import DspKb.RingSeries
import DspKb.FastFIR
import DspKb.FastConv

set_option linter.unusedSectionVars false

namespace DSP
namespace Polyphase

open Lean.Grind (CommRing)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {R : Type} [CommRing R]

/-! ### Polyphase components -/

/-- Polyphase component i for block size L: f_i(m) = f(Lm + i). For a filter these are its sub-filters. -/
def phase (L : Nat) (f : Ser R) (i : Nat) : Ser R := ⟨fun m => f.c (L * m + i)⟩

/-- g(z^L): L − 1 zeros between samples. -/
def up (L : Nat) (g : Ser R) : Ser R := ⟨fun n => if n % L = 0 then g.c (n / L) else 0⟩

/-- Delay by d samples: z⁻ᵈ·f. -/
def zpow (d : Nat) (f : Ser R) : Ser R := ⟨fun n => if d ≤ n then f.c (n - d) else 0⟩

/-- `zpow d` is d-fold multiplication by z⁻¹. -/
theorem zpow_succ (d : Nat) (f : Ser R) : zpow (d + 1) f = Ser.z * zpow d f := by
  ext n; rw [Ser.z_mul_c]; simp only [zpow]
  by_cases h : d + 1 ≤ n
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]; congr 1; omega
  · rw [if_neg h]; split
    · rw [if_neg (by omega)]
    · rfl

/-- **Polyphase decomposition** (9.3), (9.4), (9.8), (9.9) for every block size: f(z) = Σ_{i<L} z⁻ⁱ·f_i(z^L). -/
theorem polyphase_decomp (L : Nat) (hL : 0 < L) (f : Ser R) :
    f = gsum L (fun i => zpow i (up L (phase L f i))) := by
  ext n
  rw [Ser.gsum_c, gsum_single L (n % L) _ (Nat.mod_lt n hL)]
  · have hd := Nat.div_add_mod n L
    have hs : n - n % L = L * (n / L) := by omega
    simp only [zpow, up, phase]
    rw [if_pos (Nat.mod_le n L), hs, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ hL, hd]
  · intro i hi hne
    simp only [zpow, up]
    split
    · next hin =>
      rw [if_neg]
      intro h0
      apply hne
      have hdvd := Nat.div_add_mod (n - i) L
      rw [h0] at hdvd
      have : n = i + L * ((n - i) / L) := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · rfl

/-- Interleaving the components back (the parallel-to-serial converter). -/
def interleave (L : Nat) (Y : Nat → Ser R) : Ser R := ⟨fun n => (Y (n % L)).c (n / L)⟩

theorem interleave_phase (L : Nat) (f : Ser R) : interleave L (phase L f) = f := by
  ext n; simp only [interleave, phase]; rw [Nat.div_add_mod]

theorem interleave_congr (L : Nat) (hL : 0 < L) (Y Y' : Nat → Ser R) (h : ∀ j, j < L → Y j = Y' j) :
    interleave L Y = interleave L Y' := by
  ext n; simp only [interleave]; rw [h _ (Nat.mod_lt n hL)]

/-! ### The L-parallel filter -/

/-- **Parallel filtering from the polyphase decomposition**, (9.6), (9.11), (9.14), (9.15), for every block size L ≥ 1
    and every h, x: output phase j is Σ_{i≤j} H_i X_{j−i} + z⁻¹·Σ_{i>j} H_i X_{L+j−i} (z⁻¹ = one block delay = z⁻ᴸ). -/
theorem polyphase_mul (L : Nat) (h x : Ser R) (j : Nat) (hj : j < L) :
    phase L (h * x) j = gsum L (fun i => if i ≤ j then phase L h i * phase L x (j - i)
      else Ser.z * (phase L h i * phase L x (L + j - i))) := by
  ext k
  have hL : 0 < L := by omega
  rw [Ser.gsum_c]
  show (h * x).c (L * k + j) = _
  rw [Ser.mul_c, ← Ser.gsum_prefix (L * (k + 1)) (L * k + j) _ (by rw [Nat.mul_succ]; omega), gsum_block]
  apply gsum_congr; intro i hi
  have key : ∀ m, m < k → L * (k - m) = L * k - L * m ∧ L * m + L ≤ L * k := by
    intro m hm; refine ⟨Nat.mul_sub .., ?_⟩
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L hm
  split
  · next hij =>
    rw [Ser.mul_c]; apply gsum_congr; intro m hm
    have hm' : L * m ≤ L * k := Nat.mul_le_mul_left L (by omega)
    rw [if_pos (by omega)]; simp only [phase]; congr 2
    rw [Nat.mul_sub]; omega
  · next hij =>
    rw [Ser.z_mul_c, gsum_succ, if_neg (by omega)]
    split
    · next hk =>
      rw [Ser.mul_c, show k - 1 + 1 = k by omega]
      have : ∀ a : R, a + 0 = a := by intro a; grind
      rw [this]
      apply gsum_congr; intro m hm
      obtain ⟨h1, h2⟩ := key m hm
      rw [if_pos (by omega)]; simp only [phase]; congr 2
      have h3 : L * (k - 1 - m) = L * (k - m) - L := by
        rw [show k - m = (k - 1 - m) + 1 by omega, Nat.mul_succ]; omega
      rw [h3]; omega
    · next hk =>
      have : k = 0 := by omega
      subst this; simp only [gsum_zero]; grind

/-- The pseudocirculant matrix of (9.16): entry (j, l) is H_{j−l} on and below the diagonal, z⁻¹·H_{L+j−l} above it. -/
def pseudoCirc (L : Nat) (H : Nat → Ser R) (j l : Nat) : Ser R :=
  if l ≤ j then H (j - l) else Ser.z * H (L + j - l)

/-- **Matrix form (9.7), (9.12), (9.16)**: Y = H·X with H pseudocirculant. -/
theorem polyphase_matrix (L : Nat) (h x : Ser R) (j : Nat) (hj : j < L) :
    phase L (h * x) j = gsum L (fun l => pseudoCirc L (phase L h) j l * phase L x l) := by
  rw [show h * x = x * h by grind, polyphase_mul L x h j hj]
  apply gsum_congr; intro l _
  simp only [pseudoCirc]; split <;> grind

/-- **Transposing the pseudocirculant matrix and flipping rows and columns gives it back**: the reason why Y_F = Hᵀ X_F (9.27). -/
theorem pseudoCirc_flip (L : Nat) (H : Nat → Ser R) (j l : Nat) (hj : j < L) (hl : l < L) :
    pseudoCirc L H (L - 1 - l) (L - 1 - j) = pseudoCirc L H j l := by
  simp only [pseudoCirc]
  by_cases h : l ≤ j
  · rw [if_pos h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg (by omega)]; congr 2; omega

/-! ### Sub-filters -/

/-- Number of taps of sub-filter i when an N-tap filter is split into L polyphase components: ⌈(N − i)/L⌉. -/
def subLen (N L i : Nat) : Nat := (N + L - 1 - i) / L

/-- Sub-filter i of an N-tap filter has at most `subLen N L i` taps: all later coefficients are zero. -/
theorem phase_support (N L i : Nat) (hi : i < L) (h : Ser R) (hN : ∀ n, N ≤ n → h.c n = 0) (m : Nat)
    (hm : subLen N L i ≤ m) : (phase L h i).c m = 0 := by
  apply hN
  have h1 := Nat.div_add_mod (N + L - 1 - i) L
  have h2 := Nat.mod_lt (N + L - 1 - i) (show 0 < L by omega)
  have h3 : L * subLen N L i ≤ L * m := Nat.mul_le_mul_left L hm
  simp only [subLen] at h3
  omega

/-- N = L·N′: every sub-filter has N′ = N/L taps (the book's case). -/
theorem subLen_mul (N' L i : Nat) (hi : i < L) : subLen (L * N') L i = N' := by
  simp only [subLen]
  rw [show L * N' + L - 1 - i = (L - 1 - i) + L * N' by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem subLen_succ (N L i : Nat) (hi : i < L) : subLen (N + 1) L i = subLen N L i + if i = N % L then 1 else 0 := by
  have hL : 0 < L := by omega
  have hd := Nat.div_add_mod N L
  have hr := Nat.mod_lt N hL
  simp only [subLen]
  generalize hq : N / L = q at hd
  generalize hs : N % L = r at hd hr
  have e : ∀ t, t < L → (t + L * q) / L = q := fun t ht => by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt ht, Nat.zero_add]
  have e' : ∀ t, t < L → (t + L * (q + 1)) / L = q + 1 := fun t ht => by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmul : L * (q + 1) = L * q + L := Nat.mul_succ ..
  split
  · next h =>
    rw [show N + 1 + L - 1 - i = 0 + L * (q + 1) by omega, e' 0 hL,
      show N + L - 1 - i = (L - 1) + L * q by omega, e _ (by omega)]
  · next h =>
    by_cases hlt : i < r
    · rw [show N + 1 + L - 1 - i = (r - i) + L * (q + 1) by omega, e' _ (by omega),
        show N + L - 1 - i = (r - 1 - i) + L * (q + 1) by omega, e' _ (by omega)]
    · rw [show N + 1 + L - 1 - i = (r + L - i) + L * q by omega, e _ (by omega),
        show N + L - 1 - i = (r + L - 1 - i) + L * q by omega, e _ (by omega)]; rfl

/-- **The sub-filters share the N taps**: their lengths add up to N, for every N and L ≥ 1. -/
theorem subLen_sum (N L : Nat) (hL : 0 < L) : gsum L (subLen N L) = N := by
  induction N with
  | zero => exact gsum_eq_zero _ _ (fun i hi => by simp only [subLen]; exact Nat.div_eq_of_lt (by omega))
  | succ N ih =>
    rw [gsum_congr L _ (fun i => subLen N L i + if i = N % L then 1 else 0) (fun i hi => subLen_succ N L i hi),
      gsum_add, ih, gsum_single L (N % L) _ (Nat.mod_lt N hL) (fun i _ hi => if_neg hi), if_pos rfl]

/-- The traditional L-parallel filter uses every sub-filter L times: L·N multiplications (p. 260), for every N and L ≥ 1. -/
theorem plain_mults (N L : Nat) (hL : 0 < L) : gsum L (fun _ => gsum L (subLen N L)) = L * N := by
  rw [subLen_sum N L hL]
  clear hL
  induction L with
  | zero => simp
  | succ L ih => rw [gsum_succ, ih, Nat.succ_mul]

end Polyphase

/-! ## Parallel filtering algorithms Y = Q · diag(A·H) · P · X -/

open Polyphase
open Lean.Grind (CommRing)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- A parallel filtering algorithm: block size p, m sub-filters; sub-filter s has taps Σᵢ A(s,i)·Hᵢ and input Σₗ P(s,l)·Xₗ;
    output j is Σₛ Q(j,s)·(output of s). P and Q are the book's pre- and post-processing matrices; both may contain delays. -/
structure PFA (R : Type) where
  p : Nat
  m : Nat
  A : Nat → Nat → Ser R
  P : Nat → Nat → Ser R
  Q : Nat → Nat → Ser R

namespace PFA
variable {R : Type} [CommRing R]

/-- Coefficient of HᵢXₗ in output j of the p-parallel filter: 1 if i + l = j, z⁻¹ if i + l = j + p. -/
def target (p j l i : Nat) : Ser R := if l + i = j then 1 else if l + i = j + p then Ser.z else 0

/-- The finite identity that makes the algorithm correct: Q·diag(A)·P is the pseudocirculant matrix. -/
def Valid (F : PFA R) : Prop :=
  ∀ j, j < F.p → ∀ l, l < F.p → ∀ i, i < F.p → gsum F.m (fun s => F.Q j s * F.A s i * F.P s l) = target F.p j l i

def subTaps (F : PFA R) (h : Ser R) (s : Nat) : Ser R := gsum F.p (fun i => F.A s i * phase F.p h i)
def subInput (F : PFA R) (x : Ser R) (s : Nat) : Ser R := gsum F.p (fun l => F.P s l * phase F.p x l)
def post (F : PFA R) (S : Nat → Ser R) (j : Nat) : Ser R := gsum F.m (fun s => F.Q j s * S s)
/-- Output phase j of the algorithm: Y = Q·diag(A·H)·P·X. -/
def run (F : PFA R) (h x : Ser R) : Nat → Ser R := F.post (fun s => F.subTaps h s * F.subInput x s)

/-- The pseudocirculant entry is the target-weighted sum of the sub-filters. -/
theorem target_sum (p j l : Nat) (hj : j < p) (hl : l < p) (H : Nat → Ser R) :
    gsum p (fun i => target p j l i * H i) = pseudoCirc p H j l := by
  simp only [pseudoCirc]
  split
  · next h =>
    rw [gsum_single p (j - l) _ (by omega) (fun i hi hne => by
      simp only [target]; rw [if_neg (by omega), if_neg (by omega)]; grind)]
    simp only [target]; rw [if_pos (by omega)]; grind
  · next h =>
    rw [gsum_single p (p + j - l) _ (by omega) (fun i hi hne => by
      simp only [target]; rw [if_neg (by omega), if_neg (by omega)]; grind)]
    simp only [target]; rw [if_neg (by omega), if_pos (by omega)]

/-- **Every valid algorithm computes the filter**, for every commutative ring, every h (any length, or infinite) and every x. -/
theorem correct (F : PFA R) (hv : F.Valid) (h x : Ser R) (j : Nat) (hj : j < F.p) :
    F.run h x j = phase F.p (h * x) j := by
  rw [polyphase_matrix F.p h x j hj]
  have e : F.run h x j = gsum F.p (fun l => gsum F.p (fun i => gsum F.m (fun s =>
      F.Q j s * F.A s i * F.P s l) * phase F.p h i) * phase F.p x l) := by
    simp only [run, post, subTaps, subInput]
    rw [gsum_congr F.m _ (fun s => gsum F.p (fun l => gsum F.p (fun i =>
      F.Q j s * F.A s i * F.P s l * phase F.p h i * phase F.p x l))) (fun s _ => by
        rw [gsum_mul_gsum, gsum_swap, ← gsum_mul_left]; apply gsum_congr; intro l _
        rw [← gsum_mul_left]; apply gsum_congr; intro i _; grind)]
    rw [gsum_swap]; apply gsum_congr; intro l _
    rw [gsum_swap, ← gsum_mul_right]; apply gsum_congr; intro i _
    rw [← gsum_mul_right, ← gsum_mul_right]
  rw [e]; apply gsum_congr; intro l hl
  rw [gsum_congr F.p _ (fun i => target F.p j l i * phase F.p h i) (fun i hi => by rw [hv j hj l hl i hi]),
    target_sum F.p j l hj hl]

/-- The interleaved outputs are the serial filter's output. -/
theorem correct_serial (F : PFA R) (hv : F.Valid) (hp : 0 < F.p) (h x : Ser R) :
    interleave F.p (F.run h x) = h * x := by
  rw [interleave_congr F.p hp _ (phase F.p (h * x)) (fun j hj => F.correct hv h x j hj), interleave_phase]

/-! ### Transposition (§9.2.2.2, p. 264–266 [278–280]) -/

/-- Y = Q·H·P·X gives Y_F = Pᵀ·H·Qᵀ·X_F (9.29): pre- and post-processing swap, inputs and outputs are flipped. -/
def transpose (F : PFA R) : PFA R where
  p := F.p
  m := F.m
  A := F.A
  P := fun s l => F.Q (F.p - 1 - l) s
  Q := fun j s => F.P s (F.p - 1 - j)

/-- **The transposed algorithm is valid** for every valid algorithm: "Any parallel FIR filter structure can be used to
    derive another parallel equivalent structure by transpose operation" (p. 264). -/
theorem transpose_valid (F : PFA R) (hv : F.Valid) : F.transpose.Valid := by
  intro j hj l hl i hi
  simp only [transpose] at hj hl hi ⊢
  rw [gsum_congr F.m _ (fun s => F.Q (F.p - 1 - l) s * F.A s i * F.P s (F.p - 1 - j)) (fun s _ => by grind),
    hv (F.p - 1 - l) (by omega) (F.p - 1 - j) (by omega) i hi]
  simp only [target]
  by_cases h1 : l + i = j
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg h1]
    by_cases h2 : l + i = j + F.p
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

/-- The same sub-filters, so the same number of multiplications. -/
theorem transpose_subfilters (F : PFA R) (h : Ser R) (s : Nat) :
    F.transpose.m = F.m ∧ F.transpose.subTaps h s = F.subTaps h s := ⟨rfl, rfl⟩

/-! ### From linear convolutions (§9.2.2.3, p. 265–267 [279–281]) -/

/-- An L × L linear convolution algorithm s = C·diag(A h)·(D x) as a parallel filter: outputs L, …, 2L − 2 of the
    convolution belong to the next block, so they are added to outputs 0, …, L − 2 one block later. -/
def ofConv (F : FastConv.FC) (ι : Rat → R) : PFA R where
  p := F.L
  m := F.m
  A := fun s i => Ser.const (ι (F.A s i))
  P := fun s l => Ser.const (ι (F.D s l))
  Q := fun j s => Ser.const (ι (F.C j s)) + if j + F.L < 2 * F.L - 1 then Ser.z * Ser.const (ι (F.C (j + F.L) s)) else 0

theorem hom_gsum (ι : Rat → R) (h0 : ι 0 = 0) (ha : ∀ a b, ι (a + b) = ι a + ι b) (n : Nat) (f : Nat → Rat) :
    ι (FastConv.rsum n f) = gsum n (fun i => ι (f i)) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [FastConv.rsum_succ, ha, ih, gsum_succ]

/-- **Every linear convolution algorithm gives a fast parallel filter** (Cook–Toom, Winograd, iterated, by inspection,
    also those with fractions such as 1/2 or 1/6). ι is a ring homomorphism ℚ → R, e.g. the identity on ℚ. -/
theorem ofConv_valid (F : FastConv.FC) (hF : F.LinValid) (hsq : F.N = F.L) (ι : Rat → R) (h0 : ι 0 = 0) (h1 : ι 1 = 1)
    (ha : ∀ a b, ι (a + b) = ι a + ι b) (hm : ∀ a b, ι (a * b) = ι a * ι b) : (ofConv F ι).Valid := by
  intro j hj l hl i hi
  simp only [ofConv] at hj hl hi ⊢
  have ten : ∀ k, k < 2 * F.L - 1 → gsum F.m (fun s => Ser.const (ι (F.C k s)) * Ser.const (ι (F.A s i)) * Ser.const (ι (F.D s l)))
      = if i + l = k then (1 : Ser R) else 0 := by
    intro k hk
    have hn := hF.1
    have := hF.2 k (by omega) i (by omega) l hl
    simp only [FastConv.FC.tensor, FastConv.linT] at this
    rw [gsum_congr F.m _ (fun s => Ser.const (ι (F.C k s * F.A s i * F.D s l))) (fun s _ => by
      show _ = Ser.const (ι (F.C k s * F.A s i * F.D s l)); rw [hm, hm, Ser.const_mul, Ser.const_mul]), ← Ser.const_gsum, ← hom_gsum ι h0 ha, this]
    split
    · rw [h1]; rfl
    · rw [h0]; rfl
  by_cases hc : j + F.L < 2 * F.L - 1
  · rw [gsum_congr F.m _ (fun s => Ser.const (ι (F.C j s)) * Ser.const (ι (F.A s i)) * Ser.const (ι (F.D s l)) +
      Ser.z * (Ser.const (ι (F.C (j + F.L) s)) * Ser.const (ι (F.A s i)) * Ser.const (ι (F.D s l)))) (fun s _ => by
        rw [if_pos hc]; grind), gsum_add, gsum_mul_left, ten j (by omega), ten (j + F.L) hc]
    simp only [target]
    by_cases h : l + i = j
    · rw [if_pos (by omega), if_neg (by omega), if_pos h]; grind
    · rw [if_neg (by omega), if_neg h]
      by_cases h' : l + i = j + F.L
      · rw [if_pos (by omega), if_pos h']; grind
      · rw [if_neg (by omega), if_neg h']; grind
  · rw [gsum_congr F.m _ (fun s => Ser.const (ι (F.C j s)) * Ser.const (ι (F.A s i)) * Ser.const (ι (F.D s l))) (fun s _ => by
        rw [if_neg hc]; grind), ten j (by omega)]
    simp only [target]
    by_cases h : l + i = j
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, if_neg (by omega)]

/-! ### Every FFA table of FastFIR.lean, over any commutative ring -/

def cst (a : Int) : Ser R := Ser.const (a : R)

theorem cst_add (a b : Int) : (cst (a + b) : Ser R) = cst a + cst b := by
  simp only [cst]; rw [Lean.Grind.Ring.intCast_add, Ser.const_add]
theorem cst_mul (a b : Int) : (cst (a * b) : Ser R) = cst a * cst b := by
  simp only [cst]; rw [Lean.Grind.Ring.intCast_mul, Ser.const_mul]
theorem cst_zero : (cst 0 : Ser R) = 0 := by simp only [cst]; rw [Lean.Grind.Ring.intCast_zero]; rfl
theorem cst_one : (cst 1 : Ser R) = 1 := by simp only [cst]; rw [Lean.Grind.Ring.intCast_one]; rfl
theorem cst_sumTo (n : Nat) (f : Nat → Int) : (cst (sumTo n f) : Ser R) = gsum n (fun i => cst (f i)) := by
  induction n with
  | zero => exact cst_zero
  | succ n ih => rw [sumTo_succ, cst_add, ih, gsum_succ]

/-- An integer FFA table (A, B, C) as a parallel filtering algorithm over R. -/
def ofFFA (F : FastFIR.FFA) : PFA R where
  p := F.p
  m := F.m
  A := fun s i => cst (F.A s i)
  P := fun s l => cst (F.B s l)
  Q := fun j s => cst (F.C j s 0) + Ser.z * cst (F.C j s 1)

/-- **Every valid FFA (plain, 2-, 3-parallel, …) is valid over every commutative ring**, so (`correct`) it computes
    filters with integer, fixed-point (mod 2^W), rational or real coefficients. -/
theorem ofFFA_valid (F : FastFIR.FFA) (hv : F.Valid) : (ofFFA F : PFA R).Valid := by
  intro j hj l hl i hi
  simp only [ofFFA] at hj hl hi ⊢
  have ten : ∀ d, d < 2 → gsum F.m (fun s => cst (F.C j s d) * cst (F.A s i) * cst (F.B s l)) =
      (cst (FastFIR.plainCoef F.p j i l d) : Ser R) := by
    intro d hd
    rw [← hv j hj i hi l hl d hd, FastFIR.tensor, cst_sumTo]
    apply gsum_congr; intro s _; rw [cst_mul, cst_mul]; grind
  rw [gsum_congr F.m _ (fun s => cst (F.C j s 0) * cst (F.A s i) * cst (F.B s l) +
    Ser.z * (cst (F.C j s 1) * cst (F.A s i) * cst (F.B s l))) (fun s _ => by grind), gsum_add, gsum_mul_left,
    ten 0 (by omega), ten 1 (by omega)]
  simp only [target, FastFIR.plainCoef]
  by_cases h : l + i = j
  · rw [if_pos (Or.inl ⟨trivial, by omega⟩), if_neg (by omega), if_pos h, cst_one, cst_zero]; grind
  · rw [if_neg (by omega), if_neg h, cst_zero]
    by_cases h' : l + i = j + F.p
    · rw [if_pos (Or.inr ⟨trivial, by omega⟩), if_pos h', cst_one]; grind
    · rw [if_neg (by omega), if_neg h', cst_zero]; grind

/-! ### Large block sizes: cascading (§9.2.2.4, p. 268–275 [282–289]) -/

/-- The sub-filters of the first algorithm are implemented by the rest of the list; the innermost are direct filters. -/
def implS : List (PFA R) → Ser R → Ser R → Ser R
  | [], h, x => h * x
  | F :: Fs, h, x => interleave F.p (F.post (fun s => implS Fs (F.subTaps h s) (F.subInput x s)))

/-- **Any cascade of valid algorithms computes the filter** (block size Π pᵢ), transposed and mixed ones included. -/
theorem implS_correct (Fs : List (PFA R)) (hv : ∀ F ∈ Fs, F.Valid ∧ 0 < F.p) (h x : Ser R) : implS Fs h x = h * x := by
  induction Fs generalizing h x with
  | nil => rfl
  | cons F Fs ih =>
    have hF := hv F (by simp)
    simp only [implS]
    have : (fun s => implS Fs (F.subTaps h s) (F.subInput x s)) = (fun s => F.subTaps h s * F.subInput x s) := by
      funext s; exact ih (fun G hG => hv G (by simp [hG])) _ _
    rw [this]; exact F.correct_serial hF.1 hF.2 h x

end PFA

namespace FastFIR

/-- The difference form of the 2-parallel fast filter (p. 262 [276], Problem 1): sub-filters H₀, H₁ and H₀ − H₁,
    Y₀ = H₀X₀ + z⁻¹H₁X₁, Y₁ = H₀X₀ + H₁X₁ − (H₀ − H₁)(X₀ − X₁). In a narrow-band low-pass filter neighbouring
    coefficients are close, so H₀ − H₁ has fewer nonzero bits than H₀ + H₁. -/
def ffa2d : FFA where
  p := 2
  m := 3
  A := fun s i => match s, i with | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => -1 | _, _ => 0
  B := fun s l => match s, l with | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => -1 | _, _ => 0
  C := fun j s d => match j, s, d with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 0, 0 => 1 | 1, 1, 0 => 1 | 1, 2, 0 => -1
    | _, _, _ => 0

theorem ffa2d_valid : ffa2d.Valid := FFA.valid_of_check _ (by decide)

/-- (9.29): the transposed 2-parallel fast filter, over any commutative ring. -/
theorem ffa2T_correct {R : Type} [CommRing R] (h x : Ser R) :
    Polyphase.interleave 2 ((PFA.ofFFA ffa2 : PFA R).transpose.run h x) = h * x :=
  PFA.correct_serial _ (PFA.transpose_valid _ (PFA.ofFFA_valid ffa2 ffa2_valid)) (show 0 < 2 by decide) h x

/-- A 2 × 2 Cook–Toom convolution with the fractions 1/2 (Example 8.2.1) as a 2-parallel filter over ℚ. -/
theorem ex821_filter (h x : Ser Rat) :
    Polyphase.interleave 2 ((PFA.ofConv FastConv.ex821 id : PFA Rat).run h x) = h * x :=
  PFA.correct_serial _ (PFA.ofConv_valid _ FastConv.ex821_valid rfl id rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)) (show 0 < 2 by decide) h x

end FastFIR
end DSP
