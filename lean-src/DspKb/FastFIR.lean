/-
  Part 23: fast parallel FIR filters (FFAs), Fig. 3.18(c) (printed p. 78–80 [95–97]) and §9.2.2 (p. 260–270 [274–284]).

  An FFA for block size p is a *bilinear algorithm*: m sub-filters, sub-filter s filters the tap mix Σᵢ A(s,i)·Hᵢ
  with the input mix Σₗ B(s,l)·Xₗ (Hᵢ, Xₗ the polyphase components), and output j collects Σₛ C(j,s,d)·z⁻ᵈ·(sub s),
  d ∈ {0, 1} block delays. `FFA.Valid` is the finite tensor identity Σₛ A·B·C = the coefficient of HᵢXₗz⁻ᵈ in the
  plain p-parallel filter (i + l = j for d = 0, i + l = j + p for d = 1); it is checked by `decide`.

  * `ffa_correct`: for EVERY valid FFA, every N′, every tap sequence h of length pN′ and every input x, output j at
    block k equals the original filter's y(pk + j). One theorem for all FFAs.
  * `plainFFA p`: the ordinary p-parallel filter (p² sub-filters) is a valid FFA for every p (Fig. 3.18(b) is p = 2).
  * `ffa2` (Fig. 3.18(c), eq. 9.18: 3 sub-filters) and `ffa3` (eq. 9.25: 6 sub-filters) are valid.
  * `ffa_correct_sub`: correctness only needs each sub-filter to *compute* its filtering, so a sub-filter may itself be
    implemented by another FFA (nesting, §9.2.2.4); `nested_correct` composes them for block size p·q.
  * Counts (`nestMults`, `nestAdds`): Π Mᵢ · N/L multiplications and Σ Aᵢ (Π_{j<i} Mⱼ)(Π_{j>i} Lⱼ) + Π Mᵢ (N/L − 1)
    additions, matching eqs. 9.35–9.36 and Example 9.2.1 (72 mults; 96 or 98 adds).
  * The precondition is bilinearity of the sub-filter operation (linear in taps and in input): `ffa2_nonlinear_fails`
    shows the 2-parallel FFA computes the wrong output when the sub-filter squares its input.
-/
import DspKb.Formulas
import DspKb.FIR
import DspKb.Parallel
import DspKb.PowerFactor

namespace DSP
namespace FastFIR

/-! ### Sum lemmas -/

theorem sumTo_swap (a b : Nat) (f : Nat → Nat → Int) :
    sumTo a (fun i => sumTo b (fun j => f i j)) = sumTo b (fun j => sumTo a (fun i => f i j)) := by
  induction a with
  | zero => simp only [sumTo_zero]; exact (sumTo_eq_zero b _ (fun _ _ => rfl)).symm
  | succ a ih => rw [sumTo_succ, ih, ← sumTo_add]; congr 1; funext j; rw [sumTo_succ]

theorem sumTo_mul_right (L : Nat) (c : Int) (f : Nat → Int) : sumTo L (fun k => f k * c) = sumTo L f * c := by
  rw [Int.mul_comm, ← sumTo_mul]; congr 1; funext k; exact Int.mul_comm _ _

theorem sum_mul_sum (a b : Nat) (f g : Nat → Int) :
    sumTo a f * sumTo b g = sumTo a (fun i => sumTo b (fun l => f i * g l)) := by
  rw [← sumTo_mul_right]; congr 1; funext i; rw [sumTo_mul]

/-! ### Filters on coefficient sequences -/

/-- N-tap FIR filter with coefficient sequence h: y(n) = Σ_{t<N} h(t)·x(n − t). -/
def firF (N : Nat) (h : Nat → Int) (x : Signal Int) : Signal Int := fun n => sumTo N (fun t => h t * delay t x n)

/-- The book's filter `firSpec b` is `firF` of its coefficient sequence. -/
theorem firSpec_eq_firF (b : List Int) : firSpec b = firF b.length (coeffs b) := rfl

/-- Polyphase component i of a sequence (block size p): Hᵢ(m) = h(pm + i). Inputs use `toBlocks`. -/
def poly (p : Nat) (h : Nat → Int) (i : Nat) : Nat → Int := fun m => h (p * m + i)

/-- Delay commutes with linear combinations. -/
theorem delay_lin (d L : Nat) (c : Nat → Int) (X : Nat → Signal Int) (k : Nat) :
    delay d (fun n => sumTo L (fun l => c l * X l n)) k = sumTo L (fun l => c l * delay d (X l) k) := by
  simp only [delay]; split
  · rfl
  · exact (sumTo_eq_zero L _ (fun _ _ => by simp)).symm

/-! ### Bilinear algorithms -/

structure FFA where
  p : Nat
  m : Nat
  A : Nat → Nat → Int
  B : Nat → Nat → Int
  C : Nat → Nat → Nat → Int

/-- Coefficient of HᵢXₗz⁻ᵈ in output j of the plain p-parallel filter. -/
def plainCoef (p j i l d : Nat) : Int := if (d = 0 ∧ i + l = j) ∨ (d = 1 ∧ i + l = j + p) then 1 else 0

def tensor (F : FFA) (j i l d : Nat) : Int := sumTo F.m (fun s => F.A s i * F.B s l * F.C j s d)

/-- The finite check that makes an FFA correct. -/
def FFA.Valid (F : FFA) : Prop := ∀ j < F.p, ∀ i < F.p, ∀ l < F.p, ∀ d < 2, tensor F j i l d = plainCoef F.p j i l d

/-- Bool version, for `decide`. -/
def FFA.check (F : FFA) : Bool :=
  (List.range F.p).all fun j => (List.range F.p).all fun i => (List.range F.p).all fun l =>
    (List.range 2).all fun d => tensor F j i l d == plainCoef F.p j i l d

theorem FFA.valid_of_check (F : FFA) (h : F.check = true) : F.Valid := by
  intro j hj i hi l hl d hd
  simp only [FFA.check, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h j hj i hi l hl d hd

/-- Sub-filter s: taps Σᵢ A(s,i)Hᵢ, input Σₗ B(s,l)Xₗ, length N′. -/
def sub (F : FFA) (N' : Nat) (h : Nat → Int) (x : Signal Int) (s : Nat) : Signal Int :=
  firF N' (fun m => sumTo F.p (fun i => F.A s i * poly F.p h i m))
    (fun k => sumTo F.p (fun l => F.B s l * toBlocks F.p x l k))

/-- Output j of the FFA, computed from any sub-filter outputs `S s`. -/
def post (F : FFA) (S : Nat → Signal Int) (j : Nat) : Signal Int :=
  fun k => sumTo F.m (fun s => F.C j s 0 * S s k + F.C j s 1 * delay 1 (S s) k)

/-- The FFA's output blocks. -/
def run (F : FFA) (N' : Nat) (h : Nat → Int) (x : Signal Int) : Nat → Signal Int := post F (sub F N' h x)

/-- Polyphase partial product Hᵢ·Xₗ (an N′-tap filter at block rate). -/
def P (p N' : Nat) (h : Nat → Int) (x : Signal Int) (i l : Nat) : Signal Int := firF N' (poly p h i) (toBlocks p x l)

theorem sub_expand (F : FFA) (N' : Nat) (h : Nat → Int) (x : Signal Int) (s k : Nat) :
    sub F N' h x s k = sumTo F.p (fun i => sumTo F.p (fun l => F.A s i * F.B s l * P F.p N' h x i l k)) := by
  simp only [sub, firF, P]
  rw [show (fun t => sumTo F.p (fun i => F.A s i * poly F.p h i t) *
        delay t (fun k => sumTo F.p (fun l => F.B s l * toBlocks F.p x l k)) k) =
      (fun t => sumTo F.p (fun i => sumTo F.p (fun l => F.A s i * F.B s l * (poly F.p h i t * delay t (toBlocks F.p x l) k)))) from by
    funext t; rw [delay_lin, sum_mul_sum]; congr 1; funext i; congr 1; funext l; grind]
  rw [sumTo_swap]; congr 1; funext i; rw [sumTo_swap]; congr 1; funext l; rw [sumTo_mul]

theorem delay1_sub (F : FFA) (N' : Nat) (h : Nat → Int) (x : Signal Int) (s k : Nat) :
    delay 1 (sub F N' h x s) k = sumTo F.p (fun i => sumTo F.p (fun l => F.A s i * F.B s l * delay 1 (P F.p N' h x i l) k)) := by
  simp only [delay]; split
  · rw [sub_expand]
  · exact (sumTo_eq_zero _ _ (fun _ _ => sumTo_eq_zero _ _ (fun _ _ => by simp))).symm

/-- Every FFA output is the tensor-weighted sum of the partial products. -/
theorem run_expand (F : FFA) (N' : Nat) (h : Nat → Int) (x : Signal Int) (j k : Nat) :
    run F N' h x j k = sumTo F.p (fun i => sumTo F.p (fun l =>
      tensor F j i l 0 * P F.p N' h x i l k + tensor F j i l 1 * delay 1 (P F.p N' h x i l) k)) := by
  simp only [run, post]
  rw [show (fun s => F.C j s 0 * sub F N' h x s k + F.C j s 1 * delay 1 (sub F N' h x s) k) =
      (fun s => sumTo F.p (fun i => sumTo F.p (fun l => F.A s i * F.B s l * F.C j s 0 * P F.p N' h x i l k +
        F.A s i * F.B s l * F.C j s 1 * delay 1 (P F.p N' h x i l) k))) from by
    funext s; rw [sub_expand, delay1_sub, ← sumTo_mul, ← sumTo_mul, ← sumTo_add]; congr 1; funext i
    rw [← sumTo_mul, ← sumTo_mul, ← sumTo_add]; congr 1; funext l; grind]
  rw [sumTo_swap]; congr 1; funext i; rw [sumTo_swap]; congr 1; funext l
  simp only [tensor]; rw [sumTo_add, ← sumTo_mul_right, ← sumTo_mul_right]


/-! ### The original filter in polyphase form, and correctness of every valid FFA -/

theorem delay_point_le (p m k i j : Nat) (_hp : 0 < p) (hij : i ≤ j) (hj : j < p) (x : Signal Int) :
    delay (m * p + i) x (p * k + j) = delay m (toBlocks p x (j - i)) k := by
  simp only [delay, toBlocks]
  have e1 : m * p = p * m := Nat.mul_comm _ _
  by_cases hm : m ≤ k
  · have hk : p * k = p * m + p * (k - m) := by rw [← Nat.mul_add]; congr 1; omega
    rw [if_pos (by omega), if_pos hm, Nat.mul_sub]; congr 1
    have : p * m ≤ p * k := Nat.mul_le_mul_left p hm
    omega
  · have hk : p * (k + 1) ≤ p * m := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hk
    rw [if_neg (by omega), if_neg hm]

theorem delay_point_gt (p m k i j : Nat) (_hp : 0 < p) (hij : j < i) (hi : i < p) (x : Signal Int) :
    delay (m * p + i) x (p * k + j) = delay 1 (delay m (toBlocks p x (j + p - i))) k := by
  simp only [delay, toBlocks]
  have e1 : m * p = p * m := Nat.mul_comm _ _
  by_cases hm : m + 1 ≤ k
  · have hk : p * k = p * m + p * (k - 1 - m) + p := by
      rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
    have a1 : p * m ≤ p * (k - 1) := Nat.mul_le_mul_left p (by omega)
    have a2 : p * (k - 1) = p * k - p := by rw [Nat.mul_sub, Nat.mul_one]
    congr 1; omega
  · rw [if_neg (by
      intro hc
      have : p * k ≤ p * m := Nat.mul_le_mul_left p (by omega)
      omega)]
    by_cases hk1 : 1 ≤ k
    · rw [if_pos hk1, if_neg (by omega)]
    · rw [if_neg hk1]

/-- **Polyphase form of the original filter** (the plain p-parallel filter, eq. 9.6/9.15): output pk + j collects
    HᵢX_{j−i} for i ≤ j and z⁻¹HᵢX_{j+p−i} for i > j. -/
theorem direct_expand (p N' : Nat) (hp : 0 < p) (h : Nat → Int) (x : Signal Int) (j k : Nat) (hj : j < p) :
    firF (p * N') h x (p * k + j) =
      sumTo p (fun i => if i ≤ j then P p N' h x i (j - i) k else delay 1 (P p N' h x i (j + p - i)) k) := by
  simp only [firF]
  rw [Nat.mul_comm, sumTo_block, sumTo_swap]
  apply sumTo_congr; intro i hi
  split
  · next hij =>
    unfold P firF poly
    apply sumTo_congr; intro m _
    rw [delay_point_le p m k i j hp hij hj, Nat.mul_comm p m]
  · next hij =>
    unfold P firF poly
    rw [delay_lin 1 N' (fun m => h (p * m + i)) (fun m => delay m (toBlocks p x (j + p - i)))]
    apply sumTo_congr; intro m _
    rw [delay_point_gt p m k i j hp (by omega) hi, Nat.mul_comm p m]

/-- **Every valid FFA computes the filter**: output j at block k is y(pk + j), for all taps (length pN′) and inputs. -/
theorem ffa_correct (F : FFA) (hv : F.Valid) (hp : 0 < F.p) (N' : Nat) (h : Nat → Int) (x : Signal Int)
    (j k : Nat) (hj : j < F.p) : run F N' h x j k = firF (F.p * N') h x (F.p * k + j) := by
  rw [run_expand, direct_expand F.p N' hp h x j k hj]
  apply sumTo_congr; intro i hi
  rw [sumTo_congr _ _ (fun l => plainCoef F.p j i l 0 * P F.p N' h x i l k + plainCoef F.p j i l 1 * delay 1 (P F.p N' h x i l) k)
    (fun l hl => by rw [hv j hj i hi l hl 0 (by decide), hv j hj i hi l hl 1 (by decide)])]
  split
  · next hij =>
    rw [sumTo_single F.p (j - i) _ (fun l hl' hl => by simp only [plainCoef]; rw [if_neg (by omega), if_neg (by omega)]; simp)]
    rw [if_pos (by omega)]
    have a : i + (j - i) = j := by omega
    have b : ¬ i + (j - i) = j + F.p := by omega
    have c : F.p ≠ 0 := by omega
    simp [plainCoef, *]
  · next hij =>
    rw [sumTo_single F.p (j + F.p - i) _ (fun l hl' hl => by simp only [plainCoef]; rw [if_neg (by omega), if_neg (by omega)]; simp)]
    rw [if_pos (by omega)]
    have a : ¬ i + (j + F.p - i) = j := by omega
    have b : i + (j + F.p - i) = j + F.p := by omega
    have c : F.p ≠ 0 := by omega
    simp [plainCoef, *]

/-- In signal form: the FFA's outputs, interleaved by the parallel-to-serial converter, are the filter's output. -/
theorem ffa_correct_signal (F : FFA) (hv : F.Valid) (hp : 0 < F.p) (N' : Nat) (h : Nat → Int) (x : Signal Int) :
    fromBlocks F.p (run F N' h x) = firF (F.p * N') h x := by
  funext n
  simp only [fromBlocks]
  rw [ffa_correct F hv hp N' h x (n % F.p) (n / F.p) (Nat.mod_lt n hp), Nat.div_add_mod]

/-! ### The FFAs: plain p-parallel (any p), 2-parallel (Fig. 3.18(c), eq. 9.18), 3-parallel (eq. 9.25) -/

/-- The ordinary p-parallel filter as a bilinear algorithm: p² sub-filters HᵢXₗ (s = i·p + l). -/
def plainFFA (p : Nat) : FFA where
  p := p
  m := p * p
  A := fun s i => if s / p = i then 1 else 0
  B := fun s l => if s % p = l then 1 else 0
  C := fun j s d => plainCoef p j (s / p) (s % p) d

/-- **The plain p-parallel filter is valid for every p** (Fig. 3.18(b) is p = 2, Fig. 3.10 p = 3). -/
theorem plainFFA_valid (p : Nat) : (plainFFA p).Valid := by
  intro j _ i hi l hl d _
  simp only [plainFFA] at hi hl
  simp only [tensor, plainFFA]
  rw [sumTo_single (p * p) (i * p + l) _ (fun s _ hs => by
    by_cases h1 : s / p = i
    · by_cases h2 : s % p = l
      · exfalso; apply hs; rw [← h1, ← h2, Nat.mul_comm]; exact (Nat.div_add_mod s p).symm
      · simp [h2]
    · simp [h1])]
  have hp : 0 < p := by omega
  have e1 : (i * p + l) / p = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]
  have e2 : (i * p + l) % p = l := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have e3 : i * p + l < p * p := by
    have : i * p + l < i * p + p := by omega
    have : i * p + p ≤ p * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hi
    omega
  simp [e1, e2, e3]

/-- Fig. 3.18(c) / eq. 9.18: sub-filters H₀X₀, H₁X₁, (H₀+H₁)(X₀+X₁);
    Y₀ = H₀X₀ + z⁻¹H₁X₁, Y₁ = (H₀+H₁)(X₀+X₁) − H₀X₀ − H₁X₁. -/
def ffa2 : FFA where
  p := 2
  m := 3
  A := fun s i => match s, i with | 0, 0 => 1 | 1, 1 => 1 | 2, _ => 1 | _, _ => 0
  B := fun s l => match s, l with | 0, 0 => 1 | 1, 1 => 1 | 2, _ => 1 | _, _ => 0
  C := fun j s d => match j, s, d with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 2, 0 => 1 | 1, 0, 0 => -1 | 1, 1, 0 => -1
    | _, _, _ => 0

/-- Eq. 9.25: sub-filters H₀X₀, H₁X₁, H₂X₂, (H₀+H₁)(X₀+X₁), (H₁+H₂)(X₁+X₂), (H₀+H₁+H₂)(X₀+X₁+X₂). -/
def ffa3 : FFA where
  p := 3
  m := 6
  A := fun s i => match s, i with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 4, 1 => 1 | 4, 2 => 1 | 5, _ => 1 | _, _ => 0
  B := fun s l => match s, l with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 4, 1 => 1 | 4, 2 => 1 | 5, _ => 1 | _, _ => 0
  C := fun j s d => match j, s, d with
    -- Y₀ = p₀ − z⁻¹p₂ + z⁻¹(p₄ − p₁)
    | 0, 0, 0 => 1 | 0, 2, 1 => -1 | 0, 4, 1 => 1 | 0, 1, 1 => -1
    -- Y₁ = (p₃ − p₁) − (p₀ − z⁻¹p₂)
    | 1, 3, 0 => 1 | 1, 1, 0 => -1 | 1, 0, 0 => -1 | 1, 2, 1 => 1
    -- Y₂ = p₅ − (p₃ − p₁) − (p₄ − p₁)
    | 2, 5, 0 => 1 | 2, 3, 0 => -1 | 2, 4, 0 => -1 | 2, 1, 0 => 2
    | _, _, _ => 0

theorem ffa2_valid : ffa2.Valid := FFA.valid_of_check _ (by decide)
theorem ffa3_valid : ffa3.Valid := FFA.valid_of_check _ (by decide)

/-- **Fig. 3.18(c) for every N-tap filter** (N = 2N′): the area-efficient 2-parallel filter computes y(2k), y(2k+1). -/
theorem ffa2_correct (N' : Nat) (h : Nat → Int) (x : Signal Int) (j k : Nat) (hj : j < 2) :
    run ffa2 N' h x j k = firF (2 * N') h x (2 * k + j) :=
  ffa_correct ffa2 ffa2_valid (by decide) N' h x j k hj

/-- **Eq. 9.25 for every N-tap filter** (N = 3N′). -/
theorem ffa3_correct (N' : Nat) (h : Nat → Int) (x : Signal Int) (j k : Nat) (hj : j < 3) :
    run ffa3 N' h x j k = firF (3 * N') h x (3 * k + j) :=
  ffa_correct ffa3 ffa3_valid (by decide) N' h x j k hj

/-- Fig. 3.18(b) (the plain 2-parallel 4-tap filter) is an instance of `blockFIR_correct`. -/
theorem fig318b (h0 h1 h2 h3 : Int) (x : Signal Int) :
    fromBlocks 2 (blockFIR [h0, h1, h2, h3] 2 (toBlocks 2 x)) = firSpec [h0, h1, h2, h3] x :=
  blockFIR_correct [h0, h1, h2, h3] 2 (by decide) x

/-- Fig. 3.18(c) on the book's 4-tap filter: 3 sub-filters of 2 taps (6 multipliers). -/
theorem fig318c (h0 h1 h2 h3 : Int) (x : Signal Int) :
    fromBlocks 2 (run ffa2 2 (coeffs [h0, h1, h2, h3]) x) = firSpec [h0, h1, h2, h3] x := by
  rw [firSpec_eq_firF]; exact ffa_correct_signal ffa2 ffa2_valid (by decide) 2 _ x

/-! ### Nesting: any block size that is a product of FFA block sizes (§9.2.2.4) -/

def tapMix (F : FFA) (h : Nat → Int) (s : Nat) : Nat → Int := fun m => sumTo F.p (fun i => F.A s i * poly F.p h i m)
def inMix (F : FFA) (x : Signal Int) (s : Nat) : Signal Int := fun k => sumTo F.p (fun l => F.B s l * toBlocks F.p x l k)

/-- Implementation of an N-tap filter by a list of FFAs: the first FFA's sub-filters are implemented by the rest.
    The innermost sub-filters are direct-form filters of length N″. -/
def impl : List FFA → Nat → (Nat → Int) → Signal Int → Signal Int
  | [], N'', h, x => firF N'' h x
  | F :: Fs, N'', h, x => fromBlocks F.p (post F (fun s => impl Fs N'' (tapMix F h s) (inMix F x s)))

def blockSize : List FFA → Nat
  | [] => 1
  | F :: Fs => F.p * blockSize Fs

theorem blockSize_append (Fs Gs : List FFA) : blockSize (Fs ++ Gs) = blockSize Fs * blockSize Gs := by
  induction Fs with
  | nil => simp [blockSize]
  | cons F Fs ih => simp [blockSize, ih, Nat.mul_assoc]

theorem blockSize_replicate (n : Nat) (F : FFA) : blockSize (List.replicate n F) = F.p ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, blockSize, ih, Nat.pow_succ, Nat.mul_comm]

/-- **Nested FFAs are correct**: if every FFA in the list is valid, the implementation equals the
    (Π pᵢ)·N″-tap filter, for every tap sequence and every input. -/
theorem nested_correct (Fs : List FFA) (hv : ∀ F ∈ Fs, F.Valid ∧ 0 < F.p) (N'' : Nat) (h : Nat → Int) (x : Signal Int) :
    impl Fs N'' h x = firF (blockSize Fs * N'') h x := by
  induction Fs generalizing h x with
  | nil => simp [impl, blockSize]
  | cons F Fs ih =>
    have hF := hv F (by simp)
    have ih' := fun g u => ih (fun G hG => hv G (by simp [hG])) g u
    simp only [impl, ih']
    have : post F (fun s => firF (blockSize Fs * N'') (tapMix F h s) (inMix F x s)) = run F (blockSize Fs * N'') h x := rfl
    rw [this, ffa_correct_signal F hF.1 hF.2]
    simp only [blockSize, Nat.mul_assoc]

/-- p = 2ᵃ3ᵇ: nest a copies of the 2-FFA and b copies of the 3-FFA. -/
def ffa23 (a b : Nat) : List FFA := List.replicate a ffa2 ++ List.replicate b ffa3

theorem ffa23_valid (a b : Nat) : ∀ F ∈ ffa23 a b, F.Valid ∧ 0 < F.p := by
  intro F hF
  simp only [ffa23, List.mem_append, List.mem_replicate] at hF
  rcases hF with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨ffa2_valid, by decide⟩
  · exact ⟨ffa3_valid, by decide⟩

theorem ffa23_blockSize (a b : Nat) : blockSize (ffa23 a b) = 2 ^ a * 3 ^ b := by
  rw [ffa23, blockSize_append, blockSize_replicate, blockSize_replicate]; rfl

/-- **N-tap, p-parallel fast FIR for p = 2ᵃ3ᵇ** (N = p·N″): correct for every taps and input. -/
theorem ffa23_correct (a b N'' : Nat) (h : Nat → Int) (x : Signal Int) :
    impl (ffa23 a b) N'' h x = firF (2 ^ a * 3 ^ b * N'') h x := by
  rw [nested_correct _ (ffa23_valid a b), ffa23_blockSize]

/-- Any p at all, with the plain p-parallel filter as the last resort (e.g. a prime p, or p = 5·2: [plainFFA 5, ffa2]). -/
theorem nested_any (Fs : List FFA) (ps : List Nat) (hps : ∀ q ∈ ps, 0 < q) (hv : ∀ F ∈ Fs, F.Valid ∧ 0 < F.p)
    (N'' : Nat) (h : Nat → Int) (x : Signal Int) :
    impl (Fs ++ ps.map plainFFA) N'' h x = firF (blockSize (Fs ++ ps.map plainFFA) * N'') h x := by
  apply nested_correct
  intro F hF
  simp only [List.mem_append, List.mem_map] at hF
  rcases hF with hF | ⟨q, hq, rfl⟩
  · exact hv F hF
  · exact ⟨plainFFA_valid q, hps q hq⟩

/-! ### Hardware counts -/

/-- Multipliers of the nested structure: each FFA multiplies the number of sub-filters, the innermost are N″ taps. -/
def nestMults : List FFA → Nat → Nat
  | [], N'' => N''
  | F :: Fs, N'' => F.m * nestMults Fs N''

theorem nestMults_append (Fs Gs : List FFA) (N'' : Nat) : nestMults (Fs ++ Gs) N'' = nestMults Fs (nestMults Gs N'') := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simp [nestMults, ih]

theorem nestMults_replicate (n : Nat) (F : FFA) (N'' : Nat) : nestMults (List.replicate n F) N'' = F.m ^ n * N'' := by
  induction n with
  | zero => simp [nestMults]
  | succ n ih => rw [List.replicate_succ, nestMults, ih, Nat.pow_succ]; grind

/-- **Multipliers for p = 2ᵃ3ᵇ: 3ᵃ·6ᵇ·N/p** (N/p = N″), against p·N for the plain p-parallel filter. -/
theorem ffa23_mults (a b N'' : Nat) : nestMults (ffa23 a b) N'' = 3 ^ a * 6 ^ b * N'' := by
  rw [ffa23, nestMults_append, nestMults_replicate, nestMults_replicate]
  show 3 ^ a * (6 ^ b * N'') = 3 ^ a * 6 ^ b * N''
  rw [Nat.mul_assoc]

theorem plain_mults (p N'' : Nat) : nestMults [plainFFA p] N'' = p * (p * N'') := by
  simp [nestMults, plainFFA, Nat.mul_assoc]

/-- Adders (eq. 9.36): an FFA step with block size L, M sub-filters and A pre/post adders costs A adders on each of the
    Π(later L) lanes, plus M times the rest; the innermost N″-tap filters cost N″ − 1 each. Data: (L, M, A). -/
def lanes : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | (L, _, _) :: rest => L * lanes rest

def nestAdds : List (Nat × Nat × Nat) → Nat → Nat
  | [], N'' => N'' - 1
  | (_, M, A) :: rest, N'' => A * lanes rest + M * nestAdds rest N''

/-- The book's per-FFA adder counts: 2-parallel A = 4, 3-parallel A = 10 (p. 261, Example 9.2.1). -/
def step2 : Nat × Nat × Nat := (2, 3, 4)
def step3 : Nat × Nat × Nat := (3, 6, 10)

/-- Fig. 3.18(c)/eq. 9.18: 1.5N multiplications and 1.5N + 1 additions (N = 2N″, N″ ≥ 1). -/
theorem ffa2_counts (N'' : Nat) (_h : 1 ≤ N'') : nestMults [ffa2] N'' = 3 * N'' ∧ nestAdds [step2] N'' = 3 * N'' + 1 := by
  simp [nestMults, ffa2, nestAdds, step2, lanes]; omega

/-- Two nested 2-FFAs (4-parallel): 9N/4 multiplications and 20 + 9(N/4 − 1) additions (p. 268). -/
theorem ffa4_counts (N'' : Nat) : nestMults [ffa2, ffa2] N'' = 9 * N'' ∧ nestAdds [step2, step2] N'' = 20 + 9 * (N'' - 1) := by
  simp [nestMults, ffa2, nestAdds, step2, lanes]; omega

/-- Example 9.2.1 (24 taps, L = 6): 72 multiplications either way; 96 adders for 2 × 3, 98 for 3 × 2. -/
theorem example921 : nestMults [ffa2, ffa3] 4 = 72 ∧ nestMults [ffa3, ffa2] 4 = 72 ∧
    nestAdds [step2, step3] 4 = 96 ∧ nestAdds [step3, step2] 4 = 98 := by decide

/-- Example 3.4.3 / Fig. 3.18(c) on 4 taps: 6 multipliers and 7 adders (C_total = 6C_M + 7C_A, p. 81). -/
theorem fig318c_counts : nestMults [ffa2] 2 = 6 ∧ nestAdds [step2] 2 = 7 := by decide

/-! ### Precondition: the sub-filters must be bilinear (linear in taps and in input) -/

/-- An FFA run with an arbitrary sub-filter operation `op` in place of filtering. -/
def runWith (F : FFA) (op : (Nat → Int) → Signal Int → Signal Int) (h : Nat → Int) (x : Signal Int) : Nat → Signal Int :=
  post F (fun s => op (tapMix F h s) (inMix F x s))

/-- A nonlinear "sub-filter": one tap applied to the squared input. -/
def squareOp : (Nat → Int) → Signal Int → Signal Int := fun g u n => g 0 * (u n * u n)

/-- **The trick needs bilinearity**: with a squaring sub-system, the 2-parallel FFA and the plain 2-parallel structure
    built from the same sub-system disagree. All taps and inputs 1: output 1 of the FFA is 2·2² − 1 − 1 = 6, the plain
    structure gives 1 + 1 = 2, because (H₀+H₁)(X₀+X₁) − H₀X₀ − H₁X₁ = H₀X₁ + H₁X₀ uses distributivity. -/
theorem ffa2_nonlinear_fails :
    runWith ffa2 squareOp (fun _ => 1) (fun _ => 1) 1 0 ≠ runWith (plainFFA 2) squareOp (fun _ => 1) (fun _ => 1) 1 0 := by
  decide

/-! ### Example 3.4.3: low power with Fig. 3.18(c) (printed p. 80–81 [97–98]) -/

/-- Fig. 3.18(c) has C_charge = C_M + 4C_A = 12C_A (3.35) against 9C_A sequential, at clock 2T: a = ρC₁/C₂ = 2·9/12 = 3/2,
    which is the book's (3.37) 32.67β² − 25.155β + 0.6075 = 0. -/
theorem ex343_is_factor (β : Rat) :
    LowPower.betaPoly (2 * 9 / 12) (33/10) (45/100) β = 0 ↔ 3267/100 * β ^ 2 - 25155/1000 * β + 6075/10000 = 0 := by
  simp only [LowPower.betaPoly]; constructor <;> intro h <;> grind

/-- β ∈ (0.74501, 0.74502): book 0.745 (3.38); V = 3.3β ∈ (2.45853, 2.45857) V, book 2.4585 V. -/
theorem ex343_root (β : Rat) (h : 3267/100 * β ^ 2 - 25155/1000 * β + 6075/10000 = 0) (hon : β * (33/10) > 45/100) :
    74501/100000 < β ∧ β < 74502/100000 :=
  LowPower.root_between (3267/100) (-25155/1000) (6075/10000) (74501/100000) (74502/100000) (1363/10000) β (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)

/-- Power ratio (55C_A)(βV₀)²(f/2) / (35C_A·V₀²·f) = (55/70)β² ∈ (43.61 %, 43.62 %): book 43.6 % (3.41). -/
theorem ex343_ratio (β : Rat) (h : 74501/100000 < β ∧ β < 74502/100000) :
    4361/10000 < 55 / 70 * β ^ 2 ∧ 55 / 70 * β ^ 2 < 4362/10000 := by
  obtain ⟨h1, h2⟩ := h
  have p1 : 0 < (β - 74501/100000) * (β + 74501/100000) := Rat.mul_pos (by grind) (by grind)
  have p2 : 0 < (74502/100000 - β) * (β + 74502/100000) := Rat.mul_pos (by grind) (by grind)
  constructor <;> grind

end FastFIR
end DSP
