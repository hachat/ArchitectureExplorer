/-
  Part 3: the M-tap FIR filter (Parhi §1.2.3, eq. 1.7; 3-tap example eq. 1.61, Figs. 1.20–1.22).

      y(n) = Σ_{k=0}^{M-1} b(k) · x(n − k)

  * `firSpec b` : the difference equation.
  * `firSpec_eq_conv` : PROVED, the FIR filter is the convolution system whose unit-sample
    response is the finite sequence b (an instance of `conv`, Parhi §1.2.1).
  * `firDirectSFG b` : the direct-form SFG, Fig. 1.22(a), with explicit source and sink nodes
    joined by unit-gain branches, as in the book.
  * `firTransposedSFG b` : its transposition, Fig. 1.22(b), which is the data-broadcast
    structure of Fig. 1.21.
  * `conv_realizable_by_SFG` : PROVED, convolution with any finite-duration h is the response of an SFG.
  * `firDirectSFG_correct`, `firTransposedSFG_correct` : PROVED for every M ≥ 1 and every input:
    both SFGs compute the difference equation.

  Direct form node numbering (M taps):
    source  s   = 0
    tap     t_k = 1 + k        (t_k carries x(n − k))
    sum     a_k = 1 + M + k    (a_k carries Σ_{i ≤ k} b(i) x(n − i))
    sink    y   = 2M + 1
  Branches:
    s       → t_0 : 1                (source branch)
    t_{k-1} → t_k : z⁻¹              (delay line,   k = 1 … M-1)
    t_k     → a_k : b(k)             (tap multipliers)
    a_{k-1} → a_k : 1                (adder chain,  k = 1 … M-1)
    a_{M-1} → y   : 1                (sink branch)
-/
import DspKb.SFG
import DspKb.Convolution

namespace DSP

/-- Specification: the M-tap FIR difference equation, coefficients `b = [b(0), …, b(M-1)]`. -/
def firSpec (b : List Int) : System Int :=
  fun x n => sumTo b.length (fun k => coeffs b k * delay k x n)

/-- The FIR filter is convolution with its (finite) coefficient sequence. -/
theorem firSpec_eq_conv (b : List Int) : firSpec b = conv (coeffs b) := by
  funext x n
  simp only [firSpec, conv]
  -- both sides equal the sum up to max(M, n+1); the extra terms vanish
  let L := max b.length (n + 1)
  have hA : sumTo L (fun k => coeffs b k * delay k x n) = sumTo b.length (fun k => coeffs b k * delay k x n) :=
    sumTo_extend _ _ _ (by omega) (fun k hk _ => by rw [coeffs_finite b k hk]; simp)
  have hB : sumTo L (fun k => coeffs b k * delay k x n) = sumTo (n + 1) (fun k => coeffs b k * delay k x n) :=
    sumTo_extend _ _ _ (by omega) (fun k hk _ => by simp [delay, show ¬ k ≤ n from by omega])
  rw [← hA, hB]
  apply sumTo_congr; intro k hk
  simp [delay, show k ≤ n from by omega]

/-- Hence the FIR filter is LTI and causal, and its unit-sample response is `b` (all proved). -/
theorem firSpec_LTI (b : List Int) : LTI (firSpec b) := by rw [firSpec_eq_conv]; exact conv_LTI _
theorem firSpec_causal (b : List Int) : Causal (firSpec b) := by rw [firSpec_eq_conv]; exact conv_causal _
theorem firSpec_impulse (b : List Int) : firSpec b impulse = coeffs b := by
  rw [firSpec_eq_conv]; exact conv_impulse _

/-- Direct-form SFG, Parhi Fig. 1.22(a). -/
def firDirectSFG (b : List Int) : SFG Int :=
  let M := b.length
  let source : List (Branch Int) := [{ src := 0, dst := 1, gain := 1, delay := 0 }]
  let delayLine := (List.range (M - 1)).map fun i =>
    ({ src := 1 + i, dst := 1 + i + 1, gain := 1, delay := 1 } : Branch Int)
  let taps := (List.range M).map fun k =>
    ({ src := 1 + k, dst := 1 + M + k, gain := coeffs b k, delay := 0 } : Branch Int)
  let adders := (List.range (M - 1)).map fun i =>
    ({ src := 1 + M + i, dst := 1 + M + i + 1, gain := 1, delay := 0 } : Branch Int)
  let sink : List (Branch Int) := [{ src := 2 * M, dst := 2 * M + 1, gain := 1, delay := 0 }]
  { numNodes := 2 * M + 2, input := 0, output := 2 * M + 1,
    branches := source ++ delayLine ++ taps ++ adders ++ sink }

/-- Transposed SFG, Parhi Fig. 1.22(b): the data-broadcast FIR structure of Fig. 1.21.
    The input now enters at the old sink, is broadcast along the (reversed) unit-gain adder chain to
    every multiplier, and the products are summed through the reversed delay line. -/
def firTransposedSFG (b : List Int) : SFG Int := (firDirectSFG b).transpose

/-! ### General proofs

Node equations of an SFG as masked sums, sums over single terms, then induction along the tap
chain: tap nodes carry delayed inputs, adder nodes carry partial sums. -/

theorem SFG.nodeSignal_input (g : SFG Int) (x : Signal Int) (f n : Nat) :
    g.nodeSignal x (f + 1) g.input n = x n := by simp [SFG.nodeSignal]

/-- Node equation with the filter over incoming branches written as a masked sum over all branches. -/
theorem SFG.nodeSignal_succ (g : SFG Int) (x : Signal Int) (f k n : Nat) (hk : k ≠ g.input) :
    g.nodeSignal x (f + 1) k n =
      (g.branches.map (fun br => if br.dst = k then br.gain * delay br.delay (g.nodeSignal x f br.src) n else 0)).sum := by
  simp only [SFG.nodeSignal, if_neg hk]
  generalize g.branches = bs
  induction bs with
  | nil => rfl
  | cons br bs ih => by_cases h : br.dst = k <;> simp_all

theorem sum_range_map (L : Nat) (F : Nat → Int) : ((List.range L).map F).sum = sumTo L F := rfl

theorem sumTo_eq_zero (L : Nat) (G : Nat → Int) (h : ∀ i, i < L → G i = 0) : sumTo L G = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [sumTo_succ, ih (fun i hi => h i (by omega)), h L (by omega)]; rfl

theorem sumTo_single (L j : Nat) (G : Nat → Int) (h : ∀ i, i < L → i ≠ j → G i = 0) :
    sumTo L G = if j < L then G j else 0 := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih =>
    rw [sumTo_succ, ih (fun i hi hij => h i (by omega) hij)]
    by_cases hj : j = L
    · subst hj; simp
    · rw [h L (by omega) (Ne.symm hj)]
      by_cases hjL : j < L
      · simp [hjL, show j < L + 1 by omega]
      · simp [hjL, show ¬ j < L + 1 by omega]

/-- Any function summed over the branches of the direct-form SFG, split by branch kind. -/
theorem firDirect_sum (b : List Int) (F : Branch Int → Int) :
    ((firDirectSFG b).branches.map F).sum =
      F ⟨0, 1, 1, 0⟩
      + sumTo (b.length - 1) (fun i => F ⟨1 + i, 1 + i + 1, 1, 1⟩)
      + sumTo b.length (fun k => F ⟨1 + k, 1 + b.length + k, coeffs b k, 0⟩)
      + sumTo (b.length - 1) (fun i => F ⟨1 + b.length + i, 1 + b.length + i + 1, 1, 0⟩)
      + F ⟨2 * b.length, 2 * b.length + 1, 1, 0⟩ := by
  simp [firDirectSFG, List.map_append, List.sum_append, List.map_map, Function.comp_def, sum_range_map]
  omega


theorem firDirect_input (b : List Int) : (firDirectSFG b).input = 0 := rfl

/-- Tap node t_k = 1 + k of the direct form carries x(n − k). -/
theorem firDirect_tap (b : List Int) (x : Signal Int) :
    ∀ k, k < b.length → ∀ f, k + 1 ≤ f → ∀ n,
      (firDirectSFG b).nodeSignal x (f + 1) (1 + k) n = delay k x n := by
  intro k
  induction k with
  | zero =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firDirect_input]; omega), firDirect_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    have hin : ∀ m, (firDirectSFG b).nodeSignal x (f' + 1) 0 m = x m := fun m => SFG.nodeSignal_input _ x f' m
    simp [hin, delay, show ¬ 2 * b.length = 0 by omega]
  | succ k ih =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firDirect_input]; omega), firDirect_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_single _ k _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    simp only [if_neg (show ¬ (1:Nat) = 1 + (k + 1) by omega), if_neg (show ¬ 2 * b.length + 1 = 1 + (k + 1) by omega),
      if_pos (show k < b.length - 1 by omega), if_pos (show 1 + k + 1 = 1 + (k + 1) by omega)]
    have := ih (by omega) f' (by omega)
    simp only [delay] at this ⊢
    by_cases h : k + 1 ≤ n
    · simp [h, show 1 ≤ n by omega, this, show k ≤ n - 1 by omega, show n - 1 - k = n - (k + 1) by omega]
    · by_cases h1 : 1 ≤ n
      · simp [h, h1, this, show ¬ k ≤ n - 1 by omega]
      · simp [h, h1]

/-- Adder node a_k = 1 + M + k of the direct form carries the partial sum Σ_{i ≤ k} b(i) x(n − i). -/
theorem firDirect_acc (b : List Int) (x : Signal Int) :
    ∀ k, k < b.length → ∀ f, k + 2 ≤ f → ∀ n,
      (firDirectSFG b).nodeSignal x (f + 1) (1 + b.length + k) n
        = sumTo (k + 1) (fun i => coeffs b i * delay i x n) := by
  intro k
  induction k with
  | zero =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firDirect_input]; omega), firDirect_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ 0 _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    have ht := firDirect_tap b x 0 hk f' (by omega)
    simp only [Nat.add_zero] at ht
    have hne : b ≠ [] := List.ne_nil_of_length_pos hk
    simp [ht, sumTo, show ¬ 2 * b.length + 1 = 1 + b.length by omega, hk, hne]
  | succ k ih =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firDirect_input]; omega), firDirect_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ (k + 1) _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ k _ (fun i hi hik => if_neg (by first | omega | simp <;> omega))]
    have ht := firDirect_tap b x (k + 1) hk f' (by omega)
    have ha := ih (by omega) f' (by omega) n
    rw [sumTo_succ (k + 1)]
    simp [ht, ha, hk, show k < b.length - 1 by omega, show ¬ (1 = 1 + b.length + (k + 1)) by omega,
      show ¬ (2 * b.length + 1 = 1 + b.length + (k + 1)) by omega,
      show 1 + b.length + k + 1 = 1 + b.length + (k + 1) by omega]
    omega

/-- Correctness of the direct form, Parhi Fig. 1.22(a): the SFG output is the FIR difference equation. -/
theorem firDirectSFG_correct (b : List Int) (hM : 0 < b.length) (x : Signal Int) :
    (firDirectSFG b).response x = firSpec b x := by
  funext n
  have hnum : (firDirectSFG b).numNodes = 2 * b.length + 1 + 1 := rfl
  have hout : (firDirectSFG b).output = 2 * b.length + 1 := rfl
  rw [SFG.response, hnum, hout, SFG.nodeSignal_succ _ _ _ _ _ (by rw [firDirect_input]; omega), firDirect_sum]
  rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
      sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
      sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
  have ha := firDirect_acc b x (b.length - 1) (by omega) (2 * b.length) (by omega) n
  rw [show 1 + b.length + (b.length - 1) = 2 * b.length by omega, show b.length - 1 + 1 = b.length by omega] at ha
  simp [ha, firSpec, show ¬ (2 * b.length = 0) by omega]

/-! ### Transposed (data-broadcast) form -/

theorem firTransposed_input (b : List Int) : (firTransposedSFG b).input = 2 * b.length + 1 := rfl

/-- Any function summed over the branches of the transposed SFG (every direct-form branch reversed). -/
theorem firTransposed_sum (b : List Int) (F : Branch Int → Int) :
    ((firTransposedSFG b).branches.map F).sum =
      F ⟨1, 0, 1, 0⟩
      + sumTo (b.length - 1) (fun i => F ⟨1 + i + 1, 1 + i, 1, 1⟩)
      + sumTo b.length (fun k => F ⟨1 + b.length + k, 1 + k, coeffs b k, 0⟩)
      + sumTo (b.length - 1) (fun i => F ⟨1 + b.length + i + 1, 1 + b.length + i, 1, 0⟩)
      + F ⟨2 * b.length + 1, 2 * b.length, 1, 0⟩ := by
  have h := firDirect_sum b (fun br => F { br with src := br.dst, dst := br.src })
  simp only [firTransposedSFG, SFG.transpose, List.map_map, Function.comp_def] at h ⊢
  exact h

theorem sumTo_succ_front (L : Nat) (f : Nat → Int) : sumTo (L + 1) f = f 0 + sumTo L (fun i => f (i + 1)) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo_succ, ih, sumTo_succ]; omega

/-- A unit delay of a weighted sum of delayed inputs adds one to every delay. -/
theorem delay_one_sumTo (L : Nat) (c : Nat → Int) (x : Signal Int) (n : Nat) :
    delay 1 (fun m => sumTo L (fun i => c i * delay i x m)) n = sumTo L (fun i => c i * delay (i + 1) x n) := by
  by_cases h : 1 ≤ n
  · simp only [delay, if_pos h]
    apply sumTo_congr; intro i _
    by_cases hi : i ≤ n - 1
    · simp [hi, show i + 1 ≤ n by omega, show n - 1 - i = n - (i + 1) by omega]
    · simp [hi, show ¬ i + 1 ≤ n by omega]
  · simp only [delay, if_neg h]
    exact (sumTo_eq_zero _ _ (fun i _ => by simp [show ¬ i + 1 ≤ n by omega])).symm

/-- Broadcast node 2M − j (the reversed adder chain) carries the input x(n). -/
theorem firTransposed_bcast (b : List Int) (x : Signal Int) :
    ∀ j, j < b.length → ∀ f, j + 1 ≤ f → ∀ n,
      (firTransposedSFG b).nodeSignal x (f + 1) (2 * b.length - j) n = x n := by
  intro j
  induction j with
  | zero =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firTransposed_input]; omega), firTransposed_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    have hin : ∀ m, (firTransposedSFG b).nodeSignal x (f' + 1) (2 * b.length + 1) m = x m :=
      fun m => SFG.nodeSignal_input _ x f' m
    simp [hin, show ¬ (0 = 2 * b.length) by omega]
  | succ j ih =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firTransposed_input]; omega), firTransposed_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ (b.length - 2 - j) _ (fun i hi hik => if_neg (by first | omega | simp <;> omega))]
    have ha := ih (by omega) f' (by omega) n
    rw [show 2 * b.length - j = 2 * b.length - (j + 1) + 1 by omega] at ha
    simp [ha, show b.length - 2 - j < b.length - 1 by omega, show ¬ (0 = 2 * b.length - (j + 1)) by omega,
      show ¬ (2 * b.length = 2 * b.length - (j + 1)) by omega,
      show 1 + b.length + (b.length - 2 - j) = 2 * b.length - (j + 1) by omega]

/-- Delay-line node t_k (k = M − 1 − j) of the transposed form carries Σ_{i ≤ j} b(k + i) x(n − i). -/
theorem firTransposed_tail (b : List Int) (x : Signal Int) :
    ∀ j, j < b.length → ∀ f, b.length + 1 + j ≤ f → ∀ n,
      (firTransposedSFG b).nodeSignal x (f + 1) (1 + (b.length - 1 - j)) n
        = sumTo (j + 1) (fun i => coeffs b (b.length - 1 - j + i) * delay i x n) := by
  intro j
  induction j with
  | zero =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firTransposed_input]; omega), firTransposed_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ (b.length - 1) _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    have hb := firTransposed_bcast b x 0 hk f' (by omega) n
    rw [show 2 * b.length - 0 = 1 + b.length + (b.length - 1) by omega] at hb
    simp [hb, sumTo, show b.length - 1 < b.length by omega, show ¬ (0 = 1 + (b.length - 1)) by omega,
      show ¬ (2 * b.length = 1 + (b.length - 1)) by omega]
  | succ j ih =>
    intro hk f hf n
    rw [SFG.nodeSignal_succ _ _ _ _ _ (by rw [firTransposed_input]; omega), firTransposed_sum]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [sumTo_single _ (b.length - 2 - j) _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_single _ (b.length - 2 - j) _ (fun i hi hik => if_neg (by first | omega | simp <;> omega)),
        sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
    have hb := firTransposed_bcast b x (j + 1) hk f' (by omega) n
    rw [show 2 * b.length - (j + 1) = 1 + b.length + (b.length - 2 - j) by omega] at hb
    have ht : ∀ m, (firTransposedSFG b).nodeSignal x (f' + 1) (1 + (b.length - 2 - j) + 1) m
        = sumTo (j + 1) (fun i => coeffs b (b.length - 1 - j + i) * delay i x m) := by
      intro m; rw [show 1 + (b.length - 2 - j) + 1 = 1 + (b.length - 1 - j) by omega]
      exact ih (by omega) f' (by omega) m
    have hfun : (firTransposedSFG b).nodeSignal x (f' + 1) (1 + (b.length - 2 - j) + 1)
        = fun m => sumTo (j + 1) (fun i => coeffs b (b.length - 1 - j + i) * delay i x m) := funext ht
    simp only [show b.length - 1 - (j + 1) = b.length - 2 - j by omega]
    rw [sumTo_succ_front (j + 1)]
    simp [hb, hfun, delay_one_sumTo, show b.length - 2 - j < b.length - 1 by omega,
      show b.length - 2 - j < b.length by omega, show ¬ (0 = 1 + (b.length - 2 - j)) by omega,
      show ¬ (2 * b.length = 1 + (b.length - 2 - j)) by omega]
    rw [Int.add_comm]; congr 1
    apply sumTo_congr; intro i _
    rw [show b.length - 2 - j + (i + 1) = b.length - 1 - j + i by omega]

/-- Correctness of the transposed (data-broadcast) form, Parhi Fig. 1.22(b) / Fig. 1.21. -/
theorem firTransposedSFG_correct (b : List Int) (hM : 0 < b.length) (x : Signal Int) :
    (firTransposedSFG b).response x = firSpec b x := by
  funext n
  have hnum : (firTransposedSFG b).numNodes = 2 * b.length + 1 + 1 := rfl
  have hout : (firTransposedSFG b).output = 0 := rfl
  rw [SFG.response, hnum, hout, SFG.nodeSignal_succ _ _ _ _ _ (by rw [firTransposed_input]; omega), firTransposed_sum]
  rw [sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
      sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega)),
      sumTo_eq_zero _ _ (fun i hi => if_neg (by first | omega | simp <;> omega))]
  have ht := firTransposed_tail b x (b.length - 1) (by omega) (2 * b.length) (by omega) n
  rw [show 1 + (b.length - 1 - (b.length - 1)) = 1 by omega, show b.length - 1 + 1 = b.length by omega,
    show b.length - 1 - (b.length - 1) = 0 by omega] at ht
  simp [ht, firSpec, show ¬ (2 * b.length = 0) by omega]

/-! ### Convolution as a signal-flow graph

Convolution with a finite-duration unit-sample response is realised by a finite SFG (both the
direct and the transposed form). Scope: `h` must be of finite duration (FIR). An infinite `h` with a
rational transfer function needs feedback loops (IIR), which the fuel-bounded `SFG.nodeSignal`
semantics does not model yet. -/

/-- The coefficient list of an FIR response truncated to its first `L` samples. -/
theorem coeffs_range_map (h : Signal Int) (L : Nat) (hfin : FiniteDuration h L) :
    coeffs ((List.range L).map h) = h := by
  funext k
  by_cases hk : k < L
  · simp [coeffs, List.getD, hk]
  · simp [coeffs, List.getD, hk, hfin k (by omega)]

/-- Every FIR convolution is the response of the direct-form SFG with coefficients b. -/
theorem conv_coeffs_eq_firDirectSFG (b : List Int) (hM : 0 < b.length) :
    conv (coeffs b) = (firDirectSFG b).response := by
  funext x; rw [firDirectSFG_correct b hM, firSpec_eq_conv]

/-- **Convolution is a signal-flow graph** (finite-duration case): for every unit-sample response `h`
    that vanishes from sample `M` on, there is an SFG whose input–output map is `x ↦ h ∗ x`,
    namely the direct form of Fig. 1.22(a) with taps h(0), …, h(M). -/
theorem conv_realizable_by_SFG (h : Signal Int) (M : Nat) (hfin : FiniteDuration h M) :
    ∃ g : SFG Int, ∀ x, g.response x = conv h x := by
  have hfin' : FiniteDuration h (M + 1) := fun k hk => hfin k (by omega)
  refine ⟨firDirectSFG ((List.range (M + 1)).map h), fun x => ?_⟩
  rw [firDirectSFG_correct _ (by simp), firSpec_eq_conv, coeffs_range_map h (M + 1) hfin']

/-- The same holds with the transposed (data-broadcast) SFG, Fig. 1.22(b). -/
theorem conv_realizable_by_transposedSFG (h : Signal Int) (M : Nat) (hfin : FiniteDuration h M) :
    ∃ g : SFG Int, ∀ x, g.response x = conv h x := by
  have hfin' : FiniteDuration h (M + 1) := fun k hk => hfin k (by omega)
  refine ⟨firTransposedSFG ((List.range (M + 1)).map h), fun x => ?_⟩
  rw [firTransposedSFG_correct _ (by simp), firSpec_eq_conv, coeffs_range_map h (M + 1) hfin']

/-! ### Machine-checked instances (`native_decide`: evaluated by the compiled Lean program) -/

/-- Parhi's 3-tap example (1.61), b = [b0, b1, b2] = [1, 2, 3]: impulse response = coefficients. -/
example : ((firDirectSFG [1, 2, 3]).response impulse).take 5 = [1, 2, 3, 0, 0] := by native_decide
example : ((firTransposedSFG [1, 2, 3]).response impulse).take 5 = [1, 2, 3, 0, 0] := by native_decide

/-- Direct form, transposed form and difference equation agree on a ramp input. -/
example : ((firDirectSFG [1, -2, 3, 4]).response (fun n => (n : Int))).take 12
    = (firSpec [1, -2, 3, 4] (fun n => (n : Int))).take 12 := by native_decide
example : ((firTransposedSFG [1, -2, 3, 4]).response (fun n => (n : Int))).take 12
    = (firSpec [1, -2, 3, 4] (fun n => (n : Int))).take 12 := by native_decide

/-- Hardware cost read off the SFG (and kept by transposition, proved in general in SFG.lean):
    M − 1 registers and M multipliers. -/
example : (firDirectSFG [5, 6, 7, 8]).delayCount = 3 := by native_decide
example : (firDirectSFG [5, 6, 7, 8]).multiplierCount (· == 1) = 4 := by native_decide
example : (firTransposedSFG [5, 6, 7, 8]).delayCount = 3 := by
  rw [firTransposedSFG, SFG.delayCount_transpose]; native_decide

/-! ### Structural cost, proved for every M (Parhi §1.4 p. 31: an iteration of the 3-tap filter
does 3 multiplications and 2 additions; Fig. 1.20 has 2 delays) -/

/-- Direct form: M − 1 delay elements, for every M. -/
theorem firDirect_delayCount (b : List Int) : (firDirectSFG b).delayCount = b.length - 1 := by
  have hc : ∀ (c L : Nat), ((List.range L).map (fun _ => c)).sum = c * L := by
    intro c L; induction L with
    | zero => simp
    | succ L ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.mul_succ]
  simp [SFG.delayCount, firDirectSFG, List.map_append, List.sum_append, List.map_map, Function.comp_def, hc]
/-- Transposed form: also M − 1 delay elements (transposition keeps delays). -/
theorem firTransposed_delayCount (b : List Int) : (firTransposedSFG b).delayCount = b.length - 1 := by
  rw [firTransposedSFG, SFG.delayCount_transpose, firDirect_delayCount]

/-- Book cross-check (§1.4, Fig. 1.20): the 3-tap filter needs 2 adders and 3 multipliers, in both forms. -/
example : (firDirectSFG [5, 6, 7]).adderCount = 2 := by native_decide
example : (firTransposedSFG [5, 6, 7]).adderCount = 2 := by native_decide
example : (firDirectSFG [5, 6, 7]).multiplierCount (· == 1) = 3 := by native_decide
example : (firTransposedSFG [5, 6, 7]).multiplierCount (· == 1) = 3 := by native_decide
example : (firDirectSFG [1, 2, 3, 4, 5, 6, 7, 8]).adderCount = 7 := by native_decide

/-- In the transposed form the input node feeds exactly one branch (into the broadcast chain) and the
    output node is fed by exactly one branch (from the end of the delay line). -/
example : ((firTransposedSFG [1, 2, 3]).branches.filter (·.src == 7)).length = 1 := by native_decide
example : ((firTransposedSFG [1, 2, 3]).branches.filter (·.dst == 0)).length = 1 := by native_decide

end DSP
