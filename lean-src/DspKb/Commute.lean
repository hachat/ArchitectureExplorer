/-
  Part 9: in what sense SFG transposition is "commutative".

  1. Transposition commutes with taking the response (the semantics): response ∘ transpose = response
     (`SFG.transpose_same_system`, Transpose.lean). The square graph ↦ transposed graph ↦ system
     commutes.
  2. It is a symmetric relation: if h is the transpose of g then g is the transpose of h
     (`transpose_transpose`), and both realize the same algorithm (`TransposePair`).
  3. Cascades commute: every SFG (source input) computes a convolution with its impulse response
     (`response_eq_conv`), and convolution systems commute (`conv_cascade_comm`). So the order of two
     SFGs in a cascade does not matter, and the transpose of a cascade G1 → G2, which is G2ᵀ → G1ᵀ
     (reversing a cascade reverses the order of its stages), realizes the same system
     (`transpose_cascade`).

  The FIR forms are one instance of all three.
-/
import DspKb.Transpose

namespace DSP

/-! ### Sums over a triangle and reflection -/

theorem sumTo_reflect (L : Nat) (f : Nat → Int) : sumTo L f = sumTo L (fun k => f (L - 1 - k)) := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih =>
    rw [sumTo_succ_front, sumTo_succ, ih (fun k => f (k + 1))]
    have : sumTo L (fun k => f (L - 1 - k + 1)) = sumTo L (fun k => f (L + 1 - 1 - k)) :=
      sumTo_congr _ _ _ (fun k hk => by congr 1; omega)
    rw [this, show L + 1 - 1 - L = 0 by omega, Int.add_comm]

theorem sumTo_eq_lsum (L : Nat) (f : Nat → Int) : sumTo L f = ((List.range L).map f).sum := rfl

/-- Sum over the triangle k + j ≤ n can be taken in either order. -/
theorem sumTo_triangle (n : Nat) (F : Nat → Nat → Int) :
    sumTo (n + 1) (fun k => sumTo (n - k + 1) (fun j => F k j)) =
      sumTo (n + 1) (fun j => sumTo (n - j + 1) (fun k => F k j)) := by
  have sq : ∀ (G : Nat → Nat → Int), sumTo (n + 1) (fun k => sumTo (n - k + 1) (fun j => G k j)) =
      sumTo (n + 1) (fun k => sumTo (n + 1) (fun j => if k + j ≤ n then G k j else 0)) := by
    intro G
    apply sumTo_congr; intro k hk
    rw [sumTo_extend (n - k + 1) (n + 1) _ (by omega) (fun j h1 _ => by simp; omega)]
    apply sumTo_congr; intro j hj
    simp; intro h; omega
  rw [sq F, sq (fun j k => F k j)]
  simp only [sumTo_eq_lsum]
  rw [lsum_swap]
  apply lsum_congr; intro j _
  apply lsum_congr; intro k _
  rw [Nat.add_comm k j]

/-! ### Convolution: commutative in its two arguments, and cascades commute -/

/-- h ∗ x = x ∗ h. -/
theorem conv_comm (h x : Signal Int) : conv h x = conv x h := by
  funext n
  simp only [conv]
  rw [sumTo_reflect]
  apply sumTo_congr; intro k hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, Int.mul_comm]

/-- Two convolution systems in cascade commute: h₁ ∗ (h₂ ∗ x) = h₂ ∗ (h₁ ∗ x). -/
theorem conv_cascade_comm (h₁ h₂ x : Signal Int) : conv h₁ (conv h₂ x) = conv h₂ (conv h₁ x) := by
  funext n
  simp only [conv]
  have e : ∀ (a b : Signal Int), sumTo (n + 1) (fun k => a k * sumTo (n - k + 1) (fun j => b j * x (n - k - j)))
      = sumTo (n + 1) (fun k => sumTo (n - k + 1) (fun j => a k * b j * x (n - k - j))) := by
    intro a b
    apply sumTo_congr; intro k _
    rw [← sumTo_mul]
    apply sumTo_congr; intro j _
    rw [Int.mul_assoc]
  rw [e h₁ h₂, e h₂ h₁, sumTo_triangle]
  apply sumTo_congr; intro j _
  apply sumTo_congr; intro k _
  rw [Int.mul_comm (h₁ k) (h₂ j), show n - j - k = n - k - j by omega]

theorem conv_delta_left (x : Signal Int) : conv impulse x = x := by
  rw [conv_comm, conv_impulse]

theorem conv_delay_left (d : Nat) (h x : Signal Int) : conv (delay d h) x = delay d (conv h x) := by
  rw [conv_comm, conv_timeInvariant x d h, conv_comm]

theorem conv_lsum_left {β : Type} (L : List β) (H : β → Signal Int) (x : Signal Int) (n : Nat) :
    conv (fun m => (L.map (fun b => H b m)).sum) x n = (L.map (fun b => conv (H b) x n)).sum := by
  simp only [conv, sumTo_eq_lsum]
  have : ∀ k, (L.map (fun b => H b k)).sum * x (n - k) = (L.map (fun b => H b k * x (n - k))).sum := by
    intro k; rw [Int.mul_comm, lsum_mul]; apply lsum_congr; intro b _; rw [Int.mul_comm]
  simp only [this]
  rw [lsum_swap]

theorem conv_ite_mul_left (P : Prop) [Decidable P] (c : Int) (h x : Signal Int) (n : Nat) :
    conv (fun m => if P then c * h m else 0) x n = if P then c * conv h x n else 0 := by
  by_cases hP : P
  · simp only [hP, if_true, conv]; rw [← sumTo_mul]; apply sumTo_congr; intro k _; rw [Int.mul_assoc]
  · simp only [hP, if_false, conv]; apply sumTo_eq_zero; intro k _; simp

theorem conv_ite_left (P : Prop) [Decidable P] (h x : Signal Int) (n : Nat) :
    conv (fun m => if P then h m else 0) x n = if P then conv h x n else 0 := by
  by_cases hP : P
  · simp [hP]
  · simp only [hP, if_false, conv]; apply sumTo_eq_zero; intro k _; simp

namespace SFG

/-- Every walk sum is a convolution of the input with the walk sum of the impulse. -/
theorem walkSum_eq_conv (bs : List (Branch Int)) (s : Nat) (x : Signal Int) (m : Nat) :
    ∀ k, walkSum bs s x m k = conv (walkSum bs s impulse m k) x := by
  induction m with
  | zero =>
    intro k; funext n
    show (if k = s then x n else 0) = conv (fun n => if k = s then impulse n else 0) x n
    rw [conv_ite_left, conv_delta_left]
  | succ m ih =>
    intro k; funext n
    show (bs.map (fun b => if b.dst = k then b.gain * delay b.delay (walkSum bs s x m b.src) n else 0)).sum =
      conv (fun n' => (bs.map (fun b => if b.dst = k then b.gain * delay b.delay (walkSum bs s impulse m b.src) n' else 0)).sum) x n
    rw [conv_lsum_left]
    apply lsum_congr; intro b _
    rw [conv_ite_mul_left (b.dst = k) b.gain (delay b.delay (walkSum bs s impulse m b.src)), conv_delay_left, ← ih]

/-- **Every SFG is a convolution system.** If no branch enters the input node, the SFG computes the
    convolution of the input with its own impulse response: response g x = (response g δ) ∗ x. -/
theorem response_eq_conv (g : SFG Int) (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (x : Signal Int) :
    g.response x = conv (g.response impulse) x := by
  funext n
  have r : ∀ y n', g.response y n' = sumTo g.numNodes (fun m => walkSum g.branches g.input y m g.output n') :=
    fun y n' => nodeSignal_eq_walks g hsrc y _ _ _
  rw [r x n]
  have : (fun n' => g.response impulse n') = fun n' =>
      ((List.range g.numNodes).map (fun m => walkSum g.branches g.input impulse m g.output n')).sum := by
    funext n'; rw [r]; rfl
  show _ = conv (fun n' => g.response impulse n') x n
  rw [this, conv_lsum_left, sumTo_eq_lsum]
  apply lsum_congr; intro m _
  rw [walkSum_eq_conv]

/-- **Cascades of SFGs commute**: G₁ after G₂ computes the same as G₂ after G₁. -/
theorem cascade_comm (g₁ g₂ : SFG Int)
    (h₁ : ∀ b ∈ g₁.branches, b.dst ≠ g₁.input) (h₂ : ∀ b ∈ g₂.branches, b.dst ≠ g₂.input) (x : Signal Int) :
    g₁.response (g₂.response x) = g₂.response (g₁.response x) := by
  rw [response_eq_conv g₁ h₁ (g₂.response x), response_eq_conv g₂ h₂ (g₁.response x),
      response_eq_conv g₂ h₂ x, response_eq_conv g₁ h₁ x, conv_cascade_comm]

/-- **Transpose of a cascade.** Reversing the cascade x → G₁ → G₂ → y gives x → G₂ᵀ → G₁ᵀ → y
    (stages in reverse order, each transposed). It computes the same as the original cascade. -/
theorem transpose_cascade (g₁ g₂ : SFG Int)
    (hs₁ : ∀ b ∈ g₁.branches, b.dst ≠ g₁.input) (hk₁ : ∀ b ∈ g₁.branches, b.src ≠ g₁.output)
    (hs₂ : ∀ b ∈ g₂.branches, b.dst ≠ g₂.input) (hk₂ : ∀ b ∈ g₂.branches, b.src ≠ g₂.output)
    (x : Signal Int) :
    g₁.transpose.response (g₂.transpose.response x) = g₂.response (g₁.response x) := by
  rw [transpose_response g₁ hs₁ hk₁, transpose_response g₂ hs₂ hk₂, cascade_comm g₁ g₂ hs₁ hs₂]

/-! ### Transposition as a symmetric relation -/

/-- `g` and `h` are transposes of each other. -/
def TransposePair (g h : SFG Int) : Prop := h = g.transpose

/-- The relation is symmetric, because transposition is an involution. -/
theorem TransposePair.symm {g h : SFG Int} (p : TransposePair g h) : TransposePair h g := by
  unfold TransposePair at *; subst p; exact (transpose_transpose g).symm

/-- Two transposes of each other realize the same algorithm (when the input is a source and the
    output a sink). FIR direct/transposed form is one such pair. -/
theorem TransposePair.same_response {g h : SFG Int} (p : TransposePair g h)
    (hsrc : ∀ b ∈ g.branches, b.dst ≠ g.input) (hsink : ∀ b ∈ g.branches, b.src ≠ g.output) :
    h.response = g.response := by
  unfold TransposePair at p; subst p; exact transpose_same_system g hsrc hsink

end SFG

/-- The FIR direct and transposed forms are a transpose pair. -/
theorem fir_transposePair (b : List Int) : SFG.TransposePair (firDirectSFG b) (firTransposedSFG b) := rfl

end DSP
