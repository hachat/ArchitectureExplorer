/-
  Part 28: every causal LTI system is a convolution; cascades of ANY causal LTI systems commute, IIR included.

  Before this file, reordering cascaded stages was proved for convolutions (`conv_cascade_comm`, Commute.lean) and for
  SFGs through their FIR response (`SFG.cascade_comm`); the IIR case (recursive SFGs, `iirResponse`) was open in the
  catalogue. Parhi uses the commutation for any LTI stages (e.g. moving the non-recursive part of a look-ahead
  filter, §10.2, and reordering cascaded sections). Here:

  * `lti_eq_conv`: a system that is linear, time-invariant and causal IS convolution with its impulse response
    S δ (no finiteness needed: causality makes every output a finite sum).
  * `lti_cascade_comm`: any two causal LTI systems commute in a cascade.
  * `SFG.iirResponse_linear`, `iirResponse_timeInvariant`, `iirResponse_causal`: the response of every causal SFG
    (loops allowed, `SFG.Causal`) is causal LTI (via `sol_unique`).
  * `SFG.iir_cascade_comm`: so two recursive SFGs commute in a cascade, and either commutes with any other causal
    LTI block (a convolution, a delay, a gain, another SFG).
-/
import DspKb.Commute
import DspKb.IIR

set_option linter.unusedSectionVars false

namespace DSP

/-! ### Causal LTI = convolution -/

/-- Partial impulse expansion: Σ_{k<m} x(k)·δ(j − k). -/
private def impSum (x : Signal Int) (m : Nat) : Signal Int := fun j => sumTo m (fun k => x k * delay k impulse j)

private theorem delay_impulse (k j : Nat) : delay k (impulse (α := Int)) j = if k = j then 1 else 0 := by
  simp only [delay, impulse]
  by_cases h : k ≤ j
  · rw [if_pos h]; by_cases hk : k = j
    · subst hk; simp
    · rw [if_neg (by omega), if_neg hk]
  · rw [if_neg h, if_neg (by omega)]

private theorem impSum_agree (x : Signal Int) (n j : Nat) (hj : j ≤ n) : impSum x (n + 1) j = x j := by
  simp only [impSum, delay_impulse]
  rw [sumTo_single (n + 1) j _ (fun k _ hk => by simp [hk])]
  simp [show j < n + 1 by omega]

theorem Linear.zero {S : System Int} (hL : Linear S) : S zeroSig = zeroSig := by
  have e : (zeroSig : Signal Int) = gain 0 zeroSig := by funext n; simp [gain, zeroSig]
  rw [e, hL.2]; funext n; simp [gain]

/-- **Every causal LTI system is a convolution** with its impulse response h = S δ. -/
theorem lti_eq_conv (S : System Int) (hL : Linear S) (hT : TimeInvariant S) (hC : Causal S) :
    S = conv (S impulse) := by
  have hsum : ∀ (x : Signal Int) m, S (impSum x m) = fun j => sumTo m (fun k => x k * delay k (S impulse) j) := by
    intro x m
    induction m with
    | zero =>
      have : impSum x 0 = zeroSig := by funext j; rfl
      rw [this, hL.zero]; funext j; rfl
    | succ m ih =>
      have e : impSum x (m + 1) = adder (impSum x m) (gain (x m) (delay m impulse)) := by
        funext j; simp only [impSum, adder, gain, sumTo_succ]
      rw [e, hL.1, hL.2, hT, ih]
      funext j; simp only [adder, gain, sumTo_succ]
  funext x n
  rw [hC x (impSum x (n + 1)) n (fun m hm => (impSum_agree x n m hm).symm), hsum]
  simp only [conv]
  rw [sumTo_reflect]
  apply sumTo_congr
  intro k hk
  simp only [delay, show n + 1 - 1 - k = n - k by omega]
  rw [if_pos (by omega), show n - (n - k) = k by omega]
  exact Int.mul_comm _ _

/-- **Cascades of causal LTI systems commute**, whatever their realization (FIR, IIR, any graph). -/
theorem lti_cascade_comm (S T : System Int) (hS : Linear S ∧ TimeInvariant S ∧ Causal S)
    (hT : Linear T ∧ TimeInvariant T ∧ Causal T) (x : Signal Int) : S (T x) = T (S x) := by
  rw [lti_eq_conv S hS.1 hS.2.1 hS.2.2, lti_eq_conv T hT.1 hT.2.1 hT.2.2, conv_cascade_comm]

/-! ### The response of every causal SFG (IIR included) is causal LTI -/

namespace SFG

private theorem lsum_branch_add (g : SFG Int) (v : Nat) (s t : Nat → Signal Int) (n : Nat) :
    (g.branches.map (fun b => if b.dst = v then b.gain * delay b.delay (fun m => s b.src m + t b.src m) n else 0)).sum =
      (g.branches.map (fun b => if b.dst = v then b.gain * delay b.delay (s b.src) n else 0)).sum +
      (g.branches.map (fun b => if b.dst = v then b.gain * delay b.delay (t b.src) n else 0)).sum := by
  rw [← lsum_add]; apply lsum_congr; intro b _
  by_cases hd : b.dst = v
  · simp only [hd, if_true, delay]; split <;> simp [Int.mul_add]
  · simp [hd]

theorem iirResponse_linear (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) : Linear g.iirResponse := by
  constructor
  · intro x y
    have hs : g.IsSol (adder x y) (fun v m => g.iirSig x v m + g.iirSig y v m) := by
      constructor
      · intro n; simp [iirSig_input g rank hc, adder]
      · intro v hv n
        dsimp only
        rw [iirSig_eq g rank hc x v n hv, iirSig_eq g rank hc y v n hv, lsum_branch_add]
    have := sol_unique g rank hc _ _ hs
    funext n; simp only [iirResponse, adder]; rw [← this]
  · intro c x
    have hs : g.IsSol (gain c x) (fun v m => c * g.iirSig x v m) := by
      constructor
      · intro n; simp [iirSig_input g rank hc, gain]
      · intro v hv n
        dsimp only
        rw [iirSig_eq g rank hc x v n hv, lsum_mul]
        apply lsum_congr; intro b _
        by_cases hd : b.dst = v
        · simp only [hd, if_true, delay]; split
          · rw [← Int.mul_assoc, Int.mul_comm c b.gain, Int.mul_assoc]
          · simp
        · simp [hd]
    have := sol_unique g rank hc _ _ hs
    funext n; simp only [iirResponse, gain]; rw [← this]

theorem iirResponse_timeInvariant (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) :
    TimeInvariant g.iirResponse := by
  intro d x
  have hs : g.IsSol (delay d x) (fun v => delay d (g.iirSig x v)) := by
    constructor
    · intro n; simp only [delay]; split
      · rw [iirSig_input g rank hc]
      · rfl
    · intro v hv n
      dsimp only
      have e : g.iirSig x v = fun m =>
          (g.branches.map (fun b => if b.dst = v then b.gain * delay b.delay (g.iirSig x b.src) m else 0)).sum :=
        funext fun m => iirSig_eq g rank hc x v m hv
      rw [e, delay_lsum]
      apply lsum_congr; intro b _
      by_cases hd : b.dst = v
      · simp only [hd, if_true]
        rw [show (fun m => b.gain * delay b.delay (g.iirSig x b.src) m) =
            fun m => if True then b.gain * delay b.delay (g.iirSig x b.src) m else 0 by simp,
          delay_ite_mul]
        simp only [if_true, delay_delay, Nat.add_comm]
      · simp [hd]
  have := sol_unique g rank hc _ _ hs
  funext n; simp only [iirResponse]; rw [← this]; rfl

/-- The unrolled signal at time m only reads inputs up to time m. -/
private theorem nodeSignal_causal (g : SFG Int) (x y : Signal Int) (n : Nat) (hxy : ∀ m, m ≤ n → x m = y m) :
    ∀ fuel v m, m ≤ n → g.nodeSignal x fuel v m = g.nodeSignal y fuel v m := by
  intro fuel
  induction fuel with
  | zero => intro v m _; rfl
  | succ f ih =>
    intro v m hm
    simp only [nodeSignal]
    split
    · exact hxy m hm
    · congr 1; apply List.map_congr_left; intro b _
      simp only [delay]; split
      · rw [ih b.src (m - b.delay) (by omega)]
      · rfl

theorem iirResponse_causal (g : SFG Int) : DSP.Causal g.iirResponse := by
  intro x y n hxy
  simp only [iirResponse, iirSig]
  exact nodeSignal_causal g x y n hxy _ _ n (Nat.le_refl n)

/-- **Recursive SFGs commute in a cascade**: for causal SFGs g₁, g₂ (loops allowed), g₁ then g₂ computes the same
    as g₂ then g₁. -/
theorem iir_cascade_comm (g₁ g₂ : SFG Int) (r₁ r₂ : Nat → Nat) (h₁ : g₁.Causal r₁) (h₂ : g₂.Causal r₂)
    (x : Signal Int) : g₂.iirResponse (g₁.iirResponse x) = g₁.iirResponse (g₂.iirResponse x) :=
  lti_cascade_comm _ _ ⟨iirResponse_linear g₂ r₂ h₂, iirResponse_timeInvariant g₂ r₂ h₂, iirResponse_causal g₂⟩
    ⟨iirResponse_linear g₁ r₁ h₁, iirResponse_timeInvariant g₁ r₁ h₁, iirResponse_causal g₁⟩ x

/-- … and a recursive SFG is the convolution with its (infinite) impulse response. -/
theorem iirResponse_eq_conv (g : SFG Int) (rank : Nat → Nat) (hc : g.Causal rank) :
    g.iirResponse = conv (g.iirResponse impulse) :=
  lti_eq_conv _ (iirResponse_linear g rank hc) (iirResponse_timeInvariant g rank hc) (iirResponse_causal g)

end SFG
end DSP
