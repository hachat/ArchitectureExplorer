/-
  Part 24: rewrite rules for design-space exploration (e-graph saturation, OpenEvolve mutations).

  A small term language over systems `System Int` (Signal → Signal):

    Id | Gain c | Delay d | Conv h | Down M | Up L | Seq a b | Par a b

  `Seq a b` is "a, then b" in signal-flow order (`b ∘ a`), `Par a b` feeds the same input to a and b and adds the
  outputs (`DSP.parallel`). Every rewrite rule exported at /api/rules is one equation `lhs = rhs` between such
  terms, proved here for ALL arguments, under the stated side conditions only. The side conditions are themselves
  decided syntactically by closure rules that are proved here too (`Linear` / `TimeInvariant` of each constructor,
  preserved by `Seq` and `Par`).

  Rules on other sorts reuse existing theorems: SFG transposition (`SFG.transpose_transpose`,
  `SFG.transpose_response`), fast FIR decomposition (`FastFIR.ffa_correct_signal`, `FastFIR.nested_correct`),
  node split (`GDFG.split_sol`), and the global graph operators (cutset pipelining, unfolding, L-parallel).
-/
import DspKb.Primitives
import DspKb.Convolution
import DspKb.Multirate
import DspKb.Commute

namespace DSP
namespace Rewrite

/-- `a` then `b` (signal-flow order). -/
def Seq (a b : System Int) : System Int := fun x => b (a x)
/-- Same input to both branches, outputs added. -/
def Par (a b : System Int) : System Int := DSP.parallel a b
def Id : System Int := fun x => x
def Gain (c : Int) : System Int := gain c
def Delay (d : Nat) : System Int := delay d
def Conv (h : Signal Int) : System Int := conv h
def Down (M : Nat) : System Int := decimate M
def Up (L : Nat) : System Int := expand L

/-! ### Structural rules (always valid) -/

theorem seq_assoc (a b c : System Int) : Seq (Seq a b) c = Seq a (Seq b c) := rfl
theorem seq_id_left (a : System Int) : Seq Id a = a := rfl
theorem seq_id_right (a : System Int) : Seq a Id = a := rfl
theorem par_comm (a b : System Int) : Par a b = Par b a := by
  funext x; exact adder_comm _ _
theorem par_assoc (a b c : System Int) : Par (Par a b) c = Par a (Par b c) := by
  funext x; exact adder_assoc _ _ _
/-- Fan-out: anything before a Par may be duplicated into both branches (or shared back). -/
theorem seq_par_left (a b c : System Int) : Seq a (Par b c) = Par (Seq a b) (Seq a c) := rfl
/-- A branch added to itself is a doubling. -/
theorem par_self (a : System Int) : Par a a = Seq a (Gain 2) := by
  funext x n; simp only [Par, DSP.parallel, adder, Seq, Gain, gain]; omega

/-! ### Gains and delays -/

theorem delay_zero : Delay 0 = Id := by
  funext x n; simp [Delay, delay, Id]
theorem delay_delay (a b : Nat) : Seq (Delay a) (Delay b) = Delay (a + b) := by
  funext x; simp only [Seq, Delay]; rw [DSP.delay_delay, Nat.add_comm]
theorem gain_one : Gain 1 = Id := by
  funext x n; simp [Gain, gain, Id]
theorem gain_gain (a b : Int) : Seq (Gain a) (Gain b) = Gain (b * a) := by
  funext x; exact DSP.gain_gain b a x
theorem gain_par (a b : Int) : Par (Gain a) (Gain b) = Gain (a + b) := by
  funext x n; simp only [Par, DSP.parallel, adder, Gain, gain]; exact (Int.add_mul a b (x n)).symm
theorem gain_delay (c : Int) (d : Nat) : Seq (Gain c) (Delay d) = Seq (Delay d) (Gain c) := by
  funext x; exact (gain_delay_comm c d x).symm

/-! ### Rules guarded by linearity / time invariance -/

/-- Retiming a delay through any time-invariant block. -/
theorem ti_delay (S : System Int) (hS : TimeInvariant S) (d : Nat) :
    Seq (Delay d) S = Seq S (Delay d) := by
  funext x; exact hS d x
/-- A gain moves through any linear block. -/
theorem linear_gain (S : System Int) (hS : Linear S) (c : Int) :
    Seq (Gain c) S = Seq S (Gain c) := by
  funext x; exact hS.2 c x
/-- Distributivity: a linear block after an adder is duplicated into both branches (or factored out). -/
theorem par_seq_right (a b C : System Int) (hC : Linear C) : Seq (Par a b) C = Par (Seq a C) (Seq b C) := by
  funext x; exact hC.1 (a x) (b x)

/-! ### Convolution (LTI blocks given by impulse response) -/

theorem conv_seq_comm (h g : Signal Int) : Seq (Conv h) (Conv g) = Seq (Conv g) (Conv h) := by
  funext x; exact (conv_cascade_comm g h x)
theorem conv_impulse : Conv impulse = Id := by
  funext x; exact conv_delta_left x
theorem conv_delay (d : Nat) (h : Signal Int) : Conv (delay d h) = Seq (Conv h) (Delay d) := by
  funext x; exact conv_delay_left d h x

/-! ### Multirate (noble identities and friends) -/

theorem noble_down (M d : Nat) (hM : 0 < M) : Seq (Delay (M * d)) (Down M) = Seq (Down M) (Delay d) := by
  funext x; exact decimate_delay M d hM x

theorem noble_up (L d : Nat) (hL : 0 < L) : Seq (Delay d) (Up L) = Seq (Up L) (Delay (L * d)) := by
  funext x n
  simp only [Seq, Delay, Up, expand, delay]
  by_cases h1 : L * d ≤ n
  · have hm : (n - L * d) % L = n % L := by
      exact Nat.sub_mul_mod h1
    have hdv : (n - L * d) / L = n / L - d := by
      exact Nat.sub_mul_div n L d
    have hle : d ≤ n / L := (Nat.le_div_iff_mul_le hL).2 (by rw [Nat.mul_comm]; exact h1)
    simp [h1, hm, hdv, hle]
  · by_cases h2 : n % L = 0
    · have hlt : ¬ d ≤ n / L := by
        intro hd
        have := (Nat.le_div_iff_mul_le hL).1 hd
        rw [Nat.mul_comm] at this; exact h1 this
      simp [h1, h2, hlt]
    · simp [h1, h2]

theorem down_down (M N : Nat) : Seq (Down M) (Down N) = Down (M * N) := by
  funext x n; simp only [Seq, Down, decimate]; rw [Nat.mul_assoc]

theorem up_up (L K : Nat) (hL : 0 < L) (hK : 0 < K) : Seq (Up L) (Up K) = Up (L * K) := by
  funext x n
  simp only [Seq, Up, expand]
  have hLK : 0 < L * K := Nat.mul_pos hL hK
  by_cases hk : n % K = 0
  · have hn : n = K * (n / K) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)).symm
    have e1 : n / (L * K) = n / K / L := by rw [Nat.mul_comm L K, Nat.div_div_eq_div_mul]
    by_cases hl : n / K % L = 0
    · have : n % (L * K) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        have h3 : L ∣ n / K := Nat.dvd_of_mod_eq_zero hl
        obtain ⟨q, hq⟩ := h3
        exact ⟨q, by rw [hn, hq]; rw [Nat.mul_comm L K, Nat.mul_assoc]⟩
      simp [hk, hl, this, e1]
    · have : n % (L * K) ≠ 0 := by
        intro h0
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
        apply hl
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨q, ?_⟩
        rw [hq, Nat.mul_comm L K, Nat.mul_assoc, Nat.mul_div_cancel_left _ hK]
      simp [hk, hl, this]
  · have : n % (L * K) ≠ 0 := by
      intro h0
      apply hk
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨L * q, by rw [hq, Nat.mul_comm L K, Nat.mul_assoc]⟩
    simp [hk, this]

theorem up_down (L : Nat) (hL : 0 < L) : Seq (Up L) (Down L) = Id := by
  funext x n
  simp [Seq, Up, Down, Id, expand, decimate, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hL]

/-! ### Guard closure rules: how `Linear` / `TimeInvariant` are decided on terms -/

theorem id_LTI : LTI Id := ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem gain_LTI (c : Int) : LTI (Gain c) := ⟨gain_linear c, gain_timeInvariant c⟩
theorem delay_LTI (d : Nat) : LTI (Delay d) := ⟨delay_linear d, delay_timeInvariant d⟩
theorem conv_LTI' (h : Signal Int) : LTI (Conv h) := conv_LTI h
theorem down_linear (M : Nat) : Linear (Down M) := decimate_linear M
theorem up_linear (L : Nat) : Linear (Up L) := expand_linear L
theorem seq_linear {a b : System Int} (ha : Linear a) (hb : Linear b) : Linear (Seq a b) := Linear.comp hb ha
theorem seq_ti {a b : System Int} (ha : TimeInvariant a) (hb : TimeInvariant b) : TimeInvariant (Seq a b) :=
  TimeInvariant.comp hb ha
theorem par_linear {a b : System Int} (ha : Linear a) (hb : Linear b) : Linear (Par a b) := Linear.parallel ha hb
theorem par_ti {a b : System Int} (ha : TimeInvariant a) (hb : TimeInvariant b) : TimeInvariant (Par a b) :=
  TimeInvariant.parallel ha hb

/-! ### Why the guards matter (counterexamples) -/

/-- Down is not time invariant, so a delay may NOT be moved through it freely (only M·d through, as d). -/
theorem down_delay_not_comm : Seq (Delay 1) (Down 2) ≠ Seq (Down 2) (Delay 1) := by
  intro h
  have := congrFun (congrFun h (fun n => (n : Int))) 2
  simp [Seq, Delay, Down, delay, decimate] at this

end Rewrite
end DSP
