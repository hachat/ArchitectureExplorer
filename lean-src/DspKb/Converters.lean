/-
  Part 18: the serial/parallel converters with their switches (Fig. 3.11–3.13, printed p. 72–73 [89–90]),
  and the communication (I/O) bound (Fig. 3.14, p. 71–73 [88–90]).

  Switches. In Fig. 3.12 and 3.13 every switch is labelled T (it closes once per block clock T, while samples
  arrive every T/4) and the L switches of a converter are joined by one dashed control line marked 4k + 3
  (serial-to-parallel) or 4k (parallel-to-serial): they close together. The book's text does not name them;
  here a *toggle switch* is a switch closed at the sample instants n ≡ φ (mod L) (`ToggleSwitch`), and a
  *switch group* is a set of switches with one control (same L and φ), so they sample in the same instant.
  * Serial-to-parallel (Fig. 3.12): a delay line x(n), x(n−1), …, x(n−L+1) at the sample rate, read by a switch
    group closing at n = Lk + L − 1: line i gets x(Lk + i) (`s2pSwitch_eq`).
  * Parallel-to-serial (Fig. 3.13): a switch group closing at n = Lk loads y(Lk), …, y(Lk + L − 1) into a shift
    register clocked at the sample rate; it emits y(Lk + i) at n = Lk + i (`p2sSwitch_eq`).
  * Fig. 3.11 end to end: block k is complete only at n = Lk + L − 1, after the output converter has started it
    at n = Lk, so one block delay is needed: the whole system is the SISO system delayed by L samples
    (`complete_system`).

  Communication bound. Book, p. 71: "there is a fundamental limit to pipelining imposed by the input/output
  (I/O) bottlenecks. … If, for example, output-pad delay plus input-pad delay and the wire delay between the two
  chips is 8 nsec then T_clk has to be greater than or equal to 8 nsec. If the critical path computation time is
  less than 8 nsec, then the I/O bound dominates and this system is communication bounded. … pipelining can be
  used only to the extent such that the critical path computation time is limited by the communication or I/O
  bound, and once this has been reached, pipelining can no longer increase the speed. At this point, pipelining
  can be combined with parallel processing to further increase the speed".
-/
import DspKb.Block
import DspKb.FineGrain

namespace DSP

/-! ### Toggle switches and switch groups -/

/-- A toggle switch with period L and phase φ: it passes x(n) at the instants n = L·k + φ, one per block clock. -/
def ToggleSwitch (L φ : Nat) (x : Signal Int) : Signal Int := fun k => x (L * k + φ)

/-- A switch group: L switches with one control line (period L, phase φ), switch i reading tap i. -/
def switchGroup (L φ : Nat) (taps : Nat → Signal Int) (i : Nat) : Signal Int := ToggleSwitch L φ (taps i)

/-- Serial-to-parallel converter of Fig. 3.12: delay line taps x(n − j) read by a group closing at n = Lk + L − 1;
    output line i is tap L − 1 − i. -/
def s2pSwitch (L : Nat) (x : Signal Int) (i : Nat) : Signal Int :=
  switchGroup L (L - 1) (fun j => delay j x) (L - 1 - i)

theorem s2pSwitch_eq (L : Nat) (x : Signal Int) (i : Nat) (hi : i < L) : s2pSwitch L x i = toBlocks L x i := by
  funext k
  simp only [s2pSwitch, switchGroup, ToggleSwitch, delay, toBlocks]
  have h : L - 1 - i ≤ L * k + (L - 1) := by omega
  simp only [h, if_true]
  congr 1; omega

/-- The switch closes at instant L·k + L − 1, the last sample of block k: the converter's latency is L − 1 samples
    for line 0 and 0 for line L − 1. -/
theorem s2pSwitch_instant (L k : Nat) (hL : 0 < L) : (L * k + (L - 1)) / L = k ∧ (L * k + (L - 1)) % L = L - 1 := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Parallel-to-serial converter of Fig. 3.13: shift-register stage p after sample instant n. At n = Lk the switch
    group loads stage p with y(Lk + p + 1); otherwise each stage takes the next one (a 0 enters at the end). -/
def p2sReg (L : Nat) (Y : Nat → Signal Int) : Nat → Nat → Int
  | 0, p => if p + 1 < L then Y (p + 1) 0 else 0
  | n + 1, p => if (n + 1) % L = 0 then (if p + 1 < L then Y (p + 1) ((n + 1) / L) else 0) else p2sReg L Y n (p + 1)

/-- Its output: at n = Lk the switch passes y(Lk) straight through, otherwise the register's first stage. -/
def p2sSwitch (L : Nat) (Y : Nat → Signal Int) : Signal Int :=
  fun n => if n % L = 0 then Y 0 (n / L) else p2sReg L Y (n - 1) 0

private theorem step_mod (L n : Nat) (hL : 0 < L) (h : (n + 1) % L ≠ 0) : (n + 1) % L = n % L + 1 ∧ (n + 1) / L = n / L := by
  have hd := Nat.div_add_mod n L
  have hr := Nat.mod_lt n hL
  have hlt : n % L + 1 < L := by
    rcases Nat.lt_or_ge (n % L + 1) L with h' | h'
    · exact h'
    · exfalso; apply h
      have : n + 1 = L * (n / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.mul_mod_right]
  have e : n + 1 = (n % L + 1) + L * (n / L) := by omega
  constructor
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [e, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem p2sReg_eq (L : Nat) (hL : 0 < L) (Y : Nat → Signal Int) (n p : Nat) :
    p2sReg L Y n p = if n % L + p + 1 < L then Y (n % L + p + 1) (n / L) else 0 := by
  induction n generalizing p with
  | zero => simp [p2sReg, Nat.zero_mod]
  | succ n ih =>
    simp only [p2sReg]
    by_cases h : (n + 1) % L = 0
    · simp only [h, if_true, Nat.zero_add]
    · simp only [h, if_false]
      obtain ⟨h1, h2⟩ := step_mod L n hL h
      rw [ih, h1, h2]
      have : n % L + (p + 1) + 1 = n % L + 1 + p + 1 := by omega
      rw [this]

/-- **The switched parallel-to-serial converter emits y(Lk + i) at instant Lk + i** (= `fromBlocks`). -/
theorem p2sSwitch_eq (L : Nat) (hL : 0 < L) (Y : Nat → Signal Int) : p2sSwitch L Y = fromBlocks L Y := by
  funext n
  simp only [p2sSwitch, fromBlocks]
  by_cases h : n % L = 0
  · simp only [h, if_true]
  · simp only [h, if_false]
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0
    have e : n - 1 + 1 = n := by omega
    have hs := step_mod L (n - 1) hL (by rw [e]; exact h)
    rw [e] at hs
    rw [p2sReg_eq L hL, ← hs.2]
    have : (n - 1) % L + 0 + 1 = n % L := by omega
    rw [this]
    simp only [Nat.mod_lt n hL, if_true]

/-- **Fig. 3.11 end to end**: switched S/P converter, the block system, one block delay on every line (the block is
    complete only at its last sample), switched P/S converter = the SISO system delayed by L samples. -/
theorem complete_system (L : Nat) (hL : 0 < L) (S : System Int) (x : Signal Int) :
    p2sSwitch L (fun i => delay 1 (blocked L S (s2pSwitch L x) i)) = delay L (S x) := by
  rw [p2sSwitch_eq L hL, fromBlocks_delay L hL]
  have : fromBlocks L (blocked L S (s2pSwitch L x)) = S x := by
    have hs : ∀ n, fromBlocks L (s2pSwitch L x) n = x n := by
      intro n; simp only [fromBlocks]; rw [s2pSwitch_eq L x _ (Nat.mod_lt n hL)]; simp only [toBlocks]; rw [Nat.div_add_mod]
    have hx : fromBlocks L (s2pSwitch L x) = x := funext hs
    simp only [blocked]; rw [fromBlocks_toBlocks L hL, hx]
  rw [this]

/-! ### Communication (I/O) bound -/

namespace DFG

/-- With pads and wires needing `Tio` per transfer, a clock must cover both the computation and the I/O:
    sample period `Ts` is supported with block size L iff some clock T_clk is feasible, ≥ Tio, and ≤ L·Ts. -/
def SupportsSamplePeriodIO (g : DFG) (L Ts Tio : Nat) : Prop :=
  ∃ Tclk, g.ClockFeasible Tclk ∧ Tio ≤ Tclk ∧ Tclk ≤ L * Ts

/-- Communication bounded: the I/O time exceeds the computation's critical path. -/
def CommunicationBounded (g : DFG) (Tc Tio : Nat) : Prop := g.CriticalPath Tc ∧ Tc < Tio

theorem supportsIO_iff {g : DFG} {Tc : Nat} (h : g.CriticalPath Tc) (L Ts Tio : Nat) :
    g.SupportsSamplePeriodIO L Ts Tio ↔ max Tc Tio ≤ L * Ts := by
  constructor
  · rintro ⟨T, hT, h1, h2⟩
    have := h.min_clock hT
    omega
  · intro hm
    refine ⟨max Tc Tio, fun p hp => ?_, by omega, hm⟩
    have := h.1 p hp; omega

/-- **Pipelining cannot beat the I/O bound**: whatever pipelining did to the graph (L = 1), T_sample ≥ T_io. -/
theorem pipelining_io_limit (g : DFG) (Ts Tio : Nat) (h : g.SupportsSamplePeriodIO 1 Ts Tio) : Tio ≤ Ts := by
  obtain ⟨T, _, h1, h2⟩ := h; omega

/-- **Parallel processing still helps**: with block size L the bound is T_sample ≥ T_io / L, i.e. T_io ≤ L·T_s,
    achieved as soon as L·T_s also covers the critical path. -/
theorem parallel_io (g : DFG) (Tc L Ts Tio : Nat) (h : g.CriticalPath Tc) (hTc : Tc ≤ L * Ts) (hio : Tio ≤ L * Ts) :
    g.SupportsSamplePeriodIO L Ts Tio :=
  (supportsIO_iff h L Ts Tio).2 (by omega)

/-- Fig. 3.8 as a timing DFG (T_M = 10 split 6 + 4, T_A = 2). -/
def fig38T : DFG := ofList [0, 6, 6, 6, 4, 4, 4, 2, 2] (FnDFG.fig38 id id id id id id).edges

theorem fig38T_cp : fig38T.CriticalPath 6 := fig38_cp

/-- Example with T_io = 8 u.t. (T_M = 10, T_A = 2): fine-grain pipelining (Fig. 3.8, critical path 6) is
    communication bounded and only reaches T_sample = 8, not 6; the 3-parallel Fig. 3.10 (critical path 14)
    reaches T_sample = 5 < 8. -/
theorem io_example :
    CommunicationBounded fig38T 6 8 ∧
    (∀ Ts, fig38T.SupportsSamplePeriodIO 1 Ts 8 ↔ 8 ≤ Ts) ∧
    fig310.SupportsSamplePeriodIO 3 5 8 ∧ ¬ fig38T.SupportsSamplePeriodIO 1 5 8 := by
  refine ⟨⟨fig38T_cp, by decide⟩, fun Ts => ?_, parallel_io _ 14 3 5 8 fig310_cp (by decide) (by decide), ?_⟩
  · rw [supportsIO_iff fig38T_cp]; omega
  · rw [supportsIO_iff fig38T_cp]; decide

end DFG
end DSP
