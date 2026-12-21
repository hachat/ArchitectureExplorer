/-
  Part 29: fast parallel FIR (FFA) for ANY number of taps.

  `FastFIR.ffa_correct` and `nested_correct` are stated for N = p·N′ taps (N a multiple of the block size p, as in
  the book: "N = L·N″", §9.2.2). Any other length is covered by zero-padding the taps to the next multiple of p
  (the padded taps contribute nothing): `firF_pad`, `ffa_any_length`, `nested_any_length`. The cost is that of
  ⌈N/p⌉ taps per sub-filter.
-/
import DspKb.FastFIR

namespace DSP
namespace FastFIR

/-- Taps h(0), …, h(N − 1) followed by zeros. -/
def pad (N : Nat) (h : Nat → Int) : Nat → Int := fun t => if t < N then h t else 0

/-- Zero-padding a filter does not change it. -/
theorem firF_pad (N M : Nat) (hNM : N ≤ M) (h : Nat → Int) (x : Signal Int) :
    firF M (pad N h) x = firF N h x := by
  funext n
  simp only [firF]
  rw [sumTo_extend N M _ hNM (fun t ht _ => by simp [pad, show ¬ t < N by omega])]
  apply sumTo_congr; intro t ht; simp [pad, ht]

/-- Sub-filter length after padding N taps to a multiple of p: ⌈N/p⌉. -/
def padLen (p N : Nat) : Nat := (N + p - 1) / p

theorem padLen_spec (p N : Nat) (hp : 0 < p) : N ≤ p * padLen p N := by
  simp only [padLen]
  have := Nat.div_add_mod (N + p - 1) p
  have := Nat.mod_lt (N + p - 1) hp
  omega

/-- **Every valid FFA computes every N-tap filter, for every N** (not only multiples of p). -/
theorem ffa_any_length (F : FFA) (hv : F.Valid) (hp : 0 < F.p) (N : Nat) (h : Nat → Int) (x : Signal Int) :
    fromBlocks F.p (run F (padLen F.p N) (pad N h) x) = firF N h x := by
  rw [ffa_correct_signal F hv hp, firF_pad N _ (padLen_spec F.p N hp)]

/-- **Nested FFAs (any block size product) compute every N-tap filter, for every N.** -/
theorem nested_any_length (Fs : List FFA) (hv : ∀ F ∈ Fs, F.Valid ∧ 0 < F.p) (N : Nat) (h : Nat → Int)
    (x : Signal Int) :
    impl Fs (padLen (blockSize Fs) N) (pad N h) x = firF N h x := by
  have hb : 0 < blockSize Fs := by
    clear h x N
    induction Fs with
    | nil => simp [blockSize]
    | cons F Fs ih =>
      simp only [blockSize]
      exact Nat.mul_pos (hv F (by simp)).2 (ih (fun G hG => hv G (by simp [hG])))
  rw [nested_correct Fs hv, firF_pad N _ (padLen_spec _ N hb)]

end FastFIR
end DSP
