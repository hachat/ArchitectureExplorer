/-
  Part 26: an area model, and when the fast parallel FIR (Fig. 3.18(c)) is really "area-efficient".

  Book: Fig. 3.18(c) is captioned "An area-efficient 2-parallel filter" (printed p. 78 [95]); the justification is
  "more efficient than the parallel filter in Fig. 3.18(b) in the sense that it requires 6 multipliers as opposed to 8"
  (p. 80 [97]) and "the structure in Fig. 3.18(c) consumes much less area" (p. 81 [98]). Chapter 9 counts the same
  way: "a hardware (area) savings of nearly 44% when compared to the 4N multiplications" (p. 268 [282]), resting on
  "an adder has much smaller area and computation time than a multiplier" (p. 229 [244]). So the claim is about
  multiplier count; (c) needs one MORE adder than (b).

  Here area is a parametric linear model  Area = A_M·#multipliers + A_A·#adders + A_R·#delay elements
  (per word; a word-level model takes A_M ∝ W², A_A ∝ W, A_R ∝ W, after "the hardware complexity of a multiplier is
  proportional to the square of the wordlength", p. 450 [461]). The book's implicit model is A_A = A_R = 0.

  * `fig318_area`: for the drawn Fig. 3.18 graphs, (c) is smaller than (b) iff A_A < 2·A_M + A_R.
  * `ffa2_vs_plain2`, `ffa3_vs_plain3`: on top of ANY nested FFA `fs` and for every tap count, the exact condition for
    a 2-FFA (3-FFA) stage to be smaller than the plain 2-parallel (3-parallel) stage, as a function of the area
    ratios, the sub-filter length n = N/B and the inner structure (sub-filters S, adders Ad, block size B).
  * `ffa2_always_for_long_filters`: for n ≥ 3 taps per sub-filter the 2-FFA stage always wins (any A_M ≥ 1).
  * `ffa2_can_lose`: with A_M = 0 (or adders as large as several multipliers and short sub-filters) it can lose.
  * `ffa22_book_44`: the book's "nearly 44%" is the multiplier ratio 9/16; the area saving with adders and
    registers is model dependent (`ffa22_area_W16`).
-/
import DspKb.Rules

namespace DSP
namespace Area
open Rules

/-- Area per multiplier, adder and delay element (any unit, e.g. full-adder cells). -/
structure Model where
  aM : Nat
  aA : Nat
  aR : Nat
  deriving Repr, DecidableEq

def area (m : Model) (c : Cost) : Nat := m.aM * c.mults + m.aA * c.adds + m.aR * c.delays

/-- Word-level model for W-bit words: array multiplier ~ W² cells, adder and register ~ W cells. -/
def wordModel (W : Nat) : Model := ⟨W * W, W, W⟩

/-- The book's implicit model: only multipliers count. -/
def bookModel : Model := ⟨1, 0, 0⟩

theorem area_add (m : Model) (a b : Cost) : area m (a.add b) = area m a + area m b := by
  simp only [area, Cost.add]; grind

/-! ### Fig. 3.18, as drawn (counts of the graphs generated from plainFFA 2 and ffa2, fig318.json) -/

/-- (b): 8 multipliers, 6 adders, 5 delays (4 sub-filter registers + 1 output block delay). -/
def fig318b : Cost := ⟨8, 6, 5⟩
/-- (c): 6 multipliers, 7 adders (`FastFIR.fig318c_counts`), 4 delays. -/
def fig318c : Cost := ⟨6, 7, 4⟩

theorem fig318_area (m : Model) : area m fig318c < area m fig318b ↔ m.aA < 2 * m.aM + m.aR := by
  simp only [area, fig318b, fig318c]; omega

/-- Under the book's model (and any model where an adder is cheaper than two multipliers) (c) wins. -/
theorem fig318_book : area bookModel fig318c < area bookModel fig318b := by decide
theorem fig318_W16 : area (wordModel 16) fig318b = 2224 ∧ area (wordModel 16) fig318c = 1712 := by decide

theorem fig318_word (W : Nat) (hW : 2 ≤ W) : area (wordModel W) fig318c < area (wordModel W) fig318b := by
  rw [fig318_area]; simp only [wordModel]
  have : W * 2 ≤ W * W := Nat.mul_le_mul_left W hW
  omega

/-! ### One FFA stage versus the plain parallel stage, on top of any inner structure, any N -/

/-- Cost of `Ffa (f :: fs) h` by the Lean cost model (sub-filter registers only), in closed form. -/
theorem cost_cons (f : FfaName) (fs : List FfaName) (t : List Int) :
    (Term.ffa (f :: fs) t).cost =
      ⟨f.subs * ffaSubs fs * (t.length / (f.p * blockOf fs)),
       f.prepost * blockOf fs + f.subs * ffaAdds fs (t.length / (f.p * blockOf fs)),
       f.subs * ffaSubs fs * (t.length / (f.p * blockOf fs) - 1)⟩ := by
  simp only [Term.cost, ffaSubs, blockOf, ffaAdds]

/-- **2-FFA vs plain 2-parallel stage.** With S = sub-filters, Ad = adders and B = block size of the inner
    structure and n = N/(2B) taps per sub-filter: the 2-FFA stage is smaller iff
    2·B·A_A < S·n·A_M + S·(n − 1)·A_R + Ad·A_A. -/
theorem ffa2_vs_plain2 (m : Model) (fs : List FfaName) (t : List Int) :
    area m (Term.ffa (.two :: fs) t).cost < area m (Term.ffa (.plain 2 :: fs) t).cost ↔
      2 * blockOf fs * m.aA <
        ffaSubs fs * (t.length / (2 * blockOf fs)) * m.aM
        + ffaSubs fs * (t.length / (2 * blockOf fs) - 1) * m.aR
        + ffaAdds fs (t.length / (2 * blockOf fs)) * m.aA := by
  rw [cost_cons, cost_cons]
  simp only [area, FfaName.subs, FfaName.prepost, FfaName.p]
  generalize ffaSubs fs = S; generalize blockOf fs = B
  generalize t.length / (2 * B) = n; generalize ffaAdds fs n = Ad
  constructor <;> intro h <;> grind

/-- **3-FFA vs plain 3-parallel stage**: smaller iff 4·B·A_A < 3·S·n·A_M + 3·S·(n − 1)·A_R + 3·Ad·A_A. -/
theorem ffa3_vs_plain3 (m : Model) (fs : List FfaName) (t : List Int) :
    area m (Term.ffa (.three :: fs) t).cost < area m (Term.ffa (.plain 3 :: fs) t).cost ↔
      4 * blockOf fs * m.aA <
        3 * ffaSubs fs * (t.length / (3 * blockOf fs)) * m.aM
        + 3 * ffaSubs fs * (t.length / (3 * blockOf fs) - 1) * m.aR
        + 3 * ffaAdds fs (t.length / (3 * blockOf fs)) * m.aA := by
  rw [cost_cons, cost_cons]
  simp only [area, FfaName.subs, FfaName.prepost, FfaName.p]
  generalize ffaSubs fs = S; generalize blockOf fs = B
  generalize t.length / (3 * B) = n; generalize ffaAdds fs n = Ad
  constructor <;> intro h <;> grind

/-- Outermost stage over a plain filter (fs = []): the condition is 2·A_A < n·A_M + (n − 1)·A_R + (n − 1)·A_A. -/
theorem ffa2_vs_plain2_single (m : Model) (t : List Int) :
    area m (Term.ffa [.two] t).cost < area m (Term.ffa [.plain 2] t).cost ↔
      2 * m.aA < (t.length / 2) * m.aM + (t.length / 2 - 1) * m.aR + (t.length / 2 - 1) * m.aA := by
  have := ffa2_vs_plain2 m [] t
  simp only [blockOf, ffaSubs, ffaAdds, Nat.mul_one, Nat.one_mul] at this
  exact this

/-- For sub-filters of at least 3 taps the 2-FFA stage always saves area (any model with A_M ≥ 1). -/
theorem ffa2_always_for_long_filters (m : Model) (hM : 1 ≤ m.aM) (t : List Int) (hn : 6 ≤ t.length) :
    area m (Term.ffa [.two] t).cost < area m (Term.ffa [.plain 2] t).cost := by
  rw [ffa2_vs_plain2_single]
  have h3 : 3 ≤ t.length / 2 := (Nat.le_div_iff_mul_le (by decide)).2 hn
  generalize t.length / 2 = n at h3 ⊢
  have e1 : n * 1 ≤ n * m.aM := Nat.mul_le_mul_left n hM
  have e2 : 2 * m.aA ≤ (n - 1) * m.aA := Nat.mul_le_mul_right m.aA (by omega)
  omega

/-- The claim is model dependent: if adders cost as much as 3 multipliers and registers are free, the 2-FFA
    form of a 4-tap filter (Fig. 3.18) is larger than the plain one. -/
theorem ffa2_can_lose : ¬ area ⟨1, 3, 0⟩ fig318c < area ⟨1, 3, 0⟩ fig318b := by decide

/-! ### Chapter 9's "nearly 44%" (p. 268 [282]): 2 × 2 nested FFA vs the plain 4-parallel filter -/

/-- Multipliers only (the book's count): 9N/4 versus 4N, a saving of 7/16 = 43.75 %, for every N = 4n. -/
theorem ffa22_book_44 (n : Nat) (t : List Int) (ht : t.length = 4 * n) :
    (Term.ffa [.two, .two] t).cost.mults * 16 = (Term.ffa [.plain 4] t).cost.mults * 9 := by
  simp only [Term.cost, ffaSubs, blockOf, FfaName.subs, FfaName.p, ht]
  omega

/-- With adders and registers, 16-bit words (A_M = 256, A_A = A_R = 16) and N = 16 taps, the saving is
    7712 / 18112 ≈ 42.6 %, not 43.75 %; with A_A = A_M it is about 34 %. -/
theorem ffa22_area_W16 :
    area (wordModel 16) (Term.ffa [.two, .two] (List.replicate 16 2)).cost = 10400 ∧
    area (wordModel 16) (Term.ffa [.plain 4] (List.replicate 16 2)).cost = 18112 := by decide

theorem ffa22_area_equal_units :
    area ⟨1, 1, 0⟩ (Term.ffa [.two, .two] (List.replicate 16 2)).cost = 83 ∧
    area ⟨1, 1, 0⟩ (Term.ffa [.plain 4] (List.replicate 16 2)).cost = 124 := by decide

end Area
end DSP
