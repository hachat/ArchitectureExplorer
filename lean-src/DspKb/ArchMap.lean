/-
  Part 32: algorithm–architecture transformation, strength reduction and orthogonal transforms.
  Parhi §9.1 (p. 255 [269]), §9.3 (p. 275–281 [289–295]).

  Book: "Strength reduction leads to a reduction in hardware complexity by exploiting substructure sharing" (p. 255).
  "The algorithm-architecture transformations can be used to derive efficient DCT implementations where the number of
  multiplications can be reduced dramatically. The algorithm-architecture mapping technique works in a hierarchical way to
  adapt an architecture to a given algorithm or change the algorithm's description in a systematic way" (p. 277).

  Formalization, over any commutative ring R.
  * An *algorithm* is what is computed: a matrix (`Arch.Implements a M`) or, for nonlinear parts, a function.
  * An *architecture* is how: an `Arch` term, built from stages (`mat`: a layer of gains and adders, i.e. a two-layer
    signal-flow graph), black boxes (`box`: any function, linear or not), cascades (`seq`) and blocks side by side (`par`).
    Its cost is counted from the term: `mults` = gains other than 0, 1, −1, `adds` = two-input adders.
  * **`Ctx.replace`: a block may be replaced by an equivalent block anywhere in any architecture**: same function, and the
    cost changes by exactly the cost difference of the two blocks (`Ctx.replace_mults`, `Ctx.replace_adds`).
    `clocked_replace`: also inside any clocked circuit, with registers and feedback loops around it.
    `Derives`: any sequence of such steps. This is the hierarchical mapping technique as one theorem.
  * `StrengthReduces a b`: same function, fewer multiplications. `strength_in_context`: it stays a strength reduction
    in every context. `strength_pays_iff`: with areas A_M, A_A it saves area iff A_A·(extra adders) < A_M·(saved multipliers).
  * The rules of Fig. 9.13: `xc_eq_xc3` (a) four → three multiplications (general form `sym4_eq_sym3`, `skew4_eq_skew3`:
    any gains with equal or opposite off-diagonal entries), `rot_eq_xc_reversed` (b), `rot_rot` (c),
    `rot_quarter` (d).
  * `Arch.transpose`: reverse the flow graph. It implements the transposed matrix (`toMat_transpose`) with the same
    multipliers (`mults_transpose`); `adds_transpose`: adders differ by outputs − inputs.
  * `OrthTransform`: orthogonal transforms T with weights w. `inv_fwd`, `fwd_inv`, `parseval`, `inv2_fwd2` (2-D, rows then
    columns), and `inverse_by_transposition`: an architecture for T, transposed, is an architecture for T⁻¹ (p. 277).
-/
import DspKb.RingSeries

set_option linter.unusedSectionVars false

namespace DSP

open Lean.Grind (CommRing)

/-- A branch gain of a stage. Only `mul` costs a multiplier. -/
inductive Coef (R : Type) where
  | zero | one | neg
  | mul (c : R)

namespace Coef
variable {R : Type} [CommRing R]
def val : Coef R → R
  | zero => 0 | one => 1 | neg => -1 | mul c => c
omit [CommRing R] in
def isMul : Coef R → Nat | mul _ => 1 | _ => 0
def isEdge : Coef R → Nat | zero => 0 | _ => 1
end Coef

/-- A combinational architecture with `nin` inputs and `nout` outputs. -/
inductive Arch (R : Type) where
  /-- one stage: output i = Σ_j M(i,j)·(input j) -/
  | mat (m n : Nat) (M : Nat → Nat → Coef R)
  /-- any block, linear or not, with its cost -/
  | box (m n : Nat) (f : (Nat → R) → Nat → R) (mults adds : Nat)
  /-- cascade: b after a -/
  | seq (a b : Arch R)
  /-- side by side: a on the first inputs, b on the rest -/
  | par (a b : Arch R)

namespace Arch
variable {R : Type}

def nin : Arch R → Nat
  | mat _ n _ => n | box _ n _ _ _ => n | seq a _ => a.nin | par a b => a.nin + b.nin
def nout : Arch R → Nat
  | mat m _ _ => m | box m _ _ _ _ => m | seq _ b => b.nout | par a b => a.nout + b.nout

/-- Multipliers. -/
def mults : Arch R → Nat
  | mat m n M => gsum m (fun i => gsum n (fun j => (M i j).isMul))
  | box _ _ _ k _ => k | seq a b => a.mults + b.mults | par a b => a.mults + b.mults
/-- Two-input adders: an output with k incoming branches needs k − 1. -/
def adds : Arch R → Nat
  | mat m n M => gsum m (fun i => gsum n (fun j => (M i j).isEdge) - 1)
  | box _ _ _ _ k => k | seq a b => a.adds + b.adds | par a b => a.adds + b.adds

variable [CommRing R]

/-- What the architecture computes (0 on lanes that do not exist). -/
def eval : Arch R → (Nat → R) → Nat → R
  | mat m n M, x, i => if i < m then gsum n (fun j => (M i j).val * x j) else 0
  | box m _ f _ _, x, i => if i < m then f x i else 0
  | seq a b, x, i => b.eval (a.eval x) i
  | par a b, x, i => if i < a.nout then a.eval x i else b.eval (fun j => x (a.nin + j)) (i - a.nout)

/-- Two architectures are equivalent: same ports, same function. -/
def Equiv (a b : Arch R) : Prop := a.nin = b.nin ∧ a.nout = b.nout ∧ a.eval = b.eval

theorem Equiv.refl (a : Arch R) : Equiv a a := ⟨rfl, rfl, rfl⟩
theorem Equiv.symm {a b : Arch R} (h : Equiv a b) : Equiv b a := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem Equiv.trans {a b c : Arch R} (h : Equiv a b) (g : Equiv b c) : Equiv a c :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

/-! ### Replacing a block in any context -/

/-- An architecture with one hole. -/
inductive Ctx (R : Type) where
  | hole
  | seqL (C : Ctx R) (b : Arch R) | seqR (a : Arch R) (C : Ctx R)
  | parL (C : Ctx R) (b : Arch R) | parR (a : Arch R) (C : Ctx R)

omit [CommRing R] in
def Ctx.fill : Ctx R → Arch R → Arch R
  | .hole, x => x
  | .seqL C b, x => seq (C.fill x) b | .seqR a C, x => seq a (C.fill x)
  | .parL C b, x => par (C.fill x) b | .parR a C, x => par a (C.fill x)

/-- **Algorithm–architecture transformation**: replacing a block by an equivalent one, anywhere, keeps the function. -/
theorem Ctx.replace (C : Ctx R) {a b : Arch R} (h : Equiv a b) : Equiv (C.fill a) (C.fill b) := by
  induction C with
  | hole => exact h
  | seqL C c ih => exact ⟨ih.1, rfl, by funext x i; simp only [fill, eval, ih.2.2]⟩
  | seqR c C ih => exact ⟨rfl, ih.2.1, by funext x i; simp only [fill, eval, ih.2.2]⟩
  | parL C c ih =>
    exact ⟨by simp only [fill, nin, ih.1], by simp only [fill, nout, ih.2.1],
      by funext x i; simp only [fill, eval, ih.1, ih.2.1, ih.2.2]⟩
  | parR c C ih =>
    exact ⟨by simp only [fill, nin, ih.1], by simp only [fill, nout, ih.2.1], by funext x i; simp only [fill, eval, ih.2.2]⟩

/-- The multiplier count changes by exactly the difference of the two blocks. -/
theorem Ctx.replace_mults (C : Ctx R) (a b : Arch R) : (C.fill a).mults + b.mults = (C.fill b).mults + a.mults := by
  induction C with
  | hole => exact Nat.add_comm _ _
  | seqL C c ih | seqR c C ih | parL C c ih | parR c C ih => simp only [fill, mults]; omega

/-- And so does the adder count. -/
theorem Ctx.replace_adds (C : Ctx R) (a b : Arch R) : (C.fill a).adds + b.adds = (C.fill b).adds + a.adds := by
  induction C with
  | hole => exact Nat.add_comm _ _
  | seqL C c ih | seqR c C ih | parL C c ih | parR c C ih => simp only [fill, adds]; omega

/-- One transformation step: some block, somewhere, replaced by an equivalent one. -/
inductive Step : Arch R → Arch R → Prop where
  | mk (C : Ctx R) (a b : Arch R) (h : Equiv a b) : Step (C.fill a) (C.fill b)

/-- Any number of steps. -/
inductive Derives : Arch R → Arch R → Prop where
  | refl (a : Arch R) : Derives a a
  | step {a b c : Arch R} (h : Derives a b) (s : Step b c) : Derives a c

/-- **Every architecture reached by transformation steps computes the original function.** -/
theorem Derives.sound {a b : Arch R} (h : Derives a b) : Equiv a b := by
  induction h with
  | refl => exact Equiv.refl _
  | step _ s ih => cases s with | mk C a b h => exact ih.trans (C.replace h)

/-! ### Inside a clocked circuit (registers, feedback loops) -/

/-- State of a clocked circuit whose combinational core has n inputs, m outputs and s registers: the core reads the inputs
    on lanes 0 … n − 1 and the register outputs after them; it writes the outputs, then the next register contents.
    Registers start at 0. Every register placement and every feedback loop through registers has this form. -/
def clockedState (core : Arch R) (n m : Nat) (X : Nat → Nat → R) : Nat → Nat → R
  | 0 => fun _ => 0
  | k + 1 => fun i => core.eval (fun j => if j < n then X k j else clockedState core n m X k (j - n)) (m + i)

/-- Outputs of the clocked circuit at clock k. -/
def clocked (core : Arch R) (n m : Nat) (X : Nat → Nat → R) (k i : Nat) : R :=
  core.eval (fun j => if j < n then X k j else clockedState core n m X k (j - n)) i

/-- **Replacing a block inside a clocked circuit** (pipelined, recursive, …) keeps every output at every clock. -/
theorem clocked_replace (C : Ctx R) {a b : Arch R} (h : Equiv a b) (n m : Nat) (X : Nat → Nat → R) :
    clocked (C.fill a) n m X = clocked (C.fill b) n m X := by
  have hs : ∀ k, clockedState (C.fill a) n m X k = clockedState (C.fill b) n m X k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [clockedState, ih, (C.replace h).2.2]
  funext k i; simp only [clocked, hs, (C.replace h).2.2]

/-! ### Strength reduction -/

/-- b is a strength reduction of a: the same function with fewer multiplications. -/
def StrengthReduces (a b : Arch R) : Prop := Equiv a b ∧ b.mults < a.mults

/-- A strength reduction of a block is a strength reduction of the whole architecture. -/
theorem strength_in_context (C : Ctx R) {a b : Arch R} (h : StrengthReduces a b) :
    StrengthReduces (C.fill a) (C.fill b) :=
  ⟨C.replace h.1, by have := C.replace_mults a b; have := h.2; omega⟩

omit [CommRing R] in
/-- Area with multiplier area A_M and adder area A_A. -/
def area (AM AA : Nat) (a : Arch R) : Nat := AM * a.mults + AA * a.adds

omit [CommRing R] in
/-- **When strength reduction pays**: it saves area iff the added adders cost less than the removed multipliers. -/
theorem strength_pays_iff (AM AA : Nat) (a b : Arch R) (hm : b.mults ≤ a.mults) (ha : a.adds ≤ b.adds) :
    b.area AM AA < a.area AM AA ↔ AA * (b.adds - a.adds) < AM * (a.mults - b.mults) := by
  simp only [area]
  obtain ⟨d, hd⟩ : ∃ d, a.mults = b.mults + d := ⟨a.mults - b.mults, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, b.adds = a.adds + e := ⟨b.adds - a.adds, by omega⟩
  rw [hd, he, Nat.mul_add, Nat.mul_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; omega

/-! ### Linear architectures and their matrices -/

omit [CommRing R] in
/-- Connections match; no black boxes. -/
def Lin : Arch R → Prop
  | mat _ _ _ => True | box _ _ _ _ _ => False
  | seq a b => a.Lin ∧ b.Lin ∧ b.nin = a.nout | par a b => a.Lin ∧ b.Lin

/-- The matrix of a linear architecture. -/
def toMat : Arch R → Nat → Nat → R
  | mat m n M, i, j => if i < m ∧ j < n then (M i j).val else 0
  | box _ _ _ _ _, _, _ => 0
  | seq a b, i, j => gsum a.nout (fun k => b.toMat i k * a.toMat k j)
  | par a b, i, j => if i < a.nout then (if j < a.nin then a.toMat i j else 0)
      else if j < a.nin then 0 else b.toMat (i - a.nout) (j - a.nin)

theorem toMat_out (a : Arch R) (hl : a.Lin) (i j : Nat) (h : a.nout ≤ i ∨ a.nin ≤ j) : a.toMat i j = 0 := by
  induction a generalizing i j with
  | mat m n M => simp only [toMat, nin, nout] at *; exact if_neg (by omega)
  | box => rfl
  | seq a b iha ihb =>
    simp only [toMat, nin, nout] at *
    apply gsum_eq_zero; intro k hk
    rcases h with h | h
    · rw [ihb hl.2.1 i k (Or.inl h)]; grind
    · rw [iha hl.1 k j (Or.inr h)]; grind
  | par a b iha ihb =>
    simp only [toMat, nin, nout] at *
    split
    · split
      · omega
      · rfl
    · split
      · rfl
      · exact ihb hl.2 _ _ (by omega)

/-- **A linear architecture computes its matrix.** -/
theorem eval_eq (a : Arch R) (hl : a.Lin) (x : Nat → R) (i : Nat) : a.eval x i = gsum a.nin (fun j => a.toMat i j * x j) := by
  induction a generalizing x i with
  | mat m n M =>
    simp only [eval, toMat, nin]; split
    · next h => apply gsum_congr; intro j hj; rw [if_pos ⟨h, hj⟩]
    · next h => exact (gsum_eq_zero _ _ (fun j _ => by rw [if_neg (by omega)]; grind)).symm
  | box => exact absurd hl id
  | seq a b iha ihb =>
    simp only [eval, toMat, nin]
    rw [ihb hl.2.1, hl.2.2, gsum_congr _ _ (fun k => gsum a.nin (fun j => b.toMat i k * a.toMat k j * x j)) (fun k _ => by
      rw [iha hl.1, ← gsum_mul_left]; apply gsum_congr; intro j _; grind), gsum_swap]
    apply gsum_congr; intro j _; rw [gsum_mul_right]
  | par a b iha ihb =>
    simp only [eval, toMat, nin]; rw [gsum_split]; split
    · rw [iha hl.1, gsum_eq_zero b.nin _ (fun j _ => by rw [if_neg (by omega)]; grind),
        gsum_congr a.nin (fun j => (if j < a.nin then a.toMat i j else 0) * x j) (fun j => a.toMat i j * x j)
          (fun j hj => by dsimp only; rw [if_pos hj])]; grind
    · rw [ihb hl.2, gsum_eq_zero a.nin _ (fun j hj => by rw [if_pos hj]; grind),
        gsum_congr b.nin (fun j => (if a.nin + j < a.nin then 0 else b.toMat (i - a.nout) (a.nin + j - a.nin)) * x (a.nin + j))
          (fun j => b.toMat (i - a.nout) j * x (a.nin + j)) (fun j _ => by
            dsimp only; rw [if_neg (by omega), Nat.add_sub_cancel_left])]; grind

/-- The architecture implements the algorithm y = M·x (M is m × n). -/
def Implements (a : Arch R) (m n : Nat) (M : Nat → Nat → R) : Prop :=
  a.Lin ∧ a.nout = m ∧ a.nin = n ∧ ∀ i, i < m → ∀ j, j < n → a.toMat i j = M i j

theorem Implements.eval {a : Arch R} {m n : Nat} {M : Nat → Nat → R} (h : a.Implements m n M) (x : Nat → R) (i : Nat)
    (hi : i < m) : a.eval x i = gsum n (fun j => M i j * x j) := by
  rw [eval_eq a h.1, h.2.2.1]; apply gsum_congr; intro j hj; rw [h.2.2.2 i hi j hj]

/-- **Two architectures for the same algorithm are interchangeable.** -/
theorem equiv_of_implements {a b : Arch R} {m n : Nat} {M : Nat → Nat → R} (ha : a.Implements m n M) (hb : b.Implements m n M) :
    Equiv a b := by
  refine ⟨ha.2.2.1.trans hb.2.2.1.symm, ha.2.1.trans hb.2.1.symm, ?_⟩
  funext x i
  rw [eval_eq a ha.1, eval_eq b hb.1, ha.2.2.1, hb.2.2.1]; apply gsum_congr; intro j hj
  by_cases hi : i < m
  · rw [ha.2.2.2 i hi j hj, hb.2.2.2 i hi j hj]
  · rw [toMat_out a ha.1 i j (Or.inl (by rw [ha.2.1]; omega)), toMat_out b hb.1 i j (Or.inl (by rw [hb.2.1]; omega))]

/-- The direct architecture of a matrix (one stage) implements it. -/
theorem mat_implements (m n : Nat) (M : Nat → Nat → Coef R) : (mat m n M).Implements m n (fun i j => (M i j).val) :=
  ⟨trivial, rfl, rfl, fun i hi j hj => by simp only [toMat]; rw [if_pos ⟨hi, hj⟩]⟩

theorem Implements.seq {a b : Arch R} {m k n : Nat} {A B : Nat → Nat → R} (ha : a.Implements k n A) (hb : b.Implements m k B) :
    (Arch.seq a b).Implements m n (fun i j => gsum k (fun l => B i l * A l j)) :=
  ⟨⟨ha.1, hb.1, hb.2.2.1.trans ha.2.1.symm⟩, hb.2.1, ha.2.2.1, fun i hi j hj => by
    simp only [toMat]; rw [ha.2.1]; apply gsum_congr; intro l hl; rw [ha.2.2.2 l hl j hj, hb.2.2.2 i hi l hl]⟩

/-! ### Transposition -/

omit [CommRing R] in
/-- Flow-graph reversal: every stage transposed, the cascade order reversed. -/
def transpose : Arch R → Arch R
  | mat m n M => mat n m (fun i j => M j i) | box m n f a b => box m n f a b
  | seq a b => seq b.transpose a.transpose | par a b => par a.transpose b.transpose

omit [CommRing R] in
theorem transpose_ports (a : Arch R) (hl : a.Lin) : a.transpose.nin = a.nout ∧ a.transpose.nout = a.nin ∧ a.transpose.Lin := by
  induction a with
  | mat => exact ⟨rfl, rfl, trivial⟩
  | box => exact absurd hl id
  | seq a b iha ihb =>
    have h1 := iha hl.1; have h2 := ihb hl.2.1
    exact ⟨h2.1, h1.2.1, h2.2.2, h1.2.2, by rw [h1.1, h2.2.1, hl.2.2]⟩
  | par a b iha ihb =>
    have h1 := iha hl.1; have h2 := ihb hl.2
    exact ⟨by simp only [transpose, nin, nout, h1.1, h2.1], by simp only [transpose, nin, nout, h1.2.1, h2.2.1], h1.2.2, h2.2.2⟩

/-- **The transposed architecture implements the transposed matrix.** -/
theorem toMat_transpose (a : Arch R) (hl : a.Lin) (i j : Nat) : a.transpose.toMat i j = a.toMat j i := by
  induction a generalizing i j with
  | mat m n M => simp only [transpose, toMat]; split <;> split <;> first | rfl | omega
  | box => rfl
  | seq a b iha ihb =>
    simp only [transpose, toMat]; rw [(transpose_ports b hl.2.1).2.1, hl.2.2]
    apply gsum_congr; intro k _; rw [iha hl.1, ihb hl.2.1]; grind
  | par a b iha ihb =>
    have h1 := transpose_ports a hl.1
    simp only [transpose, toMat, h1.1, h1.2.1, iha hl.1, ihb hl.2]
    split <;> split <;> rfl

theorem Implements.transpose {a : Arch R} {m n : Nat} {M : Nat → Nat → R} (h : a.Implements m n M) :
    a.transpose.Implements n m (fun i j => M j i) := by
  have hp := transpose_ports a h.1
  exact ⟨hp.2.2, hp.2.1.trans h.2.2.1, hp.1.trans h.2.1, fun i hi j hj => by rw [toMat_transpose a h.1]; exact h.2.2.2 j hj i hi⟩

omit [CommRing R] in
/-- Transposition keeps the number of multipliers. -/
theorem mults_transpose (a : Arch R) : a.transpose.mults = a.mults := by
  induction a with
  | mat m n M => simp only [transpose, mults]; exact gsum_swap ..
  | box => rfl
  | seq a b iha ihb => simp only [transpose, mults, iha, ihb]; omega
  | par a b iha ihb => simp only [transpose, mults, iha, ihb]

omit [CommRing R] in
/-- Every input is used and every output is driven, in every stage. -/
def Full : Arch R → Prop
  | mat m n M => (∀ i, i < m → 1 ≤ gsum n (fun j => (M i j).isEdge)) ∧ (∀ j, j < n → 1 ≤ gsum m (fun i => (M i j).isEdge))
  | box _ _ _ _ _ => False | seq a b => a.Full ∧ b.Full | par a b => a.Full ∧ b.Full

theorem sum_pred (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → 1 ≤ f i) : gsum n (fun i => f i - 1) + n = gsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    simp only [gsum_succ]; omega

omit [CommRing R] in
/-- **Adders after transposition**: adds(aᵀ) + outputs(aᵀ) = adds(a) + outputs(a); equal for square transforms. -/
theorem adds_transpose (a : Arch R) (hl : a.Lin) (hf : a.Full) : a.transpose.adds + a.nin = a.adds + a.nout := by
  induction a with
  | mat m n M =>
    simp only [transpose, adds, nin, nout]
    rw [sum_pred n _ hf.2, sum_pred m _ hf.1]; exact gsum_swap ..
  | box => exact absurd hl id
  | seq a b iha ihb =>
    have h1 := iha hl.1 hf.1; have h2 := ihb hl.2.1 hf.2; have := hl.2.2
    simp only [transpose, adds, nin, nout]; omega
  | par a b iha ihb =>
    have h1 := iha hl.1 hf.1; have h2 := ihb hl.2 hf.2
    simp only [transpose, adds, nin, nout]; omega

/-! ### The blocks of Fig. 9.11 and the rules of Fig. 9.13 -/

omit [CommRing R] in
/-- A stage given by its rows. -/
def rows (n : Nat) (l : List (List (Coef R))) : Arch R := mat l.length n (fun i j => (l.getD i []).getD j .zero)

omit [CommRing R] in
/-- Block X±: (x + y, x − y). -/
def butterfly : Arch R := rows 2 [[.one, .one], [.one, .neg]]
/-- Block XC± with gains a, b: (a·x + b·y, b·x − a·y); 4 multiplications, 2 additions. The gain −a is a multiplier. -/
def xc {S : Type} [Neg S] (a b : S) : Arch S := rows 2 [[.mul a, .mul b], [.mul b, .mul (-a)]]
/-- Fig. 9.13(a), right: (a − b)·x + b·(x + y) and b·(x + y) − (a + b)·y; 3 multiplications, 3 additions. -/
def xc3 {S : Type} [Add S] [Sub S] (a b : S) : Arch S :=
  seq (rows 2 [[.one, .zero], [.one, .one], [.zero, .one]])
    (seq (rows 3 [[.mul (a - b), .zero, .zero], [.zero, .mul b, .zero], [.zero, .zero, .mul (a + b)]])
      (rows 3 [[.one, .one, .zero], [.zero, .one, .neg]]))
omit [CommRing R] in
/-- Exchange two wires. -/
def swap2 : Arch R := rows 2 [[.zero, .one], [.one, .zero]]
/-- Rotator (9.55): (x·cos θ − y·sin θ, x·sin θ + y·cos θ), given cos θ and sin θ. -/
def rot {S : Type} [Neg S] (cosT sinT : S) : Arch S := rows 2 [[.mul cosT, .mul (-sinT)], [.mul sinT, .mul cosT]]
/-- The rotator with 3 multiplications: XC± in its 3-multiplier form with reversed outputs. -/
def rot3 {S : Type} [Add S] [Sub S] (cosT sinT : S) : Arch S := seq (xc3 sinT cosT) swap2

/-- Block with matrix (a, b; b, d): b·(x + y) is shared by both outputs. -/
def sym4 {S : Type} (a b d : S) : Arch S := rows 2 [[.mul a, .mul b], [.mul b, .mul d]]
def sym3 {S : Type} [Sub S] (a b d : S) : Arch S :=
  seq (rows 2 [[.one, .zero], [.one, .one], [.zero, .one]])
    (seq (rows 3 [[.mul (a - b), .zero, .zero], [.zero, .mul b, .zero], [.zero, .zero, .mul (d - b)]])
      (rows 3 [[.one, .one, .zero], [.zero, .one, .one]]))
/-- Block with matrix (a, −b; b, d): b·(x − y) is shared. A rotator is a = d = cos θ, b = sin θ. -/
def skew4 {S : Type} [Neg S] (a b d : S) : Arch S := rows 2 [[.mul a, .mul (-b)], [.mul b, .mul d]]
def skew3 {S : Type} [Add S] [Sub S] (a b d : S) : Arch S :=
  seq (rows 2 [[.one, .zero], [.one, .neg], [.zero, .one]])
    (seq (rows 3 [[.mul (a - b), .zero, .zero], [.zero, .mul b, .zero], [.zero, .zero, .mul (d + b)]])
      (rows 3 [[.one, .one, .zero], [.zero, .one, .one]]))

theorem two_ports_ext (a b : Arch R) (hn : a.nin = b.nin) (ha : a.nout = 2) (hb : b.nout = 2)
    (za : ∀ x i, 2 ≤ i → a.eval x i = 0) (zb : ∀ x i, 2 ≤ i → b.eval x i = 0)
    (h0 : ∀ x, a.eval x 0 = b.eval x 0) (h1 : ∀ x, a.eval x 1 = b.eval x 1) : Equiv a b := by
  refine ⟨hn, ha.trans hb.symm, ?_⟩
  funext x i
  match i with
  | 0 => exact h0 x
  | 1 => exact h1 x
  | i + 2 => rw [za x _ (by omega), zb x _ (by omega)]

macro "arch2" : tactic => `(tactic| (
  refine two_ports_ext _ _ rfl rfl rfl ?_ ?_ ?_ ?_
  · intro x i hi; simp only [sym4, sym3, skew4, skew3, xc, xc3, rot, rot3, swap2, butterfly, rows, eval, List.length]; exact if_neg (by omega)
  · intro x i hi; simp only [sym4, sym3, skew4, skew3, xc, xc3, rot, rot3, swap2, butterfly, rows, eval, List.length]; exact if_neg (by omega)
  · intro x; simp [sym4, sym3, skew4, skew3, xc, xc3, rot, rot3, swap2, butterfly, rows, eval, gsum, Coef.val]; try grind
  · intro x; simp [sym4, sym3, skew4, skew3, xc, xc3, rot, rot3, swap2, butterfly, rows, eval, gsum, Coef.val]; try grind))

/-- **Fig. 9.13(a)**: the XC± block needs only 3 multiplications. -/
theorem xc_eq_xc3 (a b : R) : Equiv (xc a b) (xc3 a b) := by arch2

/-- **General 3-multiplication rule**: any 2 × 2 block with equal off-diagonal gains, whatever the four gains are
    (Fig. 9.13(a) is d = −a). No relation between a, b and d is needed. -/
theorem sym4_eq_sym3 (a b d : R) : Equiv (sym4 a b d) (sym3 a b d) := by arch2
/-- The same for opposite off-diagonal gains: every rotator, every complex multiplication by a constant. -/
theorem skew4_eq_skew3 (a b d : R) : Equiv (skew4 a b d) (skew3 a b d) := by arch2
theorem sym3_strength (a b d : R) : StrengthReduces (sym4 a b d) (sym3 a b d) := ⟨sym4_eq_sym3 a b d, Nat.lt_succ_self 3⟩
theorem skew3_strength (a b d : R) : StrengthReduces (skew4 a b d) (skew3 a b d) := ⟨skew4_eq_skew3 a b d, Nat.lt_succ_self 3⟩

theorem xc_cost (a b : R) : (xc a b).mults = 4 ∧ (xc a b).adds = 2 ∧ (xc3 a b).mults = 3 ∧ (xc3 a b).adds = 3 := ⟨rfl, rfl, rfl, rfl⟩

/-- So it is a strength reduction, in every context (`strength_in_context`). -/
theorem xc3_strength (a b : R) : StrengthReduces (xc a b) (xc3 a b) := ⟨xc_eq_xc3 a b, Nat.lt_succ_self 3⟩

/-- **Fig. 9.13(b)**: a rotator is XC± with a = sin θ, b = cos θ and its outputs reversed. -/
theorem rot_eq_xc_reversed (cosT sinT : R) : Equiv (rot cosT sinT) (seq (xc sinT cosT) swap2) := by arch2

/-- A rotator with 3 multiplications, for any coefficients (no trigonometric identity needed). -/
theorem rot_eq_rot3 (cosT sinT : R) : Equiv (rot cosT sinT) (rot3 cosT sinT) := by arch2

/-- **Fig. 9.13(c)**: cascaded rotators add their angles (the coefficients follow the angle-addition formulas). -/
theorem rot_rot (c1 s1 c2 s2 : R) : Equiv (seq (rot c1 s1) (rot c2 s2)) (rot (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2)) := by arch2

/-- **Fig. 9.13(d)**: the rotator by π/4 (cos = sin = g) is X± with reversed outputs, both multiplied by g:
    2 multiplications instead of 4. -/
theorem rot_quarter (g : R) :
    Equiv (rot g g) (seq butterfly (rows 2 [[.zero, .mul g], [.mul g, .zero]])) := by arch2

end Arch

/-! ## Orthogonal transforms (p. 277 [291]) -/

/-- An n-point orthogonal transform: the rows of T are orthogonal; w(k) are the scale factors of the inverse.
    "The DCT is an orthogonal transform, i.e., the transformation matrix for IDCT is a scaled version of the transpose of
    that for the DCT and vice versa." Both products are part of the definition (over a field either implies the other). -/
structure OrthTransform (R : Type) [CommRing R] where
  n : Nat
  T : Nat → Nat → R
  w : Nat → R
  cols : ∀ i, i < n → ∀ j, j < n → gsum n (fun k => T k i * (w k * T k j)) = if i = j then 1 else 0
  rows : ∀ k, k < n → ∀ l, l < n → gsum n (fun i => T k i * (T l i * w l)) = if k = l then 1 else 0

namespace OrthTransform
variable {R : Type} [CommRing R] (O : OrthTransform R)

/-- y(k) = Σᵢ T(k,i)·x(i). -/
def fwd (x : Nat → R) (k : Nat) : R := gsum O.n (fun i => O.T k i * x i)
/-- x(i) = Σₖ T(k,i)·w(k)·y(k): the scaled transpose. -/
def inv (y : Nat → R) (i : Nat) : R := gsum O.n (fun k => O.T k i * (O.w k * y k))

/-- Perfect reconstruction. -/
theorem inv_fwd (x : Nat → R) (i : Nat) (hi : i < O.n) : O.inv (O.fwd x) i = x i := by
  simp only [inv, fwd]
  rw [gsum_congr O.n _ (fun k => gsum O.n (fun j => O.T k i * (O.w k * O.T k j) * x j)) (fun k _ => by
    rw [← gsum_mul_left, ← gsum_mul_left]; apply gsum_congr; intro j _; grind), gsum_swap,
    gsum_congr O.n _ (fun j => (if i = j then 1 else 0) * x j) (fun j hj => by rw [gsum_mul_right, O.cols i hi j hj]),
    gsum_single O.n i _ hi (fun j _ hne => by rw [if_neg (fun e => hne e.symm)]; grind), if_pos rfl]; grind

theorem fwd_inv (y : Nat → R) (k : Nat) (hk : k < O.n) : O.fwd (O.inv y) k = y k := by
  simp only [inv, fwd]
  rw [gsum_congr O.n _ (fun i => gsum O.n (fun l => O.T k i * (O.T l i * O.w l) * y l)) (fun k _ => by
    rw [← gsum_mul_left]; apply gsum_congr; intro j _; grind), gsum_swap,
    gsum_congr O.n _ (fun l => (if k = l then 1 else 0) * y l) (fun l hl => by rw [gsum_mul_right, O.rows k hk l hl]),
    gsum_single O.n k _ hk (fun j _ hne => by rw [if_neg (fun e => hne e.symm)]; grind), if_pos rfl]; grind

/-- **Parseval**: inner products (so energies) are preserved, with the weights w. -/
theorem parseval (x x' : Nat → R) :
    gsum O.n (fun k => O.w k * O.fwd x k * O.fwd x' k) = gsum O.n (fun i => x i * x' i) := by
  rw [gsum_congr O.n (fun i => x i * x' i) (fun i => gsum O.n (fun k => O.T k i * (O.w k * O.fwd x k)) * x' i) (fun i hi => by
    have := O.inv_fwd x i hi; simp only [inv] at this; dsimp only; rw [this])]
  rw [gsum_congr O.n (fun i => gsum O.n (fun k => O.T k i * (O.w k * O.fwd x k)) * x' i)
    (fun i => gsum O.n (fun k => O.w k * O.fwd x k * (O.T k i * x' i))) (fun i _ => by
      dsimp only; rw [← gsum_mul_right]; apply gsum_congr; intro k _; grind), gsum_swap]
  apply gsum_congr; intro k _; rw [gsum_mul_left]; rfl

/-- 2-D transform by rows, then columns: Y = T·X·Tᵀ (image blocks). -/
def fwd2 (X : Nat → Nat → R) (k l : Nat) : R := O.fwd (fun i => O.fwd (X i) l) k
def inv2 (Y : Nat → Nat → R) (i j : Nat) : R := O.inv (fun k => O.inv (Y k) j) i

/-- The 2-D transform is inverted by the 1-D inverse on the rows, then the columns. -/
theorem inv2_fwd2 (X : Nat → Nat → R) (i j : Nat) (hi : i < O.n) (hj : j < O.n) : O.inv2 (O.fwd2 X) i j = X i j := by
  simp only [inv2]
  have e : ∀ k, O.inv (O.fwd2 X k) j = O.fwd (fun i => O.inv (O.fwd (X i)) j) k := by
    intro k; simp only [fwd2, inv, fwd]
    rw [gsum_congr O.n _ (fun l => gsum O.n (fun i => O.T k i * (O.T l j * (O.w l * gsum O.n (fun j => O.T l j * X i j)))))
      (fun l _ => by rw [← gsum_mul_left, ← gsum_mul_left]; apply gsum_congr; intro i _; grind), gsum_swap]
    apply gsum_congr; intro i _; rw [gsum_mul_left]
  rw [show (fun k => O.inv (O.fwd2 X k) j) = O.fwd (fun i => O.inv (O.fwd (X i)) j) from funext e, O.inv_fwd _ i hi,
    O.inv_fwd _ j hj]

/-- **The inverse architecture by transposition**: scale by w, then run the transposed flow graph of any architecture for T. -/
theorem inverse_by_transposition (a : Arch R) (h : a.Implements O.n O.n O.T) (x : Nat → R) (i : Nat) (hi : i < O.n) :
    a.transpose.eval (fun k => O.w k * a.eval x k) i = x i := by
  rw [h.transpose.eval _ i hi, ← O.inv_fwd x i hi]
  simp only [inv]; apply gsum_congr; intro k hk; rw [h.eval x k hk]; rfl

end OrthTransform
end DSP
