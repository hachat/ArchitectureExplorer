/-
  Part 33: binary multipliers. Wallace tree and Dadda multipliers (Parhi App. E.3, p. 758-761 [766-769]), carry-save array
  (§13.2.1.2, p. 482 [493]), Baugh-Wooley (§13.2.2, p. 484 [495]), radix-4 modified Booth recoding (§13.2.3, p. 487-488 [498-499]).

  Book: "there are 16 partial products (shown as black dots) that have to be summed ... grouping the partial products into sets
  of 3 ... summed using full adders if there are 3 dots in 1 column and using half adders if there are 2 dots" (p. 758).

  Formalization. A dot is a bit with a column c, worth 2^c. A multiplier has three parts: which dots are added, the adder tree
  that reduces them, and the final carry-propagate adder.
  * `fa_value`: a + b + c = s + 2·c_out, the one identity behind every tree. `ha_is_fa`: a half adder is a full adder with one
    input 0. `idle_fa` (rule Z): a full adder with two inputs 0 is a wire.
  * `Reduces`: any sequence of adders placed on dots of equal weight, any shape. `Reduces.value`: the weighted sum never changes.
    `trees_agree`: two trees that end in one row give the same product bits. `multiplier_correct`: array, Wallace, Dadda and
    every other tree on the AND matrix multiplies, for every wordlength.
  * Trees as wirings (`Shape`, `Wiring`): which source feeds which adder input. `conserve`: every valid wiring keeps the
    weighted sum. **`swaps_connect` (rule W): any two trees with the same adders per column (idle adders make up the
    difference) are connected by exchanging two wires of equal weight at a time, and every tree on the way is valid.**
    `adder_count`: adders = dots in - dots out, zeros included. Equality is of the weighted sum, not of the single sum
    and carry bits, so this is not an instance of `Arch.Ctx.replace`.
  * `stage_height`, `stage_capacity`: one stage takes height h to ceil(2h/3), and height d is reachable from 3d/2 at most: 2, 3, 4, 6, 9, 13 ...
  * Rules on the dots themselves: `string_rule` (S), `complement_rule` (N), `booth_correct`, `booth_row_signed`,
    `booth_row_unsigned`, `baughWooley_correct`, `booth_multiplies_signed`, `booth_multiplies_unsigned`.
  * `GDFG.retime_comb`: pipelining a circuit without registers is right from sample r(v) on for ANY node functions, so also
    for inverters and constant 1 (Baugh-Wooley, Booth), which `GDFG.retime_sol` excludes (`retime_needs_zero`).
-/
import DspKb.RingSeries
import DspKb.GeneralDFG

namespace DSP
namespace Mul

def fsum (a b c : Bool) : Bool := (a ^^ b) ^^ c
def fcar (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- The one identity behind every array, Wallace and Dadda multiplier. -/
theorem fa_value (a b c : Bool) : a.toNat + b.toNat + c.toNat = (fsum a b c).toNat + 2 * (fcar a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl
theorem ha_is_fa (a b : Bool) : fsum a b false = (a ^^ b) ∧ fcar a b false = (a && b) := by cases a <;> cases b <;> decide
theorem idle_fa (x : Bool) : fsum x false false = x ∧ fcar x false false = false := by cases x <;> decide

/-- A wire: its column and its value. A dot matrix is a list of wires; its value is Σ 2^col · bit. -/
abbrev Dots := List (Nat × Bool)
def value (d : Dots) : Nat := (d.map (fun x => 2 ^ x.1 * x.2.toNat)).sum

theorem value_perm {d e : Dots} (h : d.Perm e) : value d = value e := (h.map _).sum_nat
theorem value_cons (x : Nat × Bool) (d : Dots) : value (x :: d) = 2 ^ x.1 * x.2.toNat + value d := by simp [value]

/-- One adder anywhere (HA: one input 0; which three equal-weight dots it takes is free: this is the swap rule). -/
inductive Step : Dots → Dots → Prop where
  | perm {d e} (h : d.Perm e) : Step d e
  | fa (k a b c) (d : Dots) : Step ((k,a) :: (k,b) :: (k,c) :: d) ((k, fsum a b c) :: (k+1, fcar a b c) :: d)
  | zero (k) (d : Dots) : Step d ((k,false) :: d)
  | unzero (k) (d : Dots) : Step ((k,false) :: d) d

inductive Reduces : Dots → Dots → Prop where
  | refl (d) : Reduces d d
  | step {d e f} (h : Reduces d e) (s : Step e f) : Reduces d f

theorem Step.value {d e : Dots} (s : Step d e) : value d = value e := by
  cases s with
  | perm h => exact value_perm h
  | fa k a b c d =>
    simp only [value_cons]
    have := congrArg (2 ^ k * ·) (fa_value a b c)
    simp only [Nat.mul_add] at this
    rw [Nat.pow_succ, Nat.mul_assoc]; omega
  | zero k d => simp [value_cons]
  | unzero k d => simp [value_cons]

/-- Every reduction tree, of any shape, keeps the value. -/
theorem Reduces.value {d e : Dots} (h : Reduces d e) : value d = value e := by
  induction h with
  | refl => rfl
  | step _ s ih => exact ih.trans s.value

/-- number read from one bit per column, column 0 first -/
def ofBits : List Bool → Nat | [] => 0 | b :: l => b.toNat + 2 * ofBits l
/-- binary is unique: this is why different trees give the same product BITS after the final adder -/
theorem ofBits_inj : ∀ {l m : List Bool}, l.length = m.length → ofBits l = ofBits m → l = m
  | [], [], _, _ => rfl
  | a :: l, b :: m, h, e => by
    simp only [ofBits] at e
    have hab : a = b := by cases a <;> cases b <;> simp_all <;> omega
    subst hab
    have hl : ofBits l = ofBits m := by omega
    rw [ofBits_inj (by simpa using h) hl]

def row (k : Nat) : List Bool → Dots | [] => [] | b :: l => (k, b) :: row (k+1) l
theorem value_row (k : Nat) (l : List Bool) : value (row k l) = 2 ^ k * ofBits l := by
  induction l generalizing k with
  | nil => simp [row, value, ofBits]
  | cons b l ih => simp only [row, value_cons, ofBits, ih, Nat.pow_succ, Nat.mul_add]; rw [Nat.mul_assoc]

/-- **Any two reductions of the same dots down to one row give the same product bits.** -/
theorem trees_agree {d : Dots} {l m : List Bool} (hl : Reduces d (row 0 l)) (hm : Reduces d (row 0 m))
    (h : l.length = m.length) : l = m := by
  apply ofBits_inj h
  have := hl.value.symm.trans hm.value
  simpa [value_row] using this

/-- AND matrix: the partial products of p. 758-759. -/
def andRow (a : List Bool) (k : Nat) (b : Bool) : Dots := row k (a.map (· && b))
def andMatrix (a : List Bool) (k : Nat) : List Bool → Dots | [] => [] | b :: l => andRow a k b ++ andMatrix a (k+1) l
theorem value_append (d e : Dots) : value (d ++ e) = value d + value e := by simp [value]
theorem ofBits_and (a : List Bool) (b : Bool) : ofBits (a.map (· && b)) = ofBits a * b.toNat := by
  induction a with
  | nil => simp [ofBits]
  | cons x a ih => simp only [List.map, ofBits, ih]; cases x <;> cases b <;> simp
theorem andMatrix_value (a b : List Bool) (k : Nat) : value (andMatrix a k b) = 2 ^ k * (ofBits a * ofBits b) := by
  induction b generalizing k with
  | nil => simp [andMatrix, value, ofBits]
  | cons x b ih =>
    simp only [andMatrix, andRow, value_append, value_row, ofBits_and, ih, ofBits, Nat.pow_succ, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
/-- **Wallace, Dadda and array multipliers of any wordlength multiply.** -/
theorem multiplier_correct (a b p : List Bool) (h : Reduces (andMatrix a 0 b) (row 0 p)) : ofBits p = ofBits a * ofBits b := by
  have := h.value; rw [andMatrix_value, value_row] at this; simpa using this.symm


/-- Dots of weight 2^w or more do not change the w low product bits: the tree may drop them. -/
theorem drop_mod (d : Dots) (w : Nat) : value d % 2 ^ w = value (d.filter (fun x => x.1 < w)) % 2 ^ w := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    by_cases h : x.1 < w
    · simp only [List.filter_cons, h, decide_true, if_true, value_cons]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
    · simp only [List.filter_cons, h, decide_false, value_cons]
      obtain ⟨k, hk⟩ : ∃ k, x.1 = w + k := ⟨x.1 - w, by omega⟩
      rw [hk, Nat.pow_add, Nat.mul_assoc, Nat.mul_add_mod]; simpa using ih

/-! ### Dadda's height sequence (p. 758-759) -/
/-- A column of height h with equal neighbours: ⌊h/3⌋ full adders leave ⌊h/3⌋ sums, ⌊h/3⌋ incoming carries and h mod 3 dots. -/
theorem stage_height (h : Nat) : h / 3 + h / 3 + h % 3 = (2 * h + 2) / 3 := by omega
/-- Height d can be reached in one stage exactly from heights up to ⌊3d/2⌋ (so 2, 3, 4, 6, 9, 13, 19, 28, …). -/
theorem stage_capacity (h d : Nat) : (2 * h + 2) / 3 ≤ d ↔ h ≤ 3 * d / 2 := by omega

/-! ### Trees as wirings, and the swap rule -/

/-- n full adders (adder k in column `col k`), e input dots, t output places. Sources: sum of adder k is k, its carry is n + k,
    input dot i is 2n + i (constant zeros are input dots too). Places: 3k, 3k+1, 3k+2 are the inputs of adder k, 3n + j is output j. -/
structure Shape where
  n : Nat
  e : Nat
  t : Nat
  col : Nat → Nat
  ecol : Nat → Nat
  ocol : Nat → Nat

namespace Shape
variable (S : Shape)
def srcCol (x : Nat) : Nat := if x < S.n then S.col x else if x < 2 * S.n then S.col (x - S.n) + 1 else S.ecol (x - 2 * S.n)
def placeCol (s : Nat) : Nat := if s < 3 * S.n then S.col (s / 3) else S.ocol (s - 3 * S.n)
/-- The adder a source comes from. -/
def adderOf (x : Nat) : Nat := if x < S.n then x else x - S.n
def places : Nat := 3 * S.n + S.t
end Shape

/-- A valid tree: every source feeds exactly one place, of its own column, and adders only read earlier adders (no loop). -/
structure Wiring (S : Shape) (w : Nat → Nat) : Prop where
  size : 3 * S.n + S.t = 2 * S.n + S.e
  maps : ∀ s, s < S.places → w s < S.places
  inj : ∀ s s', s < S.places → s' < S.places → w s = w s' → s = s'
  surj : ∀ x, x < S.places → ∃ s, s < S.places ∧ w s = x
  weight : ∀ s, s < S.places → S.srcCol (w s) = S.placeCol s
  order : ∀ s, s < 3 * S.n → w s < 2 * S.n → S.adderOf (w s) < s / 3

/-- Adders = dots in − dots out (constant zeros counted), whatever the shape of the tree. -/
theorem adder_count {S : Shape} {w : Nat → Nat} (h : Wiring S w) : S.n = S.e - S.t := by have := h.size; omega

/-- Exchange the wires at two places. -/
def swap (w : Nat → Nat) (i j : Nat) : Nat → Nat := fun s => if s = i then w j else if s = j then w i else w s

/-- One swap of rule W: both ends in range, and the result is again a valid tree. -/
inductive Swaps (S : Shape) : (Nat → Nat) → (Nat → Nat) → Prop where
  | refl (w) : Swaps S w w
  | step {w u} (h : Swaps S w u) (i j : Nat) (hi : i < S.places) (hj : j < S.places)
      (weight : S.placeCol i = S.placeCol j) (hv : Wiring S (swap u i j)) : Swaps S w (swap u i j)

private theorem fix_one {S : Shape} {u v : Nat → Nat} (hu : Wiring S u) (hv : Wiring S v) (k : Nat) (hk : k < S.places)
    (agree : ∀ s, s < k → u s = v s) :
    ∃ j, j < S.places ∧ S.placeCol k = S.placeCol j ∧ Wiring S (swap u k j) ∧ ∀ s, s < k + 1 → swap u k j s = v s := by
  obtain ⟨j, hj, hjk⟩ := hu.surj (v k) (hv.maps k hk)
  have hkj : k ≤ j := by
    by_cases h : j < k
    · have := hv.inj j k (by omega) hk (by rw [← agree j h, hjk]); omega
    · omega
  have hw : S.placeCol k = S.placeCol j := by rw [← hv.weight k hk, ← hjk, hu.weight j hj]
  refine ⟨j, hj, hw, ⟨hu.size, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs; simp only [swap]; split
    · exact hu.maps j hj
    · split
      · exact hu.maps k hk
      · exact hu.maps s hs
  · intro s s' hs hs' h
    simp only [swap] at h
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;>
      first
      | omega
      | (have := hu.inj _ _ (by assumption) (by assumption) h; omega)
  · intro x hx
    obtain ⟨s, hs, hsx⟩ := hu.surj x hx
    by_cases h1 : s = k
    · refine ⟨j, hj, ?_⟩
      simp only [swap]; split
      · rename_i h; rw [h, ← h1]; exact hsx
      · simp only [if_true]; rw [← h1]; exact hsx
    · by_cases h2 : s = j
      · refine ⟨k, hk, ?_⟩; simp only [swap, if_true]; rw [← h2]; exact hsx
      · refine ⟨s, hs, ?_⟩; simp only [swap, if_neg h1, if_neg h2]; exact hsx
  · intro s hs; simp only [swap]; split
    · rename_i h; rw [h, hu.weight j hj, hw]
    · split
      · rename_i h; rw [h, hu.weight k hk, hw]
      · exact hu.weight s hs
  · intro s hs; simp only [swap]; split
    · rename_i h; subst h; rw [hjk]; exact hv.order _ hs
    · split
      · rename_i h; subst h
        intro hlt
        have := hu.order k (by omega) hlt
        have : k / 3 ≤ s / 3 := Nat.div_le_div_right hkj
        omega
      · exact hu.order s hs
  · intro s hs; simp only [swap]
    by_cases h1 : s = k
    · rw [if_pos h1, hjk, h1]
    · rw [if_neg h1]
      have hs' : s < k := by omega
      rw [if_neg (by omega)]; exact agree s hs'

/-- **Rule W reaches every tree**: two valid trees with the same adders per column are connected by exchanges of two wires of
    equal weight, one per place at most, and every tree on the way is valid. So array → Wallace → Dadda and back. -/
theorem swaps_connect {S : Shape} {w v : Nat → Nat} (hw : Wiring S w) (hv : Wiring S v) :
    ∃ u, Swaps S w u ∧ ∀ s, s < S.places → u s = v s := by
  have : ∀ k, k ≤ S.places → ∃ u, Swaps S w u ∧ Wiring S u ∧ ∀ s, s < k → u s = v s := by
    intro k; induction k with
    | zero => intro _; exact ⟨w, .refl w, hw, fun s h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨j, hj, hc, h4, h5⟩ := fix_one h2 hv k (by omega) h3
      exact ⟨swap u k j, .step h1 k j (by omega) hj hc h4, h4, h5⟩
  obtain ⟨u, h1, _, h3⟩ := this S.places (Nat.le_refl _)
  exact ⟨u, h1, h3⟩

/-- A sum over all places is a sum over all sources. -/
private theorem gsum_wiring {S : Shape} {w : Nat → Nat} (h : Wiring S w) (f : Nat → Nat) :
    gsum S.places (fun s => f (w s)) = gsum S.places f := by
  have e1 : ∀ s, s < S.places → f (w s) = gsum S.places (fun x => if w s = x then f x else 0) := by
    intro s hs
    rw [gsum_single S.places (w s) _ (h.maps s hs) (fun i _ hi => if_neg (fun e => hi e.symm))]; simp
  rw [gsum_congr _ _ _ e1, gsum_swap]
  apply gsum_congr
  intro x hx
  obtain ⟨s, hs, hsx⟩ := h.surj x hx
  rw [gsum_single S.places s _ hs (fun i hi hne => if_neg (fun e => hne (h.inj i s hi hs (e.trans hsx.symm))))]
  simp [hsx]

/-- The bits on all sources: every adder computes its sum and carry. -/
def Evaluates (S : Shape) (w : Nat → Nat) (b : Nat → Bool) : Prop :=
  ∀ k, k < S.n → b k = fsum (b (w (3 * k))) (b (w (3 * k + 1))) (b (w (3 * k + 2))) ∧
    b (S.n + k) = fcar (b (w (3 * k))) (b (w (3 * k + 1))) (b (w (3 * k + 2)))

private theorem gsum_three (n : Nat) (f : Nat → Nat) : gsum (3 * n) f = gsum n (fun k => f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]; simp only [gsum_succ, ih]; omega

/-- **Every valid tree keeps the weighted sum**: Σ outputs 2^col·bit = Σ input dots 2^col·bit. -/
theorem conserve {S : Shape} {w : Nat → Nat} (h : Wiring S w) (b : Nat → Bool) (hb : Evaluates S w b) :
    gsum S.t (fun j => 2 ^ S.ocol j * (b (w (3 * S.n + j))).toNat) = gsum S.e (fun i => 2 ^ S.ecol i * (b (2 * S.n + i)).toNat) := by
  have key := gsum_wiring h (fun x => 2 ^ S.srcCol x * (b x).toNat)
  rw [gsum_congr S.places _ (fun s => 2 ^ S.placeCol s * (b (w s)).toNat) (fun s hs => by simp only [h.weight s hs])] at key
  have hL : gsum S.places (fun s => 2 ^ S.placeCol s * (b (w s)).toNat) =
      gsum S.n (fun k => 2 ^ S.col k * (b k).toNat + 2 ^ (S.col k + 1) * (b (S.n + k)).toNat) +
      gsum S.t (fun j => 2 ^ S.ocol j * (b (w (3 * S.n + j))).toNat) := by
    rw [Shape.places, gsum_split, gsum_three]
    congr 1
    · apply gsum_congr; intro k hk
      have hp : ∀ r, r < 3 → S.placeCol (3 * k + r) = S.col k := by
        intro r hr; simp only [Shape.placeCol]; rw [if_pos (by omega)]; congr 1; omega
      have h0 := hp 0 (by omega); simp only [Nat.add_zero] at h0
      simp only [h0, hp 1 (by omega), hp 2 (by omega)]
      obtain ⟨h1, h2⟩ := hb k hk
      have := congrArg (2 ^ S.col k * ·) (fa_value (b (w (3 * k))) (b (w (3 * k + 1))) (b (w (3 * k + 2))))
      simp only [Nat.mul_add, ← h1, ← h2] at this
      rw [Nat.pow_succ, Nat.mul_assoc]; exact this
    · apply gsum_congr; intro j _
      simp only [Shape.placeCol]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hR : gsum S.places (fun x => 2 ^ S.srcCol x * (b x).toNat) =
      gsum S.n (fun k => 2 ^ S.col k * (b k).toNat + 2 ^ (S.col k + 1) * (b (S.n + k)).toNat) +
      gsum S.e (fun i => 2 ^ S.ecol i * (b (2 * S.n + i)).toNat) := by
    rw [Shape.places, h.size, gsum_split, show 2 * S.n = S.n + S.n by omega, gsum_split, gsum_add]
    congr 1
    · congr 1
      · apply gsum_congr; intro k hk; simp only [Shape.srcCol]; rw [if_pos hk]
      · apply gsum_congr; intro k hk; simp only [Shape.srcCol]
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · apply gsum_congr; intro i _; simp only [Shape.srcCol]
      rw [if_neg (by omega), if_neg (by omega), show S.n + S.n + i - 2 * S.n = i by omega]
  omega

/-! ### Rules that change the dots, over ℤ -/

/-- Rule S (string rule): x·2^k = x·2^(k+1) − x·2^k. -/
theorem string_rule (x : Int) (k : Nat) : x * 2 ^ k = x * 2 ^ (k+1) - x * 2 ^ k := by
  rw [Int.pow_succ, ← Int.mul_assoc]; omega
/-- Rule N (complement rule): a dot of negative weight is the inverted dot minus a constant. -/
theorem complement_rule (x : Bool) (w : Int) : -((x.toNat : Int) * w) = ((!x).toNat : Int) * w - w := by cases x <;> simp

/-- Radix-4 Booth digit −2·b(2i+1) + b(2i) + b(2i−1), eq. (13.10). -/
def digit (hi mid lo : Bool) : Int := -2 * hi.toNat + mid.toNat + lo.toNat
/-- Unsigned recoding of bit pairs (b(2i), b(2i+1)); the last digit is the bit lent by the top pair. -/
def booth (lo : Bool) : List (Bool × Bool) → Int | [] => lo.toNat | (mid, hi) :: l => digit hi mid lo + 4 * booth hi l
/-- Two's complement recoding: no last digit. -/
def boothS (lo : Bool) : List (Bool × Bool) → Int | [] => 0 | (mid, hi) :: l => digit hi mid lo + 4 * boothS hi l
def pairs : List (Bool × Bool) → Int | [] => 0 | (mid, hi) :: l => mid.toNat + 2 * hi.toNat + 4 * pairs l
/-- Weight 4^length and sign of the top bit. -/
def top (lo : Bool) : List (Bool × Bool) → Int | [] => lo.toNat | (_, hi) :: l => 4 * top hi l

/-- **Booth recoding keeps the multiplier's value**, any wordlength, unsigned (eq. (13.11) without the sign). -/
theorem booth_correct (l : List (Bool × Bool)) (lo : Bool) : booth lo l = pairs l + lo.toNat := by
  induction l generalizing lo with
  | nil => simp [booth, pairs]
  | cons x l ih => obtain ⟨mid, hi⟩ := x; simp only [booth, pairs, ih, digit]; omega
/-- Two's complement: Σ digits·4^i = unsigned value − 4^length·(top bit) (eq. (13.11)). -/
theorem boothS_correct (l : List (Bool × Bool)) (lo : Bool) : boothS lo l = pairs l + lo.toNat - top lo l := by
  induction l generalizing lo with
  | nil => simp [boothS, pairs, top]
  | cons x l ih => obtain ⟨mid, hi⟩ := x; simp only [boothS, pairs, top, ih, digit]; omega

/-- Two's complement value of a bit list, least significant bit first. -/
def tval : List Bool → Int | [] => 0 | [b] => -(b.toNat : Int) | b :: c :: l => b.toNat + 2 * tval (c :: l)
theorem tval_not : ∀ l : List Bool, l ≠ [] → tval (l.map (!·)) = -tval l - 1
  | [], h => absurd rfl h
  | [b], _ => by cases b <;> rfl
  | b :: c :: l, _ => by
    have := tval_not (c :: l) (by simp)
    simp only [List.map] at this ⊢
    simp only [tval, this]; cases b <;> simp <;> omega
theorem tval_ofBits : ∀ (l : List Bool) (b : Bool), tval (l ++ [b]) = (ofBits l : Int) - 2 ^ l.length * b.toNat
  | [], b => by simp [tval, ofBits]
  | [a], b => by simp [tval, ofBits]; omega
  | a :: c :: l, b => by
    have := tval_ofBits (c :: l) b
    simp only [List.cons_append] at this ⊢
    simp only [tval, this]
    simp only [ofBits, List.length_cons, Int.pow_succ]; push_cast; rw [Int.mul_sub]
    generalize ((2:Int) ^ l.length) = p
    cases b <;> simp <;> omega

/-- The selector cell (Table 13.1): one = b(2i) ⊕ b(2i−1) takes A, two takes 2A, neg inverts. -/
def bone (_hi mid lo : Bool) : Bool := mid ^^ lo
def btwo (hi mid lo : Bool) : Bool := (hi && !mid && !lo) || (!hi && mid && lo)
def bneg (hi mid lo : Bool) : Bool := hi && !(mid && lo)
def sel (hi mid lo aj aj1 : Bool) : Bool := ((bone hi mid lo && aj) || (btwo hi mid lo && aj1)) ^^ bneg hi mid lo

/-- Selected magnitude bits before inversion, for A given as bits with prev the bit below. -/
def mag (o t : Bool) (prev : Bool) : List Bool → List Bool | [] => [] | a :: l => ((o && a) || (t && prev)) :: mag o t a l

private theorem mag_ofBits (o t prev : Bool) (h : (o && t) = false) (a : List Bool) (z : Bool) (hz : z = false) :
    (ofBits (mag o t prev (a ++ [z])) : Int) = o.toNat * ofBits a + t.toNat * (2 * ofBits a + prev.toNat) := by
  subst hz
  induction a generalizing prev with
  | nil => cases o <;> cases t <;> cases prev <;> simp_all [mag, ofBits]
  | cons x a ih =>
    simp only [List.cons_append, mag, ofBits]; push_cast; rw [ih]
    cases o <;> cases t <;> cases prev <;> cases x <;> simp_all <;> omega

private theorem mag_tval (o t prev : Bool) (h : (o && t) = false) : ∀ (a : List Bool) (s : Bool),
    tval (mag o t prev (a ++ [s, s])) = o.toNat * tval (a ++ [s]) + t.toNat * (2 * tval (a ++ [s]) + prev.toNat)
  | [], s => by cases o <;> cases t <;> cases prev <;> cases s <;> simp_all [mag, tval]
  | [x], s => by cases o <;> cases t <;> cases prev <;> cases x <;> cases s <;> simp_all [mag, tval]
  | x :: y :: a, s => by
    have := mag_tval o t x h (y :: a) s
    simp only [List.cons_append, mag] at this ⊢
    simp only [tval, this]
    cases o <;> cases t <;> cases prev <;> cases x <;> simp_all <;> omega

private theorem code (hi mid lo : Bool) : (bone hi mid lo && btwo hi mid lo) = false ∧
    digit hi mid lo = (if bneg hi mid lo then -1 else 1) * ((bone hi mid lo).toNat + 2 * (btwo hi mid lo).toNat) := by
  cases hi <;> cases mid <;> cases lo <;> decide
private theorem map_xor (n : Bool) (l : List Bool) : l.map (· ^^ n) = if n then l.map (!·) else l := by
  cases n <;> simp
private theorem ofBits_not (l : List Bool) : (ofBits (l.map (!·)) : Int) = 2 ^ l.length - 1 - ofBits l := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih => simp only [List.map, ofBits, List.length_cons, Int.pow_succ]; push_cast; rw [ih]; cases b <;> simp <;> omega
private theorem mag_length (o t p : Bool) (l : List Bool) : (mag o t p l).length = l.length := by
  induction l generalizing p with | nil => rfl | cons a l ih => simp [mag, ih]

/-- **One Booth row, signed**: the selected bits (A sign-extended by one bit) read in two's complement, plus the bit neg, are digit·A. -/
theorem booth_row_signed (hi mid lo : Bool) (a : List Bool) (s : Bool) :
    tval ((mag (bone hi mid lo) (btwo hi mid lo) false (a ++ [s, s])).map (· ^^ bneg hi mid lo)) + (bneg hi mid lo).toNat
      = digit hi mid lo * tval (a ++ [s]) := by
  obtain ⟨h, hd⟩ := code hi mid lo
  have hm := mag_tval (bone hi mid lo) (btwo hi mid lo) false h a s
  have hne : mag (bone hi mid lo) (btwo hi mid lo) false (a ++ [s, s]) ≠ [] := by
    intro e; have := congrArg List.length e; simp [mag_length] at this
  rw [map_xor, hd]
  generalize bneg hi mid lo = n at *
  cases n
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, hm]
    generalize tval (a ++ [s]) = A; cases bone hi mid lo <;> cases btwo hi mid lo <;> simp <;> omega
  · simp only [if_true, tval_not _ hne, Bool.toNat_true, hm]
    generalize tval (a ++ [s]) = A; cases bone hi mid lo <;> cases btwo hi mid lo <;> simp <;> omega

/-- **One Booth row, unsigned**: the selected bits plus neg minus neg·2^(W+1) are digit·A. -/
theorem booth_row_unsigned (hi mid lo : Bool) (a : List Bool) :
    (ofBits ((mag (bone hi mid lo) (btwo hi mid lo) false (a ++ [false])).map (· ^^ bneg hi mid lo)) : Int)
      + (bneg hi mid lo).toNat - 2 ^ (a.length + 1) * (bneg hi mid lo).toNat = digit hi mid lo * ofBits a := by
  obtain ⟨h, hd⟩ := code hi mid lo
  have hm := mag_ofBits (bone hi mid lo) (btwo hi mid lo) false h a false rfl
  rw [map_xor, hd]
  generalize bneg hi mid lo = n at *
  cases n
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, hm]
    generalize (ofBits a : Int) = A; cases bone hi mid lo <;> cases btwo hi mid lo <;> simp <;> omega
  · simp only [if_true, ofBits_not, Bool.toNat_true, hm, mag_length, List.length_append, List.length_cons, List.length_nil]
    generalize (ofBits a : Int) = A; generalize ((2:Int) ^ (a.length + (0 + 1))) = p
    cases bone hi mid lo <;> cases btwo hi mid lo <;> simp <;> omega

/-- Σ over the digit rows of 4^i·(row i). -/
def rowsS (a : List Bool) (s : Bool) (lo : Bool) : List (Bool × Bool) → Int
  | [] => 0
  | (mid, hi) :: l => tval ((mag (bone hi mid lo) (btwo hi mid lo) false (a ++ [s, s])).map (· ^^ bneg hi mid lo)) + (bneg hi mid lo).toNat
      + 4 * rowsS a s hi l
/-- **The signed Booth matrix multiplies**: its rows add up to (two's complement of b)·A, any wordlength. -/
theorem booth_multiplies_signed (a : List Bool) (s : Bool) (l : List (Bool × Bool)) :
    rowsS a s false l = tval (a ++ [s]) * (pairs l - top false l) := by
  have : ∀ lo, rowsS a s lo l = boothS lo l * tval (a ++ [s]) := by
    induction l with
    | nil => intro lo; simp [rowsS, boothS]
    | cons x l ih =>
      intro lo; obtain ⟨mid, hi⟩ := x
      simp only [rowsS, boothS, ih, booth_row_signed, Int.add_mul, Int.mul_assoc]
  rw [this, boothS_correct]; simp [Int.mul_comm]

def rowsU (a : List Bool) (lo : Bool) : List (Bool × Bool) → Int
  | [] => lo.toNat * ofBits a
  | (mid, hi) :: l => (ofBits ((mag (bone hi mid lo) (btwo hi mid lo) false (a ++ [false])).map (· ^^ bneg hi mid lo)) : Int)
      + (bneg hi mid lo).toNat - 2 ^ (a.length + 1) * (bneg hi mid lo).toNat + 4 * rowsU a hi l
/-- **The unsigned Booth matrix multiplies** (the last row is the plain AND row of the lent bit). -/
theorem booth_multiplies_unsigned (a : List Bool) (l : List (Bool × Bool)) : rowsU a false l = ofBits a * pairs l := by
  have : ∀ lo, rowsU a lo l = booth lo l * ofBits a := by
    induction l with
    | nil => intro lo; simp [rowsU, booth]
    | cons x l ih =>
      intro lo; obtain ⟨mid, hi⟩ := x
      simp only [rowsU, booth, ih, booth_row_unsigned, Int.add_mul, Int.mul_assoc]
  rw [this, booth_correct]; simp [Int.mul_comm]

/-- Σ 2^j·a_j·x and its inverted form: rule N on a whole row. -/
theorem complement_row (a : List Bool) (x : Bool) :
    -((ofBits (a.map (· && x)) : Int)) = ofBits (a.map (fun y => !(y && x))) + 1 - 2 ^ a.length := by
  have := ofBits_not (a.map (· && x))
  simp only [List.map_map, List.length_map, Function.comp_def] at this
  rw [this]; omega
/-- **Baugh-Wooley** (§13.2.2, Fig. 13.8): with A = a − 2^n·s and B = b − 2^n·t in two's complement (n = W − 1 bits below the signs),
    A·B = a·b + 2^(2n)·s·t + 2^n·(inverted row a·t) + 2^n·(inverted row b·s) + 2^(n+1) − 2^(2n+1), all dots positive. -/
theorem baughWooley_correct (a b : List Bool) (s t : Bool) (hl : a.length = b.length) :
    tval (a ++ [s]) * tval (b ++ [t]) = (ofBits a * ofBits b : Int) + 2 ^ a.length * 2 ^ a.length * (s && t).toNat
      + 2 ^ a.length * ofBits (a.map (fun y => !(y && t))) + 2 ^ a.length * ofBits (b.map (fun y => !(y && s)))
      + 2 * 2 ^ a.length - 2 * (2 ^ a.length * 2 ^ a.length) := by
  rw [tval_ofBits, tval_ofBits, ← hl]
  have h1 := complement_row a t
  have h2 := complement_row b s
  rw [ofBits_and] at h1 h2
  push_cast at h1 h2
  rw [← hl] at h2
  have e1 : (ofBits (a.map (fun y => !(y && t))) : Int) = 2 ^ a.length - 1 - ofBits a * t.toNat := by omega
  have e2 : (ofBits (b.map (fun y => !(y && s))) : Int) = 2 ^ a.length - 1 - ofBits b * s.toNat := by omega
  rw [e1, e2]
  generalize ((2:Int) ^ a.length) = p; generalize (ofBits a : Int) = x; generalize (ofBits b : Int) = y
  cases s <;> cases t <;> simp <;> grind

/-! ### The multiplier in whole rows: row after row, Horner's rule, any tree
    b is given by digits d₀, d₁, … (least significant first) of base B: its bits with B = 2, its Booth digits with B = 4. One row is d·a. -/

/-- The number written by the digits. -/
def weigh (B : Int) : List Int → Int | [] => 0 | d :: l => d + B * weigh B l
/-- The rows, each shifted to its place: d₀·w·a, d₁·(w·B)·a, … -/
def rowsOf (B a w : Int) : List Int → List Int | [] => [] | d :: l => d * w * a :: rowsOf B a (w * B) l
/-- Row after row, the least significant first: the accumulator grows, the row is shifted. -/
def shiftAdd (B a : Int) : Int → Int → List Int → Int | acc, _, [] => acc | acc, w, d :: l => shiftAdd B a (acc + d * w * a) (w * B) l
theorem shiftAdd_correct (B a : Int) : ∀ (l : List Int) (acc w : Int), shiftAdd B a acc w l = acc + w * (weigh B l * a)
  | [], acc, w => by simp [shiftAdd, weigh]
  | d :: l, acc, w => by rw [shiftAdd, shiftAdd_correct B a l, weigh]; grind
/-- **Horner's rule**, eq. (13.5), p. 484: the most significant row first, s ← B·s + d·a. The row stays, the accumulator is shifted. -/
def horner (B a : Int) (l : List Int) : Int := l.reverse.foldl (fun s d => B * s + d * a) 0
theorem horner_correct (B a : Int) (l : List Int) : horner B a l = weigh B l * a := by
  unfold horner; rw [List.foldl_reverse]
  induction l with
  | nil => simp [weigh]
  | cons d l ih => rw [List.foldr_cons, ih, weigh]; grind
/-- Additions of two values in any order. -/
inductive SumTree | leaf (x : Int) | node (l r : SumTree)
def SumTree.eval : SumTree → Int | .leaf x => x | .node l r => l.eval + r.eval
def SumTree.leaves : SumTree → List Int | .leaf x => [x] | .node l r => l.leaves ++ r.leaves
theorem SumTree.eval_eq : ∀ t : SumTree, t.eval = t.leaves.sum
  | .leaf x => by simp [eval, leaves]
  | .node l r => by simp [eval, leaves, eval_eq l, eval_eq r]
theorem rowsOf_sum (B a : Int) : ∀ (l : List Int) (w : Int), (rowsOf B a w l).sum = w * (weigh B l * a)
  | [], w => by simp [rowsOf, weigh]
  | d :: l, w => by rw [rowsOf, List.sum_cons, rowsOf_sum B a l, weigh]; grind
theorem sum_perm {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2
/-- **Every tree of row adders multiplies**: whichever two rows are added first, the root is b·a. -/
theorem SumTree.multiplies (B a : Int) (l : List Int) (t : SumTree) (h : t.leaves.Perm (rowsOf B a 1 l)) : t.eval = weigh B l * a := by
  rw [t.eval_eq, sum_perm h, rowsOf_sum]; simp
/-- The bits of an unsigned number are its digits of base 2. -/
theorem weigh_bits : ∀ b : List Bool, weigh 2 (b.map (fun x => (x.toNat : Int))) = ofBits b
  | [] => rfl
  | x :: l => by simp [weigh, ofBits, weigh_bits l]

end Mul

/-! ### Pipelining a combinational circuit with any node functions -/
namespace GDFG
variable {α : Type} [Zero α]

/-- **Pipelining and retiming a circuit that has no registers and no loop** (rk numbers its nodes along the edges): every behaviour
    of the retimed circuit equals the original, r(v) samples later, from sample r(v) on. No condition on the node functions:
    inverters and constants are allowed. The first r(v) samples are start-up values. -/
theorem retime_comb (G : GDFG α) (r rk : Nat → Nat) (hw : ∀ v, ∀ e ∈ G.ins v, e.2 = 0 ∧ rk e.1 < rk v)
    (hf : G.Feasible r) (hin : ∀ v, 0 < r v → ∀ a b l, G.fn v a l = G.fn v b l)
    (inp : Nat → Signal α) (s S : Nat → Signal α) (hs : G.Sol inp s) (hS : (G.retime r).Sol inp S) :
    ∀ v n, r v ≤ n → S v n = s v (n - r v) := by
  have : ∀ m v, rk v < m → ∀ n, r v ≤ n → S v n = s v (n - r v) := by
    intro m; induction m with
    | zero => intro v h; omega
    | succ m ih =>
      intro v hv n hn
      rw [hS v n, hs v (n - r v)]
      simp only [retime, List.map_map]
      have hl : (G.ins v).map ((fun e => delay e.2 (S e.1) n) ∘ fun e => (e.1, e.2 + r v - r e.1)) =
          (G.ins v).map (fun e => delay e.2 (s e.1) (n - r v)) := by
        apply List.map_congr_left
        intro e he
        obtain ⟨h0, hr⟩ := hw v e he
        have hfe := hf v e he
        simp only [Function.comp, h0, delay]
        rw [if_pos (by omega), if_pos (by omega), ih e.1 (by omega) _ (by omega)]
        congr 1; omega
      rw [hl]
      by_cases h : 0 < r v
      · exact hin v h _ _ _
      · have : r v = 0 := by omega
        simp [this]
  exact fun v => this (rk v + 1) v (by omega)

end GDFG
end DSP
