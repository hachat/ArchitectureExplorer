/-
  Part 10: which graph metrics does transposition keep?

  Transposition keeps every branch with its gain and delay and only flips its direction. So:
  * kept for every SFG: number of branches, multipliers (`multiplierCount_transpose`), delays
    (`delayCount_transpose`), and the algorithm itself (`transpose_response`);
  * adders move: a node with k incoming branches is k − 1 adders, and after reversal the incoming
    branches of a node are its old outgoing ones. Fan-out points become sum points and sum points
    become fan-out points (`adderCount_transpose`: adders of Gᵀ = fan-out count of G).
    The total is kept for every *trim* SFG (every node lies on a path from the input to the output):
    `adderCount_transpose_trim`. A dangling node breaks it (`adders_change_untrimmed`).
  * shared registers (fan-out rule, §4.4.3) are not kept (`fanoutRegisters_change`); critical path and
    iteration bound depend on where the adders sit and are not kept either (checked by the analyzer:
    FIR critical path T_M + (M−1)T_A vs T_M + T_A, p. 69; an IIR example whose loop gains an adder).
-/
import DspKb.Commute

namespace DSP
namespace SFG

set_option linter.unusedSectionVars false
variable {α : Type} [Add α] [Mul α] [Zero α]

/-- Number of branches leaving node `k`. -/
def outDegree (g : SFG α) (k : Nat) : Nat := (g.branches.filter (·.src == k)).length

/-- Fan-out count: a node with k outgoing branches is a pick-off point feeding k − 1 extra branches. -/
def fanoutCount (g : SFG α) : Nat := ((List.range g.numNodes).map (fun k => g.outDegree k - 1)).sum

theorem branches_length_transpose (g : SFG α) : g.transpose.branches.length = g.branches.length := by
  simp [transpose]

theorem inDegree_transpose (g : SFG α) (k : Nat) : g.transpose.inDegree k = g.outDegree k := by
  simp [inDegree, outDegree, transpose, List.filter_map, Function.comp_def]

/-- Adders of the transposed SFG are the fan-out points of the original. -/
theorem adderCount_transpose (g : SFG α) : g.transpose.adderCount = g.fanoutCount := by
  simp only [adderCount, fanoutCount, inDegree_transpose]; rfl

/-! ### Counting lemmas (Nat) -/

theorem nsum_add (L : List Nat) (f g : Nat → Nat) :
    (L.map (fun k => f k + g k)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]; omega

theorem nsum_zero (L : List Nat) : (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem nsum_indicator (N j : Nat) (hj : j < N) :
    ((List.range N).map (fun k => if j = k then 1 else 0)).sum = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : j = N
    · subst h
      have : ((List.range j).map (fun k => if j = k then 1 else 0)).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) (fun k hk => by simp at hk; simp; omega)]
        exact nsum_zero _
      simp [this]
    · rw [ih (by omega)]; simp [h]

/-- Summing the in-degree (out-degree) over all nodes counts every branch once. -/
theorem nsum_count (N : Nat) (bs : List (Branch α)) (e : Branch α → Nat) (h : ∀ b ∈ bs, e b < N) :
    ((List.range N).map (fun k => (bs.filter (fun b => e b == k)).length)).sum = bs.length := by
  induction bs with
  | nil => simp [nsum_zero]
  | cons b bs ih =>
    have : ∀ k, ((b :: bs).filter (fun b => e b == k)).length = (if e b = k then 1 else 0) + (bs.filter (fun b => e b == k)).length := by
      intro k; by_cases hk : e b = k <;> simp [hk] <;> omega
    simp only [this]
    rw [nsum_add, nsum_indicator N (e b) (h b (by simp)), ih (fun b' hb' => h b' (by simp [hb']))]
    simp; omega

theorem nsum_pred_all (N : Nat) (d : Nat → Nat) (h : ∀ k, k < N → 1 ≤ d k) :
    ((List.range N).map (fun k => d k - 1)).sum + N = ((List.range N).map d).sum := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := ih (fun k hk => h k (by omega)); have := h N (by omega); omega

theorem nsum_pred_but (N i : Nat) (d : Nat → Nat) (hi : i < N) (h0 : d i = 0)
    (h : ∀ k, k < N → k ≠ i → 1 ≤ d k) :
    ((List.range N).map (fun k => d k - 1)).sum + (N - 1) = ((List.range N).map d).sum := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hN : i = N
    · subst hN
      have := nsum_pred_all i d (fun k hk => h k (by omega) (by omega)); rw [h0]; omega
    · have := ih (by omega) (fun k hk hki => h k (by omega) hki); have := h N (by omega) (Ne.symm hN); omega

/-! ### Trim SFGs keep their adder count -/

/-- A trim SFG: all branch endpoints are nodes, the input is a source and the output a sink, every node
    other than the input has an incoming branch and every node other than the output an outgoing one
    (so every node lies on an input → output path, as in all of Parhi's SFGs). -/
structure Trim (g : SFG α) : Prop where
  input_lt  : g.input < g.numNodes
  output_lt : g.output < g.numNodes
  ends_lt   : ∀ b ∈ g.branches, b.src < g.numNodes ∧ b.dst < g.numNodes
  source    : ∀ b ∈ g.branches, b.dst ≠ g.input
  sink      : ∀ b ∈ g.branches, b.src ≠ g.output
  fed       : ∀ k, k < g.numNodes → k ≠ g.input → 1 ≤ g.inDegree k
  used      : ∀ k, k < g.numNodes → k ≠ g.output → 1 ≤ g.outDegree k

theorem adderCount_trim (g : SFG α) (t : g.Trim) : g.adderCount + (g.numNodes - 1) = g.branches.length := by
  have h0 : g.inDegree g.input = 0 := by
    simp only [inDegree, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro b hb; simpa using t.source b hb
  have := nsum_pred_but g.numNodes g.input g.inDegree t.input_lt h0 t.fed
  have hc : ((List.range g.numNodes).map g.inDegree).sum = g.branches.length :=
    nsum_count g.numNodes g.branches (·.dst) (fun b hb => (t.ends_lt b hb).2)
  show ((List.range g.numNodes).map (fun k => g.inDegree k - 1)).sum + (g.numNodes - 1) = _
  omega

theorem fanoutCount_trim (g : SFG α) (t : g.Trim) : g.fanoutCount + (g.numNodes - 1) = g.branches.length := by
  have h0 : g.outDegree g.output = 0 := by
    simp only [outDegree, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro b hb; simpa using t.sink b hb
  have := nsum_pred_but g.numNodes g.output g.outDegree t.output_lt h0 t.used
  have hc : ((List.range g.numNodes).map g.outDegree).sum = g.branches.length :=
    nsum_count g.numNodes g.branches (·.src) (fun b hb => (t.ends_lt b hb).1)
  show ((List.range g.numNodes).map (fun k => g.outDegree k - 1)).sum + (g.numNodes - 1) = _
  omega

/-- **Adder count is kept** by transposing a trim SFG: adders = branches − (nodes − 1) on both sides. -/
theorem adderCount_transpose_trim (g : SFG α) (t : g.Trim) : g.transpose.adderCount = g.adderCount := by
  rw [adderCount_transpose]
  have := adderCount_trim g t; have := fanoutCount_trim g t; omega

/-! ### Exact change of the adder count for every SFG -/

/-- Number of nodes with no incoming branch (sources, including isolated nodes). -/
def sourceCount (g : SFG α) : Nat := ((List.range g.numNodes).map (fun k => if g.inDegree k = 0 then 1 else 0)).sum

/-- Number of nodes with no outgoing branch (sinks). -/
def sinkCount (g : SFG α) : Nat := ((List.range g.numNodes).map (fun k => if g.outDegree k = 0 then 1 else 0)).sum

theorem nsum_pred_count (L : List Nat) (d : Nat → Nat) :
    (L.map (fun k => d k - 1)).sum + L.length = (L.map d).sum + (L.map (fun k => if d k = 0 then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; by_cases h : d a = 0 <;> simp [h] <;> omega

/-- Adders = branches − nodes + sources (every endpoint a node). -/
theorem adderCount_formula (g : SFG α) (h : ∀ b ∈ g.branches, b.dst < g.numNodes) :
    g.adderCount + g.numNodes = g.branches.length + g.sourceCount := by
  have := nsum_pred_count (List.range g.numNodes) g.inDegree
  have hc : ((List.range g.numNodes).map g.inDegree).sum = g.branches.length := nsum_count g.numNodes g.branches (·.dst) h
  simp only [List.length_range] at this
  show ((List.range g.numNodes).map (fun k => g.inDegree k - 1)).sum + _ = _
  simp only [sourceCount]; omega

theorem fanoutCount_formula (g : SFG α) (h : ∀ b ∈ g.branches, b.src < g.numNodes) :
    g.fanoutCount + g.numNodes = g.branches.length + g.sinkCount := by
  have := nsum_pred_count (List.range g.numNodes) g.outDegree
  have hc : ((List.range g.numNodes).map g.outDegree).sum = g.branches.length := nsum_count g.numNodes g.branches (·.src) h
  simp only [List.length_range] at this
  show ((List.range g.numNodes).map (fun k => g.outDegree k - 1)).sum + _ = _
  simp only [sinkCount]; omega

/-- **Exact change of the adder count under transposition, for every SFG**:
    adders(Gᵀ) − adders(G) = #sinks(G) − #sources(G). -/
theorem adderCount_transpose_change (g : SFG α) (h : ∀ b ∈ g.branches, b.src < g.numNodes ∧ b.dst < g.numNodes) :
    (g.transpose.adderCount : Int) - g.adderCount = (g.sinkCount : Int) - g.sourceCount := by
  rw [adderCount_transpose]
  have h1 := adderCount_formula g (fun b hb => (h b hb).2)
  have h2 := fanoutCount_formula g (fun b hb => (h b hb).1)
  omega

/-- Operation count (multipliers + adders) changes by exactly the same amount: multipliers are kept. -/
theorem opCount_transpose_change (g : SFG α) (isOne : α → Bool)
    (h : ∀ b ∈ g.branches, b.src < g.numNodes ∧ b.dst < g.numNodes) :
    ((g.transpose.multiplierCount isOne + g.transpose.adderCount : Nat) : Int)
      - (g.multiplierCount isOne + g.adderCount : Nat) = (g.sinkCount : Int) - g.sourceCount := by
  have := adderCount_transpose_change g h
  rw [multiplierCount_transpose]; omega

/-- With one source and one sink (single-input single-output, nothing dangling) the change is 0. -/
theorem adderCount_transpose_siso (g : SFG α) (h : ∀ b ∈ g.branches, b.src < g.numNodes ∧ b.dst < g.numNodes)
    (hs : g.sourceCount = 1) (hk : g.sinkCount = 1) : g.transpose.adderCount = g.adderCount := by
  have := adderCount_transpose_change g h; omega

/-! ### Bounds on shared registers -/

theorem foldl_max_le (L : List Nat) (a : Nat) : L.foldl max a ≤ a + L.sum := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp only [List.foldl_cons, List.sum_cons]; have := ih (max a x); omega

theorem le_foldl_max (L : List Nat) (a : Nat) : a ≤ L.foldl max a ∧ ∀ x ∈ L, x ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => simp
  | cons y L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨by omega, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · omega
    · exact h2 x hx

theorem nsum_le (L : List Nat) (f g : Nat → Nat) (h : ∀ k ∈ L, f k ≤ g k) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; have := h a (by simp); have := ih (fun k hk => h k (by simp [hk])); omega

theorem nsum_count_w (N : Nat) (bs : List (Branch α)) (e w : Branch α → Nat) (h : ∀ b ∈ bs, e b < N) :
    ((List.range N).map (fun k => ((bs.filter (fun b => e b == k)).map w).sum)).sum = (bs.map w).sum := by
  induction bs with
  | nil => simp [nsum_zero]
  | cons b bs ih =>
    have : ∀ k, (((b :: bs).filter (fun b => e b == k)).map w).sum
        = w b * (if e b = k then 1 else 0) + ((bs.filter (fun b => e b == k)).map w).sum := by
      intro k; by_cases hk : e b = k <;> simp [hk]
    simp only [this]
    rw [nsum_add]
    have hm : ((List.range N).map (fun k => w b * (if e b = k then 1 else 0))).sum = w b := by
      have := nsum_indicator N (e b) (h b (by simp))
      have hmul : ∀ (L : List Nat) (c : Nat) (f : Nat → Nat), (L.map (fun k => c * f k)).sum = c * (L.map f).sum := by
        intro L c f; induction L with
        | nil => simp
        | cons a L ih => simp [ih, Nat.mul_add]
      rw [hmul, this, Nat.mul_one]
    rw [hm, ih (fun b' hb' => h b' (by simp [hb']))]
    simp

/-- Registers with fan-out sharing (Parhi §4.4.3, Fig. 4.11): the delays leaving a node share one
    shift register of length max w. -/
def fanoutRegisters (g : SFG α) : Nat :=
  ((List.range g.numNodes).map (fun k => ((g.branches.filter (·.src == k)).map (·.delay)).foldl max 0)).sum

/-- Shared registers never exceed the delay count. -/
theorem fanoutRegisters_le_delayCount (g : SFG α) (h : ∀ b ∈ g.branches, b.src < g.numNodes) :
    g.fanoutRegisters ≤ g.delayCount := by
  have hc := nsum_count_w g.numNodes g.branches (·.src) (·.delay) h
  calc g.fanoutRegisters ≤ ((List.range g.numNodes).map (fun k => ((g.branches.filter (·.src == k)).map (·.delay)).sum)).sum :=
        nsum_le _ _ _ (fun k _ => by have := foldl_max_le ((g.branches.filter (·.src == k)).map (·.delay)) 0; omega)
    _ = g.delayCount := hc

/-- Every single branch's delay is a lower bound. -/
theorem delay_le_fanoutRegisters (g : SFG α) (b : Branch α) (hb : b ∈ g.branches) (hsrc : b.src < g.numNodes) :
    b.delay ≤ g.fanoutRegisters := by
  have h1 : b.delay ≤ ((g.branches.filter (·.src == b.src)).map (·.delay)).foldl max 0 :=
    (le_foldl_max _ 0).2 _ (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp⟩, rfl⟩)
  have h2 : ∀ (L : List Nat) (f : Nat → Nat) (j : Nat), j ∈ L → f j ≤ (L.map f).sum := by
    intro L f j hj
    induction L with
    | nil => simp at hj
    | cons a L ih => simp only [List.map_cons, List.sum_cons]; rcases List.mem_cons.mp hj with rfl | h; · omega
                     · have := ih h; omega
  exact Nat.le_trans h1 (h2 _ (fun k => ((g.branches.filter (·.src == k)).map (·.delay)).foldl max 0) b.src (List.mem_range.mpr hsrc))

/-- **Register bound under transposition**: for G and Gᵀ alike, any branch delay ≤ shared registers
    ≤ delay count, and the delay count is the same for both. -/
theorem fanoutRegisters_transpose_bounds (g : SFG α) (h : ∀ b ∈ g.branches, b.src < g.numNodes ∧ b.dst < g.numNodes) :
    g.transpose.fanoutRegisters ≤ g.delayCount ∧ g.fanoutRegisters ≤ g.delayCount ∧
    ∀ b ∈ g.branches, b.delay ≤ g.fanoutRegisters ∧ b.delay ≤ g.transpose.fanoutRegisters := by
  have hT : ∀ b ∈ g.transpose.branches, b.src < g.transpose.numNodes := by
    intro b hb; simp only [transpose, List.mem_map] at hb; obtain ⟨b0, hb0, rfl⟩ := hb; exact (h b0 hb0).2
  refine ⟨?_, fanoutRegisters_le_delayCount g (fun b hb => (h b hb).1), fun b hb => ⟨delay_le_fanoutRegisters g b hb (h b hb).1, ?_⟩⟩
  · rw [← delayCount_transpose]; exact fanoutRegisters_le_delayCount _ hT
  · have hb' : ({ b with src := b.dst, dst := b.src } : Branch α) ∈ g.transpose.branches := by
      simp only [transpose]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
    exact delay_le_fanoutRegisters g.transpose ({ b with src := b.dst, dst := b.src } : Branch α) hb' (h b hb).2

/-! ### Counterexamples -/

/-- x → y with gain 2, plus a dangling branch x → d with gain 3 (d feeds nothing). -/
def danglingSFG : SFG Int :=
  { numNodes := 3, input := 0, output := 1, branches := [⟨0, 1, 2, 0⟩, ⟨0, 2, 3, 0⟩] }

/-- Without trimness the adder count can change: 0 adders before, 1 after (the old fan-out at x
    becomes a sum at x, adding the always-zero dangling node). -/
theorem adders_change_untrimmed : danglingSFG.adderCount = 0 ∧ danglingSFG.transpose.adderCount = 1 := by
  decide

/-- x → a with z⁻¹, x → b with z⁻², a → y (×3), b → y (×5): a trim SFG. -/
def fanoutDelaySFG : SFG Int :=
  { numNodes := 4, input := 0, output := 3,
    branches := [⟨0, 1, 1, 1⟩, ⟨0, 2, 1, 2⟩, ⟨1, 3, 3, 0⟩, ⟨2, 3, 5, 0⟩] }

/-- Shared registers are not kept: 2 before (one shift register z⁻¹z⁻¹ at x), 3 after (z⁻¹ at a and
    z⁻² at b), although the delay count is 3 on both sides. -/
theorem fanoutRegisters_change :
    fanoutDelaySFG.fanoutRegisters = 2 ∧ fanoutDelaySFG.transpose.fanoutRegisters = 3 ∧
    fanoutDelaySFG.delayCount = 3 ∧ fanoutDelaySFG.transpose.delayCount = 3 := by
  decide

theorem one_le_inDegree (g : SFG α) (br : Branch α) (h : br ∈ g.branches) (k : Nat) (hk : br.dst = k) :
    1 ≤ g.inDegree k := by
  simp only [inDegree]
  apply List.length_pos_iff_exists_mem.mpr
  exact ⟨br, List.mem_filter.mpr ⟨h, by simp [hk]⟩⟩

theorem one_le_outDegree (g : SFG α) (br : Branch α) (h : br ∈ g.branches) (k : Nat) (hk : br.src = k) :
    1 ≤ g.outDegree k := by
  simp only [outDegree]
  apply List.length_pos_iff_exists_mem.mpr
  exact ⟨br, List.mem_filter.mpr ⟨h, by simp [hk]⟩⟩

/-- The direct-form FIR SFG (Fig. 1.22a) is trim for every M ≥ 1. -/
theorem firDirect_trim (b : List Int) (hM : 0 < b.length) : (firDirectSFG b).Trim where
  input_lt := by simp [firDirectSFG]
  output_lt := by simp [firDirectSFG]
  ends_lt := by
    intro br hbr
    simp [firDirectSFG] at hbr ⊢
    rcases hbr with h | ⟨i, _, rfl⟩ | ⟨k, _, rfl⟩ | ⟨i, _, rfl⟩ | h <;> (try subst h) <;> simp <;> omega
  source := firDirect_source b
  sink := firDirect_sink b
  fed := by
    intro k hk hk0
    simp only [firDirectSFG] at hk hk0
    by_cases h1 : k = 1
    · exact one_le_inDegree _ ⟨0, 1, 1, 0⟩ (by simp [firDirectSFG]) k h1.symm
    by_cases h2 : k ≤ b.length
    · exact one_le_inDegree _ ⟨1 + (k - 2), 1 + (k - 2) + 1, 1, 1⟩
        (by simp only [firDirectSFG]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k - 2, List.mem_range.mpr (by omega), rfl⟩))))) k (by simp; omega)
    by_cases h3 : k ≤ 2 * b.length
    · exact one_le_inDegree _ ⟨1 + (k - 1 - b.length), 1 + b.length + (k - 1 - b.length), coeffs b (k - 1 - b.length), 0⟩
        (by simp only [firDirectSFG]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k - 1 - b.length, List.mem_range.mpr (by omega), rfl⟩)))) k (by simp; omega)
    · exact one_le_inDegree _ ⟨2 * b.length, 2 * b.length + 1, 1, 0⟩ (by simp [firDirectSFG]) k (by simp; omega)
  used := by
    intro k hk hk0
    simp only [firDirectSFG] at hk hk0
    by_cases h1 : k = 0
    · exact one_le_outDegree _ ⟨0, 1, 1, 0⟩ (by simp [firDirectSFG]) k h1.symm
    by_cases h2 : k ≤ b.length
    · exact one_le_outDegree _ ⟨1 + (k - 1), 1 + b.length + (k - 1), coeffs b (k - 1), 0⟩
        (by simp only [firDirectSFG]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩)))) k (by simp; omega)
    by_cases h3 : k < 2 * b.length
    · exact one_le_outDegree _ ⟨1 + b.length + (k - 1 - b.length), 1 + b.length + (k - 1 - b.length) + 1, 1, 0⟩
        (by simp only [firDirectSFG]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k - 1 - b.length, List.mem_range.mpr (by omega), rfl⟩))) k (by simp; omega)
    · exact one_le_outDegree _ ⟨2 * b.length, 2 * b.length + 1, 1, 0⟩ (by simp [firDirectSFG]) k (by simp; omega)

/-- For every M ≥ 1 the direct and transposed FIR forms have the same number of adders. -/
theorem fir_adderCount_transpose (b : List Int) (hM : 0 < b.length) :
    (firTransposedSFG b).adderCount = (firDirectSFG b).adderCount :=
  adderCount_transpose_trim _ (firDirect_trim b hM)

/-- The FIR direct form is trim, so its transposed form has the same number of adders. -/
example : (firDirectSFG [1, -2, 3, 4]).transpose.adderCount = (firDirectSFG [1, -2, 3, 4]).adderCount := by
  decide

end SFG
end DSP
