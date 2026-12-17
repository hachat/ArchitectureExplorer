/-
  Part 12: cutsets and feed-forward cutsets; pipelining on a feed-forward cutset.
  Parhi §3.2, printed p. 66–68 [pdf 83–85], Fig. 3.3 (p. 65) and Fig. 3.4 (p. 67).

  Book, p. 66: "The pipelining latches can only be placed across any feed-forward cutset of the graph.
  … Cutset: A cutset is a set of edges of a graph such that if these edges are removed from the graph,
  the graph becomes disjoint. Feed-forward Cutset: A cutset is called a feed-forward cutset if the data
  move in the forward direction on all the edges of the cutset. … We can arbitrarily place latches on a
  feed-forward cutset of any FIR filter structure without affecting the functionality of the algorithm."
  p. 68: "pipelining latches should be inserted on all the edges in the feed-forward cutset." "In the
  2-level pipelined system, the number of delay elements in any path from the input to the output is
  increased by 1."
  Ch. 4, p. 97 [113] (on DFGs): "A cutset is a set of edges that can be removed from the graph to create 2
  disconnected subgraphs." p. 99 [115]: "Pipelining is a special case of cutset retiming where there are no
  edges in the cutset from the subgraph G2 to the subgraph G1 … These cutsets are referred to as
  feed-forward cutsets."

  Which graph? A cutset only uses the nodes and the direction of the edges, so it is defined in the same
  way on an SFG (branches) and on a DFG (edges); the book uses it on an SFG in Example 3.2.1 and on DFGs
  for retiming in Ch. 4. The two halves of the claim live at two levels:
  * function: latches on every edge of a feed-forward cutset only delay the output by one sample. This
    needs the semantics, proved here for every SFG (`latchCut_response`);
  * timing: the critical path shrinks. This needs node times, so it is a DFG statement (Fig. 3.4: 4 → 2 u.t.).

  Formalization. A cut is given by a node set `S` (a Bool predicate): its cutset is the set of edges with
  exactly one end in `S`. Removing it leaves no edge between `S` and the rest (`cutset_removed_disjoint`):
  the book's "the graph becomes disjoint". It is feed-forward when every cutset edge goes from `S` to the
  rest, i.e. no edge enters `S` from outside.
-/
import DspKb.Transpose
import DspKb.Timing

namespace DSP

/-- An edge `u → v` crosses the cut `S` when exactly one of its ends lies in `S`. -/
def Crosses (S : Nat → Bool) (u v : Nat) : Bool := S u != S v

/-! ### On an SFG -/
namespace SFG
variable {α : Type}

/-- `S` is a proper cut: it contains some node and misses some node. -/
def IsCut (g : SFG α) (S : Nat → Bool) : Prop :=
  (∃ u, u < g.numNodes ∧ S u = true) ∧ (∃ v, v < g.numNodes ∧ S v = false)

/-- The cutset of `S`: the branches with exactly one end in `S` (p. 66). -/
def cutset (g : SFG α) (S : Nat → Bool) : List (Branch α) := g.branches.filter (fun b => Crosses S b.src b.dst)

/-- The graph with the cutset removed. -/
def removeCutset (g : SFG α) (S : Nat → Bool) : SFG α :=
  { g with branches := g.branches.filter (fun b => !Crosses S b.src b.dst) }

/-- Removing the cutset disconnects `S` from the rest: no remaining branch joins the two sides. -/
theorem cutset_removed_disjoint (g : SFG α) (S : Nat → Bool) :
    ∀ b ∈ (g.removeCutset S).branches, S b.src = S b.dst := by
  intro b hb
  simp only [removeCutset, List.mem_filter, Crosses, Bool.not_eq_true', bne_eq_false_iff_eq] at hb
  exact hb.2

/-- Feed-forward cutset: data move forward on every cutset edge, from `S` to the rest (p. 66). -/
def FeedForward (g : SFG α) (S : Nat → Bool) : Prop := ∀ b ∈ g.branches, S b.dst = true → S b.src = true

instance (g : SFG α) (S : Nat → Bool) : Decidable (g.FeedForward S) :=
  inferInstanceAs (Decidable (∀ b ∈ g.branches, S b.dst = true → S b.src = true))

theorem feedForward_iff (g : SFG α) (S : Nat → Bool) :
    g.FeedForward S ↔ ∀ b ∈ g.cutset S, S b.src = true ∧ S b.dst = false := by
  constructor
  · intro h b hb
    simp only [cutset, List.mem_filter, Crosses, bne_iff_ne, ne_eq] at hb
    obtain ⟨hmem, hne⟩ := hb
    cases hs : S b.src <;> cases hd : S b.dst
    · simp [hs, hd] at hne
    · simp [h b hmem hd] at hs
    · exact ⟨rfl, rfl⟩
    · simp [hs, hd] at hne
  · intro h b hb hd
    by_cases hs : S b.src = true
    · exact hs
    · have : b ∈ g.cutset S := by simp [cutset, Crosses, hd, hs, hb]
      simp [(h b this).2] at hd

/-- Place one latch (unit delay) on every edge of the cutset of `S`. -/
def latchCut (g : SFG α) (S : Nat → Bool) : SFG α :=
  { g with branches := g.branches.map (fun b => if Crosses S b.src b.dst then { b with delay := b.delay + 1 } else b) }

theorem latchCut_delayCount_le (g : SFG α) (S : Nat → Bool) :
    g.delayCount ≤ (g.latchCut S).delayCount := by
  simp only [delayCount, latchCut, List.map_map]
  induction g.branches with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp]
    split <;> simp <;> omega

theorem delay_one_mul (c : Int) (F : Signal Int) (n : Nat) :
    delay 1 (fun m => c * F m) n = c * delay 1 F n := by
  by_cases h : 1 ≤ n <;> simp [delay, h]

/-- **Pipelining on a feed-forward cutset (node level).** If `S` is feed-forward and contains the input,
    then after a latch is placed on every cutset edge, nodes in `S` carry the same signal and nodes
    outside `S` carry their old signal delayed by one sample. -/
theorem latchCut_nodeSignal (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) (hin : S g.input = true)
    (x : Signal Int) : ∀ fuel k, (g.latchCut S).nodeSignal x fuel k =
      if S k then g.nodeSignal x fuel k else delay 1 (g.nodeSignal x fuel k) := by
  intro fuel
  induction fuel with
  | zero => intro k; funext n; cases S k <;> simp [nodeSignal]
  | succ fuel ih =>
    intro k
    funext n
    by_cases hk : k = g.input
    · subst hk; simp [nodeSignal, latchCut, hin]
    have hk' : k ≠ (g.latchCut S).input := hk
    have hfil : ((g.latchCut S).branches.filter (·.dst == k)) =
        (g.branches.filter (·.dst == k)).map
          (fun b => if Crosses S b.src b.dst then { b with delay := b.delay + 1 } else b) := by
      simp only [latchCut, List.filter_map]
      congr 1
      apply List.filter_congr
      intro b _
      simp only [Function.comp]; split <;> rfl
    simp only [nodeSignal, hk', if_false, hfil, List.map_map]
    cases hS : S k
    · -- k outside S: every incoming term gains exactly one delay
      simp only [Bool.false_eq_true, if_false]
      show _ = delay 1 (nodeSignal g x (fuel + 1) k) n
      have : nodeSignal g x (fuel + 1) k = fun m => ((g.branches.filter (·.dst == k)).map
          (fun b => b.gain * delay b.delay (nodeSignal g x fuel b.src) m)).sum := by
        funext m; simp [nodeSignal, hk]
      rw [this, delay_lsum]
      apply lsum_congr
      intro b hb
      simp only [List.mem_filter, beq_iff_eq] at hb
      simp only [Function.comp]
      cases hs : S b.src
      · have hc : Crosses S b.src b.dst = false := by simp [Crosses, hs, hb.2, hS]
        simp only [hc, Bool.false_eq_true, if_false]
        rw [ih b.src]; simp only [hs, Bool.false_eq_true, if_false]
        rw [delay_one_mul, delay_delay, delay_delay, Nat.add_comm b.delay 1]
      · have hc : Crosses S b.src b.dst = true := by simp [Crosses, hs, hb.2, hS]
        simp only [hc, if_true]
        rw [ih b.src]; simp only [hs, if_true]
        rw [delay_one_mul, delay_delay, Nat.add_comm b.delay 1]
    · -- k inside S: feed-forward, so every incoming branch starts in S and is unchanged
      simp only [hk, if_false]
      apply lsum_congr
      intro b hb
      simp only [List.mem_filter, beq_iff_eq] at hb
      have hs : S b.src = true := hff b hb.1 (by rw [hb.2]; exact hS)
      have hc : Crosses S b.src b.dst = false := by simp [Crosses, hs, hb.2, hS]
      simp only [Function.comp, hc, Bool.false_eq_true, if_false]
      rw [ih b.src]; simp only [hs, if_true]

/-- **Feed-forward cutset pipelining preserves the function** (p. 66–68): with the input in `S` and the
    output outside, latches on all edges of a feed-forward cutset give the same output one sample later. -/
theorem latchCut_response (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) (hin : S g.input = true)
    (hout : S g.output = false) (x : Signal Int) :
    (g.latchCut S).response x = delay 1 (g.response x) := by
  simp only [response]
  rw [latchCut_nodeSignal g S hff hin x]
  simp [latchCut, hout]

/-! ### Fig. 3.4 (Example 3.2.1, p. 66–68) as an SFG

  Nodes 0 … 5 are A₁ … A₆ (each node sums its inputs, all gains 1). Input A₁, output A₆.
  Edges (Fig. 3.4a): A₁→A₂, A₁→A₃ (D), A₂→A₄ (D), A₃→A₄, A₃→A₅, A₅→A₄, A₄→A₆, A₅→A₆.
  The dashed line of Fig. 3.4(b, c) is the cut S = {A₁, A₃, A₅}; its cutset is
  {A₁→A₂, A₃→A₄, A₅→A₄, A₅→A₆}, all from S to the rest: a feed-forward cutset. -/

def fig34 : SFG Int :=
  { numNodes := 6, input := 0, output := 5,
    branches := [⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 1⟩, ⟨1, 3, 1, 1⟩, ⟨2, 3, 1, 0⟩,
                 ⟨2, 4, 1, 0⟩, ⟨4, 3, 1, 0⟩, ⟨3, 5, 1, 0⟩, ⟨4, 5, 1, 0⟩] }

/-- The cut of the dashed line: S = {A₁, A₃, A₅}. -/
def fig34Cut : Nat → Bool := fun v => v == 0 || v == 2 || v == 4

theorem fig34_isCut : fig34.IsCut fig34Cut := ⟨⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩

/-- Its cutset has the four edges A₁→A₂, A₃→A₄, A₅→A₄, A₅→A₆. -/
theorem fig34_cutset : (fig34.cutset fig34Cut).map (fun b => (b.src, b.dst)) = [(0, 1), (2, 3), (4, 3), (4, 5)] := by
  decide

theorem fig34_feedForward : fig34.FeedForward fig34Cut := by decide

/-- Fig. 3.4(c): latches on all four cutset edges (valid pipelining). -/
def fig34c : SFG Int := fig34.latchCut fig34Cut

/-- Fig. 3.4(c) computes the output of Fig. 3.4(a) one sample later, for every input. -/
theorem fig34c_response (x : Signal Int) : fig34c.response x = delay 1 (fig34.response x) :=
  latchCut_response fig34 fig34Cut fig34_feedForward rfl rfl x

/-- Fig. 3.4(b): only 3 latches across the cutset; A₁→A₂ was left without one. -/
def fig34b : SFG Int :=
  { fig34 with branches := [⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 1⟩, ⟨1, 3, 1, 1⟩, ⟨2, 3, 1, 1⟩,
                            ⟨2, 4, 1, 0⟩, ⟨4, 3, 1, 1⟩, ⟨3, 5, 1, 0⟩, ⟨4, 5, 1, 1⟩] }

/-- Impulse responses: (a) 4δ(n − 1); (b) δ(n − 1) + 3δ(n − 2). -/
theorem fig34_impulse : (List.range 4).map (fig34.response impulse) = [0, 4, 0, 0] := by decide
theorem fig34b_impulse : (List.range 4).map (fig34b.response impulse) = [0, 1, 3, 0] := by decide
theorem fig34c_impulse : (List.range 4).map (fig34c.response impulse) = [0, 0, 4, 0] := by decide

/-- **Fig. 3.4(b) is not a valid pipelining** (p. 68: "the functionality has been changed"): its output
    is not the output of (a) delayed by any number of samples. -/
theorem fig34b_invalid : ∀ k, fig34b.response impulse ≠ delay k (fig34.response impulse) := by
  intro k h
  have h1 := congrFun h 1
  have hb : fig34b.response impulse 1 = 1 := by decide
  match k with
  | 0 => have : fig34.response impulse 1 = 4 := by decide
         simp [delay, hb, this] at h1
  | 1 => have : fig34.response impulse 0 = 0 := by decide
         simp [delay, hb, this] at h1
  | k + 2 => simp [delay, hb] at h1

/-- A cut that is not feed-forward: S = {A₁, A₂, A₄}. A₃→A₄ and A₅→A₄ enter S from outside. -/
def fig34BackCut : Nat → Bool := fun v => v == 0 || v == 1 || v == 3

theorem fig34_backCut_isCut : fig34.IsCut fig34BackCut := ⟨⟨0, by decide, rfl⟩, ⟨2, by decide, rfl⟩⟩
theorem fig34_backCut_not_feedForward : ¬ fig34.FeedForward fig34BackCut := by decide

/-- Latches on all edges of that (not feed-forward) cutset change the function: 2δ(n − 2) + 2δ(n − 4),
    not a delayed copy of 4δ(n − 1). So the feed-forward condition cannot be dropped. -/
theorem fig34_backCut_impulse :
    (List.range 6).map ((fig34.latchCut fig34BackCut).response impulse) = [0, 0, 2, 0, 2, 0] := by decide

theorem fig34_backCut_invalid : ∀ k, (fig34.latchCut fig34BackCut).response impulse ≠ delay k (fig34.response impulse) := by
  intro k h
  have h2 := congrFun h 2
  have hb : (fig34.latchCut fig34BackCut).response impulse 2 = 2 := by decide
  match k with
  | 0 => have : fig34.response impulse 2 = 0 := by decide
         simp [delay, hb, this] at h2
  | 1 => have : fig34.response impulse 1 = 4 := by decide
         simp [delay, hb, this] at h2
  | 2 => have : fig34.response impulse 0 = 0 := by decide
         simp [delay, hb, this] at h2
  | k + 3 => simp [delay, hb] at h2

end SFG

/-! ### On a DFG: the same definitions, and the timing effect -/
namespace DFG

def IsCut (g : DFG) (S : Nat → Bool) : Prop :=
  (∃ u, u < g.numNodes ∧ S u = true) ∧ (∃ v, v < g.numNodes ∧ S v = false)
def cutset (g : DFG) (S : Nat → Bool) : List DFGEdge := g.edges.filter (fun e => Crosses S e.src e.dst)
def FeedForward (g : DFG) (S : Nat → Bool) : Prop := ∀ e ∈ g.edges, S e.dst = true → S e.src = true
instance (g : DFG) (S : Nat → Bool) : Decidable (g.FeedForward S) :=
  inferInstanceAs (Decidable (∀ e ∈ g.edges, S e.dst = true → S e.src = true))
def latchCut (g : DFG) (S : Nat → Bool) : DFG :=
  { g with edges := g.edges.map (fun e => if Crosses S e.src e.dst then { e with delay := e.delay + 1 } else e) }

/-- Arrival-time check with the edge condition stated over the edge list (decidable for a concrete DFG). -/
theorem clockFeasible_of_arrival' (g : DFG) (arr : Nat → Nat) (B : Nat) (h0 : ∀ v, g.time v ≤ arr v)
    (h1 : ∀ e ∈ g.edges, e.delay = 0 → arr e.src + g.time e.dst ≤ arr e.dst) (hB : ∀ v, arr v ≤ B) :
    g.ClockFeasible B :=
  clockFeasible_of_arrival g arr B h0 (fun _ _ ⟨e, he, hs, hd, h0⟩ => hs ▸ hd ▸ h1 e he h0) hB

/-- Fig. 3.4 as a DFG: each node A₁ … A₆ takes 1 u.t. (Example 3.2.1). -/
def fig34 : DFG :=
  { numNodes := 6, time := fun v => if v < 6 then 1 else 0,
    edges := [⟨0, 1, 0⟩, ⟨0, 2, 1⟩, ⟨1, 3, 1⟩, ⟨2, 3, 0⟩, ⟨2, 4, 0⟩, ⟨4, 3, 0⟩, ⟨3, 5, 0⟩, ⟨4, 5, 0⟩] }

theorem fig34_feedForward : fig34.FeedForward SFG.fig34Cut := by decide

/-- Lemmas for a 6-node DFG with arrival times given as a list. -/
theorem arr6_time (l : List Nat) (hl : ∀ v < 6, 1 ≤ l.getD v 0) : ∀ v, fig34.time v ≤ l.getD v 0 := by
  intro v; simp only [fig34]; split
  · exact hl v (by omega)
  · exact Nat.zero_le _

theorem getD_le (l : List Nat) (B : Nat) (h : ∀ a ∈ l, a ≤ B) : ∀ v, l.getD v 0 ≤ B := by
  intro v
  rw [List.getD_eq_getElem?_getD]
  cases hv : l[v]? with
  | none => simp
  | some a => simp only [Option.getD_some]; exact h a (List.mem_of_getElem? hv)

/-- **Example 3.2.1(a)**: the critical path of Fig. 3.4(a) is A₃ → A₅ → A₄ → A₆, 4 u.t. -/
theorem fig34_criticalPath : fig34.CriticalPath 4 := by
  refine ⟨clockFeasible_of_arrival' _ (fun v => [1, 2, 1, 3, 2, 4].getD v 0) 4
      (arr6_time _ (by decide)) (by decide) (getD_le _ 4 (by decide)), [2, 4, 3, 5], ?_, by decide⟩
  exact ⟨⟨⟨2, 4, 0⟩, by decide, rfl, rfl, rfl⟩, ⟨⟨4, 3, 0⟩, by decide, rfl, rfl, rfl⟩, ⟨⟨3, 5, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩

/-- **Fig. 3.4(c)**: after pipelining on the feed-forward cutset the critical path is 2 u.t. -/
theorem fig34c_criticalPath : (fig34.latchCut SFG.fig34Cut).CriticalPath 2 := by
  refine ⟨clockFeasible_of_arrival' _ (fun v => [1, 1, 1, 1, 2, 2].getD v 0) 2
      (arr6_time _ (by decide)) (by decide) (getD_le _ 2 (by decide)), [2, 4], ?_, by decide⟩
  exact ⟨⟨⟨2, 4, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩

/-- Fig. 3.4(b) also reaches 2 u.t., but it is not a valid pipelining (`SFG.fig34b_invalid`). -/
def fig34b : DFG :=
  { fig34 with edges := [⟨0, 1, 0⟩, ⟨0, 2, 1⟩, ⟨1, 3, 1⟩, ⟨2, 3, 1⟩, ⟨2, 4, 0⟩, ⟨4, 3, 1⟩, ⟨3, 5, 0⟩, ⟨4, 5, 1⟩] }

theorem fig34b_criticalPath : fig34b.CriticalPath 2 := by
  refine ⟨clockFeasible_of_arrival' _ (fun v => [1, 2, 1, 1, 2, 2].getD v 0) 2
      (arr6_time _ (by decide)) (by decide) (getD_le _ 2 (by decide)), [0, 1], ?_, by decide⟩
  exact ⟨⟨⟨0, 1, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩

end DFG

/-! ### Which side of the cut does the gain go? (gain, latch and memoryless nodes)

  In an SFG the multiplier is the edge itself (gain c on the branch), so a cut through that branch has
  no "side" for the gain: c·z⁻¹ = z⁻¹·c (`gain_latch_comm`). In a DFG the multiplier is a node, so a cut
  puts it on one side, and the latch lands on its input or on its output. For the function this does not
  matter, as long as the node is memoryless and maps 0 to 0 (`memoryless_latch_comm`); a register starts
  at 0, so a node with f(0) ≠ 0 is the exception (`latch_offset_counterexample`). For timing it matters:
  the latch splits a different path (`whichSide_*`). -/

/-- SFG: a latch before or after a gain gives the same signal. -/
theorem gain_latch_comm (c : Int) (Y : Signal Int) : (fun n => c * delay 1 Y n) = delay 1 (fun n => c * Y n) := by
  funext n; rw [SFG.delay_one_mul]

/-- Delays on one edge have no order: the new latch before or after the existing `d` delays is the same. -/
theorem latch_delay_comm (d : Nat) (Y : Signal Int) : delay 1 (delay d Y) = delay d (delay 1 Y) := by
  rw [delay_delay, delay_delay, Nat.add_comm]

/-- DFG: a latch moves through any memoryless node `f` with `f 0 = 0`. -/
theorem memoryless_latch_comm (f : Int → Int) (hf : f 0 = 0) (Y : Signal Int) :
    (fun n => f (delay 1 Y n)) = delay 1 (fun n => f (Y n)) := by
  funext n; by_cases h : 1 ≤ n <;> simp [delay, h, hf]

namespace FnDFG

/-- Feed-forward cut and latches on its cutset, for DFGs whose nodes apply any function. -/
def FeedForward (g : FnDFG) (S : Nat → Bool) : Prop := ∀ e ∈ g.edges, S e.dst = true → S e.src = true
instance (g : FnDFG) (S : Nat → Bool) : Decidable (g.FeedForward S) :=
  inferInstanceAs (Decidable (∀ e ∈ g.edges, S e.dst = true → S e.src = true))
def latchCut (g : FnDFG) (S : Nat → Bool) : FnDFG :=
  { g with edges := g.edges.map (fun e => if Crosses S e.src e.dst then { e with delay := e.delay + 1 } else e) }

theorem eval_succ (g : FnDFG) (x : Signal Int) (f v n : Nat) (hv : v ≠ g.input) :
    g.eval x (f + 1) v n = g.fn v ((g.edges.map (fun e => if e.dst = v then delay e.delay (g.eval x f e.src) n else 0)).sum) := by
  simp [eval, hv]
theorem latchCut_edges (g : FnDFG) (S : Nat → Bool) : (g.latchCut S).edges =
    g.edges.map (fun e => if Crosses S e.src e.dst then { e with delay := e.delay + 1 } else e) := rfl
theorem latchCut_fn (g : FnDFG) (S : Nat → Bool) : (g.latchCut S).fn = g.fn := rfl

theorem latchEdge_src (S : Nat → Bool) (e : DFGEdge) :
    (if Crosses S e.src e.dst then { e with delay := e.delay + 1 } else e).src = e.src := by split <;> rfl
theorem latchEdge_dst (S : Nat → Bool) (e : DFGEdge) :
    (if Crosses S e.src e.dst then { e with delay := e.delay + 1 } else e).dst = e.dst := by split <;> rfl

/-- **Pipelining a DFG with arbitrary (nonlinear) memoryless nodes.** On a feed-forward cut containing the
    input, if every node outside the cut maps 0 to 0, nodes in the cut keep their signal and nodes outside
    are delayed by one sample. -/
theorem latchCut_eval (g : FnDFG) (S : Nat → Bool) (hff : g.FeedForward S) (hin : S g.input = true)
    (h0 : ∀ v, S v = false → g.fn v 0 = 0) (x : Signal Int) :
    ∀ f v, (g.latchCut S).eval x f v = if S v then g.eval x f v else delay 1 (g.eval x f v) := by
  intro f
  induction f with
  | zero => intro v; funext n; cases S v <;> simp [eval]
  | succ f ih =>
    intro v; funext n
    by_cases hv : v = g.input
    · subst hv; simp [eval, latchCut, hin]
    have hv' : v ≠ (g.latchCut S).input := hv
    rw [eval_succ _ x f v n hv']
    simp only [latchCut_edges, latchCut_fn, List.map_map, Function.comp_def, latchEdge_src, latchEdge_dst]
    cases hS : S v
    · simp only [Bool.false_eq_true, if_false]
      by_cases h1 : 1 ≤ n
      · simp only [delay, h1, if_true]
        rw [eval_succ _ x f v (n - 1) hv]
        congr 1
        apply lsum_congr
        intro e he
        by_cases hd : e.dst = v
        · simp only [hd, if_true]
          rw [ih e.src]
          cases hs : S e.src
          · have hc : Crosses S e.src v = false := by simp [Crosses, hs, hS]
            simp only [hc, Bool.false_eq_true, if_false]
            simp only [delay]
            by_cases h2 : e.delay ≤ n
            · by_cases h3 : 1 ≤ n - e.delay
              · simp only [h2, h3, if_true, show e.delay ≤ n - 1 by omega, show n - e.delay - 1 = n - 1 - e.delay by omega]
              · simp only [h2, h3, if_true, if_false, show ¬ e.delay ≤ n - 1 by omega]
            · simp only [h2, if_false, show ¬ e.delay ≤ n - 1 by omega]
          · have hc : Crosses S e.src v = true := by simp [Crosses, hs, hS]
            simp only [hc, if_true, delay]
            by_cases h2 : e.delay + 1 ≤ n
            · simp only [h2, if_true, show e.delay ≤ n - 1 by omega, show n - (e.delay + 1) = n - 1 - e.delay by omega]
            · simp only [h2, if_false, show ¬ e.delay ≤ n - 1 by omega]
        · simp [hd]
      · have hd0 : ∀ Y : Signal Int, delay 1 Y n = 0 := fun Y => by simp [delay, h1]
        rw [hd0]
        have : ∀ e ∈ g.edges, (if e.dst = v then
            delay (if Crosses S e.src e.dst = true then { e with delay := e.delay + 1 } else e).delay
              ((g.latchCut S).eval x f e.src) n else 0) = 0 := by
          intro e _
          split
          · rw [ih e.src]
            have hn : n = 0 := by omega
            subst hn
            split <;> split <;> simp_all [delay, Crosses]
          · rfl
        rw [lsum_congr _ _ (fun _ => 0) this, lsum_zero]
        exact h0 v hS
    · simp only [if_true]
      rw [eval_succ _ x f v n hv]
      congr 1
      apply lsum_congr
      intro e he
      by_cases hd : e.dst = v
      · have hs : S e.src = true := hff e he (by rw [hd]; exact hS)
        have hc : Crosses S e.src v = false := by simp [Crosses, hs, hS]
        simp only [hd, if_true, hc, Bool.false_eq_true, if_false]
        rw [ih e.src]; simp only [hs, if_true]
      · simp [hd]

theorem latchCut_response (g : FnDFG) (S : Nat → Bool) (hff : g.FeedForward S) (hin : S g.input = true)
    (hout : S g.output = false) (h0 : ∀ v, S v = false → g.fn v 0 = 0) (x : Signal Int) :
    (g.latchCut S).response x = delay 1 (g.response x) := by
  simp only [response]
  rw [latchCut_eval g S hff hin h0 x]
  simp [latchCut, hout]

/-- Why `f 0 = 0` is needed: a node computing a + 1. A latch before it outputs 0 + 1 = 1 at n = 0,
    a latch after it outputs 0 (the register's initial value). -/
def offsetDemo : FnDFG := { numNodes := 2, input := 0, output := 1, edges := [⟨0, 1, 0⟩], fn := fun _ a => a + 1 }

theorem latch_offset_counterexample :
    (offsetDemo.latchCut (fun v => v == 0)).response impulse ≠ delay 1 (offsetDemo.response impulse) := by
  intro h
  have := congrFun h 0
  revert this; decide

/-! #### Which side of the multiplier: same function, different critical path

  y(n) = 3·x(n) + x(n − 1). Nodes: 0 = x, 1 = multiplier ×3 (T_M = 2), 2 = adder (T_A = 1), output.
  Cut "before": S = {x}, the latch lands on the multiplier's input. Cut "after": S = {x, ×3}, the latch
  lands on its output. In the SFG both are the same branch x → adder with gain 3 (`gain_latch_comm`). -/

def whichSide : FnDFG :=
  { numNodes := 3, input := 0, output := 2, edges := [⟨0, 1, 0⟩, ⟨1, 2, 0⟩, ⟨0, 2, 1⟩],
    fn := fun v a => if v = 1 then 3 * a else a }
def cutBefore : Nat → Bool := fun v => v == 0
def cutAfter : Nat → Bool := fun v => v == 0 || v == 1

theorem whichSide_h0 (S : Nat → Bool) : ∀ v, S v = false → whichSide.fn v 0 = 0 := by
  intro v _; simp [whichSide]

theorem whichSide_before_response (x : Signal Int) :
    (whichSide.latchCut cutBefore).response x = delay 1 (whichSide.response x) :=
  latchCut_response _ _ (by decide) rfl rfl (whichSide_h0 _) x
theorem whichSide_after_response (x : Signal Int) :
    (whichSide.latchCut cutAfter).response x = delay 1 (whichSide.response x) :=
  latchCut_response _ _ (by decide) rfl rfl (whichSide_h0 _) x

/-! #### Fig. 3.3 (p. 65): the pipelined 3-tap FIR and variants of its cut

  y(n) = a·x(n) + b·x(n − 1) + c·x(n − 2). Nodes: 0 = x, 1 = ×a, 2 = ×b, 3 = ×c, 4 = adder 1 ("node 1" of
  Table 3.1), 5 = adder 2 (output). The delay line is carried by edge weights: x → ×b has 1 delay,
  x → ×c has 2. -/

def fig33 (a b c : Int) : FnDFG :=
  { numNodes := 6, input := 0, output := 5,
    edges := [⟨0, 1, 0⟩, ⟨0, 2, 1⟩, ⟨0, 3, 2⟩, ⟨1, 4, 0⟩, ⟨2, 4, 0⟩, ⟨4, 5, 0⟩, ⟨3, 5, 0⟩],
    fn := fun v t => [1, a, b, c, 1, 1].getD v 1 * t }

theorem fig33_h0 (a b c : Int) (S : Nat → Bool) : ∀ v, S v = false → (fig33 a b c).fn v 0 = 0 := by
  intro v _; simp [fig33]

/-- The book's cut (dashed line of Fig. 3.3): S = {x, ×a, ×b, adder 1}. Its cutset is x → ×c (the latch
    after the two existing delays) and adder 1 → adder 2. -/
def fig33BookCut : Nat → Bool := fun v => v == 0 || v == 1 || v == 2 || v == 4
/-- Same cut, but ×c on the left: the latch goes on ×c's output instead of its input. -/
def fig33AfterMulCut : Nat → Bool := fun v => v == 0 || v == 1 || v == 2 || v == 3 || v == 4
/-- A cut right at the input: S = {x}. Feed-forward, but it does not split the long path. -/
def fig33InputCut : Nat → Bool := fun v => v == 0

theorem fig33_impulse : (List.range 4).map ((fig33 1 2 3).response impulse) = [1, 2, 3, 0] := by decide

theorem fig33_book_response (a b c : Int) (x : Signal Int) :
    ((fig33 a b c).latchCut fig33BookCut).response x = delay 1 ((fig33 a b c).response x) :=
  latchCut_response _ _ (by simp only [FeedForward, fig33]; decide) rfl rfl (fig33_h0 a b c _) x
theorem fig33_afterMul_response (a b c : Int) (x : Signal Int) :
    ((fig33 a b c).latchCut fig33AfterMulCut).response x = delay 1 ((fig33 a b c).response x) :=
  latchCut_response _ _ (by simp only [FeedForward, fig33]; decide) rfl rfl (fig33_h0 a b c _) x
theorem fig33_input_response (a b c : Int) (x : Signal Int) :
    ((fig33 a b c).latchCut fig33InputCut).response x = delay 1 ((fig33 a b c).response x) :=
  latchCut_response _ _ (by simp only [FeedForward, fig33]; decide) rfl rfl (fig33_h0 a b c _) x

/-- "Before the existing delay": the new latch on x → ×c before or after its two delays is the same
    edge weight 2 + 1 (`latch_delay_comm`); the cut is the book's cut. But a latch placed in the shared
    delay line *before the first D* (upstream of the b-tap) also delays ×b, while adder 1 is not delayed.
    Edge weights: x → ×b 2, x → ×c 3, adder 1 → adder 2 one latch. -/
def fig33Upstream (a b c : Int) : FnDFG :=
  { fig33 a b c with edges := [⟨0, 1, 0⟩, ⟨0, 2, 2⟩, ⟨0, 3, 3⟩, ⟨1, 4, 0⟩, ⟨2, 4, 0⟩, ⟨4, 5, 1⟩, ⟨3, 5, 0⟩] }

/-- A dashed line for it would have to cross ×b → adder 1 backwards: S = {x, ×a, adder 1} is not feed-forward. -/
theorem fig33_upstream_not_feedForward (a b c : Int) :
    ¬ (fig33 a b c).FeedForward (fun v => v == 0 || v == 1 || v == 4) := by
  simp only [FeedForward, fig33]; decide

/-- And the function changes: a·x(n − 1) + (b + c)·x(n − 3) instead of a·x(n − 1) + b·x(n − 2) + c·x(n − 3). -/
theorem fig33_upstream_impulse : (List.range 5).map ((fig33Upstream 1 2 3).response impulse) = [0, 1, 0, 5, 0] := by decide

theorem fig33_upstream_invalid :
    ∀ k, (fig33Upstream 1 2 3).response impulse ≠ delay k ((fig33 1 2 3).response impulse) := by
  intro k h
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have hb1 : (fig33Upstream 1 2 3).response impulse 1 = 1 := by decide
  have hb3 : (fig33Upstream 1 2 3).response impulse 3 = 5 := by decide
  match k with
  | 0 => have : (fig33 1 2 3).response impulse 1 = 2 := by decide
         simp [delay, hb1, this] at h1
  | 1 => have : (fig33 1 2 3).response impulse 2 = 3 := by decide
         simp [delay, hb3, this] at h3
  | 2 => have : (fig33 1 2 3).response impulse 1 = 2 := by decide
         simp [delay, hb3, this] at h3
  | 3 => have : (fig33 1 2 3).response impulse 0 = 1 := by decide
         simp [delay, hb3, this] at h3
  | k + 4 => simp [delay, hb3] at h3

end FnDFG

namespace DFG

/-- A DFG with node times given as a list. -/
def ofList (times : List Nat) (edges : List DFGEdge) : DFG :=
  { numNodes := times.length, time := fun v => times.getD v 0, edges := edges }

theorem getD_le_getD (l1 l2 : List Nat) (_hl : l1.length = l2.length)
    (h : ∀ i < l1.length, l1.getD i 0 ≤ l2.getD i 0) : ∀ v, l1.getD v 0 ≤ l2.getD v 0 := by
  intro v
  by_cases hv : v < l1.length
  · exact h v hv
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]

/-- Critical path of a concrete DFG from an arrival-time list and a witness path. -/
theorem criticalPath_ofList (times arr : List Nat) (edges : List DFGEdge) (B : Nat) (p : List Nat)
    (hl : times.length = arr.length) (h0 : ∀ i < times.length, times.getD i 0 ≤ arr.getD i 0)
    (h1 : ∀ e ∈ edges, e.delay = 0 → arr.getD e.src 0 + times.getD e.dst 0 ≤ arr.getD e.dst 0)
    (hB : ∀ a ∈ arr, a ≤ B) (hp : (ofList times edges).DelayFreePath p) (ht : (ofList times edges).pathTime p = B) :
    (ofList times edges).CriticalPath B :=
  ⟨clockFeasible_of_arrival' _ (fun v => arr.getD v 0) B (getD_le_getD _ _ hl h0) h1 (getD_le _ B hB), p, hp, ht⟩

/-- whichSide with T_M = 2, T_A = 1: original critical path ×3 → + = 3. -/
def whichSideT (edges : List DFGEdge) : DFG := ofList [0, 2, 1] edges
theorem whichSide_cp : (whichSideT [⟨0, 1, 0⟩, ⟨1, 2, 0⟩, ⟨0, 2, 1⟩]).CriticalPath 3 :=
  criticalPath_ofList _ [0, 2, 3] _ 3 [1, 2] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨1, 2, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)
/-- Latch before the multiplier: the path ×3 → + is not split, still 3 u.t. -/
theorem whichSide_before_cp : (whichSideT [⟨0, 1, 1⟩, ⟨1, 2, 0⟩, ⟨0, 2, 2⟩]).CriticalPath 3 :=
  criticalPath_ofList _ [0, 2, 3] _ 3 [1, 2] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨1, 2, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)
/-- Latch after the multiplier: the path is split, 2 u.t. (the multiplier alone). -/
theorem whichSide_after_cp : (whichSideT [⟨0, 1, 0⟩, ⟨1, 2, 1⟩, ⟨0, 2, 2⟩]).CriticalPath 2 :=
  criticalPath_ofList _ [0, 2, 1] _ 2 [1] rfl (by decide) (by decide) (by decide) trivial (by decide)

theorem whichSide_edges_before : (FnDFG.whichSide.latchCut FnDFG.cutBefore).edges = [⟨0, 1, 1⟩, ⟨1, 2, 0⟩, ⟨0, 2, 2⟩] := by decide
theorem whichSide_edges_after : (FnDFG.whichSide.latchCut FnDFG.cutAfter).edges = [⟨0, 1, 0⟩, ⟨1, 2, 1⟩, ⟨0, 2, 2⟩] := by decide

/-- Fig. 3.3 timing with T_M = 2, T_A = 1 (times: x 0, multipliers 2, adders 1). -/
def fig33T (edges : List DFGEdge) : DFG := ofList [0, 2, 2, 2, 1, 1] edges

/-- Original: T_M + 2T_A = 4 (×a → adder 1 → adder 2). -/
theorem fig33_cp : (fig33T (FnDFG.fig33 1 2 3).edges).CriticalPath 4 :=
  criticalPath_ofList _ [0, 2, 2, 2, 3, 4] _ 4 [1, 4, 5] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨1, 4, 0⟩, by decide, rfl, rfl, rfl⟩, ⟨⟨4, 5, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)
/-- The book's cut: T_M + T_A = 3. -/
theorem fig33_book_cp : (fig33T ((FnDFG.fig33 1 2 3).latchCut FnDFG.fig33BookCut).edges).CriticalPath 3 :=
  criticalPath_ofList _ [0, 2, 2, 2, 3, 3] _ 3 [1, 4] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨1, 4, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)
/-- ×c on the other side of the cut: also T_M + T_A = 3 (×a → adder 1 still decides). -/
theorem fig33_afterMul_cp : (fig33T ((FnDFG.fig33 1 2 3).latchCut FnDFG.fig33AfterMulCut).edges).CriticalPath 3 :=
  criticalPath_ofList _ [0, 2, 2, 2, 3, 1] _ 3 [1, 4] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨1, 4, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)
/-- Cut at the input: valid and one sample of latency, but the critical path stays 4. -/
theorem fig33_input_cp : (fig33T ((FnDFG.fig33 1 2 3).latchCut FnDFG.fig33InputCut).edges).CriticalPath 4 :=
  criticalPath_ofList _ [0, 2, 2, 2, 3, 4] _ 4 [1, 4, 5] rfl (by decide) (by decide) (by decide)
    ⟨⟨⟨1, 4, 0⟩, by decide, rfl, rfl, rfl⟩, ⟨⟨4, 5, 0⟩, by decide, rfl, rfl, rfl⟩, trivial⟩ (by decide)

end DFG
end DSP
