/-
  Part 16: exact metric deltas of cutset pipelining (Parhi §3.2, printed p. 66–68 [83–85]).

  Book, p. 68: "the number of delay elements in any path from the input to the output is increased by 1".
  `latchCut` adds one latch to every cutset edge, so the register count grows by exactly |cutset|; k-level
  pipelining (`pipeline g S k`, k latches per cutset edge) adds k·|cutset| registers and k samples of latency.
  Multipliers and adders are unchanged (gains and edge endpoints are kept).
-/
import DspKb.Cutset
import DspKb.FineGrain

namespace DSP

private theorem sum_latch {β : Type} (l : List β) (c : β → Bool) (d : β → Nat) (k : Nat) :
    (l.map (fun b => if c b then d b + k else d b)).sum = (l.map d).sum + k * (l.filter c).length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases c b <;> simp [Nat.mul_add] <;> omega

namespace SFG
variable {α : Type}

/-- **Pipelining adds exactly one register per cutset edge**: delays(G′) = delays(G) + |cutset|. -/
theorem latchCut_delayCount (g : SFG α) (S : Nat → Bool) :
    (g.latchCut S).delayCount = g.delayCount + (g.cutset S).length := by
  simp only [delayCount, latchCut, cutset, List.map_map]
  have := sum_latch g.branches (fun b => Crosses S b.src b.dst) (·.delay) 1
  rw [Nat.one_mul] at this
  rw [← this]; congr 1; apply List.map_congr_left; intro b _
  simp only [Function.comp]; split <;> rfl

theorem latchCut_multiplierCount (g : SFG α) (S : Nat → Bool) (isOne : α → Bool) :
    (g.latchCut S).multiplierCount isOne = g.multiplierCount isOne := by
  simp only [multiplierCount, latchCut]
  induction g.branches with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.filter_cons]; split <;> split <;> simp_all

theorem latchCut_inDegree (g : SFG α) (S : Nat → Bool) (k : Nat) :
    (g.latchCut S).inDegree k = g.inDegree k := by
  simp only [inDegree, latchCut]
  induction g.branches with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.filter_cons]; split <;> split <;> simp_all

theorem latchCut_adderCount (g : SFG α) (S : Nat → Bool) :
    (g.latchCut S).adderCount = g.adderCount := by
  simp only [adderCount, latchCut_inDegree]; rfl

theorem latchCut_cutset_length (g : SFG α) (S : Nat → Bool) :
    ((g.latchCut S).cutset S).length = (g.cutset S).length := by
  simp only [cutset, latchCut]
  induction g.branches with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.filter_cons]; split <;> simp_all

theorem latchCut_feedForward (g : SFG α) (S : Nat → Bool) (h : g.FeedForward S) :
    (g.latchCut S).FeedForward S := by
  intro b hb
  simp only [latchCut, List.mem_map] at hb
  obtain ⟨b', hb', rfl⟩ := hb
  split
  · exact h b' hb'
  · exact h b' hb'

/-- k-level pipelining on one cutset: k latches on every cutset edge. -/
def pipeline (g : SFG α) (S : Nat → Bool) : Nat → SFG α
  | 0 => g
  | k + 1 => (pipeline g S k).latchCut S

theorem pipeline_io (g : SFG α) (S : Nat → Bool) (k : Nat) :
    (g.pipeline S k).input = g.input ∧ (g.pipeline S k).output = g.output ∧ (g.pipeline S k).numNodes = g.numNodes := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih => exact ih

theorem pipeline_feedForward (g : SFG α) (S : Nat → Bool) (h : g.FeedForward S) (k : Nat) :
    (g.pipeline S k).FeedForward S := by
  induction k with
  | zero => exact h
  | succ k ih => exact latchCut_feedForward _ S ih

theorem pipeline_cutset_length (g : SFG α) (S : Nat → Bool) (k : Nat) :
    ((g.pipeline S k).cutset S).length = (g.cutset S).length := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pipeline]; rw [latchCut_cutset_length, ih]

/-- **k-level pipelining keeps the function, k samples later.** -/
theorem pipeline_response (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) (hin : S g.input = true)
    (hout : S g.output = false) (k : Nat) (x : Signal Int) :
    (g.pipeline S k).response x = delay k (g.response x) := by
  induction k with
  | zero => funext n; simp [pipeline, delay]
  | succ k ih =>
    obtain ⟨hi, ho, _⟩ := pipeline_io g S k
    simp only [pipeline]
    rw [latchCut_response _ S (pipeline_feedForward g S hff k) (by rw [hi]; exact hin) (by rw [ho]; exact hout),
      ih, delay_delay, Nat.add_comm]

/-- **Registers after k-level pipelining: delays(G) + k·|cutset|.** -/
theorem pipeline_delayCount (g : SFG α) (S : Nat → Bool) (k : Nat) :
    (g.pipeline S k).delayCount = g.delayCount + k * (g.cutset S).length := by
  induction k with
  | zero => simp [pipeline]
  | succ k ih =>
    simp only [pipeline]; rw [latchCut_delayCount, ih, pipeline_cutset_length, Nat.succ_mul, Nat.add_assoc]

theorem pipeline_multiplierCount (g : SFG α) (S : Nat → Bool) (isOne : α → Bool) (k : Nat) :
    (g.pipeline S k).multiplierCount isOne = g.multiplierCount isOne := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pipeline]; rw [latchCut_multiplierCount, ih]

theorem pipeline_adderCount (g : SFG α) (S : Nat → Bool) (k : Nat) :
    (g.pipeline S k).adderCount = g.adderCount := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pipeline]; rw [latchCut_adderCount]
    simpa [adderCount, (pipeline_io g S k).2.2] using ih

/-- Fig. 3.4: the cutset of {0, 2, 4} has 4 edges, so pipelining adds exactly 4 registers (Fig. 3.4(c)). -/
theorem fig34_delayCount : fig34c.delayCount = fig34.delayCount + 4 := by
  simp only [fig34c]; rw [latchCut_delayCount]; decide

end SFG

namespace DFG

/-- Total number of delays (registers) on the edges. -/
def delayCount (g : DFG) : Nat := (g.edges.map (·.delay)).sum

theorem latchCut_delayCount (g : DFG) (S : Nat → Bool) :
    (g.latchCut S).delayCount = g.delayCount + (g.cutset S).length := by
  simp only [delayCount, latchCut, cutset, List.map_map]
  have := sum_latch g.edges (fun e => Crosses S e.src e.dst) (·.delay) 1
  rw [Nat.one_mul] at this
  rw [← this]; congr 1; apply List.map_congr_left; intro e _
  simp only [Function.comp]; split <;> rfl

/-- Node times (operators) are untouched. -/
theorem latchCut_time (g : DFG) (S : Nat → Bool) : (g.latchCut S).time = g.time := rfl
theorem latchCut_edges_length (g : DFG) (S : Nat → Bool) : (g.latchCut S).edges.length = g.edges.length := by
  simp [latchCut]

theorem latchCut_zeroEdge (g : DFG) (S : Nat → Bool) (u v : Nat) (h : (g.latchCut S).ZeroEdge u v) : g.ZeroEdge u v := by
  obtain ⟨e, he, hs, hd, hw⟩ := h
  simp only [latchCut, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  by_cases hc : Crosses S e'.src e'.dst = true
  · simp [hc] at hw
  · simp only [hc] at hs hd hw
    simp at hs hd hw
    exact ⟨e', he', hs, hd, hw⟩

theorem latchCut_delayFreePath (g : DFG) (S : Nat → Bool) :
    ∀ p, (g.latchCut S).DelayFreePath p → g.DelayFreePath p
  | [], _ => trivial
  | [_], _ => trivial
  | u :: v :: p, ⟨h1, h2⟩ => ⟨latchCut_zeroEdge g S u v h1, latchCut_delayFreePath g S (v :: p) h2⟩

/-- **Pipelining never lengthens the critical path**: any clock period feasible before is feasible after
    (adding latches only removes delay-free paths; node times are kept). -/
theorem latchCut_clockFeasible (g : DFG) (S : Nat → Bool) (T : Nat) (h : g.ClockFeasible T) :
    (g.latchCut S).ClockFeasible T := fun p hp => h p (latchCut_delayFreePath g S p hp)

theorem latchCut_criticalPath_le (g : DFG) (S : Nat → Bool) (T T' : Nat) (h : g.CriticalPath T)
    (h' : (g.latchCut S).CriticalPath T') : T' ≤ T :=
  h'.min_clock (latchCut_clockFeasible g S T h.1)

end DFG

namespace FnDFG

def delayCount (g : FnDFG) : Nat := (g.edges.map (·.delay)).sum
def cutset (g : FnDFG) (S : Nat → Bool) : List DFGEdge := g.edges.filter (fun e => Crosses S e.src e.dst)

theorem latchCut_delayCount (g : FnDFG) (S : Nat → Bool) :
    (g.latchCut S).delayCount = g.delayCount + (g.cutset S).length := by
  simp only [delayCount, latchCut, cutset, List.map_map]
  have := sum_latch g.edges (fun e => Crosses S e.src e.dst) (·.delay) 1
  rw [Nat.one_mul] at this
  rw [← this]; congr 1; apply List.map_congr_left; intro e _
  simp only [Function.comp]; split <;> rfl

theorem latchCut_fn' (g : FnDFG) (S : Nat → Bool) : (g.latchCut S).fn = g.fn := rfl

/-- Fig. 3.8: fine-grain pipelining adds exactly 3 registers (one per split multiplier). -/
theorem fig38_delayCount (p₁ p₂ p₃ q₁ q₂ q₃ : Int → Int) :
    (fig38 p₁ p₂ p₃ q₁ q₂ q₃).delayCount = (fig38Split p₁ p₂ p₃ q₁ q₂ q₃).delayCount + 3 := by
  simp only [fig38]; rw [latchCut_delayCount]; rfl

end FnDFG
end DSP
