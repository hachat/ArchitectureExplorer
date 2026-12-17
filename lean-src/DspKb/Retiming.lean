/-
  Part 21: Retiming, Parhi Ch. 4, printed p. 91–95 [pdf 107–111].

  Book, p. 91: "Retiming is a transformation technique used to change the locations of delay elements in a
  circuit without affecting the input/output characteristics of the circuit." Eq. (4.1), p. 93:
  w_r(e) = w(e) + r(V) − r(U) for every edge e = U → V; "A retiming solution is feasible if w_r(e) ≥ 0 holds
  for all edges" (p. 94). Properties (p. 94–95): 4.2.1 w_r(p) = w(p) + r(V_k) − r(V_0) for a path p;
  4.2.2 retiming does not change the number of delays in a cycle; 4.2.3 retiming does not alter the iteration
  bound; 4.2.4 adding a constant to every r(V) does not change the retimed graph.
  Fig. 4.1/4.2 (p. 92–93): the IIR filter y(n) = a·y(n−2) + b·y(n−3) + x(n) and its retiming r(2) = 1:
  critical path 3 u.t. → 2 u.t., registers 4 → 5. §4.2.? (p. 99): pipelining is cutset retiming with no edge
  from G2 to G1.

  Formalized here
  * Weights (Int, any integer retiming): `rw` = eq. 4.1; `retime_path_weight` (4.2.1), `retime_cycle_weight`
    (4.2.2), `retime_shift` (4.2.4).
  * DFG retiming with a feasible nonnegative retiming (every feasible retiming is one after a shift, 4.2.4):
    `DFG.retime`; `DFG.retime_cycle` and `DFG.retime_cycle_preimage`: the loops of the retimed DFG are exactly
    the loops of G, with the same computation time and the same delays, so `LoopBound` (T ≥ t(c)/w(c) for every
    loop: T ≥ the iteration bound) is unchanged (`retime_loopBound`): Property 4.2.3.
  * FUNCTION (the defining claim, p. 91), on IIR SFGs with the semantics of IIR.lean: `SFG.retime_isSol`: the
    retimed SFG has the behaviour v ↦ z^{-r(v)}·v; `SFG.retime_iirResponse`: with r(input) = 0 the output is the
    original output delayed by r(output); with r(output) = 0 too, identical (`retime_iirResponse_io`).
  * `SFG.latchCut_eq_retime`: feed-forward cutset pipelining IS the retiming r = 1 outside the cut (p. 99).
  * Fig. 4.1/4.2: `fig41a`/`fig41b` as DFGs (critical paths 3 and 2 u.t., registers 4 and 5) and as SFGs
    (`fig41_same`: same output for every input and every a, b).
-/
import DspKb.IIR
import DspKb.Timing

namespace DSP

/-! ### Retimed weights (eq. 4.1) and Properties 4.2.1, 4.2.2, 4.2.4, for any integer retiming -/

/-- Eq. (4.1): w_r(e) = w(e) + r(V) − r(U) for e = U → V. -/
def rw (r : Nat → Int) (e : DFGEdge) : Int := (e.delay : Int) + r e.dst - r e.src

/-- `EWalk u es v`: the edge list `es` is a path from `u` to `v` (each edge starts where the previous ended). -/
def EWalk : Nat → List DFGEdge → Nat → Prop
  | u, [], v => u = v
  | u, e :: es, v => e.src = u ∧ EWalk e.dst es v

def pathW (es : List DFGEdge) : Int := (es.map (fun e => (e.delay : Int))).sum
def pathRW (r : Nat → Int) (es : List DFGEdge) : Int := (es.map (rw r)).sum

/-- **Property 4.2.1**: w_r(p) = w(p) + r(V_k) − r(V_0). -/
theorem retime_path_weight (r : Nat → Int) : ∀ (es : List DFGEdge) (u v : Nat), EWalk u es v →
    pathRW r es = pathW es + r v - r u := by
  intro es
  induction es with
  | nil => intro u v h; simp only [EWalk] at h; subst h; simp [pathRW, pathW]
  | cons e es ih =>
    intro u v h
    obtain ⟨hs, hw⟩ := h
    have := ih e.dst v hw
    simp only [pathRW, pathW, List.map_cons, List.sum_cons] at *
    rw [this]; simp only [rw, hs]; omega

/-- **Property 4.2.2**: retiming does not change the number of delays in a cycle. -/
theorem retime_cycle_weight (r : Nat → Int) (es : List DFGEdge) (u : Nat) (h : EWalk u es u) :
    pathRW r es = pathW es := by
  rw [retime_path_weight r es u u h]; omega

/-- **Property 4.2.4**: adding a constant j to every retiming value gives the same retimed weights. -/
theorem retime_shift (r : Nat → Int) (j : Int) (e : DFGEdge) : rw (fun v => r v + j) e = rw r e := by
  simp only [rw]; omega

/-- Feasibility (p. 94): every retimed weight is nonnegative. -/
def Feasible (r : Nat → Int) (es : List DFGEdge) : Prop := ∀ e ∈ es, 0 ≤ rw r e

/-! ### Retiming a DFG (nonnegative r; any feasible integer retiming becomes one by 4.2.4) -/

namespace DFG

/-- Feasible for a nonnegative retiming: r(U) ≤ w(e) + r(V) on every edge U → V. -/
def RFeasible (g : DFG) (r : Nat → Nat) : Prop := ∀ e ∈ g.edges, r e.src ≤ e.delay + r e.dst

def retimeEdge (r : Nat → Nat) (e : DFGEdge) : DFGEdge := { e with delay := e.delay + r e.dst - r e.src }

/-- The retimed DFG G_r: same nodes and node times, edge weights w(e) + r(V) − r(U). -/
def retime (g : DFG) (r : Nat → Nat) : DFG := { g with edges := g.edges.map (retimeEdge r) }

theorem retimeEdge_rw (r : Nat → Nat) (e : DFGEdge) (h : r e.src ≤ e.delay + r e.dst) :
    ((retimeEdge r e).delay : Int) = rw (fun v => (r v : Int)) e := by
  simp only [retimeEdge, rw]; omega

/-- A cycle of `g` given by its edges and its time (sum of the times of the nodes it enters). -/
def IsCycle (g : DFG) (u : Nat) (es : List DFGEdge) : Prop := es ≠ [] ∧ (∀ e ∈ es, e ∈ g.edges) ∧ EWalk u es u
def cycleTime (g : DFG) (es : List DFGEdge) : Nat := (es.map (fun e => g.time e.dst)).sum
def cycleDelays (es : List DFGEdge) : Nat := (es.map (·.delay)).sum

theorem ewalk_map (r : Nat → Nat) : ∀ (es : List DFGEdge) u v, EWalk u es v → EWalk u (es.map (retimeEdge r)) v := by
  intro es; induction es with
  | nil => intro u v h; exact h
  | cons e es ih => intro u v h; exact ⟨h.1, ih _ _ h.2⟩

private theorem delays_map (g : DFG) (r : Nat → Nat) (hf : g.RFeasible r) (es : List DFGEdge) (hin : ∀ e ∈ es, e ∈ g.edges) :
    ((cycleDelays (es.map (retimeEdge r)) : Nat) : Int) = pathRW (fun v => (r v : Int)) es := by
  induction es with
  | nil => simp [cycleDelays, pathRW]
  | cons e es ih =>
    have he := hf e (hin e (by simp))
    have := ih (fun e' h' => hin e' (by simp [h']))
    have he' := retimeEdge_rw r e he
    simp only [cycleDelays, pathRW, List.map_cons, List.sum_cons] at *
    omega

theorem cycleDelays_cast : ∀ es : List DFGEdge, ((cycleDelays es : Nat) : Int) = pathW es
  | [] => rfl
  | e :: es => by
    have := cycleDelays_cast es
    simp only [cycleDelays, pathW, List.map_cons, List.sum_cons] at *; omega

/-- **Every loop of G is a loop of G_r with the same time and the same number of delays.** -/
theorem retime_cycle (g : DFG) (r : Nat → Nat) (hf : g.RFeasible r) (u : Nat) (es : List DFGEdge)
    (hc : g.IsCycle u es) :
    (g.retime r).IsCycle u (es.map (retimeEdge r)) ∧
    (g.retime r).cycleTime (es.map (retimeEdge r)) = g.cycleTime es ∧
    cycleDelays (es.map (retimeEdge r)) = cycleDelays es := by
  refine ⟨⟨by simpa using hc.1, fun e he => ?_, ewalk_map r es u u hc.2.2⟩, ?_, ?_⟩
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact List.mem_map.mpr ⟨e0, hc.2.1 e0 he0, rfl⟩
  · simp [cycleTime, retime, retimeEdge, List.map_map, Function.comp_def]
  · have h1 := delays_map g r hf es hc.2.1
    have h2 := retime_cycle_weight (fun v => (r v : Int)) es u hc.2.2
    have h3 := cycleDelays_cast es
    omega

/-- **… and every loop of G_r comes from a loop of G** (retiming keeps every edge's endpoints). -/
theorem retime_cycle_preimage (g : DFG) (r : Nat → Nat) (u : Nat) :
    ∀ (es' : List DFGEdge) v, (∀ e ∈ es', e ∈ (g.retime r).edges) → EWalk u es' v →
    ∃ es, (∀ e ∈ es, e ∈ g.edges) ∧ EWalk u es v ∧ es.map (retimeEdge r) = es' := by
  intro es'
  induction es' generalizing u with
  | nil => intro v _ h; exact ⟨[], by simp, h, rfl⟩
  | cons e' es' ih =>
    intro v hin h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hin e' (by simp))
    obtain ⟨es, hes, hw, hmap⟩ := ih (retimeEdge r e).dst v (fun x hx => hin x (by simp [hx])) h.2
    refine ⟨e :: es, ?_, ⟨h.1, hw⟩, by simp [hmap]⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact hes x hx

/-- T bounds every loop ratio t(c)/w(c) (written t(c) ≤ T·w(c)): T ≥ the iteration bound (eq. 2.1, p. 47). -/
def LoopBound (g : DFG) (T : Nat) : Prop := ∀ u es, g.IsCycle u es → g.cycleTime es ≤ T * cycleDelays es

/-- **Property 4.2.3: retiming does not alter the iteration bound.** Exactly the same T bound all loop ratios. -/
theorem retime_loopBound (g : DFG) (r : Nat → Nat) (hf : g.RFeasible r) (T : Nat) :
    (g.retime r).LoopBound T ↔ g.LoopBound T := by
  constructor
  · intro h u es hc
    obtain ⟨hc', ht, hd⟩ := retime_cycle g r hf u es hc
    have := h u _ hc'; rw [ht, hd] at this; exact this
  · intro h u es' hc'
    obtain ⟨es, hes, hw, rfl⟩ := retime_cycle_preimage g r u es' u hc'.2.1 hc'.2.2
    have hc : g.IsCycle u es := ⟨by intro h0; subst h0; exact hc'.1 rfl, hes, hw⟩
    obtain ⟨_, ht, hd⟩ := retime_cycle g r hf u es hc
    rw [ht, hd]; exact h u es hc

/-- Total register count. -/
def registers (g : DFG) : Nat := (g.edges.map (·.delay)).sum

private theorem regs_map (r : Nat → Nat) : ∀ es : List DFGEdge, (∀ e ∈ es, r e.src ≤ e.delay + r e.dst) →
    ((((es.map (retimeEdge r)).map (·.delay)).sum : Nat) : Int) = ((es.map (·.delay)).sum : Nat) + (es.map (fun e => (r e.dst : Int) - r e.src)).sum
  | [], _ => rfl
  | e :: es, h => by
    have := regs_map r es (fun e' h' => h e' (by simp [h']))
    have he := h e (by simp)
    simp only [List.map_cons, List.sum_cons, retimeEdge] at *; omega

/-- **Registers after retiming**: D_r = D + Σ_{edges U → V} (r(V) − r(U)) (= D + Σ_V r(V)·(indeg V − outdeg V)). -/
theorem retime_registers (g : DFG) (r : Nat → Nat) (hf : g.RFeasible r) :
    ((g.retime r).registers : Int) = g.registers + (g.edges.map (fun e => (r e.dst : Int) - r e.src)).sum := by
  simp only [registers, retime]; exact regs_map r g.edges hf

end DFG

/-! ### Fig. 4.1 / 4.2 as DFGs: nodes 1, 2 adders (1 u.t.), 3 = ×a, 4 = ×b (2 u.t.) -/

namespace DFG

def fig41time : Nat → Nat := fun v => if v = 1 ∨ v = 2 then 1 else if v = 3 ∨ v = 4 then 2 else 0

/-- Fig. 4.2(a): 1 → 3 (D), 1 → 4 (2D), 3 → 2, 4 → 2, 2 → 1 (D). -/
def fig41a : DFG := DFG.mk 5 fig41time [⟨1, 3, 1⟩, ⟨1, 4, 2⟩, ⟨3, 2, 0⟩, ⟨4, 2, 0⟩, ⟨2, 1, 1⟩]

def fig41r : Nat → Nat := fun v => if v = 2 then 1 else 0

theorem fig41_feasible : fig41a.RFeasible fig41r := by
  intro e he; simp only [fig41a, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Fig. 4.2(b) is the retiming of (a) with r(2) = 1 (p. 93). -/
def fig41b : DFG := fig41a.retime fig41r

theorem fig41b_edges : fig41b.edges = [⟨1, 3, 1⟩, ⟨1, 4, 2⟩, ⟨3, 2, 1⟩, ⟨4, 2, 1⟩, ⟨2, 1, 0⟩] := by decide

/-- Registers 4 → 5 (p. 92). -/
theorem fig41_registers : fig41a.registers = 4 ∧ fig41b.registers = 5 := by decide

/-- The two loops 1 → 3 → 2 → 1 (2 delays) and 1 → 4 → 2 → 1 (3 delays), before and after (p. 95). -/
theorem fig41_loops : cycleDelays [⟨1, 3, 1⟩, ⟨3, 2, 0⟩, ⟨2, 1, 1⟩] = 2 ∧ cycleDelays [⟨1, 3, 1⟩, ⟨3, 2, 1⟩, ⟨2, 1, 0⟩] = 2 ∧
    cycleDelays [⟨1, 4, 2⟩, ⟨4, 2, 0⟩, ⟨2, 1, 1⟩] = 3 ∧ cycleDelays [⟨1, 4, 2⟩, ⟨4, 2, 1⟩, ⟨2, 1, 0⟩] = 3 := by decide

/-- Critical path of Fig. 4.1(a): 3 u.t. (multiplier + adder, p. 92). -/
theorem fig41a_criticalPath : fig41a.CriticalPath 3 := by
  refine ⟨clockFeasible_of_arrival _ (fun v => if v = 2 then 3 else fig41time v) 3 ?_ ?_ ?_, [3, 2], ?_, ?_⟩
  · intro v; simp only [fig41a, fig41time]; split <;> (try split) <;> (try split) <;> omega
  · rintro u v ⟨e, he, rfl, rfl, hd⟩
    simp [fig41a] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp_all [fig41a, fig41time]
  · intro v; simp only [fig41time]; split <;> (try split) <;> (try split) <;> omega
  · exact ⟨⟨⟨3, 2, 0⟩, by simp [fig41a], rfl, rfl, rfl⟩, trivial⟩
  · simp [pathTime, fig41a, fig41time]

/-- Critical path of the retimed Fig. 4.1(b): 2 u.t. (two adders, p. 92): the clock period drops by 33 %. -/
theorem fig41b_criticalPath : fig41b.CriticalPath 2 := by
  refine ⟨clockFeasible_of_arrival _ (fun v => if v = 1 then 2 else fig41time v) 2 ?_ ?_ ?_, [2, 1], ?_, ?_⟩
  · intro v; simp only [fig41b, retime, fig41a, fig41time]; split <;> (try split) <;> (try split) <;> omega
  · rintro u v ⟨e, he, rfl, rfl, hd⟩
    rw [fig41b_edges] at he
    simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp_all [fig41b, retime, fig41a, fig41time]
  · intro v; simp only [fig41time]; split <;> (try split) <;> (try split) <;> omega
  · exact ⟨⟨⟨2, 1, 0⟩, by rw [fig41b_edges]; simp, rfl, rfl, rfl⟩, trivial⟩
  · simp [pathTime, fig41b, retime, fig41a, fig41time]

end DFG

/-! ### Retiming keeps the function: on SFGs with the IIR semantics -/

namespace SFG

/-- Retiming an SFG: branch U → V gets d + r(V) − r(U) delays (r ≥ 0, feasible). -/
def retime (g : SFG Int) (r : Nat → Nat) : SFG Int :=
  { g with branches := g.branches.map (fun b => { b with delay := b.delay + r b.dst - r b.src }) }

def RFeasible (g : SFG Int) (r : Nat → Nat) : Prop := ∀ b ∈ g.branches, r b.src ≤ b.delay + r b.dst

private theorem delay_comb (d a c : Nat) (hc : c ≤ d + a) (S : Signal Int) :
    delay (d + a - c) (delay c S) = delay a (delay d S) := by
  rw [delay_delay, delay_delay, Nat.sub_add_cancel hc, Nat.add_comm]

/-- **Retiming maps behaviours to behaviours**: if `s` solves the node equations of `g` for input `x`, then
    v ↦ z^{-r(v)} s(v) solves those of the retimed SFG for input z^{-r(input)} x. -/
theorem retime_isSol (g : SFG Int) (r : Nat → Nat) (hf : g.RFeasible r) (x : Signal Int)
    (s : Nat → Signal Int) (hs : g.IsSol x s) :
    (g.retime r).IsSol (delay (r g.input) x) (fun v => delay (r v) (s v)) := by
  refine ⟨fun n => ?_, fun v hv n => ?_⟩
  · show delay (r g.input) (s g.input) n = _
    have : s g.input = x := funext hs.1
    rw [this]
  · have hv' : v ≠ g.input := hv
    have key : ((g.retime r).branches.map (fun b => if b.dst = v then b.gain * delay b.delay ((fun v => delay (r v) (s v)) b.src) n else 0)).sum
        = (g.branches.map (fun b => if b.dst = v then b.gain * delay (r v) (delay b.delay (s b.src)) n else 0)).sum := by
      simp only [retime, List.map_map]
      apply lsum_congr
      intro b hb
      simp only [Function.comp]
      by_cases hd : b.dst = v
      · have := hf b hb; rw [hd] at this
        simp only [hd, if_true]
        rw [delay_comb _ _ _ this]
      · simp [hd]
    show delay (r v) (s v) n = ((g.retime r).branches.map (fun b => if b.dst = v then b.gain * delay b.delay ((fun v => delay (r v) (s v)) b.src) n else 0)).sum
    rw [key]
    by_cases hn : r v ≤ n
    · have e1 : delay (r v) (s v) n = s v (n - r v) := by simp [delay, hn]
      rw [e1, hs.2 v hv' (n - r v)]
      apply lsum_congr; intro b _; by_cases hd : b.dst = v <;> simp [hd, delay, hn]
    · have e1 : delay (r v) (s v) n = 0 := by simp [delay, hn]
      rw [e1, lsum_congr _ _ (fun _ => 0) (fun b _ => by by_cases hd : b.dst = v <;> simp [hd, delay, hn]), lsum_zero]

/-- **Retiming preserves the input/output behaviour** (p. 91), for IIR SFGs: with r(input) = 0 the retimed
    output is the original output delayed by r(output) samples. -/
theorem retime_iirResponse (g : SFG Int) (r : Nat → Nat) (hf : g.RFeasible r) (rank : Nat → Nat) (hc : g.Causal rank)
    (rank' : Nat → Nat) (hc' : (g.retime r).Causal rank') (hin : r g.input = 0) (x : Signal Int) :
    (g.retime r).iirResponse x = delay (r g.output) (g.iirResponse x) := by
  have h := retime_isSol g r hf x _ (iirSig_isSol g rank hc x)
  rw [hin, delay_zero] at h
  have hu := sol_unique (g.retime r) rank' hc' x _ h
  funext n
  simp only [iirResponse]
  show (g.retime r).iirSig x g.output n = _
  rw [← hu]; rfl

/-- With r = 0 on the input and the output (the book's I/O nodes are not retimed): identical behaviour. -/
theorem retime_iirResponse_io (g : SFG Int) (r : Nat → Nat) (hf : g.RFeasible r) (rank : Nat → Nat) (hc : g.Causal rank)
    (rank' : Nat → Nat) (hc' : (g.retime r).Causal rank') (hin : r g.input = 0) (hout : r g.output = 0) (x : Signal Int) :
    (g.retime r).iirResponse x = g.iirResponse x := by
  rw [retime_iirResponse g r hf rank hc rank' hc' hin x, hout, delay_zero]

/-- **Pipelining is a special case of retiming** (p. 99): latches on a feed-forward cutset = retiming with
    r = 0 inside the cut and r = 1 outside. -/
theorem latchCut_eq_retime (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) :
    g.latchCut S = g.retime (fun v => if S v then 0 else 1) := by
  simp only [latchCut, retime]
  congr 1
  apply List.map_congr_left
  intro b hb
  cases hs : S b.src <;> cases hd : S b.dst
  · simp [Crosses, hs, hd]
  · have := hff b hb hd; rw [hs] at this; exact absurd this (by simp)
  · simp [Crosses, hs, hd]
  · simp [Crosses, hs, hd]

theorem latchCut_retime_feasible (g : SFG Int) (S : Nat → Bool) (hff : g.FeedForward S) :
    g.RFeasible (fun v => if S v then 0 else 1) := by
  intro b hb
  cases hs : S b.src
  · cases hd : S b.dst
    · simp [hs, hd]
    · have := hff b hb hd; rw [hs] at this; exact absurd this (by simp)
  · simp [hs]

/-! ### Fig. 4.1 as SFGs: y(n) = a·y(n−2) + b·y(n−3) + x(n)
  Nodes 0 input, 1 adder y, 2 adder w, 3 = a·y(n−1), 4 = b·y(n−2), 5 output. -/

def fig41SFG (a b : Int) : SFG Int :=
  { numNodes := 6, input := 0, output := 5,
    branches := [⟨0, 1, 1, 0⟩, ⟨2, 1, 1, 1⟩, ⟨1, 3, a, 1⟩, ⟨1, 4, b, 2⟩, ⟨3, 2, 1, 0⟩, ⟨4, 2, 1, 0⟩, ⟨1, 5, 1, 0⟩] }

def fig41rank : Nat → Nat := fun v => if v = 3 ∨ v = 4 then 1 else if v = 2 then 2 else if v = 1 then 3 else if v = 5 then 4 else 0
def fig41rank' : Nat → Nat := fun v => if v = 2 then 1 else if v = 1 then 2 else if v = 5 then 3 else 0

theorem fig41_causal (a b : Int) : (fig41SFG a b).Causal fig41rank := by
  refine ⟨fun v => ?_, fun br hb h0 => ?_⟩
  · simp only [fig41rank, fig41SFG]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · simp only [fig41SFG, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [fig41rank]

theorem fig41_feasibleSFG (a b : Int) : (fig41SFG a b).RFeasible DFG.fig41r := by
  intro br hb
  simp only [fig41SFG, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [DFG.fig41r]

/-- Fig. 4.1(b): the retimed branches (delay moved from 2 → 1 onto 3 → 2 and 4 → 2). -/
theorem fig41_retimed (a b : Int) : ((fig41SFG a b).retime DFG.fig41r).branches =
    [⟨0, 1, 1, 0⟩, ⟨2, 1, 1, 0⟩, ⟨1, 3, a, 1⟩, ⟨1, 4, b, 2⟩, ⟨3, 2, 1, 1⟩, ⟨4, 2, 1, 1⟩, ⟨1, 5, 1, 0⟩] := by
  simp [retime, fig41SFG, DFG.fig41r]

theorem fig41_causal' (a b : Int) : ((fig41SFG a b).retime DFG.fig41r).Causal fig41rank' := by
  refine ⟨fun v => ?_, fun br hb h0 => ?_⟩
  · simp only [fig41rank', retime, fig41SFG]; split <;> (try split) <;> (try split) <;> omega
  · rw [fig41_retimed] at hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [fig41rank']

/-- **Fig. 4.1(a) and (b) have the same input/output behaviour** (p. 91), for every a, b and every input. -/
theorem fig41_same (a b : Int) (x : Signal Int) :
    ((fig41SFG a b).retime DFG.fig41r).iirResponse x = (fig41SFG a b).iirResponse x :=
  retime_iirResponse_io _ _ (fig41_feasibleSFG a b) _ (fig41_causal a b) _ (fig41_causal' a b) rfl rfl x

/-- And it is the book's difference equation: y(n) = a·y(n−2) + b·y(n−3) + x(n), impulse response for a = b = 1. -/
theorem fig41_impulse : (List.range 8).map ((fig41SFG 1 1).iirResponse impulse) = [1, 0, 1, 1, 1, 2, 2, 3] := by decide

end SFG
end DSP
