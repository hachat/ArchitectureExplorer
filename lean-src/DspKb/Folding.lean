import DspKb.Block
import DspKb.Retiming
/-
  Part 24: Folding, Parhi Ch. 6, printed p. 149–156 [pdf 165–172].

  Book, p. 151: "The folding transformation provides a systematic technique for designing control circuits for
  hardware where several algorithm operations are time-multiplexed on a single functional unit."
  Folding equation (6.1), p. 151: the l-th iteration of U runs at N·l + u on unit H_U (pipelined by P_U stages),
  its result is used by iteration l + w(e) of V at N(l + w(e)) + v, so it is stored for
  D_F(U → V) = N·w(e) − P_U + v − u time units. A folding set is an ordered set of N operations executed by the
  same unit (p. 152). Realizable iff D_F ≥ 0 on every edge (p. 153); retiming (6.3) turns this into the
  constraints (6.5) r(U) − r(V) ≤ ⌊D_F(U → V)/N⌋ (p. 154), solved as in §4.3.
  Example: the biquad filter, N = 4, P_A = 1, P_M = 2, folding sets S₁ = {4, 2, 3, 1}, S₂ = {5, 8, 6, 7}:
  Table 6.2 (p. 155), the retiming r = (−1, 0, −1, 0, −1, −1, −2, −1) and the 11 folding equations (6.2) (p. 153).

  This file models the folded hardware at the level of time steps: each unit delivers at time N·l + u + P_U the
  result of iteration l of the node U in position u of its folding set; edge U → V is a register chain of
  D_F(U → V) steps, switched into H_V at N·l + v. Theorem `folded_reads`: for any DFG (loops, any delays,
  nonlinear nodes, `GDFG`), any folding with distinct positions per unit, every value the folded hardware switches
  into H_V is exactly the value the DFG feeds node V, so `folded_correct`: H_V computes iteration l of V.
-/
namespace DSP
namespace Fold

/-- A folding: factor N, the unit H_U executing node U, its folding order u (position in the folding set, < N)
    and the pipeline depth P_h of every unit h. -/
structure Folding where
  N : Nat
  unit : Nat → Nat
  order : Nat → Nat
  P : Nat → Nat

namespace Folding
variable (f : Folding)

/-- Folding equation (6.1): D_F(U → V) = N·w(e) − P_U + v − u. -/
def DF (U V w : Nat) : Int := (f.N : Int) * w - f.P (f.unit U) + f.order V - f.order U

/-- The nodes are scheduled without conflict: positions are below N and two nodes on one unit never share a
    position (a folding set holds each operation once). -/
def Valid (nodes : List Nat) : Prop :=
  0 < f.N ∧ (∀ U ∈ nodes, f.order U < f.N) ∧
  ∀ U ∈ nodes, ∀ V ∈ nodes, f.unit U = f.unit V → f.order U = f.order V → U = V

/-- Realizable: every folded edge has a nonnegative number of registers (p. 153). -/
def Realizable {α : Type} (G : GDFG α) (nodes : List Nat) : Prop := ∀ V ∈ nodes, ∀ e ∈ G.ins V, 0 ≤ f.DF e.1 V e.2

/-- The node unit `h` works for at time `t`, if any: U on h with t − P_h − u ≥ 0 a multiple of N. -/
def busy (nodes : List Nat) (h : Nat) (t : Int) : Option Nat :=
  nodes.find? (fun U => f.unit U == h && decide (0 ≤ t - f.P h - f.order U ∧ (t - f.P h - f.order U) % f.N = 0))

/-- Output of unit h at time step t: the result of iteration (t − P_h − u)/N of the node it finished, else 0. -/
def unitOut {α : Type} [Zero α] (nodes : List Nat) (s : Nat → Signal α) (h : Nat) (t : Int) : α :=
  match f.busy nodes h t with
  | some U => s U ((t - f.P h - f.order U) / f.N).toNat
  | none => 0

/-- What the folded hardware switches into H_V at N·l + v from edge (U, w): unit H_U's output, D_F steps ago. -/
def read {α : Type} [Zero α] (nodes : List Nat) (s : Nat → Signal α) (V l : Nat) (e : Nat × Nat) : α :=
  f.unitOut nodes s (f.unit e.1) ((f.N : Int) * l + f.order V - f.DF e.1 V e.2)

private theorem zero_of_bounds (N q : Int) (hN : 0 < N) (h1 : -N < N * q) (h2 : N * q < N) : q = 0 := by
  rcases Int.lt_trichotomy q 0 with h | h | h
  · have : N * q ≤ N * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact h
  · have : N * 1 ≤ N * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

private theorem nonneg_of_mul (N k : Int) (hN : 0 < N) (h : 0 ≤ N * k) : 0 ≤ k := by
  rcases Int.lt_or_le k 0 with hk | hk
  · have : N * k ≤ N * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact hk

/-- The unit output at a time step aligned with node U's slot: iteration k of U if k ≥ 0, otherwise 0
    (no other node of the same unit finishes then, because positions differ). -/
theorem unitOut_slot {α : Type} [Zero α] (nodes : List Nat) (hv : f.Valid nodes) (s : Nat → Signal α) (U : Nat) (hU : U ∈ nodes)
    (t k : Int) (ht : t - f.P (f.unit U) - f.order U = f.N * k) :
    f.unitOut nodes s (f.unit U) t = if 0 ≤ k then s U k.toNat else 0 := by
  obtain ⟨hN, hord, hcf⟩ := hv
  have hN' : (0 : Int) < f.N := by omega
  unfold unitOut busy
  split
  · rename_i U' hf
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨hu, h0, hmod⟩ := hp
    -- t − P − u' = N·k + (u − u'), a multiple of N with |u − u'| < N, so u = u'
    have e1 : t - f.P (f.unit U) - f.order U' = f.N * k + ((f.order U : Int) - f.order U') := by omega
    rw [e1] at hmod h0
    have hd : ((f.order U : Int) - f.order U') % f.N = 0 := by
      rw [Int.add_comm, Int.add_mul_emod_self_left] at hmod; exact hmod
    have hq := Int.emod_add_mul_ediv ((f.order U : Int) - f.order U') f.N
    rw [hd, Int.zero_add] at hq
    have ho := hord U hU; have ho' := hord U' hm
    have q0 := zero_of_bounds f.N (((f.order U : Int) - f.order U') / f.N) hN' (by omega) (by omega)
    rw [q0, Int.mul_zero] at hq
    have heq : f.order U' = f.order U := by omega
    have hUU : U' = U := hcf U' hm U hU hu heq
    subst hUU
    have hk : 0 ≤ k := nonneg_of_mul f.N k hN' (by omega)
    rw [if_pos hk, ← hu, ht, Int.mul_ediv_cancel_left _ (by omega)]
  · rename_i hf
    rw [List.find?_eq_none] at hf
    have := hf U hU
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at this
    split
    · rename_i hk
      exfalso
      apply this trivial
      · rw [ht]; exact Int.mul_nonneg (by omega) hk
      · rw [ht]; exact Int.mul_emod_right _ _
    · rfl

/-- **Folded data path (Fig. 6.2(b))**: the value switched into H_V at N·l + v from edge U → V with w delays is
    the DFG's delayed signal z^{−w} s_U at iteration l, for every edge, iteration and valid folding. -/
theorem folded_reads {α : Type} [Zero α] (nodes : List Nat) (hv : f.Valid nodes) (s : Nat → Signal α) (V l : Nat) (e : Nat × Nat)
    (hU : e.1 ∈ nodes) : f.read nodes s V l e = delay e.2 (s e.1) l := by
  unfold read
  have ht : ((f.N : Int) * l + f.order V - f.DF e.1 V e.2) - f.P (f.unit e.1) - f.order e.1
      = f.N * ((l : Int) - e.2) := by
    unfold DF; rw [Int.mul_sub]; generalize (f.N : Int) * l = a; generalize (f.N : Int) * e.2 = b; omega
  rw [f.unitOut_slot nodes hv s e.1 hU _ _ ht]
  unfold delay
  by_cases h : e.2 ≤ l
  · rw [if_pos (by omega), if_pos h]; congr 1; omega
  · rw [if_neg (by omega), if_neg h]

/-- The folded hardware runs the DFG: what unit H_V computes at N·l + v from the switched-in values is
    iteration l of V, for every behaviour `s` of the DFG. -/
theorem folded_correct {α : Type} [Zero α] (G : GDFG α) (nodes : List Nat) (hv : f.Valid nodes)
    (hclosed : ∀ V ∈ nodes, ∀ e ∈ G.ins V, e.1 ∈ nodes) (inp : Nat → Signal α) (s : Nat → Signal α)
    (hs : G.Sol inp s) (V : Nat) (hV : V ∈ nodes) (l : Nat) :
    G.fn V (inp V l) ((G.ins V).map (f.read nodes s V l)) = s V l := by
  rw [hs V l]
  congr 1
  apply List.map_congr_left
  intro e he
  exact f.folded_reads nodes hv s V l e (hclosed V hV e he)

/-- …and the unit H_V delivers it P_V steps later, at N·l + v + P_V, where the edges leaving V pick it up. -/
theorem unit_delivers (nodes : List Nat) (hv : f.Valid nodes) (s : Nat → Signal Int) (V l : Nat) (hV : V ∈ nodes) :
    f.unitOut nodes s (f.unit V) ((f.N : Int) * l + f.order V + f.P (f.unit V)) = s V l := by
  rw [f.unitOut_slot nodes hv s V hV _ (l : Int) (by omega)]
  simp

/-! ### Retiming for folding (§6.2, eq. 6.3–6.5) -/

/-- Retiming changes D_F by N·(r(V) − r(U)): D'_F = N·w_r(e) − P_U + v − u with w_r = w + r(V) − r(U). -/
theorem DF_retime (U V : Nat) (w : Nat) (r : Nat → Int) :
    (f.N : Int) * (w + r V - r U) - f.P (f.unit U) + f.order V - f.order U = f.DF U V w + f.N * (r V - r U) := by
  unfold DF; rw [Int.mul_sub, Int.mul_add, Int.mul_sub]; omega

/-- Constraint (6.5): the retimed edge is realizable iff r(U) − r(V) ≤ ⌊D_F(U → V)/N⌋. -/
theorem retime_realizable_iff (U V w : Nat) (r : Nat → Int) (hN : 0 < f.N) :
    0 ≤ f.DF U V w + f.N * (r V - r U) ↔ r U - r V ≤ f.DF U V w / f.N := by
  rw [Int.le_ediv_iff_mul_le (by omega)]
  constructor
  · intro h; rw [Int.sub_mul, Int.mul_comm (r U), Int.mul_comm (r V)]; rw [Int.mul_sub] at h; omega
  · intro h; rw [Int.sub_mul, Int.mul_comm (r U), Int.mul_comm (r V)] at h; rw [Int.mul_sub]; omega

/-- Registers with one chain per edge (no sharing at all). -/
def foldedRegisters (edges : List (Nat × Nat × Nat)) : Int := (edges.map (fun e => f.DF e.1 e.2.1 e.2.2)).sum

/-- Longest folded delay on the edges leaving U (0 if none): the end of U's lifetime is u + P_U + this (§6.4.1). -/
def maxDF (edges : List (Nat × Nat × Nat)) (U : Nat) : Nat :=
  ((edges.filter (fun e => e.1 == U)).map (fun e => (f.DF e.1 e.2.1 e.2.2).toNat)).foldl max 0

/-- Registers as drawn in the folded architecture before minimization (Fig. 6.4): one tapped chain at each unit's
    output, as long as the longest folded edge leaving that unit. -/
def unitRegisters (edges : List (Nat × Nat × Nat)) (units : List Nat) : Nat :=
  (units.map (fun h => ((edges.filter (fun e => f.unit e.1 == h)).map (fun e => (f.DF e.1 e.2.1 e.2.2).toNat)).foldl max 0)).sum

/-- Lifetime table (Table 6.4): node U lives from T_input = u + P_U to T_output = u + P_U + max_V D_F(U → V). -/
def lifetimes (edges : List (Nat × Nat × Nat)) (nodes : List Nat) : List (Nat × Nat) :=
  nodes.map (fun U => (f.order U + f.P (f.unit U), f.order U + f.P (f.unit U) + f.maxDF edges U))

end Folding

/-- Live variables in cycles ≡ j (mod N), over all iterations: a variable is live from the cycle after it is produced
    through the cycle it is consumed (book convention, p. 158). -/
def liveAt (N : Nat) (lts : List (Nat × Nat)) (j : Nat) : Nat :=
  (lts.map (fun p => ((List.range (p.2 - p.1)).filter (fun i => (p.1 + 1 + i) % N == j)).length)).sum

/-- Lifetime analysis (§6.3.1): the maximum number of live variables in one period, the minimum number of registers
    (achieved by forward-backward allocation, §6.3.2). -/
def maxLive (N : Nat) (lts : List (Nat × Nat)) : Nat := ((List.range N).map (liveAt N lts)).foldl max 0

namespace Folding

end Folding

/-! ### Example: the biquad filter, Parhi Fig. 6.3–6.5, Table 6.2 and eq. (6.2) -/

/-- Nodes 1–4 adders (unit 0, P_A = 1), 5–8 multipliers (unit 1, P_M = 2); S₁ = {4, 2, 3, 1}, S₂ = {5, 8, 6, 7}. -/
def biquad : Folding where
  N := 4
  unit v := if v ≤ 4 then 0 else 1
  order v := match v with | 4 => 0 | 2 => 1 | 3 => 2 | 1 => 3 | 5 => 0 | 8 => 1 | 6 => 2 | 7 => 3 | _ => 0
  P h := if h = 0 then 1 else 2

/-- Edges (U, V, w) of the original DFG, Fig. 6.5(a) (read off Table 6.2). -/
def biquadEdges : List (Nat × Nat × Nat) :=
  [(1, 2, 0), (1, 5, 1), (1, 6, 1), (1, 7, 2), (1, 8, 2), (3, 1, 0), (4, 2, 0), (5, 3, 0), (6, 4, 0), (7, 3, 0), (8, 4, 0)]

/-- Table 6.2, middle column: −3, 0, 2, 7, 5, 0, 0, 0, −4, −3, −3. -/
theorem biquad_table62 : biquadEdges.map (fun e => biquad.DF e.1 e.2.1 e.2.2) = [-3, 0, 2, 7, 5, 0, 0, 0, -4, -3, -3] := by
  decide

/-- Table 6.2, right column: r(U) − r(V) ≤ ⌊D_F/N⌋ = −1, 0, 0, 1, 1, 0, 0, 0, −1, −1, −1. -/
theorem biquad_bounds : biquadEdges.map (fun e => biquad.DF e.1 e.2.1 e.2.2 / 4) = [-1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] := by
  decide

/-- The book's solution r(1..8) = −1, 0, −1, 0, −1, −1, −2, −1 (p. 155). -/
def biquadR : Nat → Int := fun v => match v with
  | 1 => -1 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => -1 | 6 => -1 | 7 => -2 | 8 => -1 | _ => 0

theorem biquad_r_feasible : ∀ e ∈ biquadEdges, biquadR e.1 - biquadR e.2.1 ≤ biquad.DF e.1 e.2.1 e.2.2 / 4 := by
  decide

/-- Retimed delays (Fig. 6.3): w + r(V) − r(U) = 1, 1, 1, 1, 2, 0, 0, 0, 1, 1, 1. -/
theorem biquad_retimed : biquadEdges.map (fun e => (e.2.2 : Int) + biquadR e.2.1 - biquadR e.1) = [1, 1, 1, 1, 2, 0, 0, 0, 1, 1, 1] := by
  decide

/-- The retimed DFG of Fig. 6.3. -/
def biquadEdgesRetimed : List (Nat × Nat × Nat) :=
  [(1, 2, 1), (1, 5, 1), (1, 6, 1), (1, 7, 1), (1, 8, 2), (3, 1, 0), (4, 2, 0), (5, 3, 0), (6, 4, 1), (7, 3, 1), (8, 4, 1)]

/-- Eq. (6.2): the 11 folding equations of the retimed biquad, 1, 0, 2, 3, 5, 0, 0, 0, 0, 1, 1, all ≥ 0. -/
theorem biquad_eq62 : biquadEdgesRetimed.map (fun e => biquad.DF e.1 e.2.1 e.2.2) = [1, 0, 2, 3, 5, 0, 0, 0, 0, 1, 1] := by
  decide

/-- 13 registers with a chain per edge; 6 with one chain per unit as in Fig. 6.4 ("This architecture uses 6 registers",
    p. 164); lifetime analysis (Table 6.4, Fig. 6.14): node 1 lives 4 → 9, and at most 2 variables are live, so 2 registers
    suffice (Fig. 6.16). -/
theorem biquad_registers : biquad.foldedRegisters biquadEdgesRetimed = 13 ∧
    biquad.unitRegisters biquadEdgesRetimed [0, 1] = 6 := by decide

theorem biquad_lifetimes : biquad.lifetimes biquadEdgesRetimed [1, 2, 3, 4, 5, 6, 7, 8] =
    [(4, 9), (2, 2), (3, 3), (1, 1), (2, 2), (4, 4), (5, 6), (3, 4)] := by decide

theorem biquad_min_registers : maxLive 4 (biquad.lifetimes biquadEdgesRetimed [1, 2, 3, 4, 5, 6, 7, 8]) = 2 := by decide

end Fold
end DSP
