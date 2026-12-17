/-
  Part 25: the rewrite rules as Lean VALUES (single root of trust for the DSE export).

  * `Term` is a deep embedding of the system language of `Rewrite.lean` (Id, Gain, Delay, Conv, Down, Up, Sq,
    Seq, Par, and Ffa = a nested fast-FIR implementation), with `Term.eval : Term → System Int`.
  * `Pat` is a pattern over `Term` with variables of four sorts (systems, naturals, integers, tap lists);
    numeric positions may hold arithmetic (`NE`, `ZE`).
  * A `Rule` carries its patterns, its side conditions (`Guard`, decided by `Guard.ok`, executable) and the field
    `sound : ∀ σ, guards hold at σ → (lhs.inst σ).eval = (rhs.inst σ).eval`. A rule cannot be built without its
    proof, so every rule in `allRules` is proved for every instantiation.
  * `Term.isLinear` / `Term.isTI` decide the linearity / time-invariance guards on terms; `isLinear_sound`,
    `isTI_sound` prove them.
  * Certificates: `tryAt` / `replay` apply rules to a term and return the new term TOGETHER WITH a proof that it
    has the same `eval` (a subtype), so a replayed DSE result is equivalent by construction. The pattern matcher
    and position search are untrusted: every match is re-checked by `lhs.inst σ = subterm` (decidable equality).
  * `Term.cost` (multipliers, adders, delay elements) is a definition; `Pat.symCost` gives each rule's cost
    change as a formula in the pattern variables, checked against `Term.cost` by `RulesMain selftest`.

  The JSON / egglog export at /api/rules is generated from these values by `lake exe dspkb-rules export`.
-/
import DspKb.Rewrite
import DspKb.FIR
import DspKb.FastFIR

namespace DSP
namespace Rules
open Rewrite

/-! ### Terms -/

/-- Fast-FIR building blocks for nested implementations (FastFIR.lean). -/
inductive FfaName where
  | two          -- 2-parallel FFA, Fig. 3.18(c), eq. 9.18: 3 sub-filters
  | three        -- 3-parallel FFA, eq. 9.25: 6 sub-filters
  | plain (p : Nat)  -- plain p-parallel filter, p² sub-filters
  deriving DecidableEq, Repr, Inhabited

def FfaName.toFFA : FfaName → FastFIR.FFA
  | .two => FastFIR.ffa2
  | .three => FastFIR.ffa3
  | .plain p => FastFIR.plainFFA p

def FfaName.p : FfaName → Nat
  | .two => 2 | .three => 3 | .plain p => p

/-- Sub-filter count (multiplier factor) of one FFA. -/
def FfaName.subs : FfaName → Nat
  | .two => 3 | .three => 6 | .plain p => p * p

/-- Pre/post adders of one FFA (eq. 9.36 coefficient Aᵢ; FastFIR.step2/step3, plain p: p(p − 1)). -/
def FfaName.prepost : FfaName → Nat
  | .two => 4 | .three => 10 | .plain p => p * (p - 1)

theorem FfaName.p_eq (f : FfaName) : f.toFFA.p = f.p := by cases f <;> rfl

def blockOf : List FfaName → Nat
  | [] => 1
  | f :: fs => f.p * blockOf fs

theorem blockOf_eq (fs : List FfaName) : FastFIR.blockSize (fs.map FfaName.toFFA) = blockOf fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map, FastFIR.blockSize, blockOf, ih, FfaName.p_eq]

inductive Term where
  | id
  | gain (c : Int)
  | delay (d : Nat)
  | conv (taps : List Int)
  | down (m : Nat)
  | up (l : Nat)
  | sq
  | ffa (fs : List FfaName) (taps : List Int)
  | seq (a b : Term)
  | par (a b : Term)
  deriving DecidableEq, Repr, Inhabited

def Term.eval : Term → System Int
  | .id => Id
  | .gain c => Gain c
  | .delay d => Delay d
  | .conv t => Conv (coeffs t)
  | .down m => Down m
  | .up l => Up l
  | .sq => square
  | .ffa fs t => fun x => FastFIR.impl (fs.map FfaName.toFFA) (t.length / blockOf fs) (coeffs t) x
  | .seq a b => Seq a.eval b.eval
  | .par a b => Par a.eval b.eval

/-- An FFA term is usable when every block size is positive and the tap count is a multiple of the block size. -/
def ffaOk (fs : List FfaName) (t : List Int) : Bool := fs.all (fun f => 0 < f.p) && t.length % blockOf fs == 0

theorem ffa_eval (fs : List FfaName) (t : List Int) (h : ffaOk fs t = true) : (Term.ffa fs t).eval = Conv (coeffs t) := by
  simp only [ffaOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hp, hd⟩ := h
  funext x
  simp only [Term.eval, Conv]
  have hv : ∀ F ∈ fs.map FfaName.toFFA, F.Valid ∧ 0 < F.p := by
    intro F hF
    simp only [List.mem_map] at hF
    obtain ⟨f, hf, rfl⟩ := hF
    refine ⟨?_, by rw [FfaName.p_eq]; exact hp f hf⟩
    cases f with
    | two => exact FastFIR.ffa2_valid
    | three => exact FastFIR.ffa3_valid
    | plain p => exact FastFIR.plainFFA_valid p
  rw [FastFIR.nested_correct _ hv, blockOf_eq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
  rw [← firSpec_eq_conv]; rfl

/-! ### Guards decided on terms -/

def Term.isLinear : Term → Bool
  | .sq => false
  | .ffa fs t => ffaOk fs t
  | .seq a b => a.isLinear && b.isLinear
  | .par a b => a.isLinear && b.isLinear
  | _ => true

def Term.isTI : Term → Bool
  | .down _ => false
  | .ffa fs t => ffaOk fs t
  | .up _ => false
  | .seq a b => a.isTI && b.isTI
  | .par a b => a.isTI && b.isTI
  | _ => true

theorem conv_LTI_coeffs (t : List Int) : LTI (Conv (coeffs t)) := conv_LTI _


theorem Term.isLinear_sound : ∀ t : Term, t.isLinear = true → Linear t.eval
  | .id, _ => id_LTI.1
  | .gain c, _ => (gain_LTI c).1
  | .delay d, _ => (delay_LTI d).1
  | .conv t, _ => (conv_LTI_coeffs t).1
  | .down m, _ => down_linear m
  | .up l, _ => up_linear l
  | .sq, h => by simp [Term.isLinear] at h
  | .ffa fs t, h => by rw [ffa_eval fs t h]; exact (conv_LTI_coeffs t).1
  | .seq a b, h => by
      simp only [Term.isLinear, Bool.and_eq_true] at h
      exact seq_linear (Term.isLinear_sound a h.1) (Term.isLinear_sound b h.2)
  | .par a b, h => by
      simp only [Term.isLinear, Bool.and_eq_true] at h
      exact par_linear (Term.isLinear_sound a h.1) (Term.isLinear_sound b h.2)

theorem Term.isTI_sound : ∀ t : Term, t.isTI = true → TimeInvariant t.eval
  | .id, _ => id_LTI.2
  | .gain c, _ => (gain_LTI c).2
  | .delay d, _ => (delay_LTI d).2
  | .conv t, _ => (conv_LTI_coeffs t).2
  | .down _, h => by simp [Term.isTI] at h
  | .up _, h => by simp [Term.isTI] at h
  | .sq, _ => square_timeInvariant
  | .ffa fs t, h => by rw [ffa_eval fs t h]; exact (conv_LTI_coeffs t).2
  | .seq a b, h => by
      simp only [Term.isTI, Bool.and_eq_true] at h
      exact seq_ti (Term.isTI_sound a h.1) (Term.isTI_sound b h.2)
  | .par a b, h => by
      simp only [Term.isTI, Bool.and_eq_true] at h
      exact par_ti (Term.isTI_sound a h.1) (Term.isTI_sound b h.2)

/-! ### Patterns and substitutions -/

/-- Variable names, by sort and index (used in the export, the egglog program and certificates). -/
def sysNames : List String := ["a", "b", "c", "e"]
def natNames : List String := ["k", "m", "n", "l"]
def intNames : List String := ["u", "v"]
def tapNames : List String := ["h", "g"]
def ffaNames : List String := ["fs"]

structure Subst where
  sys : List (Nat × Term) := []
  nat : List (Nat × Nat) := []
  int : List (Nat × Int) := []
  taps : List (Nat × List Int) := []
  ffas : List (Nat × List FfaName) := []
  deriving Repr, Inhabited

def look {β : Type} [Inhabited β] (l : List (Nat × β)) (i : Nat) : β := ((l.find? (·.1 == i)).map (·.2)).getD default

/-- Natural-number expressions in patterns. -/
inductive NE where
  | var (i : Nat) | lit (n : Nat) | add (a b : NE) | mul (a b : NE) | div (a b : NE)
  deriving DecidableEq, Repr, Inhabited

def NE.eval (σ : Subst) : NE → Nat
  | .var i => look σ.nat i
  | .lit n => n
  | .add a b => a.eval σ + b.eval σ
  | .mul a b => a.eval σ * b.eval σ
  | .div a b => a.eval σ / b.eval σ

/-- Integer expressions in patterns. -/
inductive ZE where
  | var (i : Nat) | lit (z : Int) | add (a b : ZE) | mul (a b : ZE)
  deriving DecidableEq, Repr, Inhabited

def ZE.eval (σ : Subst) : ZE → Int
  | .var i => look σ.int i
  | .lit z => z
  | .add a b => a.eval σ + b.eval σ
  | .mul a b => a.eval σ * b.eval σ

/-- FFA-list patterns: a variable, or one FFA consed onto a pattern. -/
inductive FP where
  | var (i : Nat) | nil | cons (f : FfaName) (rest : FP)
  deriving DecidableEq, Repr, Inhabited

def FP.eval (σ : Subst) : FP → List FfaName
  | .var i => look σ.ffas i
  | .nil => []
  | .cons f r => f :: r.eval σ

inductive Pat where
  | sys (i : Nat)
  | id
  | gain (c : ZE)
  | delay (d : NE)
  | conv (i : Nat)
  | down (m : NE)
  | up (l : NE)
  | sq
  | ffa (fs : FP) (i : Nat)
  | seq (a b : Pat)
  | par (a b : Pat)
  deriving DecidableEq, Repr, Inhabited

def Pat.inst (σ : Subst) : Pat → Term
  | .sys i => look σ.sys i
  | .id => .id
  | .gain c => .gain (c.eval σ)
  | .delay d => .delay (d.eval σ)
  | .conv i => .conv (look σ.taps i)
  | .down m => .down (m.eval σ)
  | .up l => .up (l.eval σ)
  | .sq => .sq
  | .ffa fs i => .ffa (fs.eval σ) (look σ.taps i)
  | .seq a b => .seq (a.inst σ) (b.inst σ)
  | .par a b => .par (a.inst σ) (b.inst σ)

/-! ### Guards (side conditions), executable -/

inductive Guard where
  | linear (i : Nat)          -- system variable i is linear (Term.isLinear)
  | ti (i : Nat)              -- system variable i is time invariant (Term.isTI)
  | pos (e : NE)              -- e > 0
  | dvd (a b : NE)            -- a divides b
  | tapsIs (i : Nat) (t : List Int)   -- tap variable i equals t
  | ffaOk (fs : FP) (i : Nat)         -- FFA list usable for taps i (block sizes > 0, block | #taps)
  deriving DecidableEq, Repr, Inhabited

def Guard.ok (σ : Subst) : Guard → Bool
  | .linear i => (look σ.sys i).isLinear
  | .ti i => (look σ.sys i).isTI
  | .pos e => decide (0 < e.eval σ)
  | .dvd a b => b.eval σ % a.eval σ == 0
  | .tapsIs i t => look σ.taps i == t
  | .ffaOk fs i => DSP.Rules.ffaOk (fs.eval σ) (look σ.taps i)

def allOk (σ : Subst) (gs : List Guard) : Bool := gs.all (·.ok σ)

theorem allOk_get {σ : Subst} {gs : List Guard} (h : allOk σ gs = true) {g : Guard} (hg : g ∈ gs) : g.ok σ = true := by
  simp only [allOk, List.all_eq_true] at h; exact h g hg

/-! ### Rules: values that carry their own soundness proof -/

inductive Kind where
  | structural | algebraic | retiming | multirate | fastfir
  deriving DecidableEq, Repr

structure Rule where
  id : String
  name : String
  kind : Kind
  lhs : Pat
  rhs : Pat
  guards : List Guard := []
  /-- the library theorems the proof uses (double-backtick names: checked to exist at compile time) -/
  uses : List Lean.Name
  /-- what the rule means for a designer -/
  note : String := ""
  sound : ∀ σ : Subst, allOk σ guards = true → (lhs.inst σ).eval = (rhs.inst σ).eval

/-! ### The rule set -/

def seqAssoc : Rule where
  id := "seq-assoc"; name := "cascade associativity"; kind := .structural
  lhs := .seq (.seq (.sys 0) (.sys 1)) (.sys 2); rhs := .seq (.sys 0) (.seq (.sys 1) (.sys 2))
  uses := [``Rewrite.seq_assoc]
  sound := fun _ _ => Rewrite.seq_assoc _ _ _

def seqIdL : Rule where
  id := "seq-id-left"; name := "identity before a block"; kind := .structural
  lhs := .seq .id (.sys 0); rhs := .sys 0; uses := [``Rewrite.seq_id_left]
  sound := fun _ _ => Rewrite.seq_id_left _

def seqIdR : Rule where
  id := "seq-id-right"; name := "identity after a block"; kind := .structural
  lhs := .seq (.sys 0) .id; rhs := .sys 0; uses := [``Rewrite.seq_id_right]
  sound := fun _ _ => Rewrite.seq_id_right _

def parComm : Rule where
  id := "par-comm"; name := "parallel branches commute"; kind := .structural
  lhs := .par (.sys 0) (.sys 1); rhs := .par (.sys 1) (.sys 0); uses := [``Rewrite.par_comm]
  sound := fun _ _ => Rewrite.par_comm _ _

def parAssoc : Rule where
  id := "par-assoc"; name := "parallel associativity (adder tree reshaping)"; kind := .structural
  lhs := .par (.par (.sys 0) (.sys 1)) (.sys 2); rhs := .par (.sys 0) (.par (.sys 1) (.sys 2))
  uses := [``Rewrite.par_assoc]
  note := "re-associating an adder chain into a tree changes the critical path, not the counts"
  sound := fun _ _ => Rewrite.par_assoc _ _ _

def fanout : Rule where
  id := "fanout"; name := "share / duplicate a block before a fork"; kind := .structural
  lhs := .seq (.sys 0) (.par (.sys 1) (.sys 2)); rhs := .par (.seq (.sys 0) (.sys 1)) (.seq (.sys 0) (.sys 2))
  uses := [``Rewrite.seq_par_left]
  note := "left to right duplicates a; right to left shares it (no guard needed)"
  sound := fun _ _ => Rewrite.seq_par_left _ _ _

def parSelf : Rule where
  id := "par-self"; name := "a branch added to itself is a doubling"; kind := .algebraic
  lhs := .par (.sys 0) (.sys 0); rhs := .seq (.sys 0) (.gain (.lit 2)); uses := [``Rewrite.par_self]
  sound := fun _ _ => Rewrite.par_self _

def delayZero : Rule where
  id := "delay-zero"; name := "zero delay is a wire"; kind := .structural
  lhs := .delay (.lit 0); rhs := .id; uses := [``Rewrite.delay_zero]
  sound := fun _ _ => Rewrite.delay_zero

def delayMerge : Rule where
  id := "delay-merge"; name := "delays in cascade add"; kind := .retiming
  lhs := .seq (.delay (.var 0)) (.delay (.var 1)); rhs := .delay (.add (.var 0) (.var 1))
  uses := [``Rewrite.delay_delay, ``DSP.delay_delay]
  sound := fun _ _ => Rewrite.delay_delay _ _

def gainOne : Rule where
  id := "gain-one"; name := "unit gain is a wire"; kind := .algebraic
  lhs := .gain (.lit 1); rhs := .id; uses := [``Rewrite.gain_one]
  sound := fun _ _ => Rewrite.gain_one

def gainMerge : Rule where
  id := "gain-merge"; name := "multipliers in cascade multiply"; kind := .algebraic
  lhs := .seq (.gain (.var 0)) (.gain (.var 1)); rhs := .gain (.mul (.var 1) (.var 0))
  uses := [``Rewrite.gain_gain, ``DSP.gain_gain]
  sound := fun _ _ => Rewrite.gain_gain _ _

def gainPar : Rule where
  id := "gain-par"; name := "parallel gains add (coefficient sharing)"; kind := .algebraic
  lhs := .par (.gain (.var 0)) (.gain (.var 1)); rhs := .gain (.add (.var 0) (.var 1))
  uses := [``Rewrite.gain_par]
  sound := fun _ _ => Rewrite.gain_par _ _

def gainDelay : Rule where
  id := "gain-delay"; name := "move a register across a multiplier"; kind := .retiming
  lhs := .seq (.gain (.var 0)) (.delay (.var 0)); rhs := .seq (.delay (.var 0)) (.gain (.var 0))
  uses := [``Rewrite.gain_delay, ``DSP.gain_delay_comm]
  sound := fun _ _ => Rewrite.gain_delay _ _

def tiDelay : Rule where
  id := "ti-delay"; name := "move a delay through a time-invariant block (retiming)"; kind := .retiming
  lhs := .seq (.delay (.var 0)) (.sys 0); rhs := .seq (.sys 0) (.delay (.var 0)); guards := [.ti 0]
  uses := [``Rewrite.ti_delay, ``Term.isTI_sound]
  note := "the guard fails for Down/Up and for anything containing them: use noble-down / noble-up there"
  sound := fun σ h => Rewrite.ti_delay _ (Term.isTI_sound _ (allOk_get h (g := .ti 0) (by simp))) _

def linearGain : Rule where
  id := "linear-gain"; name := "move a gain through a linear block"; kind := .algebraic
  lhs := .seq (.gain (.var 0)) (.sys 0); rhs := .seq (.sys 0) (.gain (.var 0)); guards := [.linear 0]
  uses := [``Rewrite.linear_gain, ``Term.isLinear_sound]
  note := "fails for nonlinear blocks such as Sq"
  sound := fun σ h => Rewrite.linear_gain _ (Term.isLinear_sound _ (allOk_get h (g := .linear 0) (by simp))) _

def distrib : Rule where
  id := "distrib"; name := "factor a linear block out of an adder (or duplicate it into the branches)"; kind := .algebraic
  lhs := .seq (.par (.sys 0) (.sys 1)) (.sys 2); rhs := .par (.seq (.sys 0) (.sys 2)) (.seq (.sys 1) (.sys 2))
  guards := [.linear 2]
  uses := [``Rewrite.par_seq_right, ``Term.isLinear_sound]
  sound := fun σ h => Rewrite.par_seq_right _ _ _ (Term.isLinear_sound _ (allOk_get h (g := .linear 2) (by simp)))

def convComm : Rule where
  id := "conv-comm"; name := "LTI filters (convolutions) in cascade commute"; kind := .algebraic
  lhs := .seq (.conv 0) (.conv 1); rhs := .seq (.conv 1) (.conv 0)
  uses := [``Rewrite.conv_seq_comm, ``DSP.conv_cascade_comm]
  sound := fun _ _ => Rewrite.conv_seq_comm _ _

def convImpulse : Rule where
  id := "conv-impulse"; name := "the filter with taps [1] is a wire"; kind := .algebraic
  lhs := .conv 0; rhs := .id; guards := [.tapsIs 0 [1]]
  uses := [``Rewrite.conv_impulse, ``DSP.conv_delta_left]
  sound := fun σ h => by
    have h1 := allOk_get h (g := .tapsIs 0 [1]) (by simp)
    simp only [Guard.ok, beq_iff_eq] at h1
    show Conv (coeffs (look σ.taps 0)) = Rewrite.Id
    rw [h1]
    have : coeffs [1] = impulse := by funext n; cases n <;> rfl
    rw [this]; exact Rewrite.conv_impulse

def nobleDown : Rule where
  id := "noble-down"; name := "noble identity: delay before a decimator"; kind := .multirate
  lhs := .seq (.delay (.var 0)) (.down (.var 1)); rhs := .seq (.down (.var 1)) (.delay (.div (.var 0) (.var 1)))
  guards := [.pos (.var 1), .dvd (.var 1) (.var 0)]
  uses := [``Rewrite.noble_down, ``DSP.decimate_delay]
  note := "k = M·d delays at the high rate become d delays at the low rate"
  sound := fun σ h => by
    have hp := allOk_get h (g := .pos (.var 1)) (by simp)
    have hd := allOk_get h (g := .dvd (.var 1) (.var 0)) (by simp)
    simp only [Guard.ok, NE.eval, decide_eq_true_eq, beq_iff_eq] at hp hd
    show Seq (Delay (look σ.nat 0)) (Down (look σ.nat 1)) = Seq (Down (look σ.nat 1)) (Delay (look σ.nat 0 / look σ.nat 1))
    have := Rewrite.noble_down (look σ.nat 1) (look σ.nat 0 / look σ.nat 1) hp
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)] at this

def nobleUp : Rule where
  id := "noble-up"; name := "noble identity: delay after an expander"; kind := .multirate
  lhs := .seq (.up (.var 1)) (.delay (.mul (.var 1) (.var 0))); rhs := .seq (.delay (.var 0)) (.up (.var 1))
  guards := [.pos (.var 1)]
  uses := [``Rewrite.noble_up]
  note := "L·d delays after the expander are d delays before it (at the low rate)"
  sound := fun σ h => by
    have hp := allOk_get h (g := .pos (.var 1)) (by simp)
    simp only [Guard.ok, NE.eval, decide_eq_true_eq] at hp
    exact (Rewrite.noble_up _ _ hp).symm

def downDown : Rule where
  id := "down-down"; name := "decimators in cascade multiply"; kind := .multirate
  lhs := .seq (.down (.var 0)) (.down (.var 1)); rhs := .down (.mul (.var 0) (.var 1))
  uses := [``Rewrite.down_down]
  sound := fun _ _ => Rewrite.down_down _ _

def upUp : Rule where
  id := "up-up"; name := "expanders in cascade multiply"; kind := .multirate
  lhs := .seq (.up (.var 0)) (.up (.var 1)); rhs := .up (.mul (.var 0) (.var 1))
  guards := [.pos (.var 0), .pos (.var 1)]
  uses := [``Rewrite.up_up]
  sound := fun σ h => by
    have h0 := allOk_get h (g := .pos (.var 0)) (by simp)
    have h1 := allOk_get h (g := .pos (.var 1)) (by simp)
    simp only [Guard.ok, NE.eval, decide_eq_true_eq] at h0 h1
    exact Rewrite.up_up _ _ h0 h1

def upDown : Rule where
  id := "up-down"; name := "expander then decimator by the same factor cancel"; kind := .multirate
  lhs := .seq (.up (.var 0)) (.down (.var 0)); rhs := .id; guards := [.pos (.var 0)]
  uses := [``Rewrite.up_down]
  sound := fun σ h => by
    have h0 := allOk_get h (g := .pos (.var 0)) (by simp)
    simp only [Guard.ok, NE.eval, decide_eq_true_eq] at h0
    exact Rewrite.up_down _ h0

def ffaIntro : Rule where
  id := "ffa-intro"; name := "start a block (fast-FIR) implementation of a filter"; kind := .fastfir
  lhs := .conv 0; rhs := .ffa .nil 0
  uses := [``FastFIR.nested_correct, ``DSP.firSpec_eq_conv]
  note := "block size 1: the filter itself; nest FFAs with ffa-2, ffa-3, ffa-plain"
  sound := fun σ _ => (ffa_eval [] (look σ.taps 0) (by simp [ffaOk, blockOf, Nat.mod_one])).symm

def ffaNest (f : FfaName) (rid nm : String) : Rule where
  id := rid; name := nm; kind := .fastfir
  lhs := .ffa (.var 0) 0; rhs := .ffa (.cons f (.var 0)) 0
  guards := [.ffaOk (.var 0) 0, .ffaOk (.cons f (.var 0)) 0]
  uses := [``FastFIR.nested_correct, ``FastFIR.ffa_correct, ``FastFIR.ffa2_valid, ``FastFIR.ffa3_valid, ``FastFIR.plainFFA_valid]
  note := "guard: the new block size divides the number of taps"
  sound := fun σ h => by
    have h0 := allOk_get h (g := .ffaOk (.var 0) 0) (by simp)
    have h1 := allOk_get h (g := .ffaOk (.cons f (.var 0)) 0) (by simp)
    simp only [Guard.ok] at h0 h1
    show (Term.ffa _ _).eval = (Term.ffa _ _).eval
    rw [ffa_eval _ _ h0, ffa_eval _ _ h1]

def ffa2Rule : Rule := ffaNest .two "ffa-2" "add a 2-parallel fast FIR stage (Fig. 3.18(c), 3 sub-filters)"
def ffa3Rule : Rule := ffaNest .three "ffa-3" "add a 3-parallel fast FIR stage (eq. 9.25, 6 sub-filters)"

def ffaPlain (p : Nat) : Rule :=
  ffaNest (.plain p) s!"ffa-plain-{p}" s!"add a plain {p}-parallel stage ({p * p} sub-filters; Fig. 3.18(b) is p = 2)"

def allRules : List Rule :=
  [seqAssoc, seqIdL, seqIdR, parComm, parAssoc, fanout, parSelf, delayZero, delayMerge, gainOne, gainMerge, gainPar,
   gainDelay, tiDelay, linearGain, distrib, convComm, convImpulse, nobleDown, nobleUp, downDown, upUp, upDown,
   ffaIntro, ffa2Rule, ffa3Rule, ffaPlain 2, ffaPlain 3]

/-! ### Cost model (hardware counts) and symbolic cost change of each rule -/

structure Cost where
  mults : Nat
  adds : Nat
  delays : Nat
  deriving DecidableEq, Repr, Inhabited

def Cost.add (a b : Cost) : Cost := ⟨a.mults + b.mults, a.adds + b.adds, a.delays + b.delays⟩

def gainMults (c : Int) : Nat := if c = 1 then 0 else 1

def tapMults (t : List Int) : Nat := (t.filter (fun c => c ≠ 0 ∧ c ≠ 1)).length
def tapAdds (t : List Int) : Nat := (t.filter (fun c => c ≠ 0)).length - 1

/-- Adders of a nested FFA with sub-filters of length n (eq. 9.36): Aᵢ·(Π_{j<i} Mⱼ)·(Π_{j>i} Lⱼ) + ΠM·(n − 1). -/
def ffaAdds : List FfaName → Nat → Nat
  | [], n => n - 1
  | f :: fs, n => f.prepost * blockOf fs + f.subs * ffaAdds fs n

def ffaSubs : List FfaName → Nat
  | [] => 1
  | f :: fs => f.subs * ffaSubs fs

/-- Multipliers, adders and delay elements of a term, as drawn (direct-form filters, FFA sub-filters in direct
    form; for FFAs the delay count is the sub-filters' registers only). -/
def Term.cost : Term → Cost
  | .id => ⟨0, 0, 0⟩
  | .gain c => ⟨gainMults c, 0, 0⟩
  | .delay d => ⟨0, 0, d⟩
  | .conv t => ⟨tapMults t, tapAdds t, t.length - 1⟩
  | .down _ => ⟨0, 0, 0⟩
  | .up _ => ⟨0, 0, 0⟩
  | .sq => ⟨1, 0, 0⟩
  | .ffa fs t =>
      let n := t.length / blockOf fs
      ⟨ffaSubs fs * n, ffaAdds fs n, ffaSubs fs * (n - 1)⟩
  | .seq a b => a.cost.add b.cost
  | .par a b => (a.cost.add b.cost).add ⟨0, 1, 0⟩

/-- Samples per clock of a term (block size of FFA stages, 1 otherwise). -/
def Term.samplesPerClock : Term → Nat
  | .ffa fs _ => blockOf fs
  | .seq a b => max a.samplesPerClock b.samplesPerClock
  | .par a b => max a.samplesPerClock b.samplesPerClock
  | _ => 1

inductive Metric where | mults | adds | delays
  deriving DecidableEq, Repr

def Cost.get : Cost → Metric → Nat
  | c, .mults => c.mults | c, .adds => c.adds | c, .delays => c.delays

/-- Atoms of a symbolic cost: a constant, a natural pattern expression, or the cost of a variable's instance. -/
inductive Atom where
  | one
  | nat (e : NE)
  | gainM (c : ZE)
  | sys (i : Nat) (m : Metric)
  | taps (i : Nat) (m : Metric)
  | ffa (fs : FP) (i : Nat) (m : Metric)
  deriving DecidableEq, Repr

def Atom.eval (σ : Subst) : Atom → Int
  | .one => 1
  | .nat e => e.eval σ
  | .gainM c => gainMults (c.eval σ)
  | .sys i m => (look σ.sys i).cost.get m
  | .taps i m => (Term.conv (look σ.taps i)).cost.get m
  | .ffa fs i m => (Term.ffa (fs.eval σ) (look σ.taps i)).cost.get m

abbrev Lin := List (Atom × Int)

def NE.lin : NE → Lin
  | .var i => [(.nat (.var i), 1)]
  | .lit n => [(.one, n)]
  | .add a b => a.lin ++ b.lin
  | e => [(.nat e, 1)]

def Pat.sym (m : Metric) : Pat → Lin
  | .sys i => [(.sys i m, 1)]
  | .id => []
  | .gain c => if m = .mults then (match c with | .lit z => [(.one, (gainMults z : Int))] | _ => [(.gainM c, 1)]) else []
  | .delay d => if m = .delays then d.lin else []
  | .conv i => [(.taps i m, 1)]
  | .down _ => []
  | .up _ => []
  | .sq => if m = .mults then [(.one, 1)] else []
  | .ffa fs i => [(.ffa fs i m, 1)]
  | .seq a b => a.sym m ++ b.sym m
  | .par a b => a.sym m ++ b.sym m ++ (if m = .adds then [(.one, 1)] else [])

def Lin.merge (l : Lin) : Lin :=
  let keys := l.foldl (fun acc (a, _) => if acc.contains a then acc else acc ++ [a]) []
  (keys.map (fun a => (a, (l.filter (·.1 == a)).foldl (fun s p => s + p.2) 0))).filter (·.2 ≠ 0)

def Lin.eval (σ : Subst) (l : Lin) : Int := l.foldl (fun s (a, c) => s + c * a.eval σ) 0

/-- Cost change rhs − lhs of a rule, as a linear combination of atoms. -/
def Rule.delta (r : Rule) (m : Metric) : Lin :=
  Lin.merge (r.rhs.sym m ++ (r.lhs.sym m).map (fun (a, c) => (a, -c)))

/-! ### Applying rules with proof: positions, matching (untrusted), checked replacement (trusted) -/

def Term.get? : Term → List Nat → Option Term
  | t, [] => some t
  | .seq a _, 0 :: p => a.get? p
  | .seq _ b, 1 :: p => b.get? p
  | .par a _, 0 :: p => a.get? p
  | .par _ b, 1 :: p => b.get? p
  | _, _ => none

def Term.replace : Term → List Nat → Term → Term
  | _, [], r => r
  | .seq a b, 0 :: p, r => .seq (a.replace p r) b
  | .seq a b, 1 :: p, r => .seq a (b.replace p r)
  | .par a b, 0 :: p, r => .par (a.replace p r) b
  | .par a b, 1 :: p, r => .par a (b.replace p r)
  | t, _, _ => t

/-- Replacing a subterm by an equivalent one gives an equivalent term (congruence). -/
theorem Term.replace_eval : ∀ (t : Term) (p : List Nat) (s r : Term),
    t.get? p = some s → s.eval = r.eval → (t.replace p r).eval = t.eval
  | t, [], s, r, h, he => by simp [Term.get?] at h; subst h; simp [Term.replace, he]
  | .seq a b, 0 :: p, s, r, h, he => by
      simp only [Term.get?] at h; simp only [Term.replace, Term.eval]; rw [Term.replace_eval a p s r h he]
  | .seq a b, 1 :: p, s, r, h, he => by
      simp only [Term.get?] at h; simp only [Term.replace, Term.eval]; rw [Term.replace_eval b p s r h he]
  | .par a b, 0 :: p, s, r, h, he => by
      simp only [Term.get?] at h; simp only [Term.replace, Term.eval]; rw [Term.replace_eval a p s r h he]
  | .par a b, 1 :: p, s, r, h, he => by
      simp only [Term.get?] at h; simp only [Term.replace, Term.eval]; rw [Term.replace_eval b p s r h he]
  | .seq _ _, (_ + 2) :: _, _, _, h, _ => by simp [Term.get?] at h
  | .par _ _, (_ + 2) :: _, _, _, h, _ => by simp [Term.get?] at h
  | .id, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .gain _, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .delay _, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .conv _, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .down _, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .up _, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .sq, _ :: _, _, _, h, _ => by simp [Term.get?] at h
  | .ffa _ _, _ :: _, _, _, h, _ => by simp [Term.get?] at h

def Term.positions : Term → List (List Nat)
  | .seq a b => [] :: (a.positions.map (0 :: ·) ++ b.positions.map (1 :: ·))
  | .par a b => [] :: (a.positions.map (0 :: ·) ++ b.positions.map (1 :: ·))
  | _ => [[]]

def bind {β : Type} [BEq β] (l : List (Nat × β)) (i : Nat) (v : β) : Option (List (Nat × β)) :=
  match l.find? (·.1 == i) with
  | some (_, w) => if w == v then some l else none
  | none => some ((i, v) :: l)

def NE.match (σ : Subst) : NE → Nat → Option Subst
  | .var i, n => (bind σ.nat i n).map (fun l => { σ with nat := l })
  | .lit k, n => if k = n then some σ else none
  | _, _ => some σ   -- compound: checked after instantiation

def ZE.match (σ : Subst) : ZE → Int → Option Subst
  | .var i, z => (bind σ.int i z).map (fun l => { σ with int := l })
  | .lit k, z => if k = z then some σ else none
  | _, _ => some σ

def FP.match (σ : Subst) : FP → List FfaName → Option Subst
  | .var i, fs => (bind σ.ffas i fs).map (fun l => { σ with ffas := l })
  | .nil, [] => some σ
  | .cons f r, g :: gs => if f = g then r.match σ gs else none
  | _, _ => none

/-- Untrusted matcher: proposes a substitution; `tryAt` re-checks it. -/
def Pat.match (σ : Subst) : Pat → Term → Option Subst
  | .sys i, t => (bind σ.sys i t).map (fun l => { σ with sys := l })
  | .id, .id => some σ
  | .gain c, .gain z => c.match σ z
  | .delay d, .delay n => d.match σ n
  | .conv i, .conv t => (bind σ.taps i t).map (fun l => { σ with taps := l })
  | .down m, .down n => m.match σ n
  | .up m, .up n => m.match σ n
  | .sq, .sq => some σ
  | .ffa fp i, .ffa fs t => (fp.match σ fs).bind (fun σ' => (bind σ'.taps i t).map (fun l => { σ' with taps := l }))
  | .seq a b, .seq x y => (a.match σ x).bind (fun σ' => b.match σ' y)
  | .par a b, .par x y => (a.match σ x).bind (fun σ' => b.match σ' y)
  | _, _ => none

/-- Apply rule `r` (forward: lhs → rhs, backward: rhs → lhs) at position `pos` of `t`, starting from the
    substitution `σ₀` (needed only for variables the matched side does not determine). The result carries the
    proof that it is equivalent to `t`. -/
def tryAt (r : Rule) (fwd : Bool) (σ₀ : Subst) (t : Term) (pos : List Nat) : Option {t' : Term // t'.eval = t.eval} :=
  match hs : t.get? pos with
  | none => none
  | some s =>
    let src := if fwd then r.lhs else r.rhs
    let dst := if fwd then r.rhs else r.lhs
    match src.match σ₀ s with
    | none => none
    | some σ =>
      if hg : allOk σ r.guards = true then
        if he : src.inst σ = s then
          some ⟨t.replace pos (dst.inst σ), Term.replace_eval t pos s (dst.inst σ) hs (by
            rw [← he]
            have := r.sound σ hg
            cases fwd with
            | true => exact this
            | false => exact this.symm)⟩
        else none
      else none

/-- First position (pre-order) where the rule applies. -/
def tryAny (r : Rule) (fwd : Bool) (σ₀ : Subst) (t : Term) : Option {t' : Term // t'.eval = t.eval} :=
  t.positions.findSome? (tryAt r fwd σ₀ t)

structure Step where
  rule : String
  fwd : Bool := true
  path : Option (List Nat) := none
  subst : Subst := {}
  deriving Inhabited

/-- Replay a rewrite sequence. A result is a term together with the proof that it is equivalent to the start. -/
def replay (rules : List Rule) (t₀ : Term) : List Step → Except String {t : Term // t.eval = t₀.eval}
  | [] => .ok ⟨t₀, rfl⟩
  | st :: rest => do
    let some r := rules.find? (·.id == st.rule) | .error s!"unknown rule {st.rule}"
    let res := match st.path with
      | some p => tryAt r st.fwd st.subst t₀ p
      | none => tryAny r st.fwd st.subst t₀
    let some ⟨t₁, h₁⟩ := res
      | .error s!"rule {st.rule} ({if st.fwd then "forward" else "backward"}) does not apply{match st.path with | some p => s!" at {p}" | none => " anywhere"}"
    let ⟨t₂, h₂⟩ ← replay rules t₁ rest
    return ⟨t₂, h₂.trans h₁⟩

/-- **Soundness of certificates**: whatever `replay` returns is equivalent to the start term, for every rule list,
    start term and step list (the proof travels with the result). -/
theorem replay_sound (rules : List Rule) (t₀ : Term) (steps : List Step) (r : {t : Term // t.eval = t₀.eval})
    (_ : replay rules t₀ steps = .ok r) : r.1.eval = t₀.eval := r.2

end Rules
end DSP
