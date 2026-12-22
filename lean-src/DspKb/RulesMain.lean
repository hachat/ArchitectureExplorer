/-
  `lake exe dspkb-rules` : the export and the certificate checker, generated from the Lean values in Rules.lean.

    dspkb-rules export      JSON rule set (patterns, guards, cost deltas, Lean names) on stdout
    dspkb-rules egglog      egglog program (datatype, guard relations, rewrites) on stdout
    dspkb-rules selftest    cost-delta formulas vs Term.cost on sampled instances; example certificates
    dspkb-rules ppa         PPA model samples (exact rationals) for the evaluator tests and the web page
    dspkb-rules fastconv    fast-convolution normal forms (Ch. 8) and 2D systolic / delay-DG tables (§7.5–7.6)
    dspkb-rules dct         DCT architectures (Ch. 9) as signal-flow graphs with symbolic gains
    dspkb-rules check FILE  replay a certificate (JSON, FILE or - for stdin): equivalence + costs

  Nothing here decides soundness: every rule carries its proof, and `replay` returns the result with its proof.
  This file only renders and parses.
-/
import Lean.Data.Json
import DspKb.Rules
import DspKb.PPA
import DspKb.Polyphase
import DspKb.FastConvExport
import DspKb.DCTExport

open Lean (Json)
namespace DSP.Rules

/-! ### Rendering -/

def nameAt (l : List String) (pre : String) (i : Nat) : String := l.getD i s!"{pre}{i}"

def NE.render : NE → String
  | .var i => nameAt natNames "k" i
  | .lit n => toString n
  | .add a b => s!"(+ {a.render} {b.render})"
  | .mul a b => s!"(* {a.render} {b.render})"
  | .div a b => s!"(/ {a.render} {b.render})"

def ZE.render : ZE → String
  | .var i => nameAt intNames "u" i
  | .lit z => toString z
  | .add a b => s!"(+ {a.render} {b.render})"
  | .mul a b => s!"(* {a.render} {b.render})"

def FfaName.render : FfaName → String
  | .two => "(F2)" | .three => "(F3)" | .plain p => s!"(FPlain {p})"

def FP.render : FP → String
  | .var i => nameAt ffaNames "fs" i
  | .nil => "(FNil)"
  | .cons f r => s!"(FCons {f.render} {r.render})"

def tapsRender (t : List Int) : String := "(vec-of" ++ String.join (t.map (fun c => s!" {c}")) ++ ")"

def ffaListRender : List FfaName → String
  | [] => "(FNil)"
  | f :: fs => s!"(FCons {f.render} {ffaListRender fs})"

def Term.render : Term → String
  | .id => "(Id)"
  | .gain c => s!"(Gain {c})"
  | .delay d => s!"(Delay {d})"
  | .conv t => s!"(Conv {tapsRender t})"
  | .down m => s!"(Down {m})"
  | .up l => s!"(Up {l})"
  | .sq => "(Sq)"
  | .ffa fs t => s!"(Ffa {ffaListRender fs} {tapsRender t})"
  | .seq a b => s!"(Seq {a.render} {b.render})"
  | .par a b => s!"(Par {a.render} {b.render})"

def Pat.render : Pat → String
  | .sys i => nameAt sysNames "s" i
  | .id => "(Id)"
  | .gain c => s!"(Gain {c.render})"
  | .delay d => s!"(Delay {d.render})"
  | .conv i => s!"(Conv {nameAt tapNames "h" i})"
  | .down m => s!"(Down {m.render})"
  | .up l => s!"(Up {l.render})"
  | .sq => "(Sq)"
  | .ffa fs i => s!"(Ffa {fs.render} {nameAt tapNames "h" i})"
  | .seq a b => s!"(Seq {a.render} {b.render})"
  | .par a b => s!"(Par {a.render} {b.render})"

def FP.blockRender : FP → String
  | .var i => s!"(BlockSize {nameAt ffaNames "fs" i})"
  | .nil => "1"
  | .cons f r => s!"(* {f.p} {r.blockRender})"

def Guard.render : Guard → String
  | .linear i => s!"(IsLinear {nameAt sysNames "s" i})"
  | .ti i => s!"(IsTI {nameAt sysNames "s" i})"
  | .pos e => s!"(> {e.render} 0)"
  | .dvd a b => s!"(= (% {b.render} {a.render}) 0)"
  | .tapsIs i t => s!"(= {nameAt tapNames "h" i} {tapsRender t})"
  | .ffaOk fs i => s!"(= (% (vec-length {nameAt tapNames "h" i}) {fs.blockRender}) 0)"

def Guard.text : Guard → String
  | .linear i => s!"{nameAt sysNames "s" i} is linear (Term.isLinear: no Sq inside; FFA terms well-formed)"
  | .ti i => s!"{nameAt sysNames "s" i} is time invariant (Term.isTI: no Down/Up inside)"
  | .pos e => s!"{e.render} > 0"
  | .dvd a b => s!"{a.render} divides {b.render}"
  | .tapsIs i t => s!"{nameAt tapNames "h" i} = {t}"
  | .ffaOk fs i => s!"block size of {fs.render} divides the number of taps of {nameAt tapNames "h" i} (and every FFA block size > 0)"

def Metric.name : Metric → String | .mults => "mults" | .adds => "adds" | .delays => "delays"

def Atom.render : Atom → String
  | .one => "1"
  | .nat e => e.render
  | .gainM c => s!"[{c.render} ≠ 1]"
  | .sys i m => s!"{m.name}({nameAt sysNames "s" i})"
  | .taps i m => s!"{m.name}(Conv {nameAt tapNames "h" i})"
  | .ffa fs i m => s!"{m.name}(Ffa {fs.render} {nameAt tapNames "h" i})"

def Lin.render (l : Lin) : String :=
  if l.isEmpty then "0" else
  let parts := l.map (fun (a, c) =>
    let mag := if c < 0 then -c else c
    let body := match a with
      | .one => toString mag
      | _ => if mag == 1 then a.render else s!"{mag}·{a.render}"
    (decide (c < 0), body))
  match parts with
  | [] => "0"
  | (neg, b) :: rest =>
    (if neg = true then "−" ++ b else b) ++ String.join (rest.map (fun (n, b) => if n = true then s!" − {b}" else s!" + {b}"))

/-! ### Variables and matchability (for the e-graph export) -/

inductive Sort' where | sys | nat | int | taps | ffas
  deriving DecidableEq, Repr

def Sort'.name : Sort' → String
  | .sys => "Sys" | .nat => "Nat (i64 ≥ 0)" | .int => "Int (i64)" | .taps => "Taps (Vec i64)" | .ffas => "FfaList"

def NE.vars : NE → List (Sort' × Nat)
  | .var i => [(.nat, i)] | .lit _ => [] | .add a b | .mul a b | .div a b => a.vars ++ b.vars
def ZE.vars : ZE → List (Sort' × Nat)
  | .var i => [(.int, i)] | .lit _ => [] | .add a b | .mul a b => a.vars ++ b.vars
def FP.vars : FP → List (Sort' × Nat)
  | .var i => [(.ffas, i)] | .nil => [] | .cons _ r => r.vars
def Pat.vars : Pat → List (Sort' × Nat)
  | .sys i => [(.sys, i)] | .gain c => c.vars | .delay d => d.vars | .conv i => [(.taps, i)]
  | .down m => m.vars | .up l => l.vars | .ffa fs i => fs.vars ++ [(.taps, i)]
  | .seq a b | .par a b => a.vars ++ b.vars
  | _ => []
def Guard.vars : Guard → List (Sort' × Nat)
  | .linear i | .ti i => [(.sys, i)] | .pos e => e.vars | .dvd a b => a.vars ++ b.vars
  | .tapsIs i _ => [(.taps, i)] | .ffaOk fs i => fs.vars ++ [(.taps, i)]

def NE.simple : NE → Bool | .var _ | .lit _ => true | _ => false
def ZE.simple : ZE → Bool | .var _ | .lit _ => true | _ => false
/-- Below the root a variable is fine; arithmetic is not. -/
def Pat.matchSub : Pat → Bool
  | .gain c => c.simple | .delay d => d.simple | .down m => m.simple | .up l => l.simple
  | .seq a b | .par a b => a.matchSub && b.matchSub
  | _ => true

/-- Can an e-matcher use this pattern as a left-hand side (not a bare variable, no arithmetic)? -/
def Pat.matchable : Pat → Bool
  | .sys _ => false
  | .gain c => c.simple | .delay d => d.simple | .down m => m.simple | .up l => l.simple
  | .seq a b | .par a b => a.matchSub && b.matchSub
  | _ => true

def varName : Sort' × Nat → String
  | (.sys, i) => nameAt sysNames "s" i | (.nat, i) => nameAt natNames "k" i | (.int, i) => nameAt intNames "u" i
  | (.taps, i) => nameAt tapNames "h" i | (.ffas, i) => nameAt ffaNames "fs" i

def dedup {α : Type} [BEq α] (l : List α) : List α := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Directions an e-graph can use: source matchable, and every variable of the target and the guards bound by it. -/
def Rule.directions (r : Rule) : List Bool :=
  [true, false].filter (fun fwd =>
    let src := if fwd then r.lhs else r.rhs
    let dst := if fwd then r.rhs else r.lhs
    let bound := src.vars
    src.matchable && (dst.vars ++ r.guards.flatMap Guard.vars).all (bound.contains ·))

def Rule.egglog (r : Rule) (fwd : Bool) : String :=
  let src := if fwd then r.lhs else r.rhs
  let dst := if fwd then r.rhs else r.lhs
  let w := if r.guards.isEmpty then "" else " :when (" ++ " ".intercalate (r.guards.map Guard.render) ++ ")"
  s!"(rewrite {src.render} {dst.render}{w})"

def Kind.name : Kind → String
  | .structural => "structural" | .algebraic => "algebraic" | .retiming => "retiming" | .multirate => "multirate"
  | .fastfir => "fast-fir"

/-! ### The egglog program -/

def atomReps : List (String × Term) :=
  [("(Id)", .id), ("(Gain u)", .gain 0), ("(Delay k)", .delay 0), ("(Conv h)", .conv []), ("(Down k)", .down 0),
   ("(Up k)", .up 0), ("(Sq)", .sq)]

def egglogProgram : String :=
  let header := [
    ";; Generated by `lake exe dspkb-rules egglog` from DspKb/Rules.lean. Do not edit.",
    ";; Every rewrite below is a Lean `Rule` value whose `sound` field proves lhs = rhs (as systems) under the :when guards.",
    "(sort Taps (Vec i64))",
    "(datatype FfaStage (F2) (F3) (FPlain i64))",
    "(datatype FfaList (FNil) (FCons FfaStage FfaList))",
    "(datatype Sys (Id) (Gain i64) (Delay i64) (Conv Taps) (Down i64) (Up i64) (Sq) (Ffa FfaList Taps) (Seq Sys Sys) (Par Sys Sys))",
    ";; guard relations, decided exactly as Term.isLinear / Term.isTI (proved by Term.isLinear_sound / Term.isTI_sound)",
    "(relation IsLinear (Sys))",
    "(relation IsTI (Sys))"]
  let atoms := atomReps.flatMap (fun (pat, t) =>
    (if t.isLinear then [s!"(rule ((= e {pat})) ((IsLinear e)))"] else []) ++
    (if t.isTI then [s!"(rule ((= e {pat})) ((IsTI e)))"] else []))
  let comb := ["Seq", "Par"].flatMap (fun c =>
    [s!"(rule ((= e ({c} a b)) (IsLinear a) (IsLinear b)) ((IsLinear e)))",
     s!"(rule ((= e ({c} a b)) (IsTI a) (IsTI b)) ((IsTI e)))"])
  let ffa := [
    ";; FFA terms are linear and time invariant when well formed (ffa_eval); block size as in Rules.blockOf",
    "(function FfaP (FfaStage) i64 :merge old)",
    s!"(set (FfaP (F2)) {FfaName.two.p})",
    s!"(set (FfaP (F3)) {FfaName.three.p})",
    "(rule ((= f (FPlain p))) ((set (FfaP f) p)))",
    "(function BlockSize (FfaList) i64 :merge old)",
    "(rule ((= l (FNil))) ((set (BlockSize l) 1)))",
    "(rule ((= l (FCons f r)) (= b (BlockSize r)) (= p (FfaP f))) ((set (BlockSize l) (* p b))))",
    "(rule ((= e (Ffa fs h)) (= b (BlockSize fs)) (= 0 (% (vec-length h) b))) ((IsLinear e) (IsTI e)))"]
  let rws := allRules.flatMap (fun r =>
    s!";; {r.id}: {r.name}" :: r.directions.map r.egglog)
  "\n".intercalate (header ++ atoms ++ comb ++ ffa ++ rws) ++ "\n"

/-! ### JSON export -/

def jstr (s : String) : Json := Json.str s

/-- Area change A_M·Δmults + A_A·Δadds + A_R·Δdelays (DSP.Area.area is linear in the counts). -/
def Rule.areaDelta (r : Rule) : String :=
  let parts := [("A_M", r.delta .mults), ("A_A", r.delta .adds), ("A_R", r.delta .delays)].filter (fun (_, l) => !l.isEmpty)
  if parts.isEmpty then "0" else
  " + ".intercalate (parts.map (fun (a, l) => s!"{a}·({l.render})"))

def Rule.toJson (r : Rule) : Json :=
  let vars := dedup (r.lhs.vars ++ r.rhs.vars ++ r.guards.flatMap Guard.vars)
  Json.mkObj [
    ("id", jstr r.id), ("name", jstr r.name), ("kind", jstr r.kind.name),
    ("scope", jstr "local"),
    ("lhs", jstr r.lhs.render), ("rhs", jstr r.rhs.render),
    ("vars", Json.arr (vars.map (fun v => Json.mkObj [("name", jstr (varName v)), ("sort", jstr v.1.name)])).toArray),
    ("guards", Json.arr (r.guards.map (fun g => Json.mkObj [("egglog", jstr g.render), ("text", jstr g.text)])).toArray),
    ("egglog", Json.arr (r.directions.map (fun d => Json.mkObj [
        ("direction", jstr (if d then "lhs→rhs" else "rhs→lhs")), ("rule", jstr (r.egglog d))])).toArray),
    ("cost_delta", Json.mkObj [("mults", jstr (r.delta .mults).render), ("adds", jstr (r.delta .adds).render),
                               ("delays", jstr (r.delta .delays).render)]),
    ("area_delta", jstr r.areaDelta),
    ("lean", Json.arr (r.uses.map (fun n => jstr n.toString)).toArray),
    ("proof", jstr s!"field `sound` of the Rule with id \"{r.id}\" in DSP.Rules.allRules"),
    ("status", jstr "proved-general"), ("safe", Json.bool true),
    ("note", jstr r.note)]

def exportJson : Json :=
  Json.mkObj [
    ("generated_by", jstr "lake exe dspkb-rules export (lean/DspKb/RulesMain.lean)"),
    ("lean_version", jstr Lean.versionString),
    ("ir", Json.mkObj [
      ("sorts", Json.mkObj [
        ("Sys", jstr "a system Signal Int → Signal Int (Term.eval)"),
        ("Taps", jstr "finite tap list h₀…h_{N−1}"),
        ("FfaList", jstr "nested fast-FIR stages, outermost first: F2 (2-parallel, 3 sub-filters), F3 (3-parallel, 6), FPlain p (p-parallel, p²)")]),
      ("constructors", Json.arr #[
        jstr "(Id)  wire", jstr "(Gain c)  multiply by c", jstr "(Delay d)  z^-d (d registers)",
        jstr "(Conv h)  FIR filter / convolution with taps h", jstr "(Down M)  M-fold decimator y(n) = x(Mn)",
        jstr "(Up L)  L-fold expander", jstr "(Sq)  squarer x(n)² (nonlinear, time invariant)",
        jstr "(Ffa fs h)  filter h implemented as the nested FFA fs (FastFIR.impl); equals (Conv h) when the block size divides |h|",
        jstr "(Seq a b)  a then b (cascade, signal-flow order)", jstr "(Par a b)  same input to a and b, outputs added"]),
      ("cost_model", Json.mkObj [
        ("Gain c", jstr "1 multiplier unless c = 1"), ("Delay d", jstr "d delays"),
        ("Conv h", jstr "multipliers = taps ∉ {0, 1}; adders = nonzero taps − 1; delays = |h| − 1 (direct form)"),
        ("Sq", jstr "1 multiplier"), ("Down/Up/Id", jstr "0"),
        ("Ffa fs h", jstr "n = |h|/B: multipliers ΠMᵢ·n, adders Σ Aᵢ·(ΠM before)·(ΠL after) + ΠM·(n − 1) (eq. 9.36), delays ΠM·(n − 1) (sub-filter registers only; pre/post block delays not counted)"),
        ("Seq", jstr "sum"), ("Par", jstr "sum + 1 adder"),
        ("area", jstr "DSP.Area.area m c = A_M·mults + A_A·adds + A_R·delays (linear, so area_delta = A_M·Δmults + A_A·Δadds + A_R·Δdelays); word model A_M = W², A_A = A_R = W; book model A_M = 1, A_A = A_R = 0"),
        ("source", jstr "DSP.Rules.Term.cost; cost_delta = Rules.Rule.delta, checked against Term.cost by `dspkb-rules selftest`")])]),
    ("soundness", jstr "Each rule is a Lean value of type DSP.Rules.Rule; its field `sound` proves (lhs.inst σ).eval = (rhs.inst σ).eval for every substitution σ satisfying the guards. Both directions are sound. All rules here are proved-general and safe for automatic e-graph saturation; the global graph operators are listed separately with their own status."),
    ("certificates", jstr "A DSE result is a start term plus a list of steps {rule, dir, path?, subst?}. `dspkb-rules check` (or POST /api/rules/certify) replays it with DSP.Rules.replay, which returns each new term together with the proof that it is equivalent to the start (replay_sound)."),
    ("count", Json.num allRules.length),
    ("rules", Json.arr (allRules.map Rule.toJson).toArray)]

/-! ### Parsing (for certificates) -/

inductive SX where
  | atom (s : String)
  | list (l : List SX)
  deriving Inhabited

def tokenize (s : String) : List String :=
  let s := (s.replace "(" " ( ").replace ")" " ) "
  (s.split (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')).toList.map toString |>.filter (· ≠ "")

partial def parseSX : List String → Except String (SX × List String)
  | "(" :: rest => do
    let mut items : Array SX := #[]
    let mut r := rest
    repeat
      match r with
      | ")" :: r' => return (.list items.toList, r')
      | [] => throw "unbalanced parentheses"
      | _ =>
        let (x, r') ← parseSX r
        items := items.push x
        r := r'
    throw "unreachable"
  | ")" :: _ => throw "unexpected )"
  | a :: rest => return (.atom a, rest)
  | [] => throw "empty expression"

def SX.int : SX → Except String Int
  | .atom a => match a.toInt? with | some z => .ok z | none => .error s!"expected a number, got {a}"
  | _ => .error "expected a number"

def SX.nat (x : SX) : Except String Nat := do
  let z ← x.int
  if z < 0 then throw "expected a natural number" else return z.toNat

def SX.taps : SX → Except String (List Int)
  | .list (.atom "vec-of" :: xs) => xs.mapM SX.int
  | _ => .error "expected (vec-of …)"

def SX.ffaName : SX → Except String FfaName
  | .list [.atom "F2"] => .ok .two
  | .list [.atom "F3"] => .ok .three
  | .list [.atom "FPlain", p] => do return .plain (← p.nat)
  | _ => .error "expected (F2), (F3) or (FPlain p)"

partial def SX.ffaList : SX → Except String (List FfaName)
  | .list [.atom "FNil"] => .ok []
  | .list [.atom "FCons", f, r] => do return (← f.ffaName) :: (← r.ffaList)
  | _ => .error "expected (FNil) or (FCons f fs)"

partial def SX.term : SX → Except String Term
  | .atom "Id" | .list [.atom "Id"] => .ok .id
  | .atom "Sq" | .list [.atom "Sq"] => .ok .sq
  | .list [.atom "Gain", c] => do return .gain (← c.int)
  | .list [.atom "Delay", d] => do return .delay (← d.nat)
  | .list [.atom "Conv", h] => do return .conv (← h.taps)
  | .list [.atom "Down", m] => do return .down (← m.nat)
  | .list [.atom "Up", l] => do return .up (← l.nat)
  | .list [.atom "Ffa", fs, h] => do return .ffa (← fs.ffaList) (← h.taps)
  | .list [.atom "Seq", a, b] => do return .seq (← a.term) (← b.term)
  | .list [.atom "Par", a, b] => do return .par (← a.term) (← b.term)
  | _ => .error "not a Sys term"

def parseSXString (s : String) : Except String SX := do
  let (x, rest) ← parseSX (tokenize s)
  if rest.isEmpty then return x else throw "trailing tokens"

def parseTerm (s : String) : Except String Term := do (← parseSXString s).term

def idxOf (l : List String) (n : String) : Option Nat := l.findIdx? (· == n)

def parseSubst (j : Json) : Except String Subst := do
  let .obj kvs := j | if j.isNull then return {} else throw "subst must be an object"
  let mut σ : Subst := {}
  for ⟨k, v⟩ in kvs.toArray do
    if let some i := idxOf sysNames k then
      σ := { σ with sys := (i, ← parseTerm (← v.getStr?)) :: σ.sys }
    else if let some i := idxOf natNames k then
      σ := { σ with nat := (i, ← v.getNat?) :: σ.nat }
    else if let some i := idxOf intNames k then
      σ := { σ with int := (i, ← v.getInt?) :: σ.int }
    else if let some i := idxOf tapNames k then
      σ := { σ with taps := (i, ← (← v.getArr?).toList.mapM Json.getInt?) :: σ.taps }
    else if let some i := idxOf ffaNames k then
      σ := { σ with ffas := (i, ← (← parseSXString (← v.getStr?)).ffaList) :: σ.ffas }
    else throw s!"unknown variable {k}"
  return σ

def parseStep (j : Json) : Except String Step := do
  let rule ← (← j.getObjVal? "rule").getStr?
  let dir := (j.getObjValD "dir").getStr?.toOption.getD "fwd"
  let fwd ← match dir with
    | "fwd" | "forward" | "lhs→rhs" | "lhs->rhs" => pure true
    | "bwd" | "backward" | "rhs→lhs" | "rhs->lhs" => pure false
    | d => throw s!"dir must be fwd or bwd, got {d}"
  let path ← match j.getObjValD "path" with
    | .null => pure none
    | p => do pure (some (← (← p.getArr?).toList.mapM Json.getNat?))
  let subst ← parseSubst (j.getObjValD "subst")
  return { rule, fwd, path, subst }

def Cost.toJson (c : Cost) : Json :=
  Json.mkObj [("mults", Json.num c.mults), ("adds", Json.num c.adds), ("delays", Json.num c.delays)]

def termInfo (t : Term) : Json :=
  Json.mkObj [("term", jstr t.render), ("cost", t.cost.toJson), ("samples_per_clock", Json.num t.samplesPerClock),
              ("linear", Json.bool t.isLinear), ("time_invariant", Json.bool t.isTI)]

/-- Check a certificate; the equivalence comes from the proof carried by `replay`'s result. -/
def checkCert (j : Json) : Json :=
  let res : Except String Json := do
    let start ← parseTerm (← (← j.getObjVal? "start").getStr?)
    let steps ← (← (j.getObjValD "steps").getArr?).toList.mapM parseStep
    let mut trace : Array Json := #[]
    for k in [1:steps.length + 1] do
      match replay allRules start (steps.take k) with
      | .ok ⟨t, _⟩ => trace := trace.push (jstr t.render)
      | .error e => throw s!"step {k}: {e}"
    let ⟨final, _proof⟩ ← replay allRules start steps
    let expect ← match j.getObjValD "expect" with
      | .null => pure none
      | e => do pure (some (← parseTerm (← e.getStr?)))
    let okExp := match expect with | some e => decide (e = final) | none => true
    return Json.mkObj [
      ("ok", Json.bool okExp), ("equivalent", Json.bool true),
      ("why", jstr "DSP.Rules.replay returned the result with a proof of (result).eval = (start).eval (replay_sound)"),
      ("start", termInfo start), ("result", termInfo final),
      ("expect_matches", match expect with | some _ => Json.bool okExp | none => Json.null),
      ("steps", Json.num steps.length), ("trace", Json.arr trace)]
  match res with
  | .ok j => j
  | .error e => Json.mkObj [("ok", Json.bool false), ("equivalent", Json.null), ("error", jstr e)]

/-! ### Self-test: cost formulas against Term.cost -/

def sampleSys : List Term :=
  [.id, .gain 3, .gain 1, .delay 2, .conv [1, 2, 3], .sq, .down 2, .up 3, .par (.gain 2) (.delay 1),
   .seq (.conv [1, 0, 2]) (.gain (-1)), .ffa [.two] [1, 2, 3, 4]]
def sampleNat : List Nat := [0, 1, 2, 3, 4, 6]
def sampleInt : List Int := [-2, 0, 1, 3]
def sampleTaps : List (List Int) := [[1], [1, 2, 3, 4, 5, 6], [2, 0, 1, 1, 3, 5, 7, 0, 1, 2, 4, 9], [0, 1]]
def sampleFfa : List (List FfaName) := [[], [.two], [.three], [.two, .three], [.plain 2]]

def pick {α : Type} [Inhabited α] (l : List α) (seed : Nat) : α := l.getD (seed % l.length) default

def sampleSubst (seed : Nat) : Subst :=
  { sys := (List.range 4).map (fun i => (i, pick sampleSys (seed * 7 + i * 13 + seed / 3)))
    nat := (List.range 4).map (fun i => (i, pick sampleNat (seed * 5 + i * 11 + seed / 7)))
    int := (List.range 2).map (fun i => (i, pick sampleInt (seed * 3 + i * 5)))
    taps := (List.range 2).map (fun i => (i, pick sampleTaps (seed + i * 3 + seed / 5)))
    ffas := [(0, pick sampleFfa (seed / 2 + seed / 11))] }

/-- (rule id, instances checked, failures) -/
def selftestRule (r : Rule) : Nat × List String := Id.run do
  let mut n := 0
  let mut bad : List String := []
  for seed in [0:600] do
    let σ := sampleSubst seed
    if allOk σ r.guards then
      n := n + 1
      let l := (r.lhs.inst σ).cost
      let rr := (r.rhs.inst σ).cost
      for m in [Metric.mults, .adds, .delays] do
        let want : Int := (rr.get m : Int) - (l.get m : Int)
        let got := (r.delta m).eval σ
        if want != got then
          bad := bad ++ [s!"{r.id} {m.name} seed {seed}: formula {got}, Term.cost {want}"]
  return (n, bad)

def exampleCerts : List String := [
  "{\"start\": \"(Seq (Seq (Gain 3) (Delay 2)) (Down 2))\", \"steps\": [{\"rule\": \"gain-delay\"}, {\"rule\": \"seq-assoc\"}, {\"rule\": \"linear-gain\", \"path\": [1]}, {\"rule\": \"seq-assoc\", \"dir\": \"bwd\"}, {\"rule\": \"noble-down\"}], \"expect\": \"(Seq (Seq (Down 2) (Delay 1)) (Gain 3))\"}",
  "{\"start\": \"(Conv (vec-of 1 2 3 4 5 6 7 8 9 10 11 12))\", \"steps\": [{\"rule\": \"ffa-intro\"}, {\"rule\": \"ffa-3\"}, {\"rule\": \"ffa-2\"}]}",
  "{\"start\": \"(Par (Seq (Delay 1) (Gain 5)) (Seq (Delay 1) (Gain 7)))\", \"steps\": [{\"rule\": \"fanout\", \"dir\": \"bwd\"}, {\"rule\": \"gain-par\", \"path\": [1]}], \"expect\": \"(Seq (Delay 1) (Gain 12))\"}"]

def badCerts : List String := [
  "{\"start\": \"(Seq (Delay 1) (Down 2))\", \"steps\": [{\"rule\": \"ti-delay\"}]}",
  "{\"start\": \"(Seq (Gain 2) (Sq))\", \"steps\": [{\"rule\": \"linear-gain\"}]}",
  "{\"start\": \"(Conv (vec-of 1 2 3))\", \"steps\": [{\"rule\": \"ffa-intro\"}, {\"rule\": \"ffa-2\"}]}"]

/-! ### Fig. 3.18 graphs, built from the Lean FFA values (bilinear tables A, B, C) -/

open FastFIR in
def tapLabel (F : FFA) (s k : Nat) : String :=
  let terms := (List.range F.p).filterMap (fun i =>
    let c := F.A s i
    let h := s!"h{F.p * k + i}"
    if c == 0 then none else some (if c == 1 then h else if c == -1 then "−" ++ h else s!"{c}·{h}"))
  match terms with
  | [t] => t
  | ts => "(" ++ " + ".intercalate ts ++ ")"

open FastFIR in
/-- SFG of the FFA `F` with sub-filters of `N'` taps in direct form: inputs x_l (polyphase, one block per clock),
    input mixes u_s = Σ B(s,l)·x_l, sub-filter s with taps Σᵢ A(s,i)·h(pk+i), outputs y_j = Σ C(j,s,d)·z⁻ᵈ·(sub s). -/
def ffaGraph (F : FFA) (N' : Nat) (name : String) : Json := Id.run do
  let mut nodes : Array Json := #[]
  let mut edges : Array Json := #[]
  let node := fun (id : String) (op : Option String) =>
    Json.mkObj ([("id", jstr id)] ++ (match op with | some o => [("op", jstr o)] | none => []))
  let edge := fun (a b : String) (gain : Json) (d : Nat) (mult : Bool) =>
    Json.mkObj [("from", jstr a), ("to", jstr b), ("gain", gain), ("delay", Json.num d), ("multiplier", Json.bool mult)]
  for l in List.range F.p do nodes := nodes.push (node s!"x{l}" (some "input"))
  for s in List.range F.m do
    let srcs := (List.range F.p).filter (fun l => F.B s l != 0)
    -- input mix: a separate node only when it really adds signals
    let first := s!"s{s}t0"
    for k in List.range N' do
      nodes := nodes.push (node s!"s{s}t{k}" none)
      nodes := nodes.push (node s!"s{s}a{k}" none)
    match srcs with
    | [l] => if F.B s l == 1 then edges := edges.push (edge s!"x{l}" first (Json.num 1) 0 false)
             else edges := edges.push (edge s!"x{l}" first (Json.num (F.B s l)) 0 (F.B s l != -1))
    | ls =>
      nodes := nodes.push (node s!"u{s}" none)
      for l in ls do edges := edges.push (edge s!"x{l}" s!"u{s}" (Json.num (F.B s l)) 0 (F.B s l != 1 && F.B s l != -1))
      edges := edges.push (edge s!"u{s}" first (Json.num 1) 0 false)
    for k in List.range N' do
      if k + 1 < N' then edges := edges.push (edge s!"s{s}t{k}" s!"s{s}t{k+1}" (Json.num 1) 1 false)
      edges := edges.push (edge s!"s{s}t{k}" s!"s{s}a{k}" (jstr (tapLabel F s k)) 0 true)
      if k + 1 < N' then edges := edges.push (edge s!"s{s}a{k}" s!"s{s}a{k+1}" (Json.num 1) 0 false)
  for j in List.range F.p do
    nodes := nodes.push (node s!"y{j}" (some "output"))
    for s in List.range F.m do
      for d in [0, 1] do
        let c := F.C j s d
        if c != 0 then edges := edges.push (edge s!"s{s}a{N' - 1}" s!"y{j}" (Json.num c) d (c != 1 && c != -1))
  return Json.mkObj [("kind", jstr "sfg"), ("name", jstr name), ("nodes", Json.arr nodes), ("edges", Json.arr edges)]

def termCostJson (t : Term) : Json := Json.mkObj [("term", jstr t.render), ("cost", t.cost.toJson),
  ("samples_per_clock", Json.num t.samplesPerClock)]

open FastFIR in
/-- The bilinear tables of one FFA as dense arrays (A[s][i], B[s][l], C[j][s][d]), with Lean's own validity check. -/
def ffaTableJson (name : String) (F : FFA) : Json :=
  let r := fun n => List.range n
  Json.mkObj [("name", jstr name), ("p", Json.num F.p), ("m", Json.num F.m),
    ("A", Json.arr ((r F.m).map fun s => Json.arr ((r F.p).map fun i => Json.num (F.A s i)).toArray).toArray),
    ("B", Json.arr ((r F.m).map fun s => Json.arr ((r F.p).map fun l => Json.num (F.B s l)).toArray).toArray),
    ("C", Json.arr ((r F.p).map fun j => Json.arr ((r F.m).map fun s => Json.arr ((r 2).map fun d => Json.num (F.C j s d)).toArray).toArray).toArray),
    ("valid", Json.bool F.check)]

/-- Samples of the Lean cost model for nested structures: the web configurator's JavaScript must reproduce them (tests). -/
def costSamples : Json := Id.run do
  let structs : List (List FfaName) := [[.two], [.three], [.two, .two], [.two, .three], [.three, .two], [.three, .three],
    [.two, .two, .two], [.plain 2], [.plain 3], [.plain 4], [.plain 2, .two], [.two, .plain 3]]
  let mut out : Array Json := #[]
  for fs in structs do
    for n in [1, 2, 3, 5] do
      let c := (Term.ffa fs ((List.range (blockOf fs * n)).map (fun i => ((i : Nat) : Int) + 2))).cost
      out := out.push (Json.mkObj [("fs", Json.arr (fs.map (fun f => jstr (match f with | .two => "2" | .three => "3" | .plain p => s!"plain{p}"))).toArray),
        ("n", Json.num n), ("taps", Json.num (blockOf fs * n)), ("cost", c.toJson)])
  return Json.arr out

def configuratorJson : Json :=
  Json.mkObj [
    ("ffas", Json.arr (#[ffaTableJson "2" FastFIR.ffa2, ffaTableJson "3" FastFIR.ffa3, ffaTableJson "2d" FastFIR.ffa2d] ++
      ((List.range 8).map (fun i => ffaTableJson s!"plain{i+1}" (FastFIR.plainFFA (i+1)))).toArray)),
    ("graph_samples", Json.arr #[
      Json.mkObj [("ffa", jstr "3"), ("n", Json.num 2), ("graph", ffaGraph FastFIR.ffa3 2 "ffa3, N' = 2")],
      Json.mkObj [("ffa", jstr "plain3"), ("n", Json.num 3), ("graph", ffaGraph (FastFIR.plainFFA 3) 3 "plainFFA 3, N' = 3")]]),
    ("cost_samples", costSamples),
    ("lean", Json.arr #[jstr "DSP.FastFIR.ffa_correct", jstr "DSP.FastFIR.nested_correct", jstr "DSP.FastFIR.nested_any",
      jstr "DSP.FastFIR.ffa23_correct", jstr "DSP.FastFIR.plainFFA_valid", jstr "DSP.FastFIR.ffa2_valid", jstr "DSP.FastFIR.ffa3_valid", jstr "DSP.FastFIR.ffa2d_valid",
      jstr "DSP.FastFIR.ffa23_mults", jstr "DSP.FastFIR.plain_mults", jstr "DSP.Rules.ffa_eval"])]

def fig318Json : Json :=
  let h4 : List Int := [1, 2, 3, 4]  -- the cost model depends only on the tap count (4) and that no tap is 0 or 1 symbolically
  Json.mkObj [
    ("generated_by", jstr "lake exe dspkb-rules fig318 (from FastFIR.plainFFA and FastFIR.ffa2)"),
    ("book", jstr "Fig. 3.18, printed p. 79–80 [pdf 96–97]; eq. 9.18 (p. 261 [275])"),
    ("taps", Json.num 4),
    ("configurator", configuratorJson),
    ("stages", Json.arr #[
      Json.mkObj [("id", jstr "original"), ("title", jstr "4-tap FIR, direct form (the FFA with p = 1)"),
        ("graph", ffaGraph (FastFIR.plainFFA 1) 4 "4-tap FIR y = H·x (plainFFA 1, one sub-filter of 4 taps)"),
        ("term", termCostJson (.conv [5, 2, 3, 4])),
        ("lean", Json.arr #[jstr "DSP.firDirectSFG_correct", jstr "DSP.firSpec_eq_conv", jstr "DSP.FastFIR.firSpec_eq_firF", jstr "DSP.FastFIR.plainFFA_valid"]),
        ("rule", Json.null)],
      Json.mkObj [("id", jstr "b"), ("title", jstr "Fig. 3.18(b): 2-parallel filter (plain, 4 sub-filters)"),
        ("graph", ffaGraph (FastFIR.plainFFA 2) 2 "Fig. 3.18(b): plainFFA 2, sub-filters H0X0, H0X1, H1X0, H1X1"),
        ("term", termCostJson (.ffa [.plain 2] [5, 2, 3, 4])),
        ("lean", Json.arr #[jstr "DSP.FastFIR.fig318b", jstr "DSP.FastFIR.plainFFA_valid", jstr "DSP.FastFIR.ffa_correct", jstr "DSP.blockFIR_correct"]),
        ("rule", jstr "ffa-intro, then ffa-plain-2")],
      Json.mkObj [("id", jstr "c"), ("title", jstr "Fig. 3.18(c): area-efficient 2-parallel filter (2-FFA, 3 sub-filters)"),
        ("graph", ffaGraph FastFIR.ffa2 2 "Fig. 3.18(c): ffa2, sub-filters H0X0, H1X1, (H0+H1)(X0+X1)"),
        ("term", termCostJson (.ffa [.two] [5, 2, 3, 4])),
        ("lean", Json.arr #[jstr "DSP.FastFIR.fig318c", jstr "DSP.FastFIR.ffa2_valid", jstr "DSP.FastFIR.ffa_correct", jstr "DSP.FastFIR.fig318c_counts"]),
        ("rule", jstr "ffa-intro, then ffa-2")]]),
    ("note", jstr "Graphs are generated from the Lean FFA tables. Taps are symbolic h0…h3; the Lean cost model (Term.cost) counts a tap as a multiplier unless it is 0 or 1, so the term column uses taps 5, 2, 3, 4 (none 0 or 1). Delays in (b) and (c) are block delays (one clock = one block of 2 samples).")]


/-! ### PPA model samples (DSP.PPA): exact rationals, the Python evaluator must reproduce them -/

def ratJ (q : Rat) : Json := jstr (if q.den == 1 then toString q.num else s!"{q.num}/{q.den}")

open DSP.PPA in
def intrJson (x : Intrinsics) : Json := Json.mkObj [("mults", Json.num x.mults), ("adds", Json.num x.adds),
  ("regs", Json.num x.regs), ("par", Json.num x.par), ("io", Json.num x.io), ("cpM", Json.num x.cpM), ("cpA", Json.num x.cpA)]

open DSP.PPA in
def techJson (t : Tech) : Json := Json.mkObj [("TM", ratJ t.TM), ("TA", ratJ t.TA), ("CM", ratJ t.CM), ("CA", ratJ t.CA),
  ("CR", ratJ t.CR), ("CIO", ratJ t.CIO), ("AM", ratJ t.AM), ("AA", ratJ t.AA), ("AR", ratJ t.AR), ("AIO", ratJ t.AIO),
  ("V0", ratJ t.V0), ("Vt", ratJ t.Vt)]

open DSP.PPA in
def ppaJson : Json := Id.run do
  let t := Tech.word 16
  let w : Weights := ⟨1, 1000, 1⟩
  let Ts : Rat := 6
  let mut rows : Array Json := #[]
  for (grp, n, x) in examples do
    let o := objFastest t x
    let objs := (examples.filter (fun e => e.1 == grp)).map (fun e => objFastest t e.2.2)
    let peers := (examples.filter (fun e => e.1 == grp)).map (fun e => e.2.2)
    rows := rows.push (Json.mkObj [("group", jstr grp), ("name", jstr n), ("intrinsics", intrJson x),
      ("intrinsic", Json.mkObj [("objectives", Json.mkObj ((absNames.zip (absObj x)).map (fun (k, v) => (k, ratJ v)))),
        ("pareto", Json.bool (peers.all (fun y => !decide (IntrDominates y x))))]),
      ("cp0", ratJ (cp0 x t)), ("area", ratJ (area x t)), ("cap_iter", ratJ (capIter x t)),
      ("energy_per_sample", ratJ (energyPerSample x t t.V0)),
      ("fastest", Json.mkObj [("P", ratJ o.P), ("T", ratJ o.T), ("A", ratJ o.A), ("cost", ratJ (cost w o)),
        ("pareto", Json.bool (objs.all (fun p => !decide (Dominates p o))))]),
      ("at_rate", Json.mkObj [("sample_period", ratJ Ts), ("power", ratJ (powerAt x t t.V0 Ts)),
        ("data_rate", ratJ (dataRate x Ts)), ("feasible", Json.bool (decide (cp0 x t ≤ clockAt x Ts)))])])
  return Json.mkObj [("generated_by", jstr "lake exe dspkb-rules ppa (DSP.PPA, lean/DspKb/PPA.lean)"),
    ("tech", techJson t), ("tech_name", jstr "Tech.word 16"),
    ("weights", Json.mkObj [("wP", ratJ w.wP), ("wT", ratJ w.wT), ("wA", ratJ w.wA)]),
    ("note", jstr "intrinsic = target-independent objectives DSP.PPA.absObj with Pareto flags by DSP.PPA.IntrDominates within each group (the default of /api/ppa). fastest/at_rate = the optional target stage with Tech.word 16: fastest = DSP.PPA.objFastest (each design at its own maximum rate, supply V0); at_rate = DSP.PPA.powerAt / dataRate / Feasible at the sample period given, supply V0. Pareto flags are DSP.PPA.Dominates evaluated in Lean within each group (designs of the same function)."),
    ("examples", Json.arr rows),
    ("lean", Json.arr (#["power_eq_energy_rate", "dataRate_eq", "dataRate_block", "area_mono", "cap_mono", "feasible_iff",
      "replicate_area", "replicate_power", "replicate_slack", "pipeline_area", "pipeline_power", "scaled_power",
      "beta_meets_rate", "absObj", "IntrLe", "IntrDominates", "intrLe_sound", "dominates_cost_lt", "weighted_min_pareto", "pareto_exists", "costNorm_eq"].map (fun n => jstr s!"DSP.PPA.{n}")))]

end DSP.Rules

open DSP.Rules in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["export"] => IO.println exportJson.pretty; return 0
  | ["egglog"] => IO.print egglogProgram; return 0
  | ["fig318"] => IO.println fig318Json.pretty; return 0
  | ["ppa"] => IO.println ppaJson.pretty; return 0
  | ["dct"] => IO.println DSP.DCTExport.dctJson.compress; return 0
  | ["fastconv"] => IO.println DSP.FastConvExport.fastconvJson.pretty; return 0
  | ["check", f] =>
    let s ← if f == "-" then (do let stdin ← IO.getStdin; stdin.readToEnd) else IO.FS.readFile f
    match Json.parse s with
    | .error e => IO.println (Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"bad JSON: {e}")]).pretty; return 1
    | .ok j =>
      let out := checkCert j
      IO.println out.pretty
      return if out.getObjValD "ok" == Json.bool true then 0 else 1
  | ["selftest"] =>
    let mut fails := 0
    let ids := allRules.map (·.id)
    if (dedup ids).length != ids.length then IO.println "duplicate rule ids"; fails := fails + 1
    for r in allRules do
      let (n, bad) := selftestRule r
      if n == 0 then IO.println s!"{r.id}: no sampled instance satisfies the guards"; fails := fails + 1
      for b in bad do IO.println b
      fails := fails + bad.length
      if r.directions.isEmpty then IO.println s!"{r.id}: no e-graph direction"; fails := fails + 1
    for c in exampleCerts do
      match Json.parse c with
      | .ok j =>
        let out := checkCert j
        if out.getObjValD "ok" != Json.bool true then IO.println s!"example certificate failed: {out.compress}"; fails := fails + 1
      | .error e => IO.println e; fails := fails + 1
    for c in badCerts do
      match Json.parse c with
      | .ok j =>
        let out := checkCert j
        if out.getObjValD "ok" == Json.bool true then IO.println s!"unsound certificate accepted: {c}"; fails := fails + 1
      | .error e => IO.println e; fails := fails + 1
    -- every exported fast-convolution algorithm must pass its trilinear check (each is also a theorem in FastConv.lean)
    for j in DSP.FastConvExport.instances ++ DSP.FastConvExport.constructions.map (fun c => c.getObjValD "algorithm") do
      if j.getObjValD "check" != Json.bool true then IO.println s!"fast convolution check failed: {(j.getObjValD "id").compress}"; fails := fails + 1
    IO.println s!"selftest: {allRules.length} rules, {exampleCerts.length} good and {badCerts.length} bad certificates, {fails} failures"
    return if fails == 0 then 0 else 1
  | _ => IO.eprintln "usage: dspkb-rules export | egglog | fig318 | ppa | fastconv | dct | selftest | check FILE|-"; return 2
