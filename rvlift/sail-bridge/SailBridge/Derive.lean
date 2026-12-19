import SailBridge.Pc

/-!
# The table, derived from Sail's `execute` (probe)

`derive_sem n (operands) : run table e` takes one decoded instruction form, `run`, a Sail
`execute_<class>` applied to symbolic operands, and

1. normalises `run σ` for a Sail state `σ` holding a specification state `s` (`Agrees σ s`,
   `PcAgrees σ s`, `ZcaOff σ`, `LandingPadsOff σ`) with one fixed simp recipe (`recipe`) to
   `.ok RETIRE_SUCCESS σ'`;
2. reads `σ'` and reifies it into a `Sem`: an integer-register write `setX σ rd v` becomes
   `write := some (rd, t)`, where `t : Term` is found by matching `v` against the normal forms of
   the table's own operator codes (`Op1`, `Op2`, every constructor, enumeration arguments
   expanded, other arguments holes that must not depend on the state), registers `s.reg r`,
   the pc, and state-free constants;
3. declares `n.sem : operands → Sem`, the theorem `n.retires : RetiresPc run σ ((n.sem ..).run s)`
   (checked by the kernel), and `n.table : n.sem .. = e` by `rfl` against the hand table.

The only coupling to Sail is the recipe's constant names and the state shapes read in step 2.
-/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

theorem setReg_pc' (s : State) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  unfold State.setReg; split <;> rfl

/-- A meaning that writes `rd := t`, stores nothing and falls through, against a Sail run that
writes `x_rd := t.eval s` and retires. -/
theorem retiresPc_write {run : SailM ExecutionResult} {σ : SState} {s : State} {m : Sem} {rd : Reg}
    {t : Term} (hw : m.write = some (rd, t)) (hst : m.store = none) (hn : m.next = .fall)
    (h : Agrees σ s) (hpc : PcAgrees σ s)
    (hrun : run σ = .ok RETIRE_SUCCESS (setX σ rd (t.eval s))) : RetiresPc run σ (m.run s) := by
  have e : m.run s = (s.setReg rd (t.eval s)).nextPc := by
    unfold Sem.run Sem.apply; rw [hn, hst, hw]
  rw [e]
  exact retiresPc_of_retires ⟨_, hrun, retire_agrees h rd _ _ rfl⟩ hpc
    (by simp only [State.nextPc, setReg_pc'])

theorem sail_shl {n m : Nat} (a : BitVec n) (b : BitVec m) : Sail.shift_bits_left a b = a <<< b.toNat :=
  BitVec.shiftLeft_eq' ..

theorem sail_shr {n m : Nat} (a : BitVec n) (b : BitVec m) : Sail.shift_bits_right a b = a >>> b.toNat :=
  BitVec.ushiftRight_eq' ..

theorem sail_sar {n m : Nat} (a : BitVec n) (b : BitVec m) :
    shift_bits_right_arith a b = a.sshiftRight b.toNat := by
  simp [shift_bits_right_arith, BitVec.toNatInt]

theorem sail_extractLsb_zero {w : Nat} (x : BitVec w) (hi : Nat) :
    Sail.BitVec.extractLsb x hi 0 = x.setWidth (hi - 0 + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]

theorem setWidth_signExtend_of_le {w : Nat} (x : BitVec w) {u v : Nat} (h : u ≤ v) :
    (x.signExtend v).setWidth u = x.signExtend u := by
  ext i hi
  have hv : i < v := Nat.lt_of_lt_of_le hi h
  simp [BitVec.getElem_signExtend, BitVec.getElem_setWidth, hv]

/-- A value of width `w` is its own residue modulo any `m ≥ 2 ^ w`. -/
theorem toNat_mod_of_le {w : Nat} (x : BitVec w) (m : Nat) (h : 2 ^ w ≤ m) : x.toNat % m = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h)

theorem sail_extractLsb_toNat {w : Nat} (x : BitVec w) (hi lo : Nat) :
    (Sail.BitVec.extractLsb x hi lo).toNat = (x.toNat >>> lo) % 2 ^ (hi - lo + 1) :=
  BitVec.extractLsb_toNat ..

namespace Derive

open Lean Meta Elab Command Tactic

register_option derive_sem.trace : Bool := {
  defValue := false
  descr := "derive_sem: log the normal form and the words with no reducible match" }

/-- The semantic functions of the table's operator codes (unfolded on both sides). -/
def opDefs : Array Name :=
  #[``RvLift.Isa.Op1.eval, ``RvLift.Isa.Op2.eval, ``RvLift.Isa.ROp.eval, ``RvLift.Isa.IOp.eval,
    ``RvLift.Isa.SOp.eval, ``RvLift.Isa.SOp.evalW, ``RvLift.Isa.RWOp.eval, ``RvLift.Isa.addiwEval,
    ``RvLift.Isa.MOp.eval, ``RvLift.Isa.MWOp.eval]

/-- Laws between Sail's bit-vector primitives and the operators (a fixed library). -/
def opLaws : Array Name :=
  #[``RvLift.SailBridge.sail_slt, ``RvLift.SailBridge.sail_sltu,
    ``LeanRV64D.Functions.sign_extend, ``Sail.BitVec.signExtend, ``LeanRV64D.Functions.log2_xlen,
    ``RvLift.SailBridge.sail_shl, ``RvLift.SailBridge.sail_shr, ``RvLift.SailBridge.sail_sar,
    ``RvLift.SailBridge.sail_extractLsb_toNat, ``RvLift.SailBridge.toNat_mod_of_le,
    ``RvLift.SailBridge.sail_extractLsb_zero, ``RvLift.SailBridge.setWidth_signExtend_of_le,
    ``BitVec.setWidth_add, ``BitVec.sshiftRight']

/-- Sail's monad plumbing and the register-write lemma (fixed). -/
def sailDefs : Array Name :=
  #[``bind, ``EStateM.bind, ``pure, ``EStateM.pure, ``RvLift.SailBridge.wX_bits_eq,
    ``LeanRV64D.Functions.get_arch_pc, ``LeanRV64D.Functions.get_next_pc]

/-- The fixed recipe, `conv => simp [...]`, on `e`; `extra` are further simp arguments as
source text (they may name the local hypotheses). Returns the normal form and `e = nf`. -/
def normalize (e : Expr) (extra : Array String) : TermElabM (Expr × Expr) := do
  let args := (opDefs ++ opLaws ++ sailDefs).map toString ++ extra
  let src := "simp [" ++ ", ".intercalate args.toList ++ "]"
  let stx ← match Parser.runParserCategory (← getEnv) `conv src with
    | .ok s => pure s
    | .error err => throwError "derive_sem: recipe does not parse: {err}"
  let res ← IO.mkRef (none : Option (Expr × Expr))
  let g ← mkFreshExprMVar (mkConst ``True)
  let _ ← Tactic.run g.mvarId! do
    let r ← Conv.convert e (evalTactic stx)
    res.set (some r)
  g.mvarId!.assign (mkConst ``True.intro)
  match ← res.get with
  | some r => return r
  | none => throwError "derive_sem: normalisation produced nothing"

/-- A candidate operator code: `code holes` is the code, `pat holes operands` the normal form
of its evaluation. -/
structure Cand where
  nHoles : Nat
  arity : Nat
  code : Expr
  pat : Expr

/-- The constructors of an enumeration type (every constructor without fields). -/
def isEnum (T : Expr) : MetaM (Option (List Name)) := do
  let T ← whnfR T
  let .const n _ := T.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? n | return none
  if !T.getAppArgs.isEmpty then return none
  for c in iv.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    if ci.numFields != 0 then return none
  return some iv.ctors

/-- Every code of `Op1` (`arity 1`) or `Op2` (`arity 2`), read off the datatype: each
constructor, its enumeration arguments expanded, every other argument a hole. -/
def cands (opT : Name) (evalN : Name) (arity : Nat) : TermElabM (Array Cand) := do
  let some (.inductInfo iv) := (← getEnv).find? opT | throwError "not an inductive {opT}"
  let mut out := #[]
  for c in iv.ctors do
    let cty ← inferType (mkConst c)
    let combos ← forallTelescopeReducing cty fun xs _ => do
      let mut choices : List (List (Option Expr)) := [[]]
      for x in xs do
        match ← isEnum (← inferType x) with
        | some vs => choices := choices.flatMap fun pre => vs.map fun v => pre ++ [some (mkConst v)]
        | none => choices := choices.map fun pre => pre ++ [none]
      choices.mapM fun ch => do
        let holes := (xs.zip ch.toArray).filterMap fun (x, o) => if o.isNone then some x else none
        let args := (xs.zip ch.toArray).map fun (x, o) => o.getD x
        let code := mkAppN (mkConst c) args
        withLocalDeclD `a (mkConst ``RvLift.Isa.Word) fun a =>
        withLocalDeclD `b (mkConst ``RvLift.Isa.Word) fun b => do
          let ops := if arity == 1 then #[a] else #[a, b]
          let (nf, _) ← normalize (mkAppN (mkConst evalN) (#[code] ++ ops)) #[]
          return { nHoles := holes.size, arity, code := ← mkLambdaFVars holes code,
                   pat := ← mkLambdaFVars (holes ++ ops) nf : Cand }
    out := out ++ combos.toArray
  return out

/-- The kernel's time for `decl`, checked synchronously against the current environment. -/
def kernelMs (decl : Declaration) : CoreM Nat := do
  let kenv := (← getEnv).toKernelEnv
  let t ← IO.monoMsNow
  match Kernel.Environment.addDecl kenv (← getOptions) decl with
  | .ok _ => pure ()
  | .error e => throwKernelException e
  return (← IO.monoMsNow) - t

/-- The codes, computed once per process (they depend only on the table's datatypes and the recipe). -/
initialize candCache : IO.Ref (Option (Array Cand)) ← IO.mkRef none

def allCands : TermElabM (Array Cand) := do
  if let some cs := ← candCache.get then return cs
  let cs := (← cands ``RvLift.Isa.Op1 ``RvLift.Isa.Op1.eval 1) ++
    (← cands ``RvLift.Isa.Op2 ``RvLift.Isa.Op2.eval 2)
  candCache.set (some cs)
  return cs

def freeOf (st : Array Expr) (e : Expr) : Bool := !st.any fun x => e.containsFVar x.fvarId!

/-- How many matches needed default transparency (reported per entry). -/
initialize slowMatches : IO.Ref Nat ← IO.mkRef 0

/-- Reify a word into a `RvLift.Isa.Term`: registers `s.reg r`, the pc, an operator code whose
normal form matches (holes state-free), or a state-free constant. -/
partial def reify (st : Array Expr) (s : Expr) (cs : Array Cand) (v : Expr) : TermElabM Expr := do
  let v ← instantiateMVars v
  if v.isAppOfArity ``RvLift.Isa.State.reg 2 && v.appFn!.appArg! == s then
    return mkApp (mkConst ``RvLift.Isa.Term.reg) v.appArg!
  if v.isAppOfArity ``RvLift.Isa.State.pc 1 && v.appArg! == s then
    return mkConst ``RvLift.Isa.Term.pc
  for tr in [TransparencyMode.reducible] do
    if tr == .default && (← getOptions).getBool `derive_sem.trace false then
      logInfo m!"no reducible match for{indentExpr v}"
    for c in cs do
      let r? ← withNewMCtxDepth do
        let hs ← (List.range c.nHoles).toArray.mapM fun _ => mkFreshExprMVar none
        let os ← (List.range c.arity).toArray.mapM fun _ => mkFreshExprMVar (mkConst ``RvLift.Isa.Word)
        if ← withTransparency tr (isDefEq (c.pat.beta (hs ++ os)) v) then
          let hs ← hs.mapM instantiateMVars
          let os ← os.mapM instantiateMVars
          if hs.all (fun h => !h.hasMVar && freeOf st h) && os.all (fun o => !o.hasMVar) then
            return some (c.code.beta hs, os)
        return none
      if let some (code, os) := r? then
        if tr == .default then slowMatches.modify (· + 1)
        let ts ← os.mapM (reify st s cs)
        return if c.arity == 1 then mkApp2 (mkConst ``RvLift.Isa.Term.un) code ts[0]!
          else mkApp3 (mkConst ``RvLift.Isa.Term.bin) code ts[0]! ts[1]!
  if freeOf st v then
    return mkApp (mkConst ``RvLift.Isa.Term.imm) v
  throwError "derive_sem: no term for{indentExpr v}"

/-- Reify the Sail state after the run: an integer-register write `setX σ rd v`. -/
def reifyState (st : Array Expr) (σ s : Expr) (cs : Array Cand) (σ' : Expr) :
    TermElabM (Expr × Expr × Expr) := do
  if σ'.isAppOfArity ``RvLift.SailBridge.setX 3 && σ'.appFn!.appFn!.appArg! == σ then
    let rd := σ'.appFn!.appArg!
    let t ← reify st s cs σ'.appArg!
    let tT := mkConst ``RvLift.Isa.Term
    let storeTy ← mkAppM ``Prod #[mkConst ``RvLift.Isa.SWidth, ← mkAppM ``Prod #[tT, tT]]
    let sem ← mkAppM ``RvLift.Isa.Sem.mk #[← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[rd, t]],
      ← mkAppOptM ``Option.none #[some storeTy], mkConst ``RvLift.Isa.Next.fall]
    return (sem, rd, t)
  throwError "derive_sem: unrecognised state{indentExpr σ'}"

end Derive

open Lean Parser.Term in
syntax (name := deriveSemCmd) "derive_sem " ident ppSpace bracketedBinder*
  " : " term " table " term : command

open Lean Meta Elab Command Derive in
@[command_elab deriveSemCmd] def elabDeriveSem : CommandElab := fun stx => do
  match stx with
  | `(derive_sem $n $bs* : $run table $tbl) => liftTermElabM do
    let t0 ← IO.monoMsNow
    let cs ← allCands
    let t1 ← IO.monoMsNow
    Term.elabBinders bs fun ops => do
    withLocalDeclD `σ (mkConst ``RvLift.SailBridge.SState) fun σ =>
    withLocalDeclD `s (mkConst ``RvLift.Isa.State) fun s =>
    withLocalDeclD `h (mkApp2 (mkConst ``RvLift.SailBridge.Agrees) σ s) fun h =>
    withLocalDeclD `hpc (mkApp2 (mkConst ``RvLift.SailBridge.PcAgrees) σ s) fun hpc =>
    withLocalDeclD `hz (mkApp (mkConst ``RvLift.SailBridge.ZcaOff) σ) fun hz =>
    withLocalDeclD `hl (mkApp (mkConst ``RvLift.SailBridge.LandingPadsOff) σ) fun hl => do
      let runE ← Term.elabTerm run none
      Term.synthesizeSyntheticMVarsNoPostponing
      let runE ← instantiateMVars runE
      let lhs := mkApp runE σ
      let some execN := runE.getAppFn.constName? | throwError "derive_sem: run is not a constant application"
      let (nf, p) ← normalize lhs #[toString execN, "RvLift.SailBridge.rX_bits_eq σ s h",
        "RvLift.SailBridge.readReg_eq hpc.1", "RvLift.SailBridge.readReg_eq hpc.2"]
      let t2 ← IO.monoMsNow
      if (← getOptions).getBool `derive_sem.trace false then logInfo m!"normal form{indentExpr nf}"
      unless nf.isAppOfArity ``EStateM.Result.ok 5 do
        throwError "derive_sem: not a retiring run{indentExpr nf}"
      let ex := nf.getAppArgs[3]!
      let σ' := nf.getAppArgs[4]!
      unless ex.isConstOf ``LeanRV64D.Functions.RETIRE_SUCCESS do throwError "derive_sem: result {ex}"
      slowMatches.set 0
      let (semE, rd, t) ← reifyState #[σ, s] σ s cs σ'
      let slow ← slowMatches.get
      let t3 ← IO.monoMsNow
      let semN := n.getId ++ `sem
      let semTy ← mkForallFVars ops (mkConst ``RvLift.Isa.Sem)
      let semV ← mkLambdaFVars ops semE
      let dv : DefinitionVal :=
        { name := semN, levelParams := [], type := semTy, value := semV,
          hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }
      addDecl (Declaration.defnDecl dv)
      let semApp := mkAppN (mkConst semN) ops
      let tgt := mkApp3 (mkConst ``RvLift.SailBridge.RetiresPc) runE σ
        (mkApp2 (mkConst ``RvLift.Isa.Sem.run) semApp s)
      let rfl1 ← mkEqRefl (mkApp (mkConst ``RvLift.Isa.Sem.write) semApp)
      let rfl2 ← mkEqRefl (mkApp (mkConst ``RvLift.Isa.Sem.store) semApp)
      let rfl3 ← mkEqRefl (mkApp (mkConst ``RvLift.Isa.Sem.next) semApp)
      let hrunT ← mkEq lhs (mkAppN nf.getAppFn (nf.getAppArgs.pop.push
        (mkApp3 (mkConst ``RvLift.SailBridge.setX) σ rd (mkApp2 (mkConst ``RvLift.Isa.Term.eval) s t))))
      unless ← isDefEq (← inferType p) hrunT do
        throwError "derive_sem: the run's normal form is not the term's value{indentExpr (← inferType p)}{indentExpr hrunT}"
      let prf := mkAppN (mkConst ``RvLift.SailBridge.retiresPc_write)
        #[runE, σ, s, semApp, rd, t, rfl1, rfl2, rfl3, h, hpc, p]
      let hyps := ops ++ #[σ, s, h, hpc, hz, hl]
      let thmT ← mkForallFVars hyps tgt
      let thmV ← mkLambdaFVars hyps prf
      let t4 ← IO.monoMsNow
      let thm := Declaration.thmDecl { name := n.getId ++ `retires, levelParams := [], type := thmT, value := thmV }
      let kms ← kernelMs thm
      addDecl thm
      let t5 ← IO.monoMsNow
      let tblE ← Term.elabTerm tbl (some (mkConst ``RvLift.Isa.Sem))
      Term.synthesizeSyntheticMVarsNoPostponing
      let tblE ← instantiateMVars tblE
      unless ← isDefEq semApp tblE do
        throwError "derive_sem: derived{indentExpr semE}\nis not the table's{indentExpr (← whnf tblE)}"
      let eqT ← mkForallFVars ops (← mkEq semApp tblE)
      let eqV ← mkLambdaFVars ops (← mkEqRefl semApp)
      addDecl (.thmDecl { name := n.getId ++ `table, levelParams := [], type := eqT, value := eqV })
      let t6 ← IO.monoMsNow
      logInfo m!"{n.getId}: sem = {semE}\ncodes {cs.size} in {t1 - t0} ms; normalise {t2 - t1} ms; reify {t3 - t2} ms; check {t4 - t3} ms; kernel retires {kms} ms (addDecl {t5 - t4} ms); table {t6 - t5} ms; default-transparency matches {slow}"
  | _ => throwUnsupportedSyntax

end RvLift.SailBridge

namespace RvLift.SailBridge.Derive
open Lean Meta Elab Command in
/-- Print the normal form of every operator code (the reifier's patterns). -/
elab "#derive_sem_patterns" : command => liftTermElabM do
  let cs := (← cands ``RvLift.Isa.Op1 ``RvLift.Isa.Op1.eval 1) ++
    (← cands ``RvLift.Isa.Op2 ``RvLift.Isa.Op2.eval 2)
  for c in cs do
    logInfo m!"{c.code} ↦ {c.pat}"
end RvLift.SailBridge.Derive
