import SailBridge.MRegion

/-!
# Terms read off the model

`derive_term n (params) : ty := T => P T by tac`: the tactic proves `P ?T` for an unknown `?T : ty` (a `PTerm`, a `Writes`, a `Transfer`), whose
value it finds while it runs; the command declares `n := T` and the theorem `n.eq : P n`. So a table entry is what the model
computes, and the theorem says so. `field_nf` brings the model's field updates to `setBits` and `bits`; `read_term`
closes `PTerm.eval m x ?t = e` and `read_writes` closes `Writes.sail ?w m x σ = σ'` for a chain σ' of register writes.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

theorem mask_getLsbD (n i : Nat) (hi : i < 64) : (BitVec.ofNat 64 (2 ^ n - 1)).getLsbD i = decide (i < n) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]

theorem setBits_getLsbD (hi lo : Nat) (a v : Word) (i : Nat) (h : i < 64) :
    (setBits hi lo a v).getLsbD i = if lo ≤ i ∧ i - lo < hi - lo + 1 then v.getLsbD (i - lo) else a.getLsbD i := by
  unfold setBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, h, decide_true, Bool.true_and]
  by_cases h1 : i < lo
  · simp [h1, show ¬ lo ≤ i by omega]
  · rw [mask_getLsbD _ _ (by omega)]
    by_cases h2 : i - lo < hi - lo + 1 <;> simp [h1, h2, Nat.le_of_not_lt h1]

theorem update_setBits (x : BitVec 64) (hi lo : Nat) (v : BitVec (hi - lo + 1)) :
    Sail.BitVec.updateSubrange x hi lo v = setBits hi lo x (v.setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [setBits_getLsbD _ _ _ _ _ h, Sail.BitVec.updateSubrange, getLsbD_updateSubrange']
  have : i - lo < 64 := by omega
  by_cases h1 : lo ≤ i <;> by_cases h2 : i - lo < hi - lo + 1 <;>
    simp [h1, h2, h, this, Nat.not_lt.2, show ¬ i < lo ↔ lo ≤ i by omega, BitVec.getLsbD_setWidth]

theorem extract_bits (x : BitVec 64) (hi lo : Nat) : (Sail.BitVec.extractLsb x hi lo).setWidth 64 = Isa.bits hi lo x := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  unfold Isa.bits
  rw [BitVec.getLsbD_and, mask_getLsbD _ _ h]
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', h, decide_true,
    Bool.true_and, BitVec.getLsbD_ushiftRight]
  rw [Bool.and_comm]


theorem update_bit (x : BitVec 64) (i : Nat) (v : BitVec 1) : Sail.BitVec.update x i v = setBits i i x (v.setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro j h
  rw [setBits_getLsbD _ _ _ _ _ h, Sail.BitVec.update, getLsbD_updateSubrange']
  have : j - i < 64 := by omega
  by_cases h1 : i ≤ j <;> by_cases h2 : j - i < 1 <;>
    simp [h1, h2, h, this, Nat.not_lt.2, show ¬ j < i ↔ i ≤ j by omega, BitVec.getLsbD_setWidth]

/-- Two adjacent fields that make up the word: what was there is gone. -/
theorem setBits_all (a v w : Word) : setBits 62 0 (setBits 63 63 a v) w = setBits 62 0 (setBits 63 63 0 v) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [setBits_getLsbD _ _ (setBits 63 63 a v) _ _ h, setBits_getLsbD _ _ (setBits 63 63 0 v) _ _ h]
  by_cases h1 : i < 63
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · obtain rfl : i = 63 := by omega
    rw [setBits_getLsbD _ _ _ _ _ (by decide), setBits_getLsbD _ _ _ _ _ (by decide)]; simp

theorem bits_getLsbD (hi lo : Nat) (a : Word) (i : Nat) (h : i < 64) :
    (Isa.bits hi lo a).getLsbD i = (decide (i < hi - lo + 1) && a.getLsbD (lo + i)) := by
  unfold Isa.bits; rw [BitVec.getLsbD_and, mask_getLsbD _ _ h, BitVec.getLsbD_ushiftRight, Bool.and_comm]

/-- A field read after it was written, and after another was. -/
theorem bits_setBits (hi lo : Nat) (a v : Word) (h : hi < 64) (h0 : lo ≤ hi) : Isa.bits hi lo (setBits hi lo a v) = Isa.bits (hi - lo) 0 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [bits_getLsbD _ _ _ _ hi', bits_getLsbD _ _ _ _ hi']
  by_cases h1 : i < hi - lo + 1
  · rw [setBits_getLsbD _ _ _ _ _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.zero_add]; simp [h1]
  · simp [h1]
theorem bits_setBits_ne (hi lo hi' lo' : Nat) (a v : Word) (h : hi < lo' ∨ hi' < lo) (h1 : lo ≤ hi) (h2 : lo' ≤ hi') (h3 : hi < 64) :
    Isa.bits hi lo (setBits hi' lo' a v) = Isa.bits hi lo a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [bits_getLsbD _ _ _ _ hi', bits_getLsbD _ _ _ _ hi']
  by_cases h4 : i < hi - lo + 1
  · rw [setBits_getLsbD _ _ _ _ _ (by omega), ite_eq_right (by omega)]
  · simp [h4]
theorem bits_bits (k hi lo : Nat) (a : Word) (h : k = hi - lo) : Isa.bits k 0 (Isa.bits hi lo a) = Isa.bits hi lo a := by
  subst h
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [bits_getLsbD _ _ _ _ hi', bits_getLsbD _ _ _ _ hi', Nat.zero_add, bits_getLsbD _ _ _ _ hi']
  by_cases h4 : i < hi - lo + 1 <;> simp [h4]

/-- A field's value, as a word's. -/
theorem field_eq (x : BitVec 64) (hi lo : Nat) (v : BitVec (hi - lo + 1)) (h : hi - lo + 1 ≤ 64) :
    (Sail.BitVec.extractLsb x hi lo = v) ↔ Isa.bits hi lo x = v.setWidth 64 := by
  rw [← extract_bits]
  constructor
  · rintro rfl; rfl
  · intro e
    have := congrArg (BitVec.setWidth (hi - lo + 1)) e
    simpa [BitVec.setWidth_setWidth_of_le _ h] using this

theorem sail_bit_word (c : Bool) : (bool_to_bit c).setWidth 64 = Isa.bit c := by cases c <;> rfl

theorem setR_comm {σ : SState} {r r' : Register} (n : r ≠ r') (v : RegisterType r) (w : RegisterType r') :
    setR (setR σ r v) r' w = setR (setR σ r' w) r v := by
  refine setR_ext (fun q => ?_) rfl
  simp only [get_setR]
  by_cases h1 : r = q <;> by_cases h2 : r' = q <;> simp [h1, h2]
  exact absurd (h1.trans h2.symm) n

/-! ## The tactics -/
namespace Read
open Lean Meta Elab Tactic Term Command

/-- The fields of the model named in `e`: `_get_*`, `_update_*`, `Mk_*`. -/
def fieldNames (e : Expr) : Array Name :=
  (e.getUsedConstants).filter fun n => match n with
    | .str _ s => s.startsWith "_get_" || s.startsWith "_update_" || s.startsWith "Mk_"
    | _ => false

def fieldLaws : List Name := [``Functions.xlen, ``Functions.zero_extend, ``Sail.BitVec.zeroExtend, ``Functions.zeros,
  ``Int.reduceSub, ``Int.reduceToNat, ``Nat.reduceSub, ``Nat.reduceAdd, ``BitVec.reduceSetWidth, ``update_setBits, ``update_bit,
  ``extract_bits, ``sail_bit_word, ``setBits_all, ``bits_setBits, ``bits_setBits_ne, ``bits_bits, ``ite_true, ``ite_false, ``Bool.false_eq_true, ``Bool.false_and]

syntax "field_nf" ("[" Parser.Tactic.simpLemma,* "]")? : tactic
elab_rules : tactic
  | `(tactic| field_nf $[[$ts,*]]?) => withMainContext do
    let rec go (k : Nat) : TacticM Unit := do
      let ns := fieldNames (← instantiateMVars (← (← getMainGoal).getType))
      if ns.isEmpty || k == 0 then return
      for n in ns do
        let some e ← getUnfoldEqnFor? n true | continue
        evalTactic (← `(tactic| simp only [$(mkIdent e):ident]))
      go (k - 1)
    go 4
    let mut all : Array (TSyntax ``Parser.Tactic.simpLemma) := (ts.map (·.getElems)).getD #[]
    for n in fieldLaws do all := all.push (← `(Parser.Tactic.simpLemma| $(mkIdent n):ident))
    evalTactic (← `(tactic| simp +decide -failIfUnchanged only [$all,*]))

/-- The `PTerm` whose value at `m` with operand `x` is `e`, by the head symbols of a normal form. -/
partial def toPTerm (m x e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e.consumeMData
  let go := toPTerm m x
  let op (r : Name) (a b : Expr) : MetaM Expr := do
    return mkApp3 (mkConst ``PTerm.bin) (mkApp (mkConst ``Op2.r) (mkConst r)) (← go a) (← go b)
  if e == x then return mkConst ``PTerm.arg
  match e.getAppFnArgs with
  | (``MState.cell, #[m', c]) => if m' == m then return mkApp (mkConst ``PTerm.cell) c else throwError "another state{indentExpr e}"
  | (``State.pc, #[_]) => return mkConst ``PTerm.pc
  | (``PTerm.eval, #[m', x', t]) => if m' == m && x' == x then return t else throwError "another state{indentExpr e}"
  | _ =>
  unless e.hasExprMVar || (e.find? (· == m)).isSome || (!x.isLit && (e.find? (· == x)).isSome && x.isFVar) do
    return mkApp (mkConst ``PTerm.imm) (← Meta.reduceBV e)
  match e.getAppFnArgs with
  | (``RvLift.Isa.setBits, #[hi, lo, a, v]) => return mkApp4 (mkConst ``PTerm.ins) hi lo (← go a) (← go v)
  | (``RvLift.Isa.bits, #[hi, lo, a]) => return mkApp3 (mkConst ``PTerm.ext) hi lo (← go a)
  | (``HOr.hOr, #[_, _, _, _, a, b]) => op ``ROp.or a b
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => op ``ROp.and a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) => op ``ROp.xor a b
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => op ``ROp.add a b
  | (``ite, #[_, c, _, a, b]) =>
    let some (_, l, r) := c.eq? | throwError "no term for{indentExpr e}"
    unless ← isDefEq r (← mkAppOptM ``OfNat.ofNat #[mkConst ``Word, mkRawNatLit 0, none]) do throwError "not a test against 0{indentExpr e}"
    return mkApp3 (mkConst ``PTerm.sel) (← go l) (← go b) (← go a)
  | (``RvLift.Isa.bit, #[c]) =>
    match c.getAppFnArgs with
    | (``Bool.not, #[c]) =>
      let (``BitVec.ult, #[_, b, a]) := c.getAppFnArgs | throwError "no term for{indentExpr e}"
      return mkApp2 (mkConst ``PTerm.leu) (← go a) (← go b)
    | _ => throwError "no term for{indentExpr e}"
  | _ => throwError "no term for{indentExpr e}"
where
  /-- A closed word as a literal. -/
  Meta.reduceBV (e : Expr) : MetaM Expr := do
    if e.hasFVar || e.hasMVar then return e
    let n ← whnfD (← mkAppM ``BitVec.toNat #[e])
    match n.rawNatLit? <|> n.nat? with
    | some k => return mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit k)
    | none => return e

/-- Close `PTerm.eval m x ?t = e` by reading `?t` off `e`. -/
elab "read_term" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "read_term: not an equation"
  let (``PTerm.eval, #[m, x, t]) := l.getAppFnArgs | throwError "read_term: left side is not a value of a term"
  let p ← toPTerm m x r
  unless ← isDefEq t p do throwError "read_term: {indentExpr t}\nis not{indentExpr p}"
  g.assign (← mkExpectedTypeHint (← mkEqRefl r) (← g.getType))

/-- The cell of a register. -/
def cellOf (r : Name) : Option Name :=
  let s := match r with | .str _ s => s | _ => ""
  if ["mstatus", "misa", "mie", "mip", "mtvec", "mepc", "mcause", "mtval", "mtval2", "mtinst", "mscratch", "mhartid", "mcycle",
    "minstret", "mtime", "mtimecmp"].contains s then some (.str ``Cell s) else none

/-- Close `Writes.sail ?w m x σ = σ'` for a chain σ' of writes over σ. -/
elab "read_writes" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "read_writes: not an equation"
  let (``Writes.sail, #[w, m, x, σ]) := l.getAppFnArgs | throwError "read_writes: left side is not a list of cell writes"
  let ty ← mkAppM ``Prod #[mkConst ``Cell, mkConst ``PTerm]
  let rec go (τ : Expr) (k : Nat) : MetaM (List Expr) := do
    if τ == σ then return []
    let (``setR, #[τ', r, v]) := τ.consumeMData.getAppFnArgs | throwError "read_writes: not a chain over the start state{indentExpr τ}"
    let some c := r.constName?.bind cellOf | throwError "read_writes: no cell for {r}"
    match k with
    | 0 => throwError "read_writes: too long"
    | k + 1 => return (← mkAppM ``Prod.mk #[mkConst c, ← toPTerm m x v]) :: (← go τ' k)
  let ps ← go r 40
  unless ← isDefEq w (← mkListLit ty ps) do throwError "read_writes: {indentExpr w}\nis not {ps}"
  g.assign (← mkExpectedTypeHint (← mkEqRefl r) (← g.getType))

/-- The unknown `Transfer` of the goal, as an unknown for each part. -/
elab "split_transfer" : tactic => withMainContext do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  for m in (← getMVars ty) do
    if (← instantiateMVars (← m.getType)).isConstOf ``Transfer then
      m.withContext do
        let ws ← mkFreshExprMVar (← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Cell, mkConst ``PTerm]])
        let pc ← mkFreshExprMVar (mkConst ``PTerm)
        let pr ← mkFreshExprMVar (mkConst ``PTerm)
        m.assign (mkApp3 (mkConst ``Transfer.mk) ws pc pr)

/-- `derive_term n (params) : ty := T => P by tac` (module header). -/
syntax (docComment)? "derive_term " ident bracketedBinder* " : " term " := " ident " => " term " by " tacticSeq : command
elab_rules : command
  | `($[$doc:docComment]? derive_term $n:ident $bs* : $ty := $t:ident => $p by $tac) => runTermElabM fun _ => do
    let name := (← getCurrNamespace) ++ n.getId
    elabBinders bs fun xs => do
      let α ← instantiateMVars (← elabType ty)
      synthesizeSyntheticMVarsNoPostponing
      let P ← withLocalDeclD t.getId α fun T => do
        let e ← elabType p
        synthesizeSyntheticMVarsNoPostponing
        mkLambdaFVars #[T] (← instantiateMVars e)
      let T ← mkFreshExprMVar α
      let g ← mkFreshExprSyntheticOpaqueMVar (mkApp P T).headBeta
      let rest ← Tactic.run g.mvarId! (Tactic.evalTactic tac)
      unless rest.isEmpty do throwError "derive_term: unsolved goals{indentD (goalsToMessageData rest)}"
      synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars T
      if v.hasExprMVar then throwError "derive_term: the term is not determined{indentExpr v}"
      let val ← mkLambdaFVars xs v
      let vty ← mkForallFVars xs α
      addDecl <| .defnDecl { name, levelParams := [], type := vty, value := val, hints := .abbrev, safety := .safe }
      compileDecl (.defnDecl { name, levelParams := [], type := vty, value := val, hints := .abbrev, safety := .safe })
      if let some d := doc then addDocString name (← `(bracketedBinder| (x : Nat))) d <|> pure ()
      let stmt ← mkForallFVars xs (mkApp P (mkAppN (mkConst name) xs)).headBeta
      let prf ← mkLambdaFVars xs (← instantiateMVars g)
      addDecl <| .thmDecl { name := name ++ `eq, levelParams := [], type := stmt, value := prf }
      addTermInfo' n (mkConst name) (isBinder := true)
      logInfo m!"{name} := {v}"

end Read

end RvLift.SailBridge
