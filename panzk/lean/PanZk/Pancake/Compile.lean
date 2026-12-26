import Dsig.Tactics.StdAxioms
import Std.Data.HashSet.Lemmas
import PanZk.Pancake.Pan

namespace PanZk.Pancake.Compile

structure Context where
  vars : List (Name × (Pan.Shape × List Nat))
  funcs : List (Name × List Pan.Param)
  eids : List (Name × Word)
  vmax : Nat

abbrev PanExp := Pan.Exp
abbrev PanProg := Pan.Prog
abbrev CrepExp := Crep.Exp
abbrev CrepProg := Crep.Prog

def genList (start count : Nat) : List Nat := (List.range count).map (start + ·)

def nestedSeq : List CrepProg → CrepProg
  | [] => .Skip
  | p :: ps => .Seq p (nestedSeq ps)

def nestedDecs (names : List Nat) (exps : List CrepExp) (body : CrepProg) : CrepProg :=
  match names, exps with
  | [], [] => body
  | n :: ns, e :: es => .Dec n e (nestedDecs ns es body)
  | [], _ | _, [] => .Skip

def loadShape (offset : Word) : Nat → CrepExp → List CrepExp
  | 0, _ => []
  | n + 1, e =>
      let load := if offset == 0 then Crep.Exp.Load e
        else Crep.Exp.Load (.Op .Add [e, .Const offset])
      load :: loadShape (offset + 8) n e

def stores (addr : CrepExp) (values : List CrepExp) (offset : Word) : List CrepProg :=
  match values with
  | [] => []
  | value :: rest =>
      let dest := if offset == 0 then addr else Crep.Exp.Op .Add [addr, .Const offset]
      .Store dest value :: stores addr rest (offset + 8)

def loadGlobals (addr : BitVec 5) : Nat → List CrepExp
  | 0 => []
  | n + 1 => .LoadGlob addr :: loadGlobals (addr + 1) n

def storeGlobals (addr : BitVec 5) (values : List CrepExp) : List CrepProg :=
  match values with
  | [] => []
  | value :: rest => .StoreGlob addr value :: storeGlobals (addr + 1) rest

def assignRet (names : List Nat) : CrepProg :=
  nestedSeq ((names.zip (loadGlobals 0 names.length)).map (fun item => .Assign item.1 item.2))

def retVar (shape : Pan.Shape) (names : List Nat) : Option Nat :=
  match shape with
  | .One => names.head?
  | .Comb _ => if Pan.sizeOfShape shape == 1 then names.head? else none

def retHdl (shape : Pan.Shape) (names : List Nat) : CrepProg :=
  match shape with
  | .One => .Skip
  | .Comb _ => if 1 < Pan.sizeOfShape shape then assignRet names else .Skip

def wrapRt : Option (Pan.Shape × List Nat) → Option (Pan.Shape × List Nat)
  | none => none
  | some (.One, []) => none
  | value => value

def varExp : CrepExp → List Nat
  | .Const _ | .LoadGlob _ | .BaseAddr | .TopAddr => []
  | .Var v => [v]
  | .Load e | .Load32 e | .LoadByte e | .Shift _ e _ => varExp e
  | .Op _ es | .CrepopMul es => es.foldr (fun e rest => varExp e ++ rest) []
  | .Cmp _ left right => varExp left ++ varExp right

def distinctLists (left right : List Nat) : Bool := left.all (fun x => !right.contains x)

def compField (index : Nat) (shapes : List Pan.Shape) (exps : List CrepExp) :
    List CrepExp × Pan.Shape :=
  match shapes with
  | [] => ([.Const 0], .One)
  | shape :: rest =>
      if index == 0 then (exps.take (Pan.sizeOfShape shape), shape)
      else compField (index - 1) rest (exps.drop (Pan.sizeOfShape shape))

def cexpHeads : List (List CrepExp) → Option (List CrepExp)
  | [] => some []
  | [] :: _ => none
  | (e :: _) :: rest => do
    let heads ← cexpHeads rest
    some (e :: heads)

def compileExp (ctxt : Context) (e : PanExp) : List CrepExp × Pan.Shape :=
  match e with
  | .Const value => ([.Const value], .One)
  | .Var .Global _ => ([.Const 0], .One)
  | .Var .Local name =>
      match lookup name ctxt.vars with
      | some (shape, names) => (names.map Crep.Exp.Var, shape)
      | none => ([.Const 0], .One)
  | .Struct es =>
      let compiled := es.map (compileExp ctxt)
      (compiled.foldr (fun item rest => item.1 ++ rest) [], .Comb (compiled.map Prod.snd))
  | .Field index exp =>
      let (exps, shape) := compileExp ctxt exp
      match shape with
      | .One => ([.Const 0], .One)
      | .Comb shapes => compField index shapes exps
  | .Load shape addr =>
      match compileExp ctxt addr with
      | (e :: _, _) => (loadShape 0 (Pan.sizeOfShape shape) e, shape)
      | _ => ([.Const 0], .One)
  | .Load32 addr =>
      match compileExp ctxt addr with
      | ([e], .One) => ([.Load32 e], .One)
      | _ => ([.Const 0], .One)
  | .LoadByte addr =>
      match compileExp ctxt addr with
      | ([e], .One) => ([.LoadByte e], .One)
      | _ => ([.Const 0], .One)
  | .Op op args =>
      match cexpHeads ((args.map (compileExp ctxt)).map Prod.fst) with
      | some exps => ([.Op op exps], .One)
      | none => ([.Const 0], .One)
  | .PanopMul args =>
      match cexpHeads ((args.map (compileExp ctxt)).map Prod.fst) with
      | some exps => ([.CrepopMul exps], .One)
      | none => ([.Const 0], .One)
  | .Cmp cmp left right =>
      match compileExp ctxt left, compileExp ctxt right with
      | (l :: _, _), (r :: _, _) => ([.Cmp cmp l r], .One)
      | _, _ => ([.Const 0], .One)
  | .Shift shift exp amount =>
      match compileExp ctxt exp with
      | (e :: _, _) => ([.Shift shift e amount], .One)
      | ([], _) => ([.Const 0], .One)
  | .BaseAddr => ([.BaseAddr], .One)
  | .TopAddr => ([.TopAddr], .One)
  | .BytesInWord => ([.Const 8], .One)

def expHdl (vars : List (Name × (Pan.Shape × List Nat))) (name : Name) : CrepProg :=
  match lookup name vars with
  | none => .Skip
  | some (_, names) =>
      nestedSeq ((names.zip (loadGlobals 0 names.length)).map (fun item => .Assign item.1 item.2))

instance : Nonempty CrepProg := ⟨.Skip⟩

mutual
def callWithHandler (ctxt : Context) (returnVar : Option Nat) (returnBody : CrepProg)
    (handler : Option (Name × Name × PanProg)) (function : Name) (args : List CrepExp) : CrepProg :=
  match handler with
  | none => .Call (some (returnVar, returnBody, none)) function args
  | some (event, var, body) =>
      match lookup event ctxt.eids with
      | none => .Call (some (returnVar, returnBody, none)) function args
      | some eventWord =>
          let compiledHandler := .Seq (expHdl ctxt.vars var) (compile ctxt body)
          .Call (some (returnVar, returnBody, some (eventWord, compiledHandler))) function args

def compile (ctxt : Context) (prog : PanProg) : CrepProg :=
  match prog with
  | .Skip => .Skip
  | .Dec name _ exp body =>
      let (exps, shape) := compileExp ctxt exp
      let names := genList (ctxt.vmax + 1) (Pan.sizeOfShape shape)
      let next := {ctxt with vars := insert name (shape, names) ctxt.vars, vmax := ctxt.vmax + Pan.sizeOfShape shape}
      if Pan.sizeOfShape shape == exps.length then nestedDecs names exps (compile next body)
      else .Skip
  | .Assign .Global _ _ => .Skip
  | .Assign .Local name exp =>
      let (exps, _) := compileExp ctxt exp
      match lookup name ctxt.vars with
      | none => .Skip
      | some (_, names) =>
          if names.length != exps.length then .Skip
          else if distinctLists names (exps.foldr (fun e rest => varExp e ++ rest) []) then
            nestedSeq ((names.zip exps).map (fun item => .Assign item.1 item.2))
          else
            let temps := genList (ctxt.vmax + 1) names.length
            nestedDecs temps exps
              (nestedSeq ((names.zip temps).map (fun item => .Assign item.1 (.Var item.2))))
  | .Store addr value =>
      match compileExp ctxt addr with
      | (addrExp :: _, _) =>
          let (exps, shape) := compileExp ctxt value
          let adv := ctxt.vmax + 1
          let temps := genList (adv + 1) (Pan.sizeOfShape shape)
          if Pan.sizeOfShape shape == exps.length then
            nestedDecs (adv :: temps) (addrExp :: exps)
              (nestedSeq (stores (.Var adv) (temps.map Crep.Exp.Var) 0))
          else .Skip
      | _ => .Skip
  | .Store32 dest source =>
      match compileExp ctxt dest, compileExp ctxt source with
      | (addr :: _, _), (value :: _, _) => .Store32 addr value
      | _, _ => .Skip
  | .StoreByte dest source =>
      match compileExp ctxt dest, compileExp ctxt source with
      | (addr :: _, _), (value :: _, _) => .StoreByte addr value
      | _, _ => .Skip
  | .Return value =>
      let (exps, shape) := compileExp ctxt value
      if Pan.sizeOfShape shape == 0 then .Return (.Const 0)
      else match exps with
        | [] => .Skip
        | exp :: rest =>
            if Pan.sizeOfShape shape == 1 then .Return exp
            else
              let temps := genList (ctxt.vmax + 1) (Pan.sizeOfShape shape)
              if Pan.sizeOfShape shape == (exp :: rest).length then
                .Seq (nestedDecs temps (exp :: rest)
                  (nestedSeq (storeGlobals 0 (temps.map Crep.Exp.Var)))) (.Return (.Const 0))
              else .Skip
  | .Raise event value =>
      match lookup event ctxt.eids with
      | none => .Skip
      | some eventWord =>
          let (exps, shape) := compileExp ctxt value
          let temps := genList (ctxt.vmax + 1) (Pan.sizeOfShape shape)
          if Pan.sizeOfShape shape == exps.length then
            .Seq (nestedDecs temps exps (nestedSeq (storeGlobals 0 (temps.map Crep.Exp.Var))))
              (.Raise eventWord)
          else .Skip
  | .Seq first second => .Seq (compile ctxt first) (compile ctxt second)
  | .If cond thenBranch elseBranch =>
      match compileExp ctxt cond with
      | (exp :: _, _) => .If exp (compile ctxt thenBranch) (compile ctxt elseBranch)
      | _ => .Skip
  | .While cond body =>
      match compileExp ctxt cond with
      | (exp :: _, _) => .While exp (compile ctxt body)
      | _ => .Skip
  | .Break => .Break
  | .Continue => .Continue
  | .Call callType function args =>
      let compiledArgs := (args.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) []
      match callType with
      | none => .Call none function compiledArgs
      | some (none, handler) =>
          match handler with
          | none => .Call (some (none, .Skip, none)) function compiledArgs
          | some _ => callWithHandler ctxt none .Skip handler function compiledArgs
      | some (some target, handler) =>
          match wrapRt (lookup target.name ctxt.vars) with
          | none =>
              match handler with
              | none => .Call none function compiledArgs
              | some (event, _, _) =>
                  match lookup event ctxt.eids with
                  | none => .Call none function compiledArgs
                  | some _ => callWithHandler ctxt none .Skip handler function compiledArgs
          | some (shape, names) =>
              callWithHandler ctxt (retVar shape names) (retHdl shape names) handler function compiledArgs
  | .DecCall name shape function args continuation =>
      let compiledArgs := (args.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) []
      let names := genList (ctxt.vmax + 1) (Pan.sizeOfShape shape)
      let next := {ctxt with vars := insert name (shape, names) ctxt.vars, vmax := ctxt.vmax + Pan.sizeOfShape shape}
      match wrapRt (some (shape, names)) with
      | none => .Call (some (none, compile next continuation, none)) function compiledArgs
      | some (compiledShape, compiledNames) =>
          let ret := retVar compiledShape compiledNames
          let body := match ret with
            | none => nestedDecs compiledNames (loadGlobals 0 compiledNames.length) (compile next continuation)
            | some _ => compile next continuation
          let call := Crep.Prog.Call (some (ret, body, none)) function compiledArgs
          match ret with
          | none => call
          | some n => .Dec n (.Const 0) call
  | .ExtCall function ptr1 len1 ptr2 len2 =>
      let (ptr1Exps, shape1) := compileExp ctxt ptr1
      let (len1Exps, shape2) := compileExp ctxt len1
      let (ptr2Exps, shape3) := compileExp ctxt ptr2
      let (len2Exps, shape4) := compileExp ctxt len2
      let vars := (ptr1Exps ++ len1Exps ++ ptr2Exps ++ len2Exps).foldr
        (fun e rest => varExp e ++ rest) []
      let n := vars.foldl max 0
      match shape1, ptr1Exps, shape2, len1Exps, shape3, ptr2Exps, shape4, len2Exps with
      | .One, pc :: _, .One, lc :: _, .One, pc' :: _, .One, lc' :: _ =>
          .Dec (n + 1) pc (.Dec (n + 2) lc (.Dec (n + 3) pc' (.Dec (n + 4) lc'
            (.ExtCall function (n + 1) (n + 2) (n + 3) (n + 4)))))
      | _, _, _, _, _, _, _, _ => .Skip
  | .ShMemStore size addr value =>
      match compileExp ctxt addr, compileExp ctxt value with
      | (a :: _, _), (v :: _, _) =>
          let n := (varExp a).foldl max 0
          .Dec (n + 1) v (.ShMem (storeOp size) (n + 1) a)
      | _, _ => .Skip
  | .ShMemLoad size .Local name addr =>
      match compileExp ctxt addr with
      | (a :: _, _) =>
          match lookup name ctxt.vars with
          | some (_, n :: _) => .ShMem (loadOp size) n a
          | _ => .Skip
      | _ => .Skip
  | .ShMemLoad _ .Global _ _ => .Skip
  | .Tick => .Tick
  | .Annot _ _ => .Skip
where
  loadOp : Pan.OpSize → Crep.Memop
    | .Op8 => .Load8
    | .Op16 => .Load16
    | .OpW => .Load
    | .Op32 => .Load32
  storeOp : Pan.OpSize → Crep.Memop
    | .Op8 => .Store8
    | .Op16 => .Store16
    | .OpW => .Store
    | .Op32 => .Store32
end

/-- A shared-memory store compiles the value into a fresh register and leaves the address as the
address expression of `Crep.Prog.ShMem`, whose register argument is the stored word. The register is
above every variable of the address, so binding it does not change what the address evaluates to.
This is `pan_to_crep`'s `ShMemStore` clause. -/
theorem compile_shMemStore (ctxt : Context) (size : Pan.OpSize) (addr value : PanExp)
    (a v : CrepExp) (as vs : List CrepExp) (sa sv : Pan.Shape)
    (ha : compileExp ctxt addr = (a :: as, sa)) (hv : compileExp ctxt value = (v :: vs, sv)) :
    compile ctxt (.ShMemStore size addr value) =
      .Dec ((varExp a).foldl max 0 + 1) v
        (.ShMem (compile.storeOp size) ((varExp a).foldl max 0 + 1) a) := by
  rw [compile, ha, hv]

def expIds : PanProg → List Name
  | .Raise event _ => [event]
  | .Dec _ _ _ body | .DecCall _ _ _ _ body => expIds body
  | .Seq left right => expIds left ++ expIds right
  | .If _ left right => expIds left ++ expIds right
  | .While _ body => expIds body
  | .Call (some (_, some (event, _, body))) _ _ => event :: expIds body
  | _ => []

def nub [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then nub xs else x :: nub xs

def withShape (shapes : List Pan.Shape) (names : List Nat) : List (List Nat) :=
  match shapes with
  | [] => []
  | shape :: rest =>
      names.take (Pan.sizeOfShape shape) ::
        withShape rest (names.drop (Pan.sizeOfShape shape))

def makeVarMap (params : List Pan.Param) : List (Name × (Pan.Shape × List Nat)) :=
  let names := genList 0 (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape)))
  let shapeNames := withShape (params.map Pan.Param.shape) names
  (params.map Pan.Param.name).zip ((params.map Pan.Param.shape).zip shapeNames)

def compileFunction (funcs : List (Name × List Pan.Param)) (eids : List (Name × Word))
    (function : Name × Pan.Function) : Name × Crep.Function :=
  let params := function.2.params
  let vars := makeVarMap params
  let vmax := Pan.sizeOfShape (.Comb (params.map Pan.Param.shape)) - 1
  let body := compile ⟨vars, funcs, eids, vmax⟩ function.2.body
  ⟨function.1, genList 0 (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape))), body⟩

def compileToCrep (code : List (Name × Pan.Function)) : List (Name × Crep.Function) :=
  let funcs := code.map (fun item => (item.1, item.2.params))
  let events := nub (code.foldr (fun item rest => expIds item.2.body ++ rest) [])
  let eids := (List.range events.length).map (fun n => ((events.getD n ""), BitVec.ofNat 64 n))
  code.map (compileFunction funcs eids)

/-- Emit into a supplied tail. In a sequence the right subtree supplies the
tail of the left, so no prefix is copied. -/
private def expIdsAcc : PanProg → List Name → List Name
  | .Raise event _, tail => event :: tail
  | .Dec _ _ _ body, tail | .DecCall _ _ _ _ body, tail
  | .While _ body, tail => expIdsAcc body tail
  | .Seq a b, tail | .If _ a b, tail => expIdsAcc a (expIdsAcc b tail)
  | .Call (some (_, some (event, _, body))) _ _, tail => event :: expIdsAcc body tail
  | _, tail => tail

private theorem expIdsAcc_eq (p : PanProg) (tail : List Name) :
    expIdsAcc p tail = expIds p ++ tail := by
  induction p using expIds.induct generalizing tail <;> simp_all [expIdsAcc, expIds]

def expIdsFast (p : PanProg) := expIdsAcc p []

@[csimp] theorem expIds_eq_fast : expIds = expIdsFast := by
  funext p
  simp [expIdsFast, expIdsAcc_eq]

/-- Visit the suffix first. The set records all names in it, including the
duplicates that the output list omits. -/
private def eventFold (xs : List Name) : Std.HashSet Name × List Name :=
  xs.foldr (fun x acc =>
    if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) (∅, [])

private theorem eventFold_eq (xs : List Name) :
    (∀ x, (eventFold xs).1.contains x = xs.contains x) ∧ (eventFold xs).2 = nub xs := by
  induction xs with
  | nil => simp [eventFold, nub]
  | cons x xs ih =>
    rw [eventFold, List.foldr_cons, ← eventFold.eq_def xs, nub]
    simp only [ih.1]
    split <;> simp only [Std.HashSet.contains_insert, ih.1, ih.2, List.contains_cons] <;> grind

def eventIdsFast (xs : List Name) : List (Name × Word) :=
  (eventFold xs).2.zipIdx.map fun (x, i) => (x, BitVec.ofNat 64 i)

theorem eventIdsFast_eq (xs : List Name) :
    eventIdsFast xs = (List.range (nub xs).length).map
      (fun n => ((nub xs).getD n "", BitVec.ofNat 64 n)) := by
  rw [eventIdsFast, (eventFold_eq xs).2]
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map, List.length_zipIdx] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

def compileToCrepFast (code : List (Name × Pan.Function)) : List (Name × Crep.Function) :=
  let events := code.foldr (fun item rest => expIdsAcc item.2.body rest) []
  code.map (compileFunction (code.map (fun item => (item.1, item.2.params))) (eventIdsFast events))

@[csimp] theorem compileToCrep_eq_fast : compileToCrep = compileToCrepFast := by
  funext code
  simp only [compileToCrep, compileToCrepFast, eventIdsFast_eq, expIdsAcc_eq]

#assert_std_axioms expIds_eq_fast eventIdsFast_eq compileToCrep_eq_fast

end PanZk.Pancake.Compile
