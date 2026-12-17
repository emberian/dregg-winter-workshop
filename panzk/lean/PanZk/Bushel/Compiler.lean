import PanZk.Bushel.Translate
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.Compiler` — a verified compiler from `BushelProg` to panLang and word circuits

`BushelProg` is a first-order language for one bushel operation. An operation takes `nargs`
argument words and a state of `ncells` word cells (the state fields, then the conservation
ports). Slots `0 .. nargs - 1` hold the arguments, slots `nargs .. nargs + ncells - 1` hold the
fields, slot `nargs + ncells` is the accept flag (it reads `0` and is never assigned by the
program), and every `letE` binds the next slot.

* `BExp`: 64-bit arithmetic, bitwise operations, constant shifts and comparisons over slots.
* `BBody`: `set`, `letE`, `ite`, bounded `forRange k` loops, `tick`. A body never leaves the
  operation.
* `BushelProg`: a tree of `letE`, `block` and `ite` whose leaves are `reject` and `accept`.
  `accept` commits the fields; `reject` leaves memory as it was. The compiled operation has one
  exit: the leaves only set the accept flag, and after the tree the exit stores the cells whose
  field some path assigns (`writtenCells`). A field no path assigns still holds the word loaded
  from its cell, so its cell is not stored.

`BushelProg.run` is the meaning: the committed cells or `none`, and the number of clock ticks
the run takes.

`progCode` is the panLang program of a `BushelProg` and `progBody` its procedure body. For every
program that passes the decidable check `BushelProg.ok`:

* `progCode_entry`: the verified panLang translation of `progCode` is `progBody`;
* `progBody_wf`: `progBody` is well scoped;
* `progBody_exec`: the unrolled execution of `progBody` is `BushelProg.run`;
* `compileBushelProg_wprg_sound`: a satisfying trace of the compiled word circuit carries
  `BushelProg.run` on its output ports;
* `compileBushelProg_panSem_sound`: upstream `HOL4.panSem.evaluate` of the entry call returns the
  accept word of `BushelProg.run`, leaves its cells in memory and consumes its ticks;
* `compileBushelProg_fitsU32`: the emitted `WPRG` bytes decode to the compiled circuit when its
  four size counters fit 32 bits. -/

namespace PanZk.Bushel

open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.PanSemArticleBridge PanZk.HolMeta.CompilerBridge
open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Compile.TwistRam (cellAddr selLoad_cellAddr selStore_cellAddr)
open PanZk.Zkvm.WordCompile
open Dsig.Ir Dsig.Piop Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## Lists of slots and the clock -/

theorem set_at (a : List Word) (x y : Word) (t : List Word) (n : Nat) (h : a.length = n) :
    (a ++ x :: t).set n y = a ++ y :: t := by
  subst h
  induction a with
  | nil => rfl
  | cons h a ih => simp [ih]

theorem getD_at (a : List Word) (x z : Word) (t : List Word) (n : Nat) (h : a.length = n) :
    (a ++ x :: t).getD n z = x := by
  subst h
  induction a with
  | nil => rfl
  | cons h a ih => simp

theorem set_at2 (a : List Word) (x x2 y : Word) (t : List Word) (n : Nat) (h : a.length = n) :
    (a ++ x :: x2 :: t).set (n + 1) y = a ++ x :: y :: t := by
  have := set_at (a ++ [x]) x2 y t (n + 1) (by simp [h])
  simpa using this

theorem getD_at2 (a : List Word) (x x2 z : Word) (t : List Word) (n : Nat) (h : a.length = n) :
    (a ++ x :: x2 :: t).getD (n + 1) z = x2 := by
  have := getD_at (a ++ [x]) x2 z t (n + 1) (by simp [h])
  simpa using this

theorem set_lt : ∀ (a t : List Word) (v : Nat) (y : Word), v < a.length →
    (a ++ t).set v y = a.set v y ++ t
  | [], _, _, _, h => by simp at h
  | _ :: _, _, 0, _, _ => rfl
  | h :: a, t, v + 1, y, hv => by
    have := set_lt a t v y (by simpa using hv)
    simp [this]

theorem getD_lt : ∀ (a t : List Word) (v : Nat) (z : Word), v < a.length →
    (a ++ t).getD v z = a.getD v z
  | [], _, _, _, h => by simp at h
  | _ :: _, _, 0, _, _ => rfl
  | h :: a, t, v + 1, z, hv => by
    have := getD_lt a t v z (by simpa using hv)
    simpa using this

theorem set_take : ∀ (d : Nat) (r jr : List Word) (j : Word), r.length = d + 1 →
    (r ++ jr).set d j = r.take d ++ j :: jr
  | 0, [_], _, _, _ => rfl
  | 0, [], _, _, h => by simp at h
  | 0, _ :: _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | d + 1, a :: r, jr, j, h => by
    have := set_take d r jr j (by simpa using h)
    simp [this]

theorem set_last (d : Nat) (r : List Word) (x : Word) (h : r.length = d + 1) :
    r.set d x = r.take d ++ [x] := by
  have := set_take d r [] x h
  simpa using this

theorem take_set' : ∀ (l : List Word) (i d : Nat) (x : Word),
    (l.set i x).take d = (l.take d).set i x
  | [], _, _, _ => by simp
  | _ :: _, _, 0, _ => by simp
  | _ :: _, 0, _ + 1, _ => by simp
  | _ :: l, i + 1, d + 1, x => by simp [take_set' l i d x]

theorem getD_take (l : List Word) (d v : Nat) (z : Word) (h : v < d) :
    (l.take d).getD v z = l.getD v z := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ext_getD {l₁ l₂ : List Word} (hl : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem take_succ_getD (l : List Word) (j : Nat) (h : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem two_le_cases (l : List Word) (h : 2 ≤ l.length) : ∃ j j1 jr, l = j :: j1 :: jr := by
  match l, h with
  | j :: j1 :: jr, _ => exact ⟨j, j1, jr, rfl⟩
  | [], h => simp at h
  | [_], h => simp at h

theorem one_le_cases (l : List Word) (h : 1 ≤ l.length) : ∃ j jr, l = j :: jr := by
  match l, h with
  | j :: jr, _ => exact ⟨j, jr, rfl⟩
  | [], h => simp at h

/-- The clock `n` ticks later. -/
def subN (c : Word) (n : Nat) : Word := c - BitVec.ofNat 64 n

theorem subN_zero (c : Word) : subN c 0 = c := by simp [subN]

theorem subN_subN (c : Word) (a b : Nat) : subN (subN c a) b = subN c (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [subN, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem toNat_subN (c : Word) (n : Nat) (h : n ≤ c.toNat) : (subN c n).toNat = c.toNat - n := by
  have := c.isLt
  simp only [subN, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ne_zero_of_pos' (c : Word) (h : 1 ≤ c.toNat) : c ≠ 0 := by
  intro e
  subst e
  simp at h

theorem ne_zero_of_pos (c : Word) (h : 1 ≤ c.toNat) : (c != 0) = true := by
  simp only [bne_iff_ne, ne_eq]
  exact ne_zero_of_pos' c h

/-! ## Expressions -/

/-- Word expressions over slots. -/
inductive BExp where
  | const (w : Word)
  | var (i : Nat)
  | op (o : Binop) (a b : BExp)
  | mul (a b : BExp)
  | cmp (c : Cmp) (a b : BExp)
  | shift (s : Shift) (a : BExp) (n : Nat)
  deriving Repr

namespace BExp

abbrev add (a b : BExp) : BExp := .op .Add a b
abbrev sub (a b : BExp) : BExp := .op .Sub a b
abbrev and (a b : BExp) : BExp := .op .And a b
abbrev or (a b : BExp) : BExp := .op .Or a b
abbrev xor (a b : BExp) : BExp := .op .Xor a b
/-- Unsigned `a < b`, as `1` or `0`. -/
abbrev ltu (a b : BExp) : BExp := .cmp .Lower a b
/-- Unsigned `a ≤ b`, as `1` or `0`. -/
abbrev le (a b : BExp) : BExp := .cmp .NotLower b a
abbrev eq (a b : BExp) : BExp := .cmp .Equal a b
abbrev ne (a b : BExp) : BExp := .cmp .NotEqual a b
abbrev shl (a : BExp) (n : Nat) : BExp := .shift .Lsl a n
abbrev shr (a : BExp) (n : Nat) : BExp := .shift .Lsr a n
abbrev lit (n : Nat) : BExp := .const (BitVec.ofNat 64 n)

def eval (env : List Word) : BExp → Word
  | .const w => w
  | .var i => env.getD i 0
  | .op o a b => binopW o (a.eval env) (b.eval env)
  | .mul a b => a.eval env * b.eval env
  | .cmp c a b => PanZk.Pancake.boolWord (wordCmp c (a.eval env) (b.eval env))
  | .shift s a n => shiftW s (a.eval env) n

/-- Every slot read is below `d`, and every shift is by less than 64. -/
def wf (d : Nat) : BExp → Bool
  | .const _ => true
  | .var i => decide (i < d)
  | .op _ a b => a.wf d && b.wf d
  | .mul a b => a.wf d && b.wf d
  | .cmp _ a b => a.wf d && b.wf d
  | .shift _ a n => decide (n < 64) && a.wf d

def toF : BExp → FExp
  | .const w => .const w
  | .var i => .var i
  | .op o a b => .op o a.toF b.toF
  | .mul a b => .mul a.toF b.toF
  | .cmp c a b => .cmp c a.toF b.toF
  | .shift s a n => .shift s a.toF n

end BExp

/-- The panLang name of slot `i`. -/
def vn (i : Nat) : Name := String.ofList (List.replicate (i + 1) 'v')

theorem vn_inj {i j : Nat} (h : vn i = vn j) : i = j := by
  have h2 := congrArg String.length h
  simp [vn] at h2
  exact h2

theorem vn_beq (i j : Nat) : (vn i == vn j) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · have : vn i ≠ vn j := fun e => h (vn_inj e)
    simp [this, h]

def BExp.toPan : BExp → Pan.Exp
  | .const w => .Const w
  | .var i => .Var .Local (vn i)
  | .op o a b => .Op o [a.toPan, b.toPan]
  | .mul a b => .PanopMul [a.toPan, b.toPan]
  | .cmp c a b => .Cmp c a.toPan b.toPan
  | .shift s a n => .Shift s a.toPan n

namespace BExp

theorem toF_eval (L : Layout) (m : MSt) (e : BExp) : e.toF.eval L m = (e.eval m.vars, true) := by
  induction e with
  | const w => rfl
  | var i => rfl
  | op o a b iha ihb => simp [toF, FExp.eval, eval, iha, ihb]
  | mul a b iha ihb => simp [toF, FExp.eval, eval, iha, ihb]
  | cmp c a b iha ihb => simp [toF, FExp.eval, eval, iha, ihb]
  | shift s a n iha => simp [toF, FExp.eval, eval, iha]

theorem eval_append (e : BExp) (d : Nat) (env junk : List Word) (hw : e.wf d = true)
    (hd : env.length = d) : e.eval (env ++ junk) = e.eval env := by
  induction e with
  | const w => rfl
  | var i =>
    simp only [wf, decide_eq_true_eq] at hw
    simp only [eval]
    exact getD_lt env junk i 0 (by omega)
  | op o a b iha ihb =>
    simp only [wf, Bool.and_eq_true] at hw
    simp only [eval, iha hw.1, ihb hw.2]
  | mul a b iha ihb =>
    simp only [wf, Bool.and_eq_true] at hw
    simp only [eval, iha hw.1, ihb hw.2]
  | cmp c a b iha ihb =>
    simp only [wf, Bool.and_eq_true] at hw
    simp only [eval, iha hw.1, ihb hw.2]
  | shift s a n iha =>
    simp only [wf, Bool.and_eq_true] at hw
    simp only [eval, iha hw.2]

theorem toF_expWF (L : Layout) (sc : List Nat) (d : Nat) (hd : d ≤ L.nvars)
    (hsc : ∀ i, i < d → i ∈ sc) (e : BExp) (hw : e.wf d = true) : expWF L sc e.toF := by
  induction e with
  | const w => trivial
  | var i =>
    simp only [wf, decide_eq_true_eq] at hw
    exact ⟨by omega, hsc i hw⟩
  | op o a b iha ihb =>
    simp only [wf, Bool.and_eq_true] at hw
    exact ⟨iha hw.1, ihb hw.2⟩
  | mul a b iha ihb =>
    simp only [wf, Bool.and_eq_true] at hw
    exact ⟨iha hw.1, ihb hw.2⟩
  | cmp c a b iha ihb =>
    simp only [wf, Bool.and_eq_true] at hw
    exact ⟨iha hw.1, ihb hw.2⟩
  | shift s a n iha =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1, iha hw.2⟩

end BExp

/-! ## Reading a compiled body back -/

theorem FExp.ofCrep_toCrep (f : FExp) : FExp.ofCrep f.toCrep = some f := by
  induction f with
  | const w => rfl
  | var i => rfl
  | load a ih => simp [FExp.toCrep, FExp.ofCrep, ih]
  | op o a b iha ihb => simp [FExp.toCrep, FExp.ofCrep, iha, ihb]
  | mul a b iha ihb => simp [FExp.toCrep, FExp.ofCrep, iha, ihb]
  | cmp c a b iha ihb => simp [FExp.toCrep, FExp.ofCrep, iha, ihb]
  | shift s a n ih => simp [FExp.toCrep, FExp.ofCrep, ih]

/-- Every loop of the body is unrolled `B` times. -/
def AllBound (B : Nat) : Stmt → Prop
  | .skip | .assign _ _ | .store _ _ | .ret _ | .brk | .cont | .tick => True
  | .seq a b => AllBound B a ∧ AllBound B b
  | .ite _ t e => AllBound B t ∧ AllBound B e
  | .while n _ b => n = B ∧ AllBound B b
  | .dec _ _ b => AllBound B b

theorem Stmt.ofCrep_toCrep (B : Nat) (s : Stmt) (h : AllBound B s) :
    Stmt.ofCrep B s.toCrep = some s := by
  induction s with
  | skip => rfl
  | brk => rfl
  | cont => rfl
  | tick => rfl
  | assign i e => simp [Stmt.toCrep, Stmt.ofCrep, FExp.ofCrep_toCrep]
  | ret e => simp [Stmt.toCrep, Stmt.ofCrep, FExp.ofCrep_toCrep]
  | store a v => simp [Stmt.toCrep, Stmt.ofCrep, FExp.ofCrep_toCrep]
  | seq a b iha ihb => simp [Stmt.toCrep, Stmt.ofCrep, iha h.1, ihb h.2]
  | ite c t e iht ihe => simp [Stmt.toCrep, Stmt.ofCrep, FExp.ofCrep_toCrep, iht h.1, ihe h.2]
  | «while» n c b ih =>
    obtain ⟨rfl, hb⟩ := h
    simp [Stmt.toCrep, Stmt.ofCrep, FExp.ofCrep_toCrep, ih hb]
  | dec v e b ih =>
    have hb : AllBound B b := h
    simp [Stmt.toCrep, Stmt.ofCrep, FExp.ofCrep_toCrep, ih hb]

/-! ## The panLang translation context -/

/-- The translation context at depth `d`: slot `i < d` is the one-word variable `vn i`, and the
next fresh slot is `d`. -/
structure CtxOK (ctxt : Context) (d : Nat) : Prop where
  vmax : ctxt.vmax + 1 = d
  look : ∀ i, i < d → PanZk.Pancake.lookup (vn i) ctxt.vars = some (Pan.Shape.One, [i])

/-- The context inside `Dec (vn d)`. -/
def pushCtx (ctxt : Context) (d : Nat) : Context :=
  { ctxt with
    vars := PanZk.Pancake.insert (vn d) (Pan.Shape.One, [d]) ctxt.vars
    vmax := ctxt.vmax + 1 }

theorem CtxOK.push {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) : CtxOK (pushCtx ctxt d) (d + 1) := by
  refine ⟨by simp [pushCtx, h.vmax], fun i hi => ?_⟩
  by_cases hid : i = d
  · subst hid
    simp only [pushCtx]
    exact PanZk.Pancake.lookup_insert_self _ _ _
  · have hne : vn i ≠ vn d := fun e => hid (vn_inj e)
    simp only [pushCtx]
    rw [PanZk.Pancake.lookup_insert_ne hne]
    exact h.look i (by omega)

theorem compileExp_B {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (e : BExp)
    (hw : e.wf d = true) : compileExp ctxt e.toPan = ([e.toF.toCrep], Pan.Shape.One) := by
  induction e with
  | const w => simp [BExp.toPan, compileExp, BExp.toF, FExp.toCrep]
  | var i =>
    simp only [BExp.wf, decide_eq_true_eq] at hw
    simp [BExp.toPan, compileExp, h.look i hw, BExp.toF, FExp.toCrep]
  | op o a b iha ihb =>
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp [BExp.toPan, compileExp, iha hw.1, ihb hw.2, cexpHeads, BExp.toF, FExp.toCrep]
  | mul a b iha ihb =>
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp [BExp.toPan, compileExp, iha hw.1, ihb hw.2, cexpHeads, BExp.toF, FExp.toCrep]
  | cmp c a b iha ihb =>
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp [BExp.toPan, compileExp, iha hw.1, ihb hw.2, BExp.toF, FExp.toCrep]
  | shift s a n iha =>
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp [BExp.toPan, compileExp, iha hw.2, BExp.toF, FExp.toCrep]

theorem compile_dec_of {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (pe : Pan.Exp)
    (ce : Crep.Exp) (he : compileExp ctxt pe = ([ce], Pan.Shape.One)) (body : Pan.Prog) :
    compile ctxt (.Dec (vn d) .One pe body) = .Dec d ce (compile (pushCtx ctxt d) body) := by
  have hv := h.vmax
  simp [compile, he, Pan.sizeOfShape, genList, nestedDecs, pushCtx, hv]

theorem compile_dec_B {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (e : BExp)
    (hw : e.wf d = true) (body : Pan.Prog) :
    compile ctxt (.Dec (vn d) .One e.toPan body) =
      .Dec d e.toF.toCrep (compile (pushCtx ctxt d) body) :=
  compile_dec_of h _ _ (compileExp_B h e hw) body

theorem compile_assign_var {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (v w : Nat)
    (hv : v < d) (hw : w < d) (hne : w ≠ v) :
    compile ctxt (.Assign .Local (vn v) (.Var .Local (vn w))) = .Seq (.Assign v (.Var w)) .Skip := by
  have hne' : v ≠ w := Ne.symm hne
  simp [compile, compileExp, h.look v hv, h.look w hw, distinctLists, varExp, nestedSeq, hne']

theorem compile_store_cell {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (a : Word) (s : Nat)
    (hs : s < d) :
    compile ctxt (.Store (.Const a) (.Var .Local (vn s))) =
      .Dec d (.Const a) (.Dec (d + 1) (.Var s) (.Seq (.Store (.Var d) (.Var (d + 1))) .Skip)) := by
  have hv := h.vmax
  simp [compile, compileExp, h.look s hs, Pan.sizeOfShape, genList, nestedDecs, nestedSeq, stores, hv]

theorem compile_assign_const {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (v : Nat) (w : Word)
    (hv : v < d) :
    compile ctxt (.Assign .Local (vn v) (BExp.const w).toPan) = .Seq (.Assign v (.Const w)) .Skip := by
  simp [compile, compileExp, BExp.toPan, h.look v hv, distinctLists, varExp, nestedSeq]

theorem compile_seq (ctxt : Context) (a b : Pan.Prog) :
    compile ctxt (.Seq a b) = .Seq (compile ctxt a) (compile ctxt b) := by
  simp [compile]

theorem compile_skip (ctxt : Context) : compile ctxt .Skip = .Skip := by
  simp [compile]

theorem compile_if_B {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (c : BExp)
    (hw : c.wf d = true) (t e : Pan.Prog) :
    compile ctxt (.If c.toPan t e) = .If c.toF.toCrep (compile ctxt t) (compile ctxt e) := by
  simp [compile, compileExp_B h c hw]

theorem compile_return_B {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (e : BExp)
    (hw : e.wf d = true) : compile ctxt (.Return e.toPan) = .Return e.toF.toCrep := by
  simp [compile, compileExp_B h e hw, Pan.sizeOfShape]

/-! ## Machine states -/

/-- A running state: no failure, no completion pending. -/
def stOf (vars mem : List Word) (clock rv : Word) : St :=
  ⟨⟨vars, mem, clock, true⟩, false, rv, false, false⟩

/-- A state that has returned `rv`. -/
def doneSt (vars mem : List Word) (clock rv : Word) : St :=
  ⟨⟨vars, mem, clock, true⟩, true, rv, false, false⟩

theorem exec_skip' (L : Layout) (en : Bool) (s : St) : exec L .skip en s = s := rfl

theorem exec_seq' (L : Layout) (a b : Stmt) (en : Bool) (s : St) :
    exec L (.seq a b) en s = exec L b en (exec L a en s) := rfl

theorem exec_while' (L : Layout) (n : Nat) (c : FExp) (b : Stmt) (en : Bool) (s : St) :
    exec L (.while n c b) en s = loop L c (exec L b) n en s := rfl

theorem decIn_B (L : Layout) (v : Nat) (e : BExp) (vars mem : List Word) (clock rv : Word) :
    decIn L v e.toF (stOf vars mem clock rv) = stOf (vars.set v (e.eval vars)) mem clock rv := by
  simp [decIn, stOf, BExp.toF_eval]

theorem exec_dec_B (L : Layout) (v : Nat) (e : BExp) (b : Stmt) (vars mem : List Word)
    (clock rv : Word) :
    exec L (.dec v e.toF b) true (stOf vars mem clock rv) =
      decOut v (stOf vars mem clock rv)
        (exec L b true (stOf (vars.set v (e.eval vars)) mem clock rv)) := by
  rw [exec_dec_run L v e.toF b _ rfl, decIn_B]

theorem decOut_stOf (v : Nat) (vars mem vars' mem' : List Word) (clock rv clock' rv' : Word) :
    decOut v (stOf vars mem clock rv) (stOf vars' mem' clock' rv') =
      stOf (vars'.set v (vars.getD v 0)) mem' clock' rv' := rfl

theorem decOut_doneSt (v : Nat) (vars mem vars' mem' : List Word) (clock rv clock' rv' : Word) :
    decOut v (stOf vars mem clock rv) (doneSt vars' mem' clock' rv') =
      doneSt (vars'.set v (vars.getD v 0)) mem' clock' rv' := rfl

theorem exec_assign_B (L : Layout) (i : Nat) (e : BExp) (vars mem : List Word) (clock rv : Word) :
    exec L (.assign i e.toF) true (stOf vars mem clock rv) =
      stOf (vars.set i (e.eval vars)) mem clock rv := by
  rw [exec_assign_run L i e.toF _ rfl]
  simp [stOf, BExp.toF_eval]

theorem exec_ite_B (L : Layout) (c : BExp) (t e : Stmt) (vars mem : List Word) (clock rv : Word) :
    exec L (.ite c.toF t e) true (stOf vars mem clock rv) =
      if c.eval vars = 0 then exec L e true (stOf vars mem clock rv)
      else exec L t true (stOf vars mem clock rv) := by
  have hg : guardSt L c.toF (stOf vars mem clock rv) = stOf vars mem clock rv := by
    simp [guardSt, stOf, BExp.toF_eval]
  have hc : (c.toF.eval L (stOf vars mem clock rv).m).1 = c.eval vars := by
    rw [BExp.toF_eval]; rfl
  by_cases h : c.eval vars = 0
  · rw [exec_ite_zero L _ _ _ _ rfl (by rw [hc]; exact h), hg]
    simp only [h, ↓reduceIte]
  · rw [exec_ite_nonzero L _ _ _ _ rfl (by rw [hc]; exact h), hg]
    simp only [h, ↓reduceIte]

theorem exec_ret_B (L : Layout) (e : BExp) (vars mem : List Word) (clock rv : Word) :
    exec L (.ret e.toF) true (stOf vars mem clock rv) = doneSt vars mem clock (e.eval vars) := by
  rw [exec_ret_run L e.toF _ rfl]
  simp [stOf, doneSt, BExp.toF_eval]

theorem exec_tick_B (L : Layout) (vars mem : List Word) (clock rv : Word) (h : 1 ≤ clock.toNat) :
    exec L .tick true (stOf vars mem clock rv) = stOf vars mem (subN clock 1) rv := by
  rw [exec_tick_run L _ rfl]
  unfold stOf subN
  simp
  exact ne_zero_of_pos' clock h

theorem exec_store_cell (L : Layout) (a b j : Nat) (vars mem : List Word) (clock rv : Word)
    (ha : vars.getD a 0 = cellAddr L.base j) (hlen : mem.length < 2 ^ 61) (hj : j < mem.length) :
    exec L (.store (BExp.var a).toF (BExp.var b).toF) true (stOf vars mem clock rv) =
      stOf vars (mem.set j (vars.getD b 0)) clock rv := by
  have e1 : (BExp.var a).toF.eval L (stOf vars mem clock rv).m = (cellAddr L.base j, true) := by
    rw [BExp.toF_eval]
    exact congrArg (fun x => (x, true)) ha
  have e2 : (BExp.var b).toF.eval L (stOf vars mem clock rv).m = (vars.getD b 0, true) :=
    BExp.toF_eval _ _ _
  rw [exec_store_run L _ _ _ rfl, e1, e2]
  simp only [stOf, selStore_cellAddr mem L.base _ j hlen hj,
    selLoad_cellAddr mem L.base j hlen hj, Bool.and_self]

/-! ## Bodies -/

/-- Statements that stay inside the operation. -/
inductive BBody where
  | skip
  | seq (a b : BBody)
  /-- Assign slot `v`. -/
  | set (v : Nat) (e : BExp)
  /-- Bind the next slot for `body`. -/
  | letE (e : BExp) (body : BBody)
  | ite (c : BExp) (t e : BBody)
  /-- Run `body` for `i = 0 .. k - 1`, with `i` in the next slot. Each iteration is one tick. -/
  | forRange (k : Nat) (body : BBody)
  | tick
  deriving Repr

/-- `m` iterations of a loop body from counter `i`, over an environment of `d` slots. -/
def forIter (f : List Word → List Word × Nat) (d : Nat) : Nat → Nat → List Word → List Word × Nat
  | 0, _, env => (env, 0)
  | m + 1, i, env =>
    let r := f (env ++ [BitVec.ofNat 64 i])
    let r' := forIter f d m (i + 1) (r.1.take d)
    (r'.1, 1 + r.2 + r'.2)

namespace BBody

/-- The environment after the body, and the ticks it took. -/
def run : BBody → List Word → List Word × Nat
  | .skip, env => (env, 0)
  | .seq a b, env =>
    let r := a.run env
    let r' := b.run r.1
    (r'.1, r.2 + r'.2)
  | .set v e, env => (env.set v (e.eval env), 0)
  | .letE e b, env =>
    let r := b.run (env ++ [e.eval env])
    (r.1.take env.length, r.2)
  | .ite c t e, env => if c.eval env = 0 then e.run env else t.run env
  | .forRange k b, env => forIter b.run env.length k 0 env
  | .tick, env => (env, 1)

/-- Well-scoped at depth `d`; the slots of `fz` are never assigned. -/
def wf : BBody → Nat → List Nat → Bool
  | .skip, _, _ => true
  | .seq a b, d, fz => a.wf d fz && b.wf d fz
  | .set v e, d, fz => decide (v < d) && (!fz.contains v && e.wf d)
  | .letE e b, d, fz => e.wf d && b.wf (d + 1) fz
  | .ite c t e, d, fz => c.wf d && (t.wf d fz && e.wf d fz)
  | .forRange _ b, d, fz => b.wf (d + 1) (d :: fz)
  | .tick, _, _ => true

/-- Scratch slots the compiled body uses above its depth. -/
def need : BBody → Nat
  | .skip => 0
  | .seq a b => max a.need b.need
  | .set _ _ => 1
  | .letE _ b => b.need + 1
  | .ite _ t e => max t.need e.need
  | .forRange _ b => max (b.need + 1) 2
  | .tick => 0

/-- The largest loop count. -/
def maxLoop : BBody → Nat
  | .skip => 0
  | .seq a b => max a.maxLoop b.maxLoop
  | .set _ _ => 0
  | .letE _ b => b.maxLoop
  | .ite _ t e => max t.maxLoop e.maxLoop
  | .forRange k b => max k b.maxLoop
  | .tick => 0

end BBody

def setStmt (d v : Nat) (e : BExp) : Stmt :=
  .dec d e.toF (.seq (.assign v (BExp.var d).toF) .skip)

def setPan (d v : Nat) (e : BExp) : Pan.Prog :=
  .Dec (vn d) .One e.toPan (.Assign .Local (vn v) (.Var .Local (vn d)))

def incrE (d : Nat) : BExp := .op .Add (.var d) (.const (BitVec.ofNat 64 1))

def loopCond (d k : Nat) : BExp := .cmp .Lower (.var d) (.const (BitVec.ofNat 64 k))

namespace BBody

/-- The procedure body at depth `d`, with every loop unrolled `B` times. -/
def toStmt (B : Nat) : BBody → Nat → Stmt
  | .skip, _ => .skip
  | .seq a b, d => .seq (a.toStmt B d) (b.toStmt B d)
  | .set v e, d => setStmt d v e
  | .letE e b, d => .dec d e.toF (b.toStmt B (d + 1))
  | .ite c t e, d => .ite c.toF (t.toStmt B d) (e.toStmt B d)
  | .forRange k b, d =>
    .dec d (BExp.const (BitVec.ofNat 64 0)).toF
      (.while B (loopCond d k).toF
        (.seq (b.toStmt B (d + 1)) (setStmt (d + 1) d (incrE d))))
  | .tick, _ => .tick

/-- The panLang source at depth `d`. -/
def toPan : BBody → Nat → Pan.Prog
  | .skip, _ => .Skip
  | .seq a b, d => .Seq (a.toPan d) (b.toPan d)
  | .set v e, d => setPan d v e
  | .letE e b, d => .Dec (vn d) .One e.toPan (b.toPan (d + 1))
  | .ite c t e, d => .If c.toPan (t.toPan d) (e.toPan d)
  | .forRange k b, d =>
    .Dec (vn d) .One (BExp.const (BitVec.ofNat 64 0)).toPan
      (.While (loopCond d k).toPan
        (.Seq (b.toPan (d + 1)) (setPan (d + 1) d (incrE d))))
  | .tick, _ => .Tick

end BBody

theorem forIter_length (f : List Word → List Word × Nat) (d : Nat)
    (hf : ∀ e, (f e).1.length = e.length) :
    ∀ (m i : Nat) (env : List Word), env.length = d → (forIter f d m i env).1.length = d
  | 0, _, _, h => h
  | m + 1, i, env, h => by
    simp only [forIter]
    exact forIter_length f d hf m (i + 1) _ (by
      simp only [List.length_take, hf, List.length_append, List.length_singleton, h]; omega)

theorem BBody.run_length : ∀ (b : BBody) (env : List Word), (b.run env).1.length = env.length
  | .skip, _ => rfl
  | .tick, _ => rfl
  | .seq a b, env => by
    simp only [BBody.run]
    rw [BBody.run_length b, BBody.run_length a]
  | .set v e, env => by simp [BBody.run]
  | .letE e b, env => by
    simp only [BBody.run, List.length_take, BBody.run_length b, List.length_append,
      List.length_singleton]
    omega
  | .ite c t e, env => by
    simp only [BBody.run]
    split
    · exact BBody.run_length e env
    · exact BBody.run_length t env
  | .forRange k b, env => by
    simp only [BBody.run]
    exact forIter_length _ _ (BBody.run_length b) k 0 env rfl

theorem forIter_frozen (f : List Word → List Word × Nat) (d v : Nat) (hv : v < d)
    (hlen : ∀ e, (f e).1.length = e.length)
    (hf : ∀ e, e.length = d + 1 → (f e).1.getD v 0 = e.getD v 0) :
    ∀ (m i : Nat) (env : List Word), env.length = d →
      (forIter f d m i env).1.getD v 0 = env.getD v 0
  | 0, _, _, _ => rfl
  | m + 1, i, env, h => by
    simp only [forIter]
    rw [forIter_frozen f d v hv hlen hf m (i + 1) _ (by
      simp only [List.length_take, hlen, List.length_append, List.length_singleton, h]; omega)]
    rw [getD_take _ _ _ _ hv, hf _ (by simp [h]), getD_lt _ _ _ _ (by omega)]

/-- A body leaves its frozen slots as they were. -/
theorem BBody.run_frozen : ∀ (b : BBody) (d : Nat) (fz : List Nat) (env : List Word),
    b.wf d fz = true → env.length = d → ∀ v, v ∈ fz → v < d →
      (b.run env).1.getD v 0 = env.getD v 0
  | .skip, _, _, _, _, _, _, _, _ => rfl
  | .tick, _, _, _, _, _, _, _, _ => rfl
  | .seq a b, d, fz, env, hw, hd, v, hv, hvd => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.run]
    rw [BBody.run_frozen b d fz _ hw.2 (by rw [BBody.run_length, hd]) v hv hvd,
      BBody.run_frozen a d fz env hw.1 hd v hv hvd]
  | .set v' e, d, fz, env, hw, hd, v, hv, hvd => by
    simp only [BBody.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hne : v ≠ v' := by
      intro h
      subst h
      have := hw.2.1
      simp [hv] at this
    simp only [BBody.run]
    exact getD_set_ne _ _ _ _ hne
  | .letE e b, d, fz, env, hw, hd, v, hv, hvd => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.run]
    rw [getD_take _ _ _ _ (by omega),
      BBody.run_frozen b (d + 1) fz _ hw.2 (by simp [hd]) v hv (by omega),
      getD_lt _ _ _ _ (by omega)]
  | .ite c t e, d, fz, env, hw, hd, v, hv, hvd => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.run]
    split
    · exact BBody.run_frozen e d fz env hw.2.2 hd v hv hvd
    · exact BBody.run_frozen t d fz env hw.2.1 hd v hv hvd
  | .forRange k b, d, fz, env, hw, hd, v, hv, hvd => by
    simp only [BBody.wf] at hw
    simp only [BBody.run]
    rw [hd]
    exact forIter_frozen b.run d v hvd (BBody.run_length b)
      (fun e he => BBody.run_frozen b (d + 1) (d :: fz) e hw he v (List.mem_cons_of_mem _ hv)
        (by omega)) k 0 env hd

/-- The slots a body assigns, on any path. -/
def BBody.sets : BBody → List Nat
  | .skip => []
  | .seq a b => a.sets ++ b.sets
  | .set v _ => [v]
  | .letE _ b => b.sets
  | .ite _ t e => t.sets ++ e.sets
  | .forRange _ b => b.sets
  | .tick => []

/-- A body leaves every slot it does not assign as it was. -/
theorem BBody.run_unset : ∀ (b : BBody) (env : List Word) (v : Nat), v ∉ b.sets →
    v < env.length → (b.run env).1.getD v 0 = env.getD v 0
  | .skip, _, _, _, _ => rfl
  | .tick, _, _, _, _ => rfl
  | .seq a b, env, v, hv, hvd => by
    simp only [BBody.sets, List.mem_append, not_or] at hv
    simp only [BBody.run]
    rw [BBody.run_unset b _ v hv.2 (by rw [BBody.run_length]; exact hvd),
      BBody.run_unset a env v hv.1 hvd]
  | .set v' e, env, v, hv, _ => by
    have hne : v ≠ v' := by
      intro h
      exact hv (by simp [BBody.sets, h])
    simp only [BBody.run]
    exact getD_set_ne _ _ _ _ hne
  | .letE e b, env, v, hv, hvd => by
    simp only [BBody.sets] at hv
    simp only [BBody.run]
    rw [getD_take _ _ _ _ hvd,
      BBody.run_unset b _ v hv (by simp only [List.length_append, List.length_singleton]; omega),
      getD_lt _ _ _ _ hvd]
  | .ite c t e, env, v, hv, hvd => by
    simp only [BBody.sets, List.mem_append, not_or] at hv
    simp only [BBody.run]
    split
    · exact BBody.run_unset e env v hv.2 hvd
    · exact BBody.run_unset t env v hv.1 hvd
  | .forRange k b, env, v, hv, hvd => by
    simp only [BBody.sets] at hv
    simp only [BBody.run]
    exact forIter_frozen b.run env.length v hvd (BBody.run_length b)
      (fun e he => BBody.run_unset b e v hv (by omega)) k 0 env rfl

/-! ### Bodies: scoping, loop bounds and the panLang translation -/

theorem setStmt_wf (L : Layout) (sc : List Nat) (d v : Nat) (e : BExp) (hd : d + 1 ≤ L.nvars)
    (hsc : ∀ i, i < d → i ∈ sc) (hv : v < d) (he : e.wf d = true) : (setStmt d v e).WF L sc := by
  refine ⟨by omega, BExp.toF_expWF L sc d (by omega) hsc e he, ⟨by omega, ?_, by omega, ?_⟩, trivial⟩
  · exact List.mem_cons_of_mem _ (hsc v hv)
  · exact List.mem_cons_self

theorem BBody.toStmt_wf (L : Layout) (B : Nat) : ∀ (b : BBody) (d : Nat) (fz sc : List Nat),
    b.wf d fz = true → d + b.need ≤ L.nvars → (∀ i, i < d → i ∈ sc) → (b.toStmt B d).WF L sc
  | .skip, _, _, _, _, _, _ => trivial
  | .tick, _, _, _, _, _, _ => trivial
  | .seq a b, d, fz, sc, hw, hn, hsc => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.need] at hn
    exact ⟨BBody.toStmt_wf L B a d fz sc hw.1 (by omega) hsc,
      BBody.toStmt_wf L B b d fz sc hw.2 (by omega) hsc⟩
  | .set v e, d, fz, sc, hw, hn, hsc => by
    simp only [BBody.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [BBody.need] at hn
    exact setStmt_wf L sc d v e hn hsc hw.1 hw.2.2
  | .letE e b, d, fz, sc, hw, hn, hsc => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.need] at hn
    refine ⟨by omega, BExp.toF_expWF L sc d (by omega) hsc e hw.1,
      BBody.toStmt_wf L B b (d + 1) fz (d :: sc) hw.2 (by omega) fun i hi => ?_⟩
    by_cases h : i = d
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsc i (by omega))
  | .ite c t e, d, fz, sc, hw, hn, hsc => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.need] at hn
    exact ⟨BExp.toF_expWF L sc d (by omega) hsc c hw.1,
      BBody.toStmt_wf L B t d fz sc hw.2.1 (by omega) hsc,
      BBody.toStmt_wf L B e d fz sc hw.2.2 (by omega) hsc⟩
  | .forRange k b, d, fz, sc, hw, hn, hsc => by
    simp only [BBody.wf] at hw
    simp only [BBody.need] at hn
    have hsc' : ∀ i, i < d + 1 → i ∈ d :: sc := fun i hi => by
      by_cases h : i = d
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsc i (by omega))
    refine ⟨by omega, trivial, ⟨⟨by omega, List.mem_cons_self⟩, trivial⟩,
      BBody.toStmt_wf L B b (d + 1) (d :: fz) (d :: sc) hw (by omega) hsc', ?_⟩
    exact setStmt_wf L (d :: sc) (d + 1) d (incrE d) (by omega) hsc' (by omega)
      (by simp [incrE, BExp.wf])

theorem setStmt_allBound (B d v : Nat) (e : BExp) : AllBound B (setStmt d v e) :=
  ⟨trivial, trivial⟩

theorem BBody.toStmt_allBound (B : Nat) : ∀ (b : BBody) (d : Nat), AllBound B (b.toStmt B d)
  | .skip, _ => trivial
  | .tick, _ => trivial
  | .seq a b, d => ⟨BBody.toStmt_allBound B a d, BBody.toStmt_allBound B b d⟩
  | .set v e, d => setStmt_allBound B d v e
  | .letE _ b, d => BBody.toStmt_allBound B b (d + 1)
  | .ite _ t e, d => ⟨BBody.toStmt_allBound B t d, BBody.toStmt_allBound B e d⟩
  | .forRange _ b, d =>
    ⟨rfl, BBody.toStmt_allBound B b (d + 1), setStmt_allBound B (d + 1) d (incrE d)⟩

theorem setPan_compile {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) (v : Nat) (e : BExp)
    (hv : v < d) (he : e.wf d = true) :
    compile ctxt (setPan d v e) = (setStmt d v e).toCrep := by
  rw [setPan, compile_dec_B h e he,
    compile_assign_var h.push v d (by omega) (by omega) (by omega)]
  rfl

theorem BBody.compile_toPan (B : Nat) : ∀ (b : BBody) (d : Nat) (fz : List Nat) (ctxt : Context),
    CtxOK ctxt d → b.wf d fz = true → compile ctxt (b.toPan d) = (b.toStmt B d).toCrep
  | .skip, _, _, _, _, _ => by simp [BBody.toPan, BBody.toStmt, compile, Stmt.toCrep]
  | .tick, _, _, _, _, _ => by simp [BBody.toPan, BBody.toStmt, compile, Stmt.toCrep]
  | .seq a b, d, fz, ctxt, h, hw => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp [BBody.toPan, BBody.toStmt, compile, Stmt.toCrep,
      BBody.compile_toPan B a d fz ctxt h hw.1, BBody.compile_toPan B b d fz ctxt h hw.2]
  | .set v e, d, fz, ctxt, h, hw => by
    simp only [BBody.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact setPan_compile h v e hw.1 hw.2.2
  | .letE e b, d, fz, ctxt, h, hw => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    rw [BBody.toPan, compile_dec_B h e hw.1, BBody.compile_toPan B b (d + 1) fz _ h.push hw.2]
    rfl
  | .ite c t e, d, fz, ctxt, h, hw => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp [BBody.toPan, BBody.toStmt, compile, Stmt.toCrep, compileExp_B h c hw.1,
      BBody.compile_toPan B t d fz ctxt h hw.2.1, BBody.compile_toPan B e d fz ctxt h hw.2.2]
  | .forRange k b, d, fz, ctxt, h, hw => by
    simp only [BBody.wf] at hw
    have hc : (loopCond d k).wf (d + 1) = true := by simp [loopCond, BExp.wf]
    have hi : (incrE d).wf (d + 1) = true := by simp [incrE, BExp.wf]
    rw [BBody.toPan, compile_dec_B h _ (by simp [BExp.wf])]
    simp [BBody.toStmt, compile, Stmt.toCrep, compileExp_B h.push (loopCond d k) hc,
      BBody.compile_toPan B b (d + 1) (d :: fz) _ h.push hw,
      setPan_compile h.push d (incrE d) (by omega) hi]

/-! ### Bodies: the unrolled execution -/

theorem set_exec (L : Layout) (d v : Nat) (e : BExp) (env : List Word) (j : Word)
    (jr mem : List Word) (clock rv : Word) (hd : env.length = d) (hv : v < d)
    (he : e.wf d = true) :
    exec L (setStmt d v e) true (stOf (env ++ j :: jr) mem clock rv) =
      stOf (env.set v (e.eval env) ++ j :: jr) mem clock rv := by
  unfold setStmt
  rw [exec_dec_B, BExp.eval_append e d env (j :: jr) he hd, set_at _ _ _ _ _ hd, exec_seq',
    exec_assign_B, exec_skip', decOut_stOf]
  have h1 : (BExp.var d).eval (env ++ e.eval env :: jr) = e.eval env :=
    getD_at _ _ _ _ _ hd
  rw [h1, getD_at _ _ _ _ _ hd, set_lt _ _ _ _ (by omega),
    set_at _ _ _ _ _ (by simp [hd])]

theorem loopCond_eval (d k i : Nat) (env jr : List Word) (hd : env.length = d) (hk : k < 2 ^ 64)
    (hi : i ≤ k) :
    (loopCond d k).eval (env ++ BitVec.ofNat 64 i :: jr) = if i < k then 1 else 0 := by
  simp only [loopCond, BExp.eval, getD_at _ _ _ _ _ hd, wordCmp, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
  by_cases h : i < k <;> simp [h, PanZk.Pancake.boolWord]

theorem incrE_eval (d i : Nat) (r : List Word) (h : r.getD d 0 = BitVec.ofNat 64 i) :
    (incrE d).eval r = BitVec.ofNat 64 (i + 1) := by
  simp only [incrE, BExp.eval, binopW, h]
  simp [BitVec.ofNat_add]

/-- The unrolled loop of `forRange`: `m` live copies from counter `i`, then idle copies. -/
theorem loop_run (L : Layout) (k d : Nat) (hk : k < 2 ^ 64) (b : BBody) (bodyS : Stmt)
    (mem jr : List Word) (rv : Word)
    (hbody : ∀ (i : Nat) (env : List Word) (clock : Word), env.length = d → i < k →
      (b.run (env ++ [BitVec.ofNat 64 i])).2 ≤ clock.toNat →
      exec L bodyS true (stOf (env ++ BitVec.ofNat 64 i :: jr) mem clock rv) =
        stOf ((b.run (env ++ [BitVec.ofNat 64 i])).1.take d ++ BitVec.ofNat 64 (i + 1) :: jr) mem
          (subN clock (b.run (env ++ [BitVec.ofNat 64 i])).2) rv) :
    ∀ (m n i : Nat) (env : List Word) (clock : Word), i + m = k → m ≤ n → env.length = d →
      (forIter b.run d m i env).2 ≤ clock.toNat →
      loop L (loopCond d k).toF (exec L bodyS) n true
          (stOf (env ++ BitVec.ofNat 64 i :: jr) mem clock rv) =
        stOf ((forIter b.run d m i env).1 ++ BitVec.ofNat 64 k :: jr) mem
          (subN clock (forIter b.run d m i env).2) rv := by
  intro m
  induction m with
  | zero =>
    intro n i env clock hik _ hd _
    have hi : i = k := by omega
    subst hi
    have hcv := loopCond_eval d i i env jr hd hk (Nat.le_refl i)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcv
    have hc : ((loopCond d i).toF.eval L (stOf (env ++ BitVec.ofNat 64 i :: jr) mem clock rv).m).1
        = 0 := by
      rw [BExp.toF_eval]; exact hcv
    simp only [forIter, subN_zero]
    cases n with
    | zero =>
      rw [loop_zero L _ _ _ rfl]
      simp [stOf, BExp.toF_eval, hcv]
    | succ n =>
      rw [loop_succ_exit L _ _ (fun s => exec_disabled L _ s) n _ rfl hc]
      simp [guardSt, stOf, BExp.toF_eval]
  | succ m ihm =>
    intro n i env clock hik hmn hd hcl
    have hi : i < k := by omega
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [forIter] at hcl ⊢
    have hcv := loopCond_eval d k i env jr hd hk (by omega)
    simp only [hi, ↓reduceIte] at hcv
    have hne : ((loopCond d k).toF.eval L (stOf (env ++ BitVec.ofNat 64 i :: jr) mem clock rv).m).1
        ≠ 0 := by
      rw [BExp.toF_eval]
      show (loopCond d k).eval (env ++ BitVec.ofNat 64 i :: jr) ≠ 0
      rw [hcv]
      decide
    rw [loop_succ_live L _ _ n _ rfl hne]
    have hin : loopIn L (loopCond d k).toF (stOf (env ++ BitVec.ofNat 64 i :: jr) mem clock rv) =
        stOf (env ++ BitVec.ofNat 64 i :: jr) mem (subN clock 1) rv := by
      unfold loopIn stOf subN
      simp [BExp.toF_eval]
      exact ne_zero_of_pos' clock (by omega)
    rw [hin, hbody i env (subN clock 1) hd hi (by rw [toNat_subN _ _ (by omega)]; omega)]
    show loop L (loopCond d k).toF (exec L bodyS) n true (stOf _ mem _ rv) = _
    rw [ihm n (i + 1) _ _ (by omega) (by omega)
      (by simp only [List.length_take, BBody.run_length, List.length_append,
            List.length_singleton, hd]; omega)
      (by rw [subN_subN, toNat_subN _ _ (by omega)]; omega)]
    rw [subN_subN, subN_subN, Nat.add_assoc]

/-- **The compiled body runs as `BBody.run`.** -/
theorem BBody.exec_toStmt (L : Layout) (B : Nat) (hB : B < 2 ^ 64) (mem : List Word) (rv : Word)
    (b : BBody) :
    ∀ (d : Nat) (fz : List Nat) (env junk : List Word) (clock : Word),
      b.wf d fz = true → b.maxLoop ≤ B → env.length = d → b.need ≤ junk.length →
      (b.run env).2 ≤ clock.toNat →
      exec L (b.toStmt B d) true (stOf (env ++ junk) mem clock rv) =
        stOf ((b.run env).1 ++ junk) mem (subN clock (b.run env).2) rv := by
  induction b with
  | skip =>
    intro d fz env junk clock _ _ _ _ _
    simp only [BBody.toStmt, BBody.run, exec_skip', subN_zero]
  | tick =>
    intro d fz env junk clock _ _ _ _ hc
    simp only [BBody.run] at hc
    simp only [BBody.toStmt, BBody.run]
    exact exec_tick_B L _ _ _ _ hc
  | seq a b iha ihb =>
    intro d fz env junk clock hw hl hd hn hc
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.maxLoop] at hl
    simp only [BBody.need] at hn
    simp only [BBody.run] at hc ⊢
    simp only [BBody.toStmt, exec_seq']
    rw [iha d fz env junk clock hw.1 (by omega) hd (by omega) (by omega),
      ihb d fz _ junk _ hw.2 (by omega) (by rw [BBody.run_length, hd]) (by omega)
        (by rw [toNat_subN _ _ (by omega)]; omega),
      subN_subN]
  | set v e =>
    intro d fz env junk clock hw _ hd hn _
    simp only [BBody.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [BBody.need] at hn
    obtain ⟨j, jr, rfl⟩ := one_le_cases junk hn
    simp only [BBody.toStmt, BBody.run, subN_zero]
    exact set_exec L d v e env j jr mem clock rv hd hw.1 hw.2.2
  | letE e b ih =>
    intro d fz env junk clock hw hl hd hn hc
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.maxLoop] at hl
    simp only [BBody.need] at hn
    simp only [BBody.run] at hc ⊢
    obtain ⟨j, jr, rfl⟩ := one_le_cases junk (by omega)
    simp only [BBody.toStmt]
    rw [exec_dec_B, BExp.eval_append e d env _ hw.1 hd, set_at _ _ _ _ _ hd]
    have hassoc : env ++ e.eval env :: jr = (env ++ [e.eval env]) ++ jr := by simp
    rw [hassoc, ih (d + 1) fz (env ++ [e.eval env]) jr clock hw.2 hl (by simp [hd])
      (by simp only [List.length_cons] at hn; omega) hc, decOut_stOf, getD_at _ _ _ _ _ hd,
      set_take d _ jr j (by rw [BBody.run_length]; simp [hd]), hd]
  | ite c t e iht ihe =>
    intro d fz env junk clock hw hl hd hn hc
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.maxLoop] at hl
    simp only [BBody.need] at hn
    simp only [BBody.toStmt]
    rw [exec_ite_B, BExp.eval_append c d env junk hw.1 hd]
    simp only [BBody.run] at hc ⊢
    by_cases h : c.eval env = 0
    · simp only [h, ↓reduceIte] at hc ⊢
      exact ihe d fz env junk clock hw.2.2 (by omega) hd (by omega) hc
    · simp only [h, ↓reduceIte] at hc ⊢
      exact iht d fz env junk clock hw.2.1 (by omega) hd (by omega) hc
  | forRange k b ih =>
    intro d fz env junk clock hw hl hd hn hc
    simp only [BBody.wf] at hw
    simp only [BBody.maxLoop] at hl
    simp only [BBody.need] at hn
    simp only [BBody.run] at hc ⊢
    rw [hd] at hc ⊢
    obtain ⟨j, j1, jr, rfl⟩ := two_le_cases junk (by omega)
    simp only [BBody.toStmt]
    rw [exec_dec_B, set_at _ _ _ _ _ hd, exec_while']
    have hbody : ∀ (i : Nat) (env' : List Word) (clock' : Word), env'.length = d → i < k →
        (b.run (env' ++ [BitVec.ofNat 64 i])).2 ≤ clock'.toNat →
        exec L (.seq (b.toStmt B (d + 1)) (setStmt (d + 1) d (incrE d))) true
            (stOf (env' ++ BitVec.ofNat 64 i :: j1 :: jr) mem clock' rv) =
          stOf ((b.run (env' ++ [BitVec.ofNat 64 i])).1.take d ++
              BitVec.ofNat 64 (i + 1) :: j1 :: jr) mem
            (subN clock' (b.run (env' ++ [BitVec.ofNat 64 i])).2) rv := by
      intro i env' clock' hd' _ hc'
      have hlen : (b.run (env' ++ [BitVec.ofNat 64 i])).1.length = d + 1 := by
        rw [BBody.run_length]; simp [hd']
      have hctr : (b.run (env' ++ [BitVec.ofNat 64 i])).1.getD d 0 = BitVec.ofNat 64 i := by
        rw [BBody.run_frozen b (d + 1) (d :: fz) _ hw (by simp [hd']) d List.mem_cons_self
          (by omega)]
        exact getD_at env' _ _ [] d hd'
      have hassoc : env' ++ BitVec.ofNat 64 i :: j1 :: jr =
          (env' ++ [BitVec.ofNat 64 i]) ++ j1 :: jr := by simp
      rw [exec_seq', hassoc,
        ih (d + 1) (d :: fz) (env' ++ [BitVec.ofNat 64 i]) (j1 :: jr) clock' hw (by omega)
          (by simp [hd']) (by simp only [List.length_cons] at hn ⊢; omega) hc',
        set_exec L (d + 1) d (incrE d) _ j1 jr mem _ rv hlen (by omega)
          (by simp [incrE, BExp.wf]),
        incrE_eval d i _ hctr, set_last d _ _ hlen]
      simp
    have hrun := loop_run L k d (by omega) b _ mem (j1 :: jr) rv hbody k B 0 env clock (by omega)
      (by omega) hd hc
    have h0 : (BExp.const (BitVec.ofNat 64 0)).eval (env ++ j :: j1 :: jr) = BitVec.ofNat 64 0 :=
      rfl
    rw [h0, hrun, decOut_stOf, getD_at _ _ _ _ _ hd,
      set_at _ _ _ _ _ (forIter_length _ _ (BBody.run_length b) k 0 env hd)]

/-! ## Programs -/

/-- The shape of an operation: argument words, state cells, and the address of the first cell. -/
structure ProgSig where
  nargs : Nat
  ncells : Nat
  base : Word
  deriving Repr

/-- An operation: a tree of bindings, blocks and tests that ends in `reject` or `accept`. -/
inductive BushelProg where
  | letE (e : BExp) (k : BushelProg)
  | block (b : BBody) (k : BushelProg)
  | ite (c : BExp) (t e : BushelProg)
  /-- Refuse the operation; memory is left as it was. -/
  | reject
  /-- Commit the field slots to memory. -/
  | accept
  deriving Repr

/-- The field slots of an environment. -/
def cellsOf (sg : ProgSig) (env : List Word) : List Word :=
  (List.range sg.ncells).map fun j => env.getD (sg.nargs + j) 0

namespace BushelProg

/-- The committed cells (`none` on `reject`), the final environment, and the ticks taken. -/
def run (sg : ProgSig) : BushelProg → List Word → Option (List Word) × List Word × Nat
  | .letE e k, env =>
    let r := k.run sg (env ++ [e.eval env])
    (r.1, r.2.1.take env.length, r.2.2)
  | .block b k, env =>
    let r := b.run env
    let r' := k.run sg r.1
    (r'.1, r'.2.1, r.2 + r'.2.2)
  | .ite c t e, env => if c.eval env = 0 then e.run sg env else t.run sg env
  | .reject, env => (none, env, 0)
  | .accept, env => (some (cellsOf sg env), env, 0)

/-- Well-scoped at depth `d`; the argument slots and the accept flag are never assigned. -/
def wf (sg : ProgSig) : BushelProg → Nat → Bool
  | .letE e k, d => e.wf d && k.wf sg (d + 1)
  | .block b k, d => b.wf d ((sg.nargs + sg.ncells) :: List.range sg.nargs) && k.wf sg d
  | .ite c t e, d => c.wf d && (t.wf sg d && e.wf sg d)
  | .reject, _ => true
  | .accept, _ => true

def need : BushelProg → Nat
  | .letE _ k => k.need + 1
  | .block b k => max b.need k.need
  | .ite _ t e => max t.need e.need
  | .reject => 0
  | .accept => 0

def maxLoop : BushelProg → Nat
  | .letE _ k => k.maxLoop
  | .block b k => max b.maxLoop k.maxLoop
  | .ite _ t e => max t.maxLoop e.maxLoop
  | .reject => 0
  | .accept => 0

end BushelProg

/-- Store field slot `nargs + j` to cell `j`. -/
def storeCell (sg : ProgSig) (d j : Nat) : Stmt :=
  .dec d (BExp.const (cellAddr sg.base j)).toF
    (.dec (d + 1) (BExp.var (sg.nargs + j)).toF
      (.seq (.store (BExp.var d).toF (BExp.var (d + 1)).toF) .skip))

def commitStmt (sg : ProgSig) (d : Nat) : List Nat → Stmt
  | [] => .skip
  | j :: js => .seq (storeCell sg d j) (commitStmt sg d js)

def commitPan (sg : ProgSig) : List Nat → Pan.Prog
  | [] => .Skip
  | j :: js =>
    .Seq (.Store (.Const (cellAddr sg.base j)) (.Var .Local (vn (sg.nargs + j)))) (commitPan sg js)

namespace BushelProg

def toStmt (sg : ProgSig) (B : Nat) : BushelProg → Nat → Stmt
  | .letE e k, d => .dec d e.toF (k.toStmt sg B (d + 1))
  | .block b k, d => .seq (b.toStmt B d) (k.toStmt sg B d)
  | .ite c t e, d => .ite c.toF (t.toStmt sg B d) (e.toStmt sg B d)
  | .reject, _ => .skip
  | .accept, _ => .seq (.assign (sg.nargs + sg.ncells) (BExp.const 1).toF) .skip

def toPan (sg : ProgSig) : BushelProg → Nat → Pan.Prog
  | .letE e k, d => .Dec (vn d) .One e.toPan (k.toPan sg (d + 1))
  | .block b k, d => .Seq (b.toPan d) (k.toPan sg d)
  | .ite c t e, d => .If c.toPan (t.toPan sg d) (e.toPan sg d)
  | .reject, _ => .Skip
  | .accept, _ => .Assign .Local (vn (sg.nargs + sg.ncells)) (BExp.const 1).toPan

theorem run_length (sg : ProgSig) : ∀ (p : BushelProg) (env : List Word),
    (p.run sg env).2.1.length = env.length
  | .letE e k, env => by
    simp only [run, List.length_take, run_length sg k, List.length_append, List.length_singleton]
    omega
  | .block b k, env => by
    simp only [run]
    rw [run_length sg k, BBody.run_length]
  | .ite c t e, env => by
    simp only [run]
    split
    · exact run_length sg e env
    · exact run_length sg t env
  | .reject, _ => rfl
  | .accept, _ => rfl

/-- A program leaves its argument slots and the accept flag as they were. -/
theorem run_frozen (sg : ProgSig) : ∀ (p : BushelProg) (d : Nat) (env : List Word),
    p.wf sg d = true → env.length = d →
      ∀ v, v ∈ (sg.nargs + sg.ncells) :: List.range sg.nargs → v < d →
      (p.run sg env).2.1.getD v 0 = env.getD v 0
  | .letE e k, d, env, hw, hd, v, hv, hvd => by
    simp only [wf, Bool.and_eq_true] at hw
    simp only [run]
    rw [getD_take _ _ _ _ (by omega), run_frozen sg k (d + 1) _ hw.2 (by simp [hd]) v hv (by omega),
      getD_lt _ _ _ _ (by omega)]
  | .block b k, d, env, hw, hd, v, hv, hvd => by
    simp only [wf, Bool.and_eq_true] at hw
    simp only [run]
    rw [run_frozen sg k d _ hw.2 (by rw [BBody.run_length, hd]) v hv hvd,
      BBody.run_frozen b d _ env hw.1 hd v hv hvd]
  | .ite c t e, d, env, hw, hd, v, hv, hvd => by
    simp only [wf, Bool.and_eq_true] at hw
    simp only [run]
    split
    · exact run_frozen sg e d env hw.2.2 hd v hv hvd
    · exact run_frozen sg t d env hw.2.1 hd v hv hvd
  | .reject, _, _, _, _, _, _, _ => rfl
  | .accept, _, _, _, _, _, _, _ => rfl

/-- The slots a program assigns, on any path. -/
def sets : BushelProg → List Nat
  | .letE _ k => k.sets
  | .block b k => b.sets ++ k.sets
  | .ite _ t e => t.sets ++ e.sets
  | .reject => []
  | .accept => []

/-- A program leaves every slot it does not assign as it was. -/
theorem run_unset (sg : ProgSig) : ∀ (p : BushelProg) (env : List Word) (v : Nat), v ∉ p.sets →
    v < env.length → (p.run sg env).2.1.getD v 0 = env.getD v 0
  | .letE e k, env, v, hv, hvd => by
    simp only [sets] at hv
    simp only [run]
    rw [getD_take _ _ _ _ hvd,
      run_unset sg k _ v hv (by simp only [List.length_append, List.length_singleton]; omega),
      getD_lt _ _ _ _ hvd]
  | .block b k, env, v, hv, hvd => by
    simp only [sets, List.mem_append, not_or] at hv
    simp only [run]
    rw [run_unset sg k _ v hv.2 (by rw [BBody.run_length]; exact hvd),
      BBody.run_unset b env v hv.1 hvd]
  | .ite c t e, env, v, hv, hvd => by
    simp only [sets, List.mem_append, not_or] at hv
    simp only [run]
    split
    · exact run_unset sg e env v hv.2 hvd
    · exact run_unset sg t env v hv.1 hvd
  | .reject, _, _, _, _ => rfl
  | .accept, _, _, _, _ => rfl

end BushelProg

/-- **The cells an operation can write**: cell `j` is listed when some path of the program
assigns its field slot. The exit stores these cells and no others. -/
def writtenCells (sg : ProgSig) (p : BushelProg) : List Nat :=
  (List.range sg.ncells).filter fun j => p.sets.contains (sg.nargs + j)

theorem writtenCells_lt (sg : ProgSig) (p : BushelProg) :
    ∀ j ∈ writtenCells sg p, j < sg.ncells :=
  fun _ hj => List.mem_range.mp (List.mem_filter.mp hj).1

/-- A cell outside `writtenCells` has a field slot the program never assigns. -/
theorem not_mem_sets_of_not_written (sg : ProgSig) (p : BushelProg) (j : Nat) (hj : j < sg.ncells)
    (hn : j ∉ writtenCells sg p) : sg.nargs + j ∉ p.sets := by
  intro hm
  exact hn (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simpa using hm⟩)

/-! ### Programs: scoping, loop bounds and the panLang translation -/

theorem storeCell_wf (L : Layout) (sg : ProgSig) (sc : List Nat) (d j : Nat)
    (hd : d + 2 ≤ L.nvars) (hsc : ∀ i, i < d → i ∈ sc) (hj : sg.nargs + j < d) :
    (storeCell sg d j).WF L sc := by
  refine ⟨by omega, trivial, by omega, ⟨by omega, List.mem_cons_of_mem _ (hsc _ hj)⟩,
    ⟨⟨by omega, ?_⟩, by omega, List.mem_cons_self⟩, trivial⟩
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem commitStmt_wf (L : Layout) (sg : ProgSig) (sc : List Nat) (d : Nat)
    (hd : d + 2 ≤ L.nvars) (hsc : ∀ i, i < d → i ∈ sc) (hc : sg.nargs + sg.ncells ≤ d) :
    ∀ js : List Nat, (∀ j ∈ js, j < sg.ncells) → (commitStmt sg d js).WF L sc
  | [], _ => trivial
  | j :: js, h =>
    ⟨storeCell_wf L sg sc d j hd hsc (by have := h j List.mem_cons_self; omega),
      commitStmt_wf L sg sc d hd hsc hc js fun j' hj' => h j' (List.mem_cons_of_mem _ hj')⟩

theorem BushelProg.toStmt_wf (L : Layout) (sg : ProgSig) (B : Nat) :
    ∀ (p : BushelProg) (d : Nat) (sc : List Nat), p.wf sg d = true → d + p.need ≤ L.nvars →
      sg.nargs + sg.ncells < d → (∀ i, i < d → i ∈ sc) → (p.toStmt sg B d).WF L sc
  | .letE e k, d, sc, hw, hn, hc, hsc => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    refine ⟨by omega, BExp.toF_expWF L sc d (by omega) hsc e hw.1,
      BushelProg.toStmt_wf L sg B k (d + 1) (d :: sc) hw.2 (by omega) (by omega) fun i hi => ?_⟩
    by_cases h : i = d
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsc i (by omega))
  | .block b k, d, sc, hw, hn, hc, hsc => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    exact ⟨BBody.toStmt_wf L B b d _ sc hw.1 (by omega) hsc,
      BushelProg.toStmt_wf L sg B k d sc hw.2 (by omega) hc hsc⟩
  | .ite c t e, d, sc, hw, hn, hc, hsc => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    exact ⟨BExp.toF_expWF L sc d (by omega) hsc c hw.1,
      BushelProg.toStmt_wf L sg B t d sc hw.2.1 (by omega) hc hsc,
      BushelProg.toStmt_wf L sg B e d sc hw.2.2 (by omega) hc hsc⟩
  | .reject, _, _, _, _, _, _ => trivial
  | .accept, d, sc, _, hn, hc, hsc => ⟨⟨by omega, hsc _ hc, trivial⟩, trivial⟩

theorem commitStmt_allBound (sg : ProgSig) (B d : Nat) :
    ∀ js : List Nat, AllBound B (commitStmt sg d js)
  | [] => trivial
  | _ :: js => ⟨⟨trivial, trivial⟩, commitStmt_allBound sg B d js⟩

theorem BushelProg.toStmt_allBound (sg : ProgSig) (B : Nat) :
    ∀ (p : BushelProg) (d : Nat), AllBound B (p.toStmt sg B d)
  | .letE _ k, d => BushelProg.toStmt_allBound sg B k (d + 1)
  | .block b k, d => ⟨BBody.toStmt_allBound B b d, BushelProg.toStmt_allBound sg B k d⟩
  | .ite _ t e, d => ⟨BushelProg.toStmt_allBound sg B t d, BushelProg.toStmt_allBound sg B e d⟩
  | .reject, _ => trivial
  | .accept, _ => ⟨trivial, trivial⟩

theorem commitPan_compile (sg : ProgSig) {ctxt : Context} {d : Nat} (h : CtxOK ctxt d) :
    ∀ js : List Nat, (∀ j ∈ js, sg.nargs + j < d) →
      compile ctxt (commitPan sg js) = (commitStmt sg d js).toCrep
  | [], _ => by simp [commitPan, commitStmt, compile, Stmt.toCrep]
  | j :: js, hj => by
    have ih := commitPan_compile sg h js fun j' hj' => hj j' (List.mem_cons_of_mem _ hj')
    have hs := compile_store_cell h (cellAddr sg.base j) (sg.nargs + j) (hj j List.mem_cons_self)
    simp only [commitPan, commitStmt]
    rw [compile, hs, ih]
    rfl

theorem BushelProg.compile_toPan (sg : ProgSig) (B : Nat) :
    ∀ (p : BushelProg) (d : Nat) (ctxt : Context), CtxOK ctxt d → p.wf sg d = true →
      sg.nargs + sg.ncells < d → compile ctxt (p.toPan sg d) = (p.toStmt sg B d).toCrep
  | .letE e k, d, ctxt, h, hw, hc => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    rw [BushelProg.toPan, compile_dec_B h e hw.1,
      BushelProg.compile_toPan sg B k (d + 1) _ h.push hw.2 (by omega)]
    rfl
  | .block b k, d, ctxt, h, hw, hc => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    rw [BushelProg.toPan, compile, BBody.compile_toPan B b d _ ctxt h hw.1,
      BushelProg.compile_toPan sg B k d ctxt h hw.2 hc]
    rfl
  | .ite c t e, d, ctxt, h, hw, hc => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp [BushelProg.toPan, BushelProg.toStmt, compile, Stmt.toCrep, compileExp_B h c hw.1,
      BushelProg.compile_toPan sg B t d ctxt h hw.2.1 hc,
      BushelProg.compile_toPan sg B e d ctxt h hw.2.2 hc]
  | .reject, d, ctxt, h, _, _ => by
    rw [BushelProg.toPan, compile_skip]
    rfl
  | .accept, d, ctxt, h, _, hc => by
    rw [BushelProg.toPan, compile_assign_const h _ _ hc]
    rfl

/-! ### Programs: the unrolled execution -/

/-- Write `f j` to cell `j`, for the listed cells. -/
def setAll (f : Nat → Word) : List Nat → List Word → List Word
  | [], m => m
  | j :: js, m => setAll f js (m.set j (f j))

theorem setAll_length (f : Nat → Word) : ∀ (js : List Nat) (m : List Word),
    (setAll f js m).length = m.length
  | [], _ => rfl
  | j :: js, m => by rw [setAll, setAll_length f js, List.length_set]

theorem setAll_getD (f : Nat → Word) : ∀ (js : List Nat) (m : List Word) (i : Nat),
    i < m.length → (setAll f js m).getD i 0 = if i ∈ js then f i else m.getD i 0
  | [], _, _, _ => by simp [setAll]
  | j :: js, m, i, hi => by
    rw [setAll, setAll_getD f js _ i (by rw [List.length_set]; exact hi)]
    by_cases hij : i = j
    · subst hij
      rw [getD_set_self _ _ _ hi]
      simp
    · rw [getD_set_ne _ _ _ _ hij]
      simp [hij]

theorem setAll_range (f : Nat → Word) (n : Nat) (m : List Word) (h : m.length = n) :
    setAll f (List.range n) m = (List.range n).map f := by
  apply ext_getD (by simp [setAll_length, h])
  intro i hi
  have hi' : i < n := by simpa [setAll_length, h] using hi
  rw [setAll_getD f _ m i (by omega)]
  simp [List.getD_eq_getElem?_getD, hi']

/-- Writing only the listed cells gives every cell its value, when the cells not listed already
hold theirs. -/
theorem setAll_written (f : Nat → Word) (n : Nat) (js : List Nat) (m : List Word)
    (h : m.length = n) (hun : ∀ j, j < n → j ∉ js → m.getD j 0 = f j) :
    setAll f js m = (List.range n).map f := by
  apply ext_getD (by simp [setAll_length, h])
  intro i hi
  have hi' : i < n := by simpa [setAll_length, h] using hi
  rw [setAll_getD f _ m i (by omega)]
  by_cases hm : i ∈ js
  · simp [List.getD_eq_getElem?_getD, hi', hm]
  · simp only [hm, ↓reduceIte, hun i hi' hm]
    simp [List.getD_eq_getElem?_getD, hi']

theorem getD_append_add : ∀ (a b : List Word) (j : Nat),
    (a ++ b).getD (a.length + j) 0 = b.getD j 0
  | [], b, j => by simp
  | x :: a, b, j => by
    have e : (x :: a).length + j = (a.length + j) + 1 := by simp only [List.length_cons]; omega
    rw [e, List.cons_append, List.getD_cons_succ]
    exact getD_append_add a b j

theorem storeCell_exec (L : Layout) (sg : ProgSig) (hb : L.base = sg.base) (d j : Nat)
    (env : List Word) (j0 j1 : Word) (jr mem : List Word) (clock rv : Word)
    (hd : env.length = d) (hj : sg.nargs + j < d) (hlen : mem.length < 2 ^ 61)
    (hjm : j < mem.length) :
    exec L (storeCell sg d j) true (stOf (env ++ j0 :: j1 :: jr) mem clock rv) =
      stOf (env ++ j0 :: j1 :: jr) (mem.set j (env.getD (sg.nargs + j) 0)) clock rv := by
  unfold storeCell
  rw [exec_dec_B, exec_dec_B]
  have h0 : (BExp.const (cellAddr sg.base j)).eval (env ++ j0 :: j1 :: jr) = cellAddr sg.base j :=
    rfl
  rw [h0, set_at _ _ _ _ _ hd]
  have h1 : (BExp.var (sg.nargs + j)).eval (env ++ cellAddr sg.base j :: j1 :: jr) =
      env.getD (sg.nargs + j) 0 := getD_lt _ _ _ _ (by omega)
  rw [h1, set_at2 _ _ _ _ _ _ hd, exec_seq',
    exec_store_cell L d (d + 1) j _ mem clock rv (by rw [getD_at _ _ _ _ _ hd, hb]) hlen hjm,
    exec_skip', getD_at2 _ _ _ _ _ _ hd, decOut_stOf, decOut_stOf, getD_at2 _ _ _ _ _ _ hd,
    set_at2 _ _ _ _ _ _ hd, getD_at _ _ _ _ _ hd, set_at _ _ _ _ _ hd]

theorem commitStmt_exec (L : Layout) (sg : ProgSig) (hb : L.base = sg.base) (d : Nat)
    (env : List Word) (j0 j1 : Word) (jr : List Word) (clock rv : Word) (hd : env.length = d)
    (hc : sg.nargs + sg.ncells ≤ d) :
    ∀ (js : List Nat) (mem : List Word), mem.length = sg.ncells → sg.ncells < 2 ^ 61 →
      (∀ j ∈ js, j < sg.ncells) →
      exec L (commitStmt sg d js) true (stOf (env ++ j0 :: j1 :: jr) mem clock rv) =
        stOf (env ++ j0 :: j1 :: jr) (setAll (fun j => env.getD (sg.nargs + j) 0) js mem) clock rv
  | [], _, _, _, _ => rfl
  | j :: js, mem, hm, hn, hjs => by
    have hj := hjs j List.mem_cons_self
    rw [commitStmt, exec_seq',
      storeCell_exec L sg hb d j env j0 j1 jr mem clock rv hd (by omega) (by omega) (by omega),
      commitStmt_exec L sg hb d env j0 j1 jr clock rv hd hc js _
        (by rw [List.length_set]; exact hm) hn fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')]
    rfl

/-- Memory after a run: the committed cells, or the old memory. -/
def outMem (mem : List Word) : Option (List Word) → List Word
  | none => mem
  | some c => c

/-- The returned word of a run: `1` when accepted. -/
def accWord : Option (List Word) → Word
  | none => 0
  | some _ => 1

/-- The environment with the accept flag set, when the run accepted. -/
def markAcc (sg : ProgSig) : Option (List Word) → List Word → List Word
  | none, e => e
  | some _, e => e.set (sg.nargs + sg.ncells) 1

theorem markAcc_set_take (sg : ProgSig) (res : Option (List Word)) (d : Nat) (r jr : List Word)
    (j : Word) (hr : r.length = d + 1) :
    (markAcc sg res r ++ jr).set d j = markAcc sg res (r.take d) ++ j :: jr := by
  cases res with
  | none => exact set_take d r jr j hr
  | some c =>
    show ((r.set _ 1) ++ jr).set d j = (r.take d).set _ 1 ++ j :: jr
    rw [set_take d _ jr j (by simp [hr]), take_set']

/-- **The compiled program tree runs as `BushelProg.run`**: it leaves the final environment in
the slots, with the accept flag set exactly when the run accepted. -/
theorem BushelProg.exec_toStmt (L : Layout) (sg : ProgSig) (B : Nat) (hB : B < 2 ^ 64)
    (mem : List Word) (rv : Word) (p : BushelProg) :
    ∀ (d : Nat) (env junk : List Word) (clock : Word),
      p.wf sg d = true → p.maxLoop ≤ B → env.length = d → sg.nargs + sg.ncells < d →
      p.need ≤ junk.length → (p.run sg env).2.2 ≤ clock.toNat →
      exec L (p.toStmt sg B d) true (stOf (env ++ junk) mem clock rv) =
        stOf (markAcc sg (p.run sg env).1 (p.run sg env).2.1 ++ junk) mem
          (subN clock (p.run sg env).2.2) rv := by
  induction p with
  | letE e k ih =>
    intro d env junk clock hw hl hd hc hn hcl
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.maxLoop] at hl
    simp only [BushelProg.need] at hn
    simp only [BushelProg.run] at hcl ⊢
    obtain ⟨j, jr, rfl⟩ := one_le_cases junk (by omega)
    simp only [BushelProg.toStmt]
    rw [exec_dec_B, BExp.eval_append e d env _ hw.1 hd, set_at _ _ _ _ _ hd]
    have hassoc : env ++ e.eval env :: jr = (env ++ [e.eval env]) ++ jr := by simp
    rw [hassoc, ih (d + 1) (env ++ [e.eval env]) jr clock hw.2 hl (by simp [hd]) (by omega)
      (by simp only [List.length_cons] at hn; omega) hcl, decOut_stOf, getD_at _ _ _ _ _ hd,
      markAcc_set_take sg _ d _ jr j (by rw [BushelProg.run_length]; simp [hd]), hd]
  | block b k ih =>
    intro d env junk clock hw hl hd hc hn hcl
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.maxLoop] at hl
    simp only [BushelProg.need] at hn
    simp only [BushelProg.run] at hcl ⊢
    simp only [BushelProg.toStmt, exec_seq']
    rw [BBody.exec_toStmt L B hB mem rv b d _ env junk clock hw.1 (by omega) hd (by omega)
        (by omega),
      ih d _ junk _ hw.2 (by omega) (by rw [BBody.run_length, hd]) hc (by omega)
        (by rw [toNat_subN _ _ (by omega)]; omega),
      subN_subN]
  | ite c t e iht ihe =>
    intro d env junk clock hw hl hd hc hn hcl
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.maxLoop] at hl
    simp only [BushelProg.need] at hn
    simp only [BushelProg.toStmt]
    rw [exec_ite_B, BExp.eval_append c d env junk hw.1 hd]
    simp only [BushelProg.run] at hcl ⊢
    by_cases h : c.eval env = 0
    · simp only [h, ↓reduceIte] at hcl ⊢
      exact ihe d env junk clock hw.2.2 (by omega) hd hc (by omega) hcl
    · simp only [h, ↓reduceIte] at hcl ⊢
      exact iht d env junk clock hw.2.1 (by omega) hd hc (by omega) hcl
  | reject =>
    intro d env junk clock _ _ _ _ _ _
    simp only [BushelProg.toStmt, BushelProg.run, markAcc, subN_zero, exec_skip']
  | accept =>
    intro d env junk clock _ _ hd hc _ _
    simp only [BushelProg.toStmt, BushelProg.run, markAcc, subN_zero, exec_seq', exec_skip']
    rw [exec_assign_B, set_lt _ _ _ _ (by omega)]
    rfl

theorem cellsOf_take (sg : ProgSig) (r : List Word) (d : Nat) (h : sg.nargs + sg.ncells ≤ d) :
    cellsOf sg (r.take d) = cellsOf sg r :=
  List.map_congr_left fun j hj => getD_take _ _ _ _ (by have := List.mem_range.mp hj; omega)

/-- The committed cells are the field slots of the final environment. -/
theorem BushelProg.run_cells (sg : ProgSig) : ∀ (p : BushelProg) (env c : List Word),
    sg.nargs + sg.ncells ≤ env.length → (p.run sg env).1 = some c →
      c = cellsOf sg (p.run sg env).2.1
  | .letE e k, env, c, hl, h => by
    simp only [BushelProg.run] at h ⊢
    rw [cellsOf_take sg _ _ hl]
    exact BushelProg.run_cells sg k _ c (by simp; omega) h
  | .block b k, env, c, hl, h => by
    simp only [BushelProg.run] at h ⊢
    exact BushelProg.run_cells sg k _ c (by rw [BBody.run_length]; exact hl) h
  | .ite cnd t e, env, c, hl, h => by
    simp only [BushelProg.run] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact BushelProg.run_cells sg e env c hl h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact BushelProg.run_cells sg t env c hl h
  | .reject, _, _, _, h => by simp [BushelProg.run] at h
  | .accept, env, c, _, h => by
    simp only [BushelProg.run, Option.some.injEq] at h ⊢
    exact h.symm

/-! ## The single exit -/

/-- Declare the accept flag, run the tree, store the fields the program can write when the flag
is set, and return the flag. A field no path assigns still holds the word loaded from its cell,
so its cell is not stored. -/
def epilogue (sg : ProgSig) (B : Nat) (p : BushelProg) : Stmt :=
  .dec (sg.nargs + sg.ncells) (BExp.const 0).toF
    (.seq (p.toStmt sg B (sg.nargs + sg.ncells + 1))
      (.seq (.ite (BExp.var (sg.nargs + sg.ncells)).toF
          (commitStmt sg (sg.nargs + sg.ncells + 1) (writtenCells sg p)) .skip)
        (.ret (BExp.var (sg.nargs + sg.ncells)).toF)))

def epiloguePan (sg : ProgSig) (p : BushelProg) : Pan.Prog :=
  .Dec (vn (sg.nargs + sg.ncells)) .One (BExp.const 0).toPan
    (.Seq (p.toPan sg (sg.nargs + sg.ncells + 1))
      (.Seq (.If (BExp.var (sg.nargs + sg.ncells)).toPan
          (commitPan sg (writtenCells sg p)) .Skip)
        (.Return (BExp.var (sg.nargs + sg.ncells)).toPan)))

theorem epilogue_wf (L : Layout) (sg : ProgSig) (B : Nat) (p : BushelProg) (sc : List Nat)
    (hw : p.wf sg (sg.nargs + sg.ncells + 1) = true)
    (hn : sg.nargs + sg.ncells + 1 + max p.need 2 ≤ L.nvars)
    (hsc : ∀ i, i < sg.nargs + sg.ncells → i ∈ sc) : (epilogue sg B p).WF L sc := by
  have hsc' : ∀ i, i < sg.nargs + sg.ncells + 1 → i ∈ (sg.nargs + sg.ncells) :: sc := fun i hi => by
    by_cases h : i = sg.nargs + sg.ncells
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsc i (by omega))
  have hv : expWF L ((sg.nargs + sg.ncells) :: sc) (BExp.var (sg.nargs + sg.ncells)).toF :=
    ⟨by omega, List.mem_cons_self⟩
  exact ⟨by omega, trivial,
    BushelProg.toStmt_wf L sg B p _ _ hw (by omega) (Nat.lt_succ_self _) hsc',
    ⟨hv, commitStmt_wf L sg _ _ (by omega) hsc' (by omega) _ (writtenCells_lt sg p),
      trivial⟩, hv⟩

theorem epilogue_allBound (sg : ProgSig) (B : Nat) (p : BushelProg) :
    AllBound B (epilogue sg B p) :=
  ⟨BushelProg.toStmt_allBound sg B p _, ⟨commitStmt_allBound sg B _ _, trivial⟩, trivial⟩

theorem epiloguePan_compile (sg : ProgSig) (B : Nat) (p : BushelProg) (ctxt : Context)
    (h : CtxOK ctxt (sg.nargs + sg.ncells)) (hw : p.wf sg (sg.nargs + sg.ncells + 1) = true) :
    compile ctxt (epiloguePan sg p) = (epilogue sg B p).toCrep := by
  have hv : (BExp.var (sg.nargs + sg.ncells)).wf (sg.nargs + sg.ncells + 1) = true := by
    simp [BExp.wf]
  rw [epiloguePan, compile_dec_B h _ rfl, compile_seq, compile_seq, compile_if_B h.push _ hv,
    compile_return_B h.push _ hv, compile_skip,
    BushelProg.compile_toPan sg B p _ _ h.push hw (Nat.lt_succ_self _),
    commitPan_compile sg h.push _ fun j hj => by have := writtenCells_lt sg p j hj; omega]
  rfl

/-- **The single exit computes `BushelProg.run`**: from the arguments and the fields in the
slots, each field slot holding the word of its cell, it returns the accept word, stores the
written fields so that memory holds every committed field, and restores the flag slot. -/
theorem epilogue_exec (L : Layout) (sg : ProgSig) (hb : L.base = sg.base) (B : Nat)
    (hB : B < 2 ^ 64) (p : BushelProg) (hw : p.wf sg (sg.nargs + sg.ncells + 1) = true)
    (hl : p.maxLoop ≤ B) (hnc : sg.ncells < 2 ^ 61) (env junk mem : List Word) (a0 clock rv : Word)
    (henv : env.length = sg.nargs + sg.ncells) (hm : mem.length = sg.ncells)
    (hem : ∀ j, j < sg.ncells → env.getD (sg.nargs + j) 0 = mem.getD j 0)
    (hjunk : max p.need 2 ≤ junk.length) (hcl : (p.run sg (env ++ [0])).2.2 ≤ clock.toNat) :
    exec L (epilogue sg B p) true (stOf (env ++ a0 :: junk) mem clock rv) =
      doneSt ((p.run sg (env ++ [0])).2.1.take (sg.nargs + sg.ncells) ++ a0 :: junk)
        (outMem mem (p.run sg (env ++ [0])).1) (subN clock (p.run sg (env ++ [0])).2.2)
        (accWord (p.run sg (env ++ [0])).1) := by
  obtain ⟨j0, j1, jr, rfl⟩ := two_le_cases junk (by omega)
  have hlen1 : (env ++ [(0 : Word)]).length = sg.nargs + sg.ncells + 1 := by simp [henv]
  have he1 : (p.run sg (env ++ [0])).2.1.length = sg.nargs + sg.ncells + 1 := by
    rw [BushelProg.run_length, hlen1]
  have hfz : (p.run sg (env ++ [0])).2.1.getD (sg.nargs + sg.ncells) 0 = 0 := by
    rw [BushelProg.run_frozen sg p _ (env ++ [0]) hw hlen1 _ List.mem_cons_self (by omega)]
    exact getD_at env 0 0 [] _ henv
  have h0 : (BExp.const 0).eval (env ++ a0 :: j0 :: j1 :: jr) = 0 := rfl
  have hassoc : env ++ (0 : Word) :: j0 :: j1 :: jr = (env ++ [0]) ++ j0 :: j1 :: jr := by simp
  unfold epilogue
  rw [exec_dec_B, h0, set_at _ _ _ _ _ henv, exec_seq', exec_seq', hassoc,
    BushelProg.exec_toStmt L sg B hB mem rv p _ (env ++ [0]) _ clock hw hl hlen1
      (Nat.lt_succ_self _) (by simp only [List.length_cons] at hjunk ⊢; omega) hcl,
    exec_ite_B]
  have hrc := BushelProg.run_cells sg p (env ++ [0])
  have hun : ∀ j, j < sg.ncells → j ∉ writtenCells sg p →
      mem.getD j 0 = (p.run sg (env ++ [0])).2.1.getD (sg.nargs + j) 0 := fun j hj hn => by
    rw [BushelProg.run_unset sg p (env ++ [0]) (sg.nargs + j)
      (not_mem_sets_of_not_written sg p j hj hn)
      (by rw [hlen1]; omega), getD_lt _ _ _ _ (by rw [henv]; omega), hem j hj]
  generalize p.run sg (env ++ [0]) = r at he1 hfz hrc hun ⊢
  obtain ⟨res, r1, t⟩ := r
  simp only at he1 hfz hrc hun ⊢
  cases res with
  | none =>
    have hv : (BExp.var (sg.nargs + sg.ncells)).eval (r1 ++ j0 :: j1 :: jr) = 0 :=
      (getD_lt _ _ _ _ (by omega)).trans hfz
    simp only [markAcc, outMem, accWord, hv, ↓reduceIte, exec_skip']
    rw [exec_ret_B, hv, decOut_doneSt, getD_at _ _ _ _ _ henv, set_take _ r1 _ a0 he1]
  | some c =>
    have hc := hrc c (by rw [hlen1]; omega) rfl
    have hlen2 : (r1.set (sg.nargs + sg.ncells) 1).length = sg.nargs + sg.ncells + 1 := by
      simp [he1]
    have hv : (BExp.var (sg.nargs + sg.ncells)).eval
        (r1.set (sg.nargs + sg.ncells) 1 ++ j0 :: j1 :: jr) = 1 := by
      show (r1.set (sg.nargs + sg.ncells) 1 ++ j0 :: j1 :: jr).getD (sg.nargs + sg.ncells) 0 = 1
      rw [getD_lt _ _ _ _ (by omega), getD_set_self _ _ _ (by omega)]
    have h10 : ¬ ((1 : Word) = 0) := by decide
    have hcells : (List.range sg.ncells).map
        (fun j => (r1.set (sg.nargs + sg.ncells) 1).getD (sg.nargs + j) 0) = c := by
      rw [hc]
      exact List.map_congr_left fun j hj =>
        getD_set_ne _ _ _ _ (by have := List.mem_range.mp hj; omega)
    simp only [markAcc, outMem, accWord, hv, h10, ↓reduceIte]
    rw [commitStmt_exec L sg hb _ _ j0 j1 jr _ rv hlen2 (by omega) _ mem hm hnc
        (writtenCells_lt sg p),
      exec_ret_B, hv,
      setAll_written _ _ _ _ hm (fun j hj hn => by
        show mem.getD j 0 = (r1.set (sg.nargs + sg.ncells) 1).getD (sg.nargs + j) 0
        rw [getD_set_ne _ _ _ _ (by omega)]
        exact hun j hj hn),
      hcells, decOut_doneSt, getD_at _ _ _ _ _ henv,
      set_take _ _ _ a0 hlen2, take_set', List.set_eq_of_length_le (by simp [he1])]

/-! ## The entry function -/

/-- Bind the field slots to the cells of memory, around `inner`. -/
def loadCells (sg : ProgSig) (inner : Stmt) : Nat → Nat → Stmt
  | _, 0 => inner
  | j, rem + 1 =>
    .dec (sg.nargs + j) (.load (.const (cellAddr sg.base j))) (loadCells sg inner (j + 1) rem)

def loadCellsPan (sg : ProgSig) (inner : Pan.Prog) : Nat → Nat → Pan.Prog
  | _, 0 => inner
  | j, rem + 1 =>
    .Dec (vn (sg.nargs + j)) .One (.Load .One (.Const (cellAddr sg.base j)))
      (loadCellsPan sg inner (j + 1) rem)

theorem loadCells_wf (L : Layout) (sg : ProgSig) (inner : Stmt) :
    ∀ (rem j : Nat) (sc : List Nat), sg.nargs + j + rem ≤ L.nvars →
      (∀ i, i < sg.nargs + j → i ∈ sc) →
      (∀ sc', (∀ i, i < sg.nargs + j + rem → i ∈ sc') → inner.WF L sc') →
      (loadCells sg inner j rem).WF L sc
  | 0, _, sc, _, hsc, hin => hin sc hsc
  | rem + 1, j, sc, hn, hsc, hin => by
    refine ⟨by omega, trivial, loadCells_wf L sg inner rem (j + 1) _ (by omega) (fun i hi => ?_)
      (fun sc' h => hin sc' fun i hi => h i (by omega))⟩
    by_cases h : i = sg.nargs + j
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsc i (by omega))

theorem loadCells_allBound (sg : ProgSig) (B : Nat) (inner : Stmt) (h : AllBound B inner) :
    ∀ (rem j : Nat), AllBound B (loadCells sg inner j rem)
  | 0, _ => h
  | rem + 1, j => loadCells_allBound sg B inner h rem (j + 1)

theorem loadCellsPan_compile (sg : ProgSig) (innerP : Pan.Prog) (innerS : Stmt) :
    ∀ (rem j : Nat) (ctxt : Context), CtxOK ctxt (sg.nargs + j) →
      (∀ ctxt', CtxOK ctxt' (sg.nargs + j + rem) → compile ctxt' innerP = innerS.toCrep) →
      compile ctxt (loadCellsPan sg innerP j rem) = (loadCells sg innerS j rem).toCrep
  | 0, _, ctxt, h, hin => hin ctxt h
  | rem + 1, j, ctxt, h, hin => by
    have he : compileExp ctxt (.Load .One (.Const (cellAddr sg.base j))) =
        ([Crep.Exp.Load (.Const (cellAddr sg.base j))], Pan.Shape.One) := by
      simp [compileExp, loadShape, Pan.sizeOfShape]
    rw [loadCellsPan, compile_dec_of h _ _ he,
      loadCellsPan_compile sg innerP innerS rem (j + 1) _ h.push fun ctxt' h' =>
        hin ctxt' (by have e : sg.nargs + j + (rem + 1) = sg.nargs + (j + 1) + rem := by omega
                      rw [e]; exact h')]
    rfl

theorem loadCells_exec (L : Layout) (sg : ProgSig) (hb : L.base = sg.base) (inner : Stmt)
    (args junk mem : List Word) (clock rv : Word) (hmem : mem.length = sg.ncells)
    (hn : sg.ncells < 2 ^ 61) (hargs : args.length = sg.nargs)
    (cs mem' : List Word) (clock' rv' : Word) (hcs : cs.length = sg.ncells)
    (hinner : exec L inner true (stOf (args ++ mem ++ junk) mem clock rv) =
      doneSt (args ++ cs ++ junk) mem' clock' rv') :
    ∀ (rem j : Nat) (tc : List Word), j + rem = sg.ncells → tc.length = rem →
      exec L (loadCells sg inner j rem) true
          (stOf (args ++ mem.take j ++ (tc ++ junk)) mem clock rv) =
        doneSt (args ++ cs.take j ++ (tc ++ junk)) mem' clock' rv'
  | 0, j, tc, hj, htc => by
    have hj' : j = sg.ncells := by omega
    subst hj'
    match tc, htc with
    | [], _ =>
      simp only [loadCells, List.take_of_length_le (Nat.le_of_eq hmem),
        List.take_of_length_le (Nat.le_of_eq hcs), List.nil_append]
      exact hinner
  | rem + 1, j, tc, hj, htc => by
    match tc, htc with
    | t :: tc', htc =>
      have hjm : j < mem.length := by omega
      have hjc : j < cs.length := by omega
      have hl1 : (args ++ mem.take j).length = sg.nargs + j := by
        simp [hargs, Nat.min_eq_left (Nat.le_of_lt hjm)]
      have hl2 : (args ++ cs.take j).length = sg.nargs + j := by
        simp [hargs, Nat.min_eq_left (Nat.le_of_lt hjc)]
      have hdec : decIn L (sg.nargs + j) (.load (.const (cellAddr sg.base j)))
          (stOf (args ++ mem.take j ++ (t :: tc' ++ junk)) mem clock rv) =
          stOf ((args ++ mem.take j ++ (t :: tc' ++ junk)).set (sg.nargs + j) (mem.getD j 0))
            mem clock rv := by
        simp [decIn, stOf, FExp.eval, ← hb, selLoad_cellAddr mem L.base j (by omega) hjm]
      rw [loadCells, exec_dec_run L _ _ _ _ rfl, hdec, List.cons_append,
        set_at _ _ _ _ _ hl1]
      have e1 : args ++ mem.take j ++ mem.getD j 0 :: (tc' ++ junk) =
          args ++ mem.take (j + 1) ++ (tc' ++ junk) := by
        rw [take_succ_getD mem j hjm]; simp
      rw [e1, loadCells_exec L sg hb inner args junk mem clock rv hmem hn hargs cs mem' clock' rv'
        hcs hinner rem (j + 1) tc' (by omega) (by simpa using htc), decOut_doneSt,
        getD_at _ _ _ _ _ hl1, take_succ_getD cs j hjc]
      have e2 : args ++ (cs.take j ++ [cs.getD j 0]) ++ (tc' ++ junk) =
          args ++ cs.take j ++ cs.getD j 0 :: (tc' ++ junk) := by simp
      rw [e2, set_at _ _ _ _ _ hl2]

theorem execEntry_stOf (L : Layout) (body : Stmt) (vars mem : List Word) (clock rv : Word)
    (h : 1 ≤ clock.toNat) (vars' mem' : List Word) (clock' rv' : Word)
    (hb : exec L body true (stOf vars mem (subN clock 1) rv) = doneSt vars' mem' clock' rv') :
    execEntry L body (stOf vars mem clock rv) = doneSt vars' mem' clock' rv' := by
  have e1 : stOf vars mem (subN clock 1) rv =
      ⟨⟨vars, mem, clock - 1, true && (clock != 0)⟩, false, rv, false, false⟩ := by
    unfold stOf subN
    rw [ne_zero_of_pos clock h]
    rfl
  show (fun s2 : St => ({ s2 with m := { s2.m with ok := s2.m.ok && s2.ret } } : St))
      (exec L body true ⟨⟨vars, mem, clock - 1, true && (clock != 0)⟩, false, rv, false, false⟩) = _
  rw [← e1, hb]
  rfl

theorem prefix_of_getD (a l : List Word) (h : a.length ≤ l.length)
    (hg : ∀ v, v < a.length → l.getD v 0 = a.getD v 0) : l = a ++ l.drop a.length := by
  have ht : l.take a.length = a := by
    apply ext_getD (by simp [Nat.min_eq_left h])
    intro i hi
    have hi' : i < a.length := by simpa [Nat.min_eq_left h] using hi
    rw [getD_take _ _ _ _ hi', hg i hi']
  have := (List.take_append_drop a.length l).symm
  rw [ht] at this
  exact this

/-- The procedure body of a program: load the fields, run the tree, exit once. -/
def entryBody (sg : ProgSig) (B : Nat) (p : BushelProg) : Stmt :=
  loadCells sg (epilogue sg B p) 0 sg.ncells

def entryPan (sg : ProgSig) (p : BushelProg) : Pan.Prog :=
  loadCellsPan sg (epiloguePan sg p) 0 sg.ncells

/-- **The entry function runs as `BushelProg.run`**: from the arguments and the cells it returns
the accept word, leaves the committed cells in memory, restores every slot, and takes one tick
for the call plus the ticks of the run. -/
theorem entryBody_exec (L : Layout) (sg : ProgSig) (hb : L.base = sg.base) (B : Nat)
    (hB : B < 2 ^ 64) (p : BushelProg) (hw : p.wf sg (sg.nargs + sg.ncells + 1) = true)
    (hl : p.maxLoop ≤ B) (hnc : sg.ncells < 2 ^ 61)
    (args cells tc junk : List Word) (a0 clock rv : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htc : tc.length = sg.ncells) (hjunk : max p.need 2 ≤ junk.length)
    (hcl : 1 + (p.run sg (args ++ cells ++ [0])).2.2 ≤ clock.toNat) :
    execEntry L (entryBody sg B p) (stOf (args ++ (tc ++ a0 :: junk)) cells clock rv) =
      doneSt (args ++ (tc ++ a0 :: junk)) (outMem cells (p.run sg (args ++ cells ++ [0])).1)
        (subN clock (1 + (p.run sg (args ++ cells ++ [0])).2.2))
        (accWord (p.run sg (args ++ cells ++ [0])).1) := by
  have hlen : (args ++ cells).length = sg.nargs + sg.ncells := by simp [hargs, hcells]
  have hlen1 : (args ++ cells ++ [(0 : Word)]).length = sg.nargs + sg.ncells + 1 := by
    simp only [List.length_append, List.length_singleton, hargs, hcells]
  have hfl := BushelProg.run_length sg p (args ++ cells ++ [0])
  have htl : ((p.run sg (args ++ cells ++ [0])).2.1.take (sg.nargs + sg.ncells)).length =
      sg.nargs + sg.ncells := by
    rw [List.length_take, hfl, hlen1]; omega
  have hpre := prefix_of_getD args ((p.run sg (args ++ cells ++ [0])).2.1.take (sg.nargs + sg.ncells))
    (by rw [htl]; omega) fun v hv => by
      rw [getD_take _ _ _ _ (by omega),
        BushelProg.run_frozen sg p _ (args ++ cells ++ [0]) hw hlen1 v
          (List.mem_cons_of_mem _ (List.mem_range.mpr (by omega))) (by omega),
        getD_lt _ _ _ _ (by rw [hlen]; omega), getD_lt _ _ _ _ hv]
  have hcs : (((p.run sg (args ++ cells ++ [0])).2.1.take (sg.nargs + sg.ncells)).drop
      args.length).length = sg.ncells := by
    rw [List.length_drop, htl]; omega
  have hinner := epilogue_exec L sg hb B hB p hw hl hnc (args ++ cells) junk cells a0
    (subN clock 1) rv hlen hcells (fun j _ => by rw [← hargs]; exact getD_append_add args cells j)
    hjunk (by rw [toNat_subN _ _ (by omega)]; omega)
  rw [subN_subN, hpre] at hinner
  have hmain := loadCells_exec L sg hb _ args (a0 :: junk) cells (subN clock 1) rv hcells hnc
    hargs _ _ _ _ hcs hinner sg.ncells 0 tc (by omega) htc
  simp only [List.take_zero, List.append_nil] at hmain
  exact execEntry_stOf L _ _ _ _ _ (by omega) _ _ _ _ hmain

/-! ## The panLang program -/

def paramsFrom : Nat → Nat → List Pan.Param
  | _, 0 => []
  | s, n + 1 => ⟨vn s, .One⟩ :: paramsFrom (s + 1) n

def idxFrom : Nat → Nat → List Nat
  | _, 0 => []
  | s, n + 1 => s :: idxFrom (s + 1) n

def varMapFrom : Nat → Nat → List (Name × (Pan.Shape × List Nat))
  | _, 0 => []
  | s, n + 1 => (vn s, (.One, [s])) :: varMapFrom (s + 1) n

theorem genList_eq_idxFrom : ∀ (n s : Nat), genList s n = idxFrom s n
  | 0, s => by simp [genList, idxFrom]
  | n + 1, s => by
    have ih := genList_eq_idxFrom n (s + 1)
    rw [idxFrom, ← ih]
    simp only [genList, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    exact List.map_congr_left fun x _ => by simp only [Function.comp]; omega

theorem genList_zero (n : Nat) : genList 0 n = List.range n := by
  simp [genList]

theorem foldl_paramsFrom : ∀ (n s acc : Nat),
    ((paramsFrom s n).map Pan.Param.shape).foldl
      (fun total shape => total + Pan.sizeOfShape shape) acc = acc + n
  | 0, _, _ => by simp [paramsFrom]
  | n + 1, s, acc => by
    simp only [paramsFrom, List.map_cons, List.foldl_cons, Pan.sizeOfShape]
    rw [foldl_paramsFrom n (s + 1) (acc + 1)]
    omega

theorem sizeOf_paramsFrom (n s : Nat) :
    Pan.sizeOfShape (.Comb ((paramsFrom s n).map Pan.Param.shape)) = n := by
  rw [Pan.sizeOfShape, foldl_paramsFrom]
  omega

theorem zip_paramsFrom : ∀ (n s : Nat),
    ((paramsFrom s n).map Pan.Param.name).zip (((paramsFrom s n).map Pan.Param.shape).zip
      (withShape ((paramsFrom s n).map Pan.Param.shape) (idxFrom s n))) = varMapFrom s n
  | 0, _ => by simp [paramsFrom, varMapFrom]
  | n + 1, s => by
    simp [paramsFrom, idxFrom, varMapFrom, withShape, Pan.sizeOfShape, zip_paramsFrom n (s + 1)]

theorem makeVarMap_paramsFrom (n : Nat) : makeVarMap (paramsFrom 0 n) = varMapFrom 0 n := by
  simp only [makeVarMap, sizeOf_paramsFrom, genList_eq_idxFrom, zip_paramsFrom]

theorem lookup_varMapFrom : ∀ (n s i : Nat), s ≤ i → i < s + n →
    PanZk.Pancake.lookup (vn i) (varMapFrom s n) = some (Pan.Shape.One, [i])
  | 0, _, _, _, h => by omega
  | n + 1, s, i, hs, hi => by
    simp only [varMapFrom, PanZk.Pancake.lookup, vn_beq]
    by_cases h : i = s
    · subst h; simp
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact lookup_varMapFrom n (s + 1) i (by omega) (by omega)

theorem ctxOK_entry (n : Nat) (hn : 1 ≤ n) (funcs : List (Name × List Pan.Param))
    (eids : List (Name × Word)) :
    CtxOK ⟨makeVarMap (paramsFrom 0 n), funcs, eids, n - 1⟩ n :=
  ⟨by show n - 1 + 1 = n; omega, fun i hi => by
    show PanZk.Pancake.lookup (vn i) (makeVarMap (paramsFrom 0 n)) = _
    rw [makeVarMap_paramsFrom]
    exact lookup_varMapFrom n 0 i (by omega) (by omega)⟩

/-- A program with a single function translates to its compiled body. -/
theorem panEntryParams_single (n : Name) (fn : Pan.Function) (B N : Nat) (body : Stmt)
    (hN : Pan.sizeOfShape (.Comb (fn.params.map Pan.Param.shape)) = N)
    (hbody : ∀ funcs eids,
      compile ⟨makeVarMap fn.params, funcs, eids, N - 1⟩ fn.body = body.toCrep)
    (hB : AllBound B body) :
    panEntryParams [(n, fn)] n B = some (genList 0 N, body) := by
  simp [panEntryParams, panEntryProgParams, compileToCrep, compileFunction, PanZk.Pancake.lookup,
    hN, hbody, Stmt.ofCrep_toCrep B body hB]

def mainName : Name := "main"

/-- The panLang program of an operation: one function `main` over the argument words. -/
def progCode (sg : ProgSig) (p : BushelProg) : List (Name × Pan.Function) :=
  [(mainName, ⟨paramsFrom 0 sg.nargs, entryPan sg p⟩)]

/-- The procedure body of an operation, with every loop unrolled `p.maxLoop` times. -/
def progBody (sg : ProgSig) (p : BushelProg) : Stmt := entryBody sg p.maxLoop p

/-- Argument slots, field slots, the accept flag, then the scratch slots of the tree and of the
exit. -/
def progLayout (sg : ProgSig) (p : BushelProg) : Layout :=
  ⟨sg.nargs + sg.ncells + 1 + max p.need 2, sg.ncells, sg.base⟩

/-- Scratch words of an operation beyond its arguments: the field slots, the accept flag, and
the scratch slots. -/
def progTmp (sg : ProgSig) (p : BushelProg) : Nat := sg.ncells + 1 + max p.need 2

/-- The decidable side conditions of the compiler. -/
def BushelProg.ok (sg : ProgSig) (p : BushelProg) : Bool :=
  decide (1 ≤ sg.nargs) && (decide (sg.ncells < 2 ^ 61) && (decide (p.maxLoop < 2 ^ 64) &&
    p.wf sg (sg.nargs + sg.ncells + 1)))

theorem BushelProg.ok_parts {sg : ProgSig} {p : BushelProg} (h : p.ok sg = true) :
    1 ≤ sg.nargs ∧ sg.ncells < 2 ^ 61 ∧ p.maxLoop < 2 ^ 64 ∧
      p.wf sg (sg.nargs + sg.ncells + 1) = true := by
  simpa only [BushelProg.ok, Bool.and_eq_true, decide_eq_true_eq] using h

/-- **The verified panLang translation of `progCode` is `progBody`.** -/
theorem progCode_entry (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true) :
    panEntryParams (progCode sg p) mainName p.maxLoop = some (List.range sg.nargs, progBody sg p) := by
  obtain ⟨hn, _, _, hw⟩ := BushelProg.ok_parts h
  have key := panEntryParams_single mainName ⟨paramsFrom 0 sg.nargs, entryPan sg p⟩ p.maxLoop
    sg.nargs (progBody sg p) (sizeOf_paramsFrom sg.nargs 0)
    (fun funcs eids =>
      loadCellsPan_compile sg _ _ sg.ncells 0 _ (ctxOK_entry sg.nargs hn funcs eids)
        fun ctxt' h' => epiloguePan_compile sg p.maxLoop p ctxt' h' hw)
    (loadCells_allBound sg _ _ (epilogue_allBound sg _ p) _ _)
  rw [genList_zero] at key
  exact key

/-- **`progBody` is well scoped** in the layout of the program, with the arguments in scope. -/
theorem progBody_wf (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true) :
    (progBody sg p).WF (progLayout sg p) (List.range sg.nargs) := by
  obtain ⟨_, _, _, hw⟩ := BushelProg.ok_parts h
  refine loadCells_wf _ sg _ sg.ncells 0 _ (by simp only [progLayout]; omega)
    (fun i hi => List.mem_range.mpr (by omega)) fun sc' hsc' => ?_
  exact epilogue_wf _ sg _ p sc' hw (by simp only [progLayout]; omega)
    (fun i hi => hsc' i (by omega))

/-- The machine state an operation starts from. -/
def progIn (args cells tmp : List Word) (clock : Word) : St := stOf (args ++ tmp) cells clock 0

/-- The environment an operation starts from: the arguments, the cells, and the accept flag. -/
def opEnv (args cells : List Word) : List Word := args ++ cells ++ [0]

/-- The machine state `BushelProg.run` prescribes. -/
def progOut (sg : ProgSig) (p : BushelProg) (args cells tmp : List Word) (clock : Word) : St :=
  doneSt (args ++ tmp) (outMem cells (p.run sg (opEnv args cells)).1)
    (subN clock (1 + (p.run sg (opEnv args cells)).2.2)) (accWord (p.run sg (opEnv args cells)).1)

/-- **`progBody` computes `BushelProg.run`**, for every program that passes `ok`. -/
theorem progBody_exec (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p)
    (hcl : 1 + (p.run sg (opEnv args cells)).2.2 ≤ clock.toNat) :
    execEntry (progLayout sg p) (progBody sg p) (progIn args cells tmp clock) =
      progOut sg p args cells tmp clock := by
  obtain ⟨_, hnc, hB, hw⟩ := BushelProg.ok_parts h
  unfold progTmp at htmp
  obtain ⟨a0, junk, hdrop⟩ := one_le_cases (tmp.drop sg.ncells) (by rw [List.length_drop]; omega)
  have hsplit : tmp = tmp.take sg.ncells ++ a0 :: junk := by
    rw [← hdrop]; exact (List.take_append_drop _ _).symm
  have hjl : junk.length = max p.need 2 := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at this
    omega
  unfold progIn progOut opEnv
  rw [hsplit]
  exact entryBody_exec (progLayout sg p) sg rfl p.maxLoop hB p hw (Nat.le_refl _) hnc args cells
    _ junk a0 clock 0 hargs hcells (by rw [List.length_take, htmp]; omega) (by omega) hcl

/-! ## The compiler and its soundness -/

/-- What `compileBushelProg` emits. -/
structure BushelArtifact where
  code : List (Name × Pan.Function)
  start : Name
  bound : Nat
  L : Layout
  body : Stmt
  circuit : WordCircuit
  wprog : ByteArray

/-- The word circuit of an operation: the circuit of `entryWordRegion`, the entry region with
every branch on a known condition resolved. The body loads each cell and stores each written
cell at a constant address, so a load is a copy from the cell's port into its field slot and a
store a copy back, where `entryRegion` tests the address against every cell. -/
def progCircuit (sg : ProgSig) (p : BushelProg) : WordCircuit :=
  compileWordRegion (entryWordRegion (progLayout sg p) (progBody sg p))

/-- **The compiler.** For a program that passes `ok`: its panLang source, its procedure body, its
word circuit and the `WPRG` v1 bytes of the circuit. -/
def compileBushelProg (sg : ProgSig) (p : BushelProg) : Option BushelArtifact :=
  if p.ok sg then
    some
      { code := progCode sg p
        start := mainName
        bound := p.maxLoop
        L := progLayout sg p
        body := progBody sg p
        circuit := progCircuit sg p
        wprog := encodeWordCircuitWprg (progCircuit sg p) }
  else none

theorem compileBushelProg_eq (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true) :
    compileBushelProg sg p = some
      { code := progCode sg p
        start := mainName
        bound := p.maxLoop
        L := progLayout sg p
        body := progBody sg p
        circuit := progCircuit sg p
        wprog := encodeWordCircuitWprg (progCircuit sg p) } := by
  simp [compileBushelProg, h]

theorem progBody_boundsWord (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true) :
    (progBody sg p).BoundsWord :=
  panEntryParams_boundsWord (progCode_entry sg p h) (BushelProg.ok_parts h).2.2.1

theorem progRegion_isWord (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true) :
    (entryRegion (progLayout sg p) (progBody sg p)).IsWord :=
  entryRegion_isWord_scope _ _ _ (progBody_wf sg p h) (progBody_boundsWord sg p h)

theorem progWordRegion_isWord (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true) :
    (entryWordRegion (progLayout sg p) (progBody sg p)).IsWord :=
  entryWordRegion_isWord_scope _ _ _ (progBody_wf sg p h) (progBody_boundsWord sg p h)

theorem progIn_shaped (sg : ProgSig) (p : BushelProg) (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p) :
    (progIn args cells tmp clock).m.Shaped (progLayout sg p) :=
  ⟨by simp [progIn, stOf, progLayout, progTmp, hargs, htmp]; omega,
    by simp [progIn, stOf, progLayout, hcells]⟩

theorem outMem_length (sg : ProgSig) (cells : List Word) (hcells : cells.length = sg.ncells)
    (r : Option (List Word)) (hr : ∀ c, r = some c → c.length = sg.ncells) :
    (outMem cells r).length = sg.ncells := by
  cases r with
  | none => exact hcells
  | some c => exact hr c rfl

theorem BushelProg.run_cells_length (sg : ProgSig) : ∀ (p : BushelProg) (env c : List Word),
    (p.run sg env).1 = some c → c.length = sg.ncells
  | .letE e k, env, c, h => by
    simp only [BushelProg.run] at h
    exact BushelProg.run_cells_length sg k _ c h
  | .block b k, env, c, h => by
    simp only [BushelProg.run] at h
    exact BushelProg.run_cells_length sg k _ c h
  | .ite cnd t e, env, c, h => by
    simp only [BushelProg.run] at h
    split at h
    · exact BushelProg.run_cells_length sg e env c h
    · exact BushelProg.run_cells_length sg t env c h
  | .reject, _, _, h => by simp [BushelProg.run] at h
  | .accept, env, c, h => by
    simp only [BushelProg.run, Option.some.injEq] at h
    subst h
    simp [cellsOf]

theorem progOut_shaped (sg : ProgSig) (p : BushelProg) (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p) :
    (progOut sg p args cells tmp clock).m.Shaped (progLayout sg p) :=
  ⟨by simp [progOut, doneSt, progLayout, progTmp, hargs, htmp]; omega,
    outMem_length sg cells hcells _ fun c hc => BushelProg.run_cells_length sg p _ c hc⟩

/-- The region of the compiled body maps the encoded start state to the encoded result. -/
theorem progRegion_eval (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p)
    (hcl : 1 + (p.run sg (opEnv args cells)).2.2 ≤ clock.toNat) :
    (entryRegion (progLayout sg p) (progBody sg p)).eval
        (encodeP (progLayout sg p) (progIn args cells tmp clock)) =
      encodeP (progLayout sg p) (progOut sg p args cells tmp clock) := by
  rw [entryRegion_eval_scope _ _ _ _ (progIn_shaped sg p args cells tmp clock hargs hcells htmp)
    (progBody_wf sg p h) (progBody_boundsWord sg p h),
    progBody_exec sg p h args cells tmp clock hargs hcells htmp hcl]

/-- **Circuit soundness, for every program.** A word trace that satisfies the compiled circuit
and carries the arguments, the cells and the clock on its input ports carries the result of
`BushelProg.run` on its output ports. -/
theorem compileBushelProg_wprg_sound (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p)
    (hcl : 1 + (p.run sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (progCircuit sg p).Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout sg p)),
      (w i.val).toNat = encodeP (progLayout sg p) (progIn args cells tmp clock) i) :
    ∀ j : Fin (nPortsP (progLayout sg p)),
      (w ((progCircuit sg p).outputOffset + j.val)).toNat =
        encodeP (progLayout sg p) (progOut sg p args cells tmp clock) j := by
  obtain ⟨_, hOut⟩ := word_region_eval _ (progWordRegion_isWord sg p h) w hsat
  intro j
  have hfun : (fun i : Fin (nPortsP (progLayout sg p)) => (w i.val).toNat) =
      encodeP (progLayout sg p) (progIn args cells tmp clock) := funext hin
  have hj := hOut j
  rw [hfun, entryWordRegion_eval_eq,
    progRegion_eval sg p h args cells tmp clock hargs hcells htmp hcl] at hj
  exact hj

/-- The returned word and the cell ports of a satisfying trace: the accept word and the cells of
`BushelProg.run`. -/
theorem compileBushelProg_wprg_ports (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p)
    (hcl : 1 + (p.run sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (progCircuit sg p).Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout sg p)),
      (w i.val).toNat = encodeP (progLayout sg p) (progIn args cells tmp clock) i) :
    w ((progCircuit sg p).outputOffset + (nPorts (progLayout sg p) + 1)) =
        accWord (p.run sg (opEnv args cells)).1 ∧
    ∀ k, k < sg.ncells →
      w ((progCircuit sg p).outputOffset + ((progLayout sg p).nvars + k)) =
        (outMem cells (p.run sg (opEnv args cells)).1).getD k 0 := by
  have hs := compileBushelProg_wprg_sound sg p h args cells tmp clock hargs hcells htmp hcl w hsat
    hin
  refine ⟨BitVec.eq_of_toNat_eq ?_, fun k hk => BitVec.eq_of_toNat_eq ?_⟩
  · have hj := hs ⟨nPorts (progLayout sg p) + 1, rvPort_lt _⟩
    rw [encodeP_rv] at hj
    exact hj
  · have hj := hs ⟨(progLayout sg p).nvars + k, memPort_lt _ k hk⟩
    rw [encodeP_mem _ _ k hk] at hj
    exact hj

/-- **`HOL4.panSem.evaluate` computes `BushelProg.run`, for every program.** In any HOL model of
the `panSem` evaluation equations, the entry call of `progCode` on the argument words, from a
state holding the cells, returns the accept word of the run, leaves its cells in memory, and
consumes one tick for the call plus the ticks of the run. The one hypothesis about the program
beyond `ok` is the row bound of its descriptor. -/
theorem compileBushelProg_panSem_sound (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (hcost : regionCost (entryRegion (progLayout sg p) (progBody sg p)) ≤ 2 ^ 24)
    (M : Model) (R : PanSemRep M) (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (args cells : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (hcl : 1 + (p.run sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (ps : PanState) (hready : PanReady (progCode sg p) ps)
    (hmem : ps.memaddrs = addrsFrom sg.base sg.ncells ∧
      ps.memory = memFrom sg.base cells ∧ ps.clock = clock.toNat)
    (hCodeSh : noShMemCode ps.code) (hWF : StateWF ps)
    (res : Option PanResult) (ps1 : PanState)
    (hhol : R.holEvaluate
        (R.pair (R.encProg (.Call none mainName (args.map .Const))) (R.encState ps)) =
      R.pair (R.encOptRes res) (R.encState ps1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word (accWord (p.run sg (opEnv args cells)).1)) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ accWord (p.run sg (opEnv args cells)).1 = 0)) ∧
      ps1.memaddrs = addrsFrom sg.base sg.ncells ∧
      ps1.memory = memFrom sg.base (outMem cells (p.run sg (opEnv args cells)).1) ∧
      ps1.clock = clock.toNat - (1 + (p.run sg (opEnv args cells)).2.2) := by
  let tmp : List Word := List.replicate (progTmp sg p) 0
  have htmp : tmp.length = progTmp sg p := List.length_replicate
  have hshIn := progIn_shaped sg p args cells tmp clock hargs hcells htmp
  have hshOut := progOut_shaped sg p args cells tmp clock hargs hcells htmp
  have hsat : Dsig.Ir.Sat (panDescriptor (progLayout sg p) (progBody sg p))
      (panStatement (progLayout sg p) (progBody sg p) (progIn args cells tmp clock)
        (progOut sg p args cells tmp clock))
      (regionWitness (entryRegion (progLayout sg p) (progBody sg p))
        (encodeP (progLayout sg p) (progIn args cells tmp clock))) := by
    have hc := compileRegion_complete (entryRegion (progLayout sg p) (progBody sg p))
      (progRegion_isWord sg p h) hcost (encodeP (progLayout sg p) (progIn args cells tmp clock))
      (encodeP_lt _ _)
    rw [progRegion_eval sg p h args cells tmp clock hargs hcells htmp hcl] at hc
    exact hc
  have hholds : HoldsParams (progLayout sg p) (List.range sg.nargs) args
      (progIn args cells tmp clock) ps := by
    refine ⟨⟨?_, hmem.2.1, hmem.2.2⟩, by simp [hargs], fun k hk => ?_⟩
    · show ps.memaddrs = addrsFrom sg.base cells.length
      rw [hcells, hmem.1]
    · have hk' : k < args.length := by rw [hargs]; simpa using hk
      show (args ++ tmp).getD (List.range sg.nargs)[k] 0 = args.getD k 0
      rw [List.getElem_range]
      exact getD_lt _ _ _ _ hk'
  obtain ⟨v, hv, hw, hma, hmm, hck⟩ := hol_panSem_params_sound M R hEqs hInj (progCode sg p)
    mainName p.maxLoop (List.range sg.nargs) (progBody sg p) (progCode_entry sg p h)
    (BushelProg.ok_parts h).2.2.1 (progLayout sg p) (progBody_wf sg p h) hcost args
    (progIn args cells tmp clock) (progOut sg p args cells tmp clock) hshIn rfl hshOut rfl _ hsat
    ps hready hholds hCodeSh hWF res ps1 hhol hres
  refine ⟨v, hv, hw, ?_, hmm, ?_⟩
  · rw [hma]
    exact congrArg (addrsFrom sg.base) hshOut.2
  · rw [hck]
    exact toNat_subN _ _ hcl

/-! ## The emitted bytes -/

/-- The size counters of a circuit fit 32 bits: `FitsU32`, given that its word indices do once
its word count does. For a concrete circuit this is seven numeric facts. -/
def CountsFit (c : WordCircuit) : Prop :=
  (c.numWords < 2 ^ 32 → ∀ lin ∈ c.allLins, ∀ t ∈ lin.terms, t.1 < 2 ^ 32) → c.FitsU32

theorem countsFit_of_counters (c : WordCircuit) (h : c.CountersFit) : CountsFit c :=
  fun hb => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, hb h.1⟩

/-- Decide the seven size counters of a compiled circuit from one number read off its region's
syntax, `a + r.wordCost + 4 * b < 2 ^ 32` (`compileWordRegion_countersFit`): the kernel
evaluates the region's cost and never compiles the circuit. -/
macro "bushel_counts" : tactic =>
  `(tactic| exact countsFit_of_counters _ (compileWordRegion_countersFit _ (by decide +kernel)))

/-- **The circuit of every program fits the `WPRG` format** once its counters do: the bound on
the word indices, the one clause of `FitsU32` that ranges over every term, comes from the
compiler. -/
theorem compileBushelProg_fitsU32 (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (hc : CountsFit (progCircuit sg p)) : (progCircuit sg p).FitsU32 :=
  hc fun hn lin hl t ht =>
    Nat.lt_trans (compileWordRegion_bounded _ (progWordRegion_isWord sg p h) lin hl t ht) hn

/-- The same for the circuit of any certified operation, hand-written or compiled. -/
theorem OpCert.fitsU32 {B : BushelSpec} {src : OpSource B} {body : Stmt} (cert : OpCert src body)
    (hc : CountsFit (opCircuit src body)) : (opCircuit src body).FitsU32 :=
  hc fun hn lin hl t ht =>
    Nat.lt_trans (compileWordRegion_bounded _ cert.wordIsWord lin hl t ht) hn

/-- **Soundness for the emitted bytes.** Any circuit decoded from the emitted `WPRG` bytes is the
compiled circuit, so its satisfying traces compute `BushelProg.run`. -/
theorem compileBushelProg_bytes_sound (sg : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (hc : CountsFit (progCircuit sg p)) (C : WordCircuit)
    (hdec : decodeWordCircuitWprg (encodeWordCircuitWprg (progCircuit sg p)) = .ok C)
    (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg p)
    (hcl : 1 + (p.run sg (opEnv args cells)).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : C.Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout sg p)),
      (w i.val).toNat = encodeP (progLayout sg p) (progIn args cells tmp clock) i) :
    ∀ j : Fin (nPortsP (progLayout sg p)),
      (w (C.outputOffset + j.val)).toNat =
        encodeP (progLayout sg p) (progOut sg p args cells tmp clock) j := by
  rw [decodeWordCircuitWprg_encode _ (compileBushelProg_fitsU32 sg p h hc)] at hdec
  cases hdec
  exact compileBushelProg_wprg_sound sg p h args cells tmp clock hargs hcells htmp hcl w hsat hin

/-! ### The size counters, bounded from the procedure statement

`Region.wordCost` adds up what the lowering of a region can emit. On a lowered pure statement it
is `stmtWordCost`, read off the statement itself; folding a branch on a known condition only
removes cost (`foldKnown_wordCost`). So the counters of an operation's circuit are bounded by one
number computed from its entry statement, without folding it or building its region: the kernel
evaluates this number for a class of fifty-five cells where compiling the circuit would not fit. -/

/-- `Region.wordCost` of a lowered expression. -/
def expWordCost {k : Nat} : PureExp k → Nat
  | .const _ => 3
  | .var _ => 0
  | .bin _ a b => 13 + expWordCost a + expWordCost b

/-- `Region.wordCost` of a lowered statement. -/
def stmtWordCost {k : Nat} : PureStmt k → Nat
  | .assign _ e => expWordCost e
  | .seq a b => stmtWordCost a + stmtWordCost b
  | .ite c t e => expWordCost c + stmtWordCost t + stmtWordCost e + 7 * (k + 1)
  | .rep n b => n * stmtWordCost b

theorem lowerExp_wordCost {k : Nat} : ∀ e : PureExp k, (lowerExp e).wordCost = expWordCost e
  | .const _ => rfl
  | .var _ => rfl
  | .bin _ a b => by
    simp only [lowerExp, Region.wordCost, expWordCost, lowerExp_wordCost a, lowerExp_wordCost b,
      dupR]
    omega

theorem lowerPan_wordCost {k : Nat} : ∀ st : PureStmt k,
    (lowerPanToRegion st).wordCost = stmtWordCost st
  | .assign _ e => by
    simp only [lowerPanToRegion, Region.wordCost, stmtWordCost, lowerExp_wordCost, dupR,
      Region.idR]
    omega
  | .seq a b => by
    simp only [lowerPanToRegion, Region.wordCost, stmtWordCost, lowerPan_wordCost a,
      lowerPan_wordCost b]
  | .ite c t e => by
    simp only [lowerPanToRegion, Region.wordCost, stmtWordCost, lowerExp_wordCost,
      lowerPan_wordCost t, lowerPan_wordCost e, dupR, Region.idR]
    omega
  | .rep n b => by
    simp only [lowerPanToRegion, Region.wordCost, stmtWordCost, lowerPan_wordCost b]

/-- Folding a branch on a known condition removes the condition, the other branch and the mux. -/
theorem foldKnown_wordCost {k : Nat} : ∀ (st : PureStmt k) (K : Known),
    stmtWordCost (foldKnown st K).1 ≤ stmtWordCost st
  | .assign _ _, _ => Nat.le_refl _
  | .seq a b, K => by
    simp only [foldKnown, stmtWordCost]
    exact Nat.add_le_add (foldKnown_wordCost a K) (foldKnown_wordCost b _)
  | .ite c t e, K => by
    cases hc : knownExp K c with
    | some n =>
      have ht := foldKnown_wordCost t K
      have he := foldKnown_wordCost e K
      by_cases hn : n = 0
      · have hf : foldKnown (.ite c t e) K = foldKnown e K := by
          simp only [foldKnown, hc, hn, ↓reduceIte]
        rw [hf]
        simp only [stmtWordCost]
        omega
      · have hf : foldKnown (.ite c t e) K = foldKnown t K := by
          simp only [foldKnown, hc, hn, ↓reduceIte]
        rw [hf]
        simp only [stmtWordCost]
        omega
    | none =>
      have hf : foldKnown (.ite c t e) K =
          (.ite c (foldKnown t K).1 (foldKnown e K).1,
            Known.meet (foldKnown t K).2 (foldKnown e K).2) := by
        simp only [foldKnown, hc]
      rw [hf]
      simp only [stmtWordCost]
      have := foldKnown_wordCost t K
      have := foldKnown_wordCost e K
      omega
  | .rep _ _, _ => Nat.le_refl _

theorem zeros_wordCost : ∀ n : Nat, (zeros n).wordCost = 3 * n
  | 0 => rfl
  | n + 1 => by
    simp only [zeros, Region.wordCost, zeros_wordCost n]
    omega

theorem entryWordRegion_wordCost_le (L : Layout) (body : Stmt) :
    (entryWordRegion L body).wordCost ≤ 3 * body.bodyK + stmtWordCost (entryStmt L body) := by
  simp only [entryWordRegion, wrapP, Region.wordCost, Region.idR, zeros_wordCost,
    lowerPan_wordCost]
  have := foldKnown_wordCost (entryStmt L body)
    (Array.replicate (nPorts L + (4 + body.bodyK)) none)
  omega

/-- The number every size counter of an operation's circuit is at most, read off its entry
statement (`compileWordRegion_countersFit`, `entryWordRegion_wordCost_le`) without compiling
the circuit. -/
def progWordCost (sg : ProgSig) (p : BushelProg) : Nat :=
  nPortsP (progLayout sg p) +
    (3 * (progBody sg p).bodyK + stmtWordCost (entryStmt (progLayout sg p) (progBody sg p))) +
    4 * nPortsP (progLayout sg p)

/-- **An operation's circuit has counters that fit 32 bits once `progWordCost` does.** -/
theorem progCircuit_countsFit (sg : ProgSig) (p : BushelProg) (h : progWordCost sg p < 2 ^ 32) :
    CountsFit (progCircuit sg p) :=
  countsFit_of_counters _ (compileWordRegion_countersFit _
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left
      (entryWordRegion_wordCost_le _ _) _) _) h))

#assert_std_axioms progCode_entry
#assert_std_axioms progBody_exec
#assert_std_axioms compileBushelProg_wprg_sound
#assert_std_axioms compileBushelProg_panSem_sound
#assert_std_axioms compileBushelProg_bytes_sound
#assert_std_axioms progCircuit_countsFit

end PanZk.Bushel
