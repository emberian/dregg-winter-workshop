-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.Rvsdg
import Dsig.Compiler.WRegionOpt

/-! # `Dsig.Compiler.RvsdgWRegion`: structured regions over 64-bit words to `WRegion`

`toWRegion T r` lowers an `RvsdgRegion` whose values are words. `toWRegion_eval`: on every input the
result returns the outputs of `evalRegion (wordEnv T) r` and leaves the same store, as RAM. It never
traps, as `evalRegion` does not: a table read past the end gives 0.

* A conditional with several arms becomes a chain of two-armed ones, one comparison per arm.
* A tail-controlled loop becomes a counted one that carries its continue flag and stops changing once
  the flag is 0.
* `coprocCall` ids name the word operations a ring lacks (`WordPrim`): division, comparisons, shifts.

`none` for an unknown id, a wrong number of operands, a conditional without arms, and regions whose
argument or result counts do not match their use. -/

namespace Dsig.Compiler

open Dsig.Piop
open Dsig.Compiler.WRegion

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## Words as a ring -/

instance : LawfulCommRing Word64 where
  zero := 0#64
  one := 1#64
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)
  add_assoc := BitVec.add_assoc
  add_comm := BitVec.add_comm
  zero_add := BitVec.zero_add
  add_zero := BitVec.add_zero
  add_left_neg := BitVec.add_left_neg
  sub_eq_add_neg := BitVec.sub_eq_add_neg
  mul_assoc := BitVec.mul_assoc
  mul_comm := BitVec.mul_comm
  one_mul := BitVec.one_mul
  mul_one := BitVec.mul_one
  left_distrib := fun _ _ _ => BitVec.mul_add
  right_distrib := fun _ _ _ => BitVec.add_mul

theorem natToRing_word : ∀ n : Nat, (natToRing n : Word64) = BitVec.ofNat 64 n
  | 0 => rfl
  | n + 1 => by
    show 1#64 + natToRing n = _
    rw [natToRing_word n, ← BitVec.ofNat_add, Nat.add_comm]

namespace WordRvsdg

/-- The word operations that are not ring operations. -/
inductive WordPrim where
  | bin (op : WBinOp)
  | cmp (op : WCmpOp)
  | shift (op : WShiftOp) (k : Fin 64)
  deriving DecidableEq, Repr

def WordPrim.code : WordPrim → Nat
  | .bin op => op.ctorIdx
  | .cmp op => 8 + op.ctorIdx
  | .shift op k => 18 + 64 * op.ctorIdx + k.val

def WordPrim.ofCode? (n : Nat) : Option WordPrim :=
  if n < 8 then [WBinOp.add, .sub, .mul, .udiv, .urem, .and, .or, .xor][n]?.map .bin
  else if n < 18 then [WCmpOp.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge][n - 8]?.map .cmp
  else [WShiftOp.lsl, .lsr, .asr][(n - 18) / 64]?.map fun op => .shift op ⟨(n - 18) % 64, Nat.mod_lt _ (by decide)⟩

theorem WordPrim.ofCode?_code (p : WordPrim) : WordPrim.ofCode? p.code = some p := by
  cases p with
  | bin op => cases op <;> rfl
  | cmp op => cases op <;> rfl
  | shift op k =>
    revert k
    cases op <;> decide

/-- The value of an operation, 0 on the wrong number of operands. -/
def WordPrim.eval : WordPrim → List Word64 → Word64
  | .bin op, [a, b] => op.eval a b
  | .cmp op, [a, b] => if op.eval a b then 1#64 else 0#64
  | .shift op k, [a] => op.eval a k.val
  | _, _ => 0#64

/-- Entry `i` of table `tid`, 0 past the end. -/
def tableAt (T : List (List Word64)) (tid : Nat) (i : Word64) : Word64 := (T.getD tid []).getD i.toNat 0#64

/-- Words as selectors and addresses, the tables `T`, and the operations of `WordPrim`. -/
def wordEnv (T : List (List Word64)) : RvsdgEnv Word64 where
  lutLookup := tableAt T
  coprocEval id args := ((WordPrim.ofCode? id).map (·.eval args)).getD 0#64
  valToIndex := BitVec.toNat

/-! ## The lowering -/

/-- Append a node; its first result. -/
def put (b : Array WNode) (n : WNode) : Array WNode × WPort := (b.push n, .out b.size 0)

/-- The port of a value. `ps` are those of the values so far, and `n` the number of arguments. -/
def portW (n : Nat) (b : Array WNode) (ps : Array WPort) : PortRef Word64 → Array WNode × WPort
  | .input i => if i < n then (b, .inp i) else put b (.const64 0#64)
  | .node i => match ps[i]? with
    | some p => (b, p)
    | none => put b (.const64 0#64)
  | .const v => put b (.const64 v)
  | .erased => put b (.const64 0#64)

def portsW (n : Nat) (ps : Array WPort) : Array WNode → List (PortRef Word64) → Array WNode × List WPort
  | b, [] => (b, [])
  | b, p :: rest =>
    let r := portW n b ps p
    let q := portsW n ps r.1 rest
    (q.1, r.2 :: q.2)

def bin2 (n : Nat) (b : Array WNode) (ps : Array WPort) (f : WPort → WPort → WNode) (x y : PortRef Word64) :
    Array WNode × WPort :=
  let r := portW n b ps x
  let q := portW n r.1 ps y
  put q.1 (f r.2 q.2)

def opW (T : List (List Word64)) (n : Nat) (b : Array WNode) (ps : Array WPort) :
    RvsdgOp Word64 → Option (Array WNode × WPort)
  | .const v => some (put b (.const64 v))
  | .add x y => some (bin2 n b ps (.binOp .add) x y)
  | .sub x y => some (bin2 n b ps (.binOp .sub) x y)
  | .mul x y => some (bin2 n b ps (.binOp .mul) x y)
  | .scale c x => some (bin2 n b ps (.binOp .mul) (.const c) x)
  | .eqZero x => some (bin2 n b ps (.cmpOp .eq) x (.const 0#64))
  | .bitAnd x y => some (bin2 n b ps (.binOp .and) x y)
  | .bitXor x y => some (bin2 n b ps (.binOp .xor) x y)
  | .lutQuery tid x =>
    if tid < T.length then
      if (T.getD tid []).length < 2 ^ 64 then
      let r := portW n b ps x
      let l := put r.1 (.const64 (BitVec.ofNat 64 (T.getD tid []).length))
      let c := put l.1 (.cmpOp .ult r.2 l.2)
      some (put c.1 (.shoutRead tid c.2 r.2))
      else none
    else some (put b (.const64 0#64))
  | .coprocCall id args =>
    match WordPrim.ofCode? id, args with
    | some (.bin op), [x, y] => some (bin2 n b ps (.binOp op) x y)
    | some (.cmp op), [x, y] => some (bin2 n b ps (.cmpOp op) x y)
    | some (.shift op k), [x] =>
      let r := portW n b ps x
      some (put r.1 (.shiftConst op r.2 k.val))
    | _, _ => none
  | .stateRead _ a => some (bin2 n b ps .ramLoad (.const 1#64) a)
  | .stateWrite _ a v =>
    let r := portW n b ps a
    let q := portW n r.1 ps v
    let l := put q.1 (.const64 1#64)
    some (l.1.push (.ramStore l.2 r.2 q.2), q.2)

/-- The results at `idxs` of the node `g`, which has `m`; past the end a word 0. -/
def pickOuts (g m : Nat) : Array WNode → Array WPort → List Nat → Array WNode × Array WPort
  | b, ps, [] => (b, ps)
  | b, ps, j :: js =>
    if j < m then pickOuts g m b (ps.push (.out g j)) js
    else let r := put b (.const64 0#64); pickOuts g m r.1 (ps.push r.2) js

def sorts (n : Nat) : List WRegSort := List.replicate n .word64
def inps (n : Nat) : List WPort := (List.range n).map .inp

/-- `sel` picks between the arm at `k`, taken when `sel` is `k`, and the later ones. Both take `n` arguments,
then `sel`. -/
def armChain (n m k : Nat) (here later : WRegion) : WRegion :=
  let test : List WNode := if k = 0 then [] else [.const64 (BitVec.ofNat 64 k), .cmpOp .ne (.inp n) (.out 0 0)]
  let p : WPort := if k = 0 then .inp n else .out 1 0
  .mk (sorts (n + 1)) (test ++ [.gamma p (inps (n + 1)) later here]) ((List.range m).map (.out test.length))

/-- One round of a loop on `n` variables: `body`, giving the flag and then the variables, while the last input,
the flag, is not 0. -/
def roundW (n : Nat) (body : WRegion) : WRegion :=
  .mk (sorts (n + 1)) [.gamma (.inp n) (inps (n + 1)) body
    (.mk (sorts (n + 1)) [.const64 0#64] (.out 0 0 :: inps n))]
    ((List.range n).map (fun i => .out 0 (i + 1)) ++ [.out 0 0])

mutual
/-- The region with `extra` further inputs it does not read. -/
def regW (T : List (List Word64)) (extra : Nat) : RvsdgRegion Word64 → Option WRegion
  | .mk n _ ns outs _ =>
    (nodesW T n ns #[] #[]).map fun r =>
      let q := portsW n r.2 r.1 outs
      .mk (sorts (n + extra)) q.1.toList q.2

def nodesW (T : List (List Word64)) (n : Nat) : List (RvsdgNode Word64) → Array WNode → Array WPort →
    Option (Array WNode × Array WPort)
  | [], b, ps => some (b, ps)
  | nd :: ns, b, ps => (nodeW T n nd b ps).bind fun r => nodesW T n ns r.1 r.2

def nodeW (T : List (List Word64)) (n : Nat) : RvsdgNode Word64 → Array WNode → Array WPort →
    Option (Array WNode × Array WPort)
  | .simple op _, b, ps => (opW T n b ps op).map fun r => (r.1, ps.push r.2)
  | .gamma p args _ arms idxs _, b, ps =>
    let m := (arms.head?.map (·.outputs.length)).getD 0
    (armsW T args.length m 0 arms).map fun g =>
      let r := portW n b ps p
      let q := portsW n ps r.1 args
      pickOuts q.1.size m (q.1.push (.theta 1 (q.2 ++ [r.2]) g)) ps idxs
  | .theta args _ k body idxs _, b, ps =>
    let v := args.length
    if body.numInputs = v ∧ body.outputs.length = v + 1 then
      (regW T 1 body).map fun g =>
        let q := portsW n ps b args
        let l := put q.1 (.const64 1#64)
        pickOuts l.1.size v (l.1.push (.theta k (q.2 ++ [l.2]) (roundW v g))) ps idxs
    else none

/-- The arms from index `k` on, on `n` arguments and then the selector. -/
def armsW (T : List (List Word64)) (n m k : Nat) : List (RvsdgRegion Word64) → Option WRegion
  | [] => none
  | [a] => if a.numInputs = n ∧ a.outputs.length = m then regW T 1 a else none
  | a :: a' :: as =>
    if a.numInputs = n ∧ a.outputs.length = m ∧ k < 2 ^ 64 then
      (regW T 1 a).bind fun here => (armsW T n m (k + 1) (a' :: as)).map (armChain n m k here)
    else none
end

def toWRegion (T : List (List Word64)) (r : RvsdgRegion Word64) : Option WRegion := regW T 0 r

/-! ## Runs of node lists -/

/-- RAM holds the store and the tables are `T`. -/
def Rel (T : List (List Word64)) (st : LinStore Word64) (w : WExecState) : Prop :=
  w.tables = T ∧ ∀ a : Word64, w.ram a = readLinStore st a.toNat

/-- The nodes `b` on `ins` from state `w0` give the values `vs` and leave `w`. -/
structure At (ins : List WVal) (w0 : WExecState) (b : Array WNode) (vs : List (List WVal)) (w : WExecState) : Prop where
  run : evalWNodes b.toList ins [] w0 true = some (vs, w)
  len : vs.length = b.size

variable {T : List (List Word64)} {ins : List WVal} {w0 w w' : WExecState} {b : Array WNode} {vs : List (List WVal)}

theorem At.start (ins : List WVal) (w : WExecState) : At ins w #[] [] w := ⟨rfl, rfl⟩

theorem At.push (h : At ins w0 b vs w) {n : WNode} {o : List WVal} (hn : evalWNode n ins vs w true = some (o, w')) :
    At ins w0 (b.push n) (vs ++ [o]) w' where
  run := by
    rw [Array.toList_push, Opt.evalWNodes_append, h.run]
    simp only [Option.bind_some, evalWNodes, hn]
  len := by simp [h.len]

/-- Values may be added at the end. -/
def Grow (vs vs' : List (List WVal)) : Prop := ∃ t, vs' = vs ++ t

theorem Grow.refl (vs : List (List WVal)) : Grow vs vs := ⟨[], (List.append_nil _).symm⟩
theorem Grow.trans {a b c : List (List WVal)} (h : Grow a b) (k : Grow b c) : Grow a c := by
  obtain ⟨t, rfl⟩ := h; obtain ⟨u, rfl⟩ := k
  exact ⟨t ++ u, List.append_assoc _ _ _⟩
theorem Grow.push (vs : List (List WVal)) (o : List WVal) : Grow vs (vs ++ [o]) := ⟨_, rfl⟩

theorem Grow.get {vs vs' : List (List WVal)} (h : Grow vs vs') {p : WPort} {v : WVal}
    (hp : getWVal ins vs p = some v) : getWVal ins vs' p = some v := by
  obtain ⟨t, rfl⟩ := h
  induction t generalizing vs with
  | nil => simpa using hp
  | cons o t ih =>
    have := ih (Opt.getWVal_append o hp)
    rwa [List.append_assoc] at this

/-- `ps` are the ports of the values `nv`. -/
def Ports (ins : List WVal) (vs : List (List WVal)) (ps : Array WPort) (nv : List Word64) : Prop :=
  ps.size = nv.length ∧ ∀ (i : Nat) (p : WPort), ps[i]? = some p → ∃ v : Word64, nv[i]? = some v ∧ getWVal ins vs p = some (.w64 v)

theorem Ports.grow {ps : Array WPort} {nv : List Word64} {vs' : List (List WVal)} (h : Ports ins vs ps nv)
    (hg : Grow vs vs') : Ports ins vs' ps nv :=
  ⟨h.1, fun i p hp => let ⟨v, h1, h2⟩ := h.2 i p hp; ⟨v, h1, hg.get h2⟩⟩

theorem Ports.push {ps : Array WPort} {nv : List Word64} (h : Ports ins vs ps nv) {p : WPort} {v : Word64}
    (hp : getWVal ins vs p = some (.w64 v)) : Ports ins vs (ps.push p) (nv ++ [v]) := by
  refine ⟨by simp [h.1], fun i q hq => ?_⟩
  rw [Array.getElem?_push] at hq
  split at hq
  · rename_i hi
    cases hq
    exact ⟨v, by rw [hi, h.1]; simp, hp⟩
  · obtain ⟨u, h1, h2⟩ := h.2 i q hq
    exact ⟨u, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩

/-- `put` of a node that gives one value. -/
theorem put_spec (h : At ins w0 b vs w) {n : WNode} {v : Word64} (hn : evalWNode n ins vs w true = some ([.w64 v], w')) :
    ∃ vs', At ins w0 (put b n).1 vs' w' ∧ Grow vs vs' ∧ getWVal ins vs' (put b n).2 = some (.w64 v) :=
  ⟨_, h.push hn, Grow.push _ _, by
    show getWVal ins _ (.out b.size 0) = _
    rw [← h.len, Opt.getWVal_new]; rfl⟩

theorem const_spec (h : At ins w0 b vs w) (c : Word64) :
    ∃ vs', At ins w0 (put b (.const64 c)).1 vs' w ∧ Grow vs vs' ∧ getWVal ins vs' (put b (.const64 c)).2 = some (.w64 c) :=
  put_spec h (by simp only [evalWNode])

theorem cmp_spec (h : At ins w0 b vs w) (op : WCmpOp) {p q : WPort} {x y : Word64} (hp : getWVal ins vs p = some (.w64 x))
    (hq : getWVal ins vs q = some (.w64 y)) :
    ∃ vs', At ins w0 (put b (.cmpOp op p q)).1 vs' w ∧ Grow vs vs' ∧
      getWVal ins vs' (put b (.cmpOp op p q)).2 = some (.w64 (if op.eval x y then 1#64 else 0#64)) :=
  put_spec h (by simp only [evalWNode, hp, hq, WVal.asWord64]; rfl)

theorem shift_spec (h : At ins w0 b vs w) (op : WShiftOp) {k : Nat} (hk : k < 64) {p : WPort} {x : Word64}
    (hp : getWVal ins vs p = some (.w64 x)) :
    ∃ vs', At ins w0 (put b (.shiftConst op p k)).1 vs' w ∧ Grow vs vs' ∧
      getWVal ins vs' (put b (.shiftConst op p k)).2 = some (.w64 (op.eval x k)) :=
  put_spec h (by simp only [evalWNode, hp, WVal.asWord64, hk, ↓reduceIte])

/-- A read with a live flag that is 0 past the end of the table. -/
theorem read_spec {st : LinStore Word64} (h : At ins w0 b vs w) (hr : Rel T st w) {tid : Nat} (ht : tid < T.length)
    {p q : WPort} {c : Bool} {x : Word64} (hc : c = decide (x.toNat < (T.getD tid []).length))
    (hp : getWVal ins vs p = some (.w64 (if c then 1#64 else 0#64))) (hq : getWVal ins vs q = some (.w64 x)) :
    ∃ vs' w', At ins w0 (put b (.shoutRead tid p q)).1 vs' w' ∧ Grow vs vs' ∧ Rel T st w' ∧
      getWVal ins vs' (put b (.shoutRead tid p q)).2 = some (.w64 (tableAt T tid x)) := by
  have hT : T[tid]? = some (T.getD tid []) := by simp [ht]
  cases c with
  | true =>
    have hl : x.toNat < (T.getD tid []).length := of_decide_eq_true hc.symm
    have h1 : (T.getD tid [])[x.toNat]? = some (tableAt T tid x) := by
      rw [tableAt, List.getD_eq_getElem?_getD (l := T.getD tid []), List.getElem?_eq_getElem hl]; rfl
    obtain ⟨v, a, g, e⟩ := put_spec (n := .shoutRead tid p q) h (v := tableAt T tid x)
      (w' := { w with shoutTrace := w.shoutTrace ++ [⟨tid, true, x, tableAt T tid x⟩] })
      (by
        have hp : getWVal ins vs p = some (.w64 1#64) := hp
        simp only [evalWNode, hp, hq, hr.1, hT, WVal.asWord64, h1]; rfl)
    exact ⟨v, _, a, g, hr, e⟩
  | false =>
    have hl : ¬ x.toNat < (T.getD tid []).length := of_decide_eq_false hc.symm
    have h1 : tableAt T tid x = 0#64 := by
      rw [tableAt, List.getD_eq_getElem?_getD (l := T.getD tid []), List.getElem?_eq_none (Nat.le_of_not_lt hl)]; rfl
    obtain ⟨v, a, g, e⟩ := put_spec (n := .shoutRead tid p q) h (v := tableAt T tid x)
      (w' := { w with shoutTrace := w.shoutTrace ++ [⟨tid, false, x, 0#64⟩] })
      (by
        have hp : getWVal ins vs p = some (.w64 0#64) := hp
        simp only [evalWNode, hp, hq, h1]; rfl)
    exact ⟨v, _, a, g, hr, e⟩

/-- The arguments, then words the region does not read. -/
def Args (n : Nat) (ins : List WVal) (iv : List Word64) : Prop :=
  iv.length = n ∧ ∀ i, i < n → ins[i]? = (iv[i]?).map .w64

theorem portW_spec {n : Nat} {iv nv : List Word64} {ps : Array WPort} (ha : Args n ins iv) (h : At ins w0 b vs w)
    (hp : Ports ins vs ps nv) (p : PortRef Word64) :
    ∃ vs', At ins w0 (portW n b ps p).1 vs' w ∧ Grow vs vs' ∧
      getWVal ins vs' (portW n b ps p).2 = some (.w64 (evalPortRef iv nv p)) := by
  cases p with
  | input i =>
    simp only [portW]
    split
    · rename_i hi
      refine ⟨vs, h, Grow.refl _, ?_⟩
      have : iv[i]? = some (iv[i]'(by rw [ha.1]; exact hi)) := List.getElem?_eq_getElem _
      simp only [getWVal, evalPortRef, ha.2 i hi, this, Option.map_some, Option.getD_some]
    · rename_i hi
      have : iv[i]? = none := List.getElem?_eq_none (by rw [ha.1]; omega)
      simp only [evalPortRef, this]
      exact const_spec h _
  | node i =>
    simp only [portW]
    split
    · rename_i q hq
      obtain ⟨v, h1, h2⟩ := hp.2 i q hq
      exact ⟨vs, h, Grow.refl _, by simp only [evalPortRef, h1, Option.getD_some]; exact h2⟩
    · rename_i hq
      have : nv[i]? = none := List.getElem?_eq_none (by rw [← hp.1]; exact Array.getElem?_eq_none_iff.mp hq)
      simp only [evalPortRef, this]
      exact const_spec h _
  | const v => exact const_spec h v
  | erased => exact const_spec h _

theorem portsW_spec {n : Nat} {iv nv : List Word64} {ps : Array WPort} (ha : Args n ins iv) :
    ∀ (l : List (PortRef Word64)) {b : Array WNode} {vs : List (List WVal)} (_ : At ins w0 b vs w) (_ : Ports ins vs ps nv),
      ∃ vs', At ins w0 (portsW n ps b l).1 vs' w ∧ Grow vs vs' ∧
        (portsW n ps b l).2.mapM (getWVal ins vs') = some ((l.map (evalPortRef iv nv)).map .w64)
  | [], b, vs, h, _ => ⟨vs, h, Grow.refl _, rfl⟩
  | p :: l, b, vs, h, hp => by
    obtain ⟨v1, a1, g1, e1⟩ := portW_spec ha h hp p
    obtain ⟨v2, a2, g2, e2⟩ := portsW_spec ha l a1 (hp.grow g1)
    refine ⟨v2, a2, g1.trans g2, ?_⟩
    simp only [portsW, List.mapM_cons, g2.get e1, e2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons]

theorem bin2_spec {n : Nat} {iv nv : List Word64} {ps : Array WPort} (ha : Args n ins iv) (h : At ins w0 b vs w)
    (hp : Ports ins vs ps nv) (f : WPort → WPort → WNode) (x y : PortRef Word64) {z : Word64}
    (hf : ∀ vs' p q, getWVal ins vs' p = some (.w64 (evalPortRef iv nv x)) →
      getWVal ins vs' q = some (.w64 (evalPortRef iv nv y)) → evalWNode (f p q) ins vs' w true = some ([.w64 z], w')) :
    ∃ vs', At ins w0 (bin2 n b ps f x y).1 vs' w' ∧ Grow vs vs' ∧
      getWVal ins vs' (bin2 n b ps f x y).2 = some (.w64 z) := by
  obtain ⟨v1, a1, g1, e1⟩ := portW_spec ha h hp x
  obtain ⟨v2, a2, g2, e2⟩ := portW_spec ha a1 (hp.grow g1) y
  obtain ⟨v3, a3, g3, e3⟩ := put_spec a2 (hf v2 _ _ (g2.get e1) e2)
  exact ⟨v3, a3, (g1.trans g2).trans g3, e3⟩

theorem read_write (st : LinStore Word64) (a b : Nat) (v : Word64) :
    readLinStore (writeLinStore st a v) b = if b = a then v else readLinStore st b := by
  unfold readLinStore writeLinStore
  by_cases h : b = a
  · subst h; simp
  · have h1 : (a == b) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    rw [List.find?_cons, h1, ite_eq_right h]
    congr 1
    induction st with
    | nil => rfl
    | cons p st ih =>
      by_cases hp : p.1 = b
      · simp [hp, h]
      · by_cases hq : p.1 = a <;> simp_all

theorem opW_spec {n : Nat} {iv nv : List Word64} {ps : Array WPort} {st : LinStore Word64} (ha : Args n ins iv)
    (h : At ins w0 b vs w) (hp : Ports ins vs ps nv) (hr : Rel T st w) (op : RvsdgOp Word64)
    {r : Array WNode × WPort} (hop : opW T n b ps op = some r) :
    ∃ vs' w', At ins w0 r.1 vs' w' ∧ Grow vs vs' ∧ Rel T (evalSimpleOp (wordEnv T) iv nv st op).2 w' ∧
      getWVal ins vs' r.2 = some (.w64 (evalSimpleOp (wordEnv T) iv nv st op).1) := by
  have B : ∀ (f : WPort → WPort → WNode) (x y : PortRef Word64) (z : Word64),
      (∀ vs' p q, getWVal ins vs' p = some (.w64 (evalPortRef iv nv x)) →
        getWVal ins vs' q = some (.w64 (evalPortRef iv nv y)) → evalWNode (f p q) ins vs' w true = some ([.w64 z], w)) →
      ∃ vs' w', At ins w0 (bin2 n b ps f x y).1 vs' w' ∧ Grow vs vs' ∧ Rel T st w' ∧
        getWVal ins vs' (bin2 n b ps f x y).2 = some (.w64 z) := fun f x y z hf => by
    obtain ⟨v1, a1, g1, e1⟩ := bin2_spec ha h hp f x y hf
    exact ⟨v1, w, a1, g1, hr, e1⟩
  cases op with
  | const v => cases hop; obtain ⟨v1, a1, g1, e1⟩ := const_spec h v; exact ⟨v1, w, a1, g1, hr, e1⟩
  | add x y => cases hop; exact B _ x y _ fun vs' p q h1 h2 => by simp only [evalWNode, h1, h2]; rfl
  | sub x y => cases hop; exact B _ x y _ fun vs' p q h1 h2 => by simp only [evalWNode, h1, h2]; rfl
  | mul x y => cases hop; exact B _ x y _ fun vs' p q h1 h2 => by simp only [evalWNode, h1, h2]; rfl
  | scale c x => cases hop; exact B _ (.const c) x _ fun vs' p q h1 h2 => by simp only [evalWNode, h1, h2]; rfl
  | eqZero x =>
    cases hop
    refine B _ x (.const 0#64) _ fun vs' p q h1 h2 => ?_
    simp only [evalWNode, h1, h2, evalPortRef, WVal.asWord64, WCmpOp.eval, evalSimpleOp, beq_iff_eq]; rfl
  | bitAnd x y =>
    cases hop
    refine B _ x y _ fun vs' p q h1 h2 => ?_
    simp only [evalWNode, h1, h2, WVal.asWord64, WBinOp.eval, evalSimpleOp, wordEnv, natToRing_word]
    refine congrArg (fun z => some ([WVal.w64 z], w)) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, ← Nat.mod_eq_of_lt ((evalPortRef iv nv x &&& evalPortRef iv nv y).isLt), BitVec.toNat_and]; rfl
  | bitXor x y =>
    cases hop
    refine B _ x y _ fun vs' p q h1 h2 => ?_
    simp only [evalWNode, h1, h2, WVal.asWord64, WBinOp.eval, evalSimpleOp, wordEnv, natToRing_word]
    refine congrArg (fun z => some ([WVal.w64 z], w)) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, ← Nat.mod_eq_of_lt ((evalPortRef iv nv x ^^^ evalPortRef iv nv y).isLt), BitVec.toNat_xor]; rfl
  | lutQuery tid x =>
    simp only [opW] at hop
    split at hop
    · rename_i ht
      split at hop
      · rename_i hlen
        cases hop
        obtain ⟨v1, a1, g1, e1⟩ := portW_spec ha h hp x
        obtain ⟨v2, a2, g2, e2⟩ := const_spec a1 (BitVec.ofNat 64 (T.getD tid []).length)
        obtain ⟨v3, a3, g3, e3⟩ := cmp_spec a2 .ult (g2.get e1) e2
        obtain ⟨v4, w4, a4, g4, r4, e4⟩ := read_spec a3 hr ht (x := evalPortRef iv nv x)
          (by rw [WCmpOp.eval, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]) e3 (g3.get (g2.get e1))
        exact ⟨v4, w4, a4, ((g1.trans g2).trans g3).trans g4, r4, e4⟩
      · cases hop
    · rename_i ht
      cases hop
      obtain ⟨v1, a1, g1, e1⟩ := const_spec h 0#64
      refine ⟨v1, w, a1, g1, hr, ?_⟩
      rw [e1]
      simp [evalSimpleOp, wordEnv, tableAt, List.getElem?_eq_none (Nat.le_of_not_lt ht)]
  | coprocCall id args =>
    simp only [opW] at hop
    split at hop
    · rename_i op x y he
      cases hop
      exact B _ x y _ fun vs' p q h1 h2 => by
        simp only [evalWNode, h1, h2, WVal.asWord64, evalSimpleOp, wordEnv, he]; rfl
    · rename_i op x y he
      cases hop
      exact B _ x y _ fun vs' p q h1 h2 => by
        simp only [evalWNode, h1, h2, WVal.asWord64, evalSimpleOp, wordEnv, he]; rfl
    · rename_i op k x he
      cases hop
      obtain ⟨v1, a1, g1, e1⟩ := portW_spec ha h hp x
      obtain ⟨v2, a2, g2, e2⟩ := shift_spec a1 op k.isLt e1
      refine ⟨v2, w, a2, g1.trans g2, hr, e2.trans ?_⟩
      simp only [evalSimpleOp, wordEnv, he]; rfl
    · cases hop
  | stateRead t a =>
    cases hop
    obtain ⟨v1, a1, g1, e1⟩ := bin2_spec ha h hp .ramLoad (.const 1#64) a (z := w.ram (evalPortRef iv nv a))
      (w' := { w with ramTrace := w.ramTrace ++ [⟨false, true, evalPortRef iv nv a, w.ram (evalPortRef iv nv a)⟩] })
      fun vs' p q h1 h2 => by simp only [evalWNode, h1, h2, evalPortRef]; rfl
    exact ⟨v1, _, a1, g1, hr, e1.trans (by rw [hr.2]; rfl)⟩
  | stateWrite t a v =>
    cases hop
    obtain ⟨v1, a1, g1, e1⟩ := portW_spec ha h hp a
    obtain ⟨v2, a2, g2, e2⟩ := portW_spec ha a1 (hp.grow g1) v
    obtain ⟨v3, a3, g3, e3⟩ := const_spec a2 1#64
    refine ⟨_, { w with
        ram := fun x => if x = evalPortRef iv nv a then evalPortRef iv nv v else w.ram x
        ramTrace := w.ramTrace ++ [⟨true, true, evalPortRef iv nv a, evalPortRef iv nv v⟩] },
      a3.push (o := []) ?_, ((g1.trans g2).trans g3).trans (Grow.push _ _), ⟨hr.1, fun x => ?_⟩, ?_⟩
    · simp only [evalWNode, e3, g3.get (g2.get e1), g3.get e2]; rfl
    · show _ = readLinStore (writeLinStore _ _ _) _
      rw [read_write]
      by_cases hx : x = evalPortRef iv nv a
      · subst hx; simp [wordEnv]
      · have : x.toNat ≠ (evalPortRef iv nv a).toNat := fun e => hx (BitVec.eq_of_toNat_eq e)
        simp [hx, wordEnv, this, hr.2]
    · exact (Grow.push _ _).get (g3.get e2)

/-- `os` are the first `m` results of node `g`. -/
theorem pickOuts_spec {g m : Nat} {os ex : List Word64} {st : LinStore Word64} (hr : Rel T st w) (hm : os.length = m) :
    ∀ (js : List Nat) {b : Array WNode} {ps : Array WPort} {vs : List (List WVal)} {nv : List Word64},
      At ins w0 b vs w → Ports ins vs ps nv → vs[g]? = some ((os ++ ex).map .w64) →
      ∃ vs', At ins w0 (pickOuts g m b ps js).1 vs' w ∧ Grow vs vs' ∧
        Ports ins vs' (pickOuts g m b ps js).2 (nv ++ selectVals js os)
  | [], b, ps, vs, nv, h, hp, _ => ⟨vs, h, Grow.refl _, by simpa [selectVals, pickOuts] using hp⟩
  | j :: js, b, ps, vs, nv, h, hp, hg => by
    unfold pickOuts
    split
    · rename_i hj
      have e : getWVal ins vs (.out g j) = some (.w64 (os[j]?.getD CommRingOps.zero)) := by
        have : j < os.length := by omega
        simp [getWVal, hg, List.getElem?_append_left, this]
      obtain ⟨v, a, g1, p⟩ := pickOuts_spec hr hm js h (hp.push e) hg
      exact ⟨v, a, g1, by simpa [selectVals, List.append_assoc] using p⟩
    · rename_i hj
      obtain ⟨v1, a1, g1, e1⟩ := const_spec h 0#64
      have e1 : getWVal ins v1 _ = some (.w64 CommRingOps.zero) := e1
      obtain ⟨t, ht⟩ := g1
      have hg' : v1[g]? = some ((os ++ ex).map .w64) := by
        rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1]; exact hg
      obtain ⟨v, a, g2, p⟩ := pickOuts_spec hr hm js a1 ((hp.grow ⟨t, ht⟩).push e1) hg'
      refine ⟨v, a, Grow.trans ⟨t, ht⟩ g2, ?_⟩
      have : os[j]? = none := List.getElem?_eq_none (by omega)
      simpa [selectVals, List.append_assoc, this] using p

/-! ## Regions -/

theorem inps_eval (l : List Word64) (rest : List WVal) (vs : List (List WVal)) :
    (inps l.length).mapM (getWVal (l.map .w64 ++ rest) vs) = some (l.map .w64) := by
  have : ∀ (js : List Nat), (∀ j ∈ js, j < l.length) →
      (js.map WPort.inp).mapM (getWVal (l.map .w64 ++ rest) vs) = some (js.map fun j => .w64 (l.getD j 0#64)) := by
    intro js
    induction js with
    | nil => intro _; rfl
    | cons j js ih =>
      intro h
      have hj := h j List.mem_cons_self
      have e : getWVal (l.map WVal.w64 ++ rest) vs (.inp j) = some (.w64 (l.getD j 0#64)) := by
        simp [getWVal, hj, List.getElem?_append_left]
      simp only [List.map_cons, List.mapM_cons, e, ih fun i hi => h i (List.mem_cons_of_mem _ hi)]
      rfl
  rw [inps, this _ fun j hj => List.mem_range.mp hj]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [h1]

/-- The results of node `g`, whose values are `os`. -/
theorem outs_eval (ins : List WVal) (vs : List (List WVal)) (g : Nat) (os : List Word64) (hg : vs[g]? = some (os.map .w64))
    (f : Nat → Nat) (n : Nat) (hf : ∀ i, i < n → f i < os.length) :
    ((List.range n).map fun i => WPort.out g (f i)).mapM (getWVal ins vs) =
      some ((List.range n).map fun i => .w64 (os.getD (f i) 0#64)) := by
  have : ∀ (js : List Nat), (∀ j ∈ js, f j < os.length) →
      (js.map fun i => WPort.out g (f i)).mapM (getWVal ins vs) = some (js.map fun i => .w64 (os.getD (f i) 0#64)) := by
    intro js
    induction js with
    | nil => intro _; rfl
    | cons j js ih =>
      intro h
      have hj := h j List.mem_cons_self
      have e : getWVal ins vs (.out g (f j)) = some (.w64 (os.getD (f j) 0#64)) := by simp [getWVal, hg, hj]
      simp only [List.map_cons, List.mapM_cons, e, ih fun i hi => h i (List.mem_cons_of_mem _ hi)]
      rfl
  exact this _ fun j hj => hf j (List.mem_range.mp hj)

theorem evalRegion_length (env : RvsdgEnv Word64) (r : RvsdgRegion Word64) (iv : List Word64) (st : LinStore Word64) :
    (evalRegion env r iv st).1.length = r.outputs.length := by
  cases r
  simp [evalRegion, RvsdgRegion.outputs]

/-- What a lowered region does: the outputs of `r`, and its store as RAM. -/
def Runs (T : List (List Word64)) (extra : Nat) (r : RvsdgRegion Word64) (g : WRegion) : Prop :=
  ∀ (iv ex : List Word64) (st : LinStore Word64) (w : WExecState), iv.length = r.numInputs → ex.length = extra → Rel T st w →
    ∃ w', Rel T (evalRegion (wordEnv T) r iv st).2 w' ∧
      g.eval ((iv ++ ex).map .w64) w true = some ((evalRegion (wordEnv T) r iv st).1.map .w64, w')

/-- The same for the arms from index `k` on, given the arguments and then the selector. -/
def ArmsRun (T : List (List Word64)) (n k : Nat) (arms : List (RvsdgRegion Word64)) (g : WRegion) : Prop :=
  ∀ (iv : List Word64) (sel : Word64) (st : LinStore Word64) (w : WExecState), iv.length = n → k ≤ sel.toNat → Rel T st w →
    ∃ w', Rel T (evalGammaArm (wordEnv T) (sel.toNat - k) iv st arms).2 w' ∧
      g.eval ((iv ++ [sel]).map .w64) w true = some ((evalGammaArm (wordEnv T) (sel.toNat - k) iv st arms).1.map .w64, w')

theorem eval_mk {tys : List WRegSort} {nodes : List WNode} {outs : List WPort} {ins : List WVal} {w w' : WExecState}
    {vs : List (List WVal)} {o : List WVal} (hl : ins.length = tys.length)
    (hn : evalWNodes nodes ins [] w true = some (vs, w')) (ho : outs.mapM (getWVal ins vs) = some o) :
    (WRegion.mk tys nodes outs).eval ins w true = some (o, w') := by
  simp only [WRegion.eval, hl, ↓reduceIte, hn, ho]

theorem nodes_cons {n : WNode} {ns : List WNode} {o : List WVal} (h : evalWNode n ins vs w true = some (o, w')) :
    evalWNodes (n :: ns) ins vs w true = evalWNodes ns ins (vs ++ [o]) w' true := by
  simp only [evalWNodes, h]

theorem gamma_eval {p : WPort} {args : List WPort} {t e : WRegion} {x : Word64} {a : List WVal}
    (hp : getWVal ins vs p = some (.w64 x)) (ha : args.mapM (getWVal ins vs) = some a) :
    evalWNode (.gamma p args t e) ins vs w true = if x ≠ 0#64 then t.eval a w true else e.eval a w true := by
  simp only [evalWNode, hp, ha]
  by_cases h : x = 0#64
  · subst h; rfl
  · rw [ite_eq_left h]
    exact ite_eq_left (bne_iff_ne.mpr h)

theorem theta_eval {k : Nat} {args : List WPort} {body : WRegion} {a o : List WVal} (ha : args.mapM (getWVal ins vs) = some a)
    (h : iterateW (fun xs s => body.eval xs s true) k a w = some (o, w')) :
    evalWNode (.theta k args body) ins vs w true = some (o, w') := by
  simp only [evalWNode, ha]; exact h

theorem armChain_run {n m k : Nat} {a : RvsdgRegion Word64} {rest : List (RvsdgRegion Word64)} {here later : WRegion}
    (hk : k < 2 ^ 64) (han : a.numInputs = n) (ham : a.outputs.length = m) (hne : rest ≠ [])
    (hm : ∀ sel iv st, (evalGammaArm (wordEnv T) sel iv st rest).1.length = m)
    (h1 : Runs T 1 a here) (h2 : ArmsRun T n (k + 1) rest later) : ArmsRun T n k (a :: rest) (armChain n m k here later) := by
  intro iv sel st w hl hle hr
  obtain ⟨ins, hins⟩ : ∃ x, x = (iv ++ [sel]).map WVal.w64 := ⟨_, rfl⟩
  have hil : ins.length = n + 1 := by simp [hins, hl]
  have hli : (iv ++ [sel]).length = n + 1 := by simp [hl]
  have hsel : ∀ vs, getWVal ins vs (.inp n) = some (.w64 sel) := fun vs => by simp [getWVal, hins, ← hl]
  have hargs : ∀ vs, (inps (n + 1)).mapM (getWVal ins vs) = some ins := fun vs => by
    have := inps_eval (iv ++ [sel]) [] vs
    rwa [hli, List.append_nil, ← hins] at this
  -- the arm that runs
  have key : ∃ w', Rel T (evalGammaArm (wordEnv T) (sel.toNat - k) iv st (a :: rest)).2 w' ∧
      (if sel.toNat ≠ k then later.eval ins w true else here.eval ins w true) =
        some ((evalGammaArm (wordEnv T) (sel.toNat - k) iv st (a :: rest)).1.map .w64, w') := by
    by_cases he : sel.toNat = k
    · obtain ⟨w', r', e'⟩ := h1 iv [sel] st w (by rw [hl, han]) rfl hr
      have : evalGammaArm (wordEnv T) (sel.toNat - k) iv st (a :: rest) = evalRegion (wordEnv T) a iv st := by
        rw [he, Nat.sub_self, evalGammaArm]
      rw [this, ite_eq_right (by simp [he]), hins]
      exact ⟨w', r', e'⟩
    · obtain ⟨w', r', e'⟩ := h2 iv sel st w hl (by omega) hr
      have : evalGammaArm (wordEnv T) (sel.toNat - k) iv st (a :: rest) =
          evalGammaArm (wordEnv T) (sel.toNat - (k + 1)) iv st rest := by
        obtain ⟨j, hj⟩ : ∃ j, sel.toNat - k = j + 1 := ⟨sel.toNat - k - 1, by omega⟩
        cases rest with
        | nil => exact absurd rfl hne
        | cons b bs => rw [hj, show sel.toNat - (k + 1) = j by omega, evalGammaArm]; simp
      rw [this, ite_eq_left he, hins]
      exact ⟨w', r', e'⟩
  obtain ⟨w', r', e'⟩ := key
  refine ⟨w', r', ?_⟩
  rw [← hins]
  have hos : (evalGammaArm (wordEnv T) (sel.toNat - k) iv st (a :: rest)).1.length = m := by
    by_cases he : sel.toNat = k
    · rw [he, Nat.sub_self, evalGammaArm, evalRegion_length, ham]
    · obtain ⟨j, hj⟩ : ∃ j, sel.toNat - k = j + 1 := ⟨sel.toNat - k - 1, by omega⟩
      cases rest with
      | nil => exact absurd rfl hne
      | cons b bs => rw [hj, evalGammaArm]; exact hm _ _ _; simp
  generalize evalGammaArm (wordEnv T) (sel.toNat - k) iv st (a :: rest) = res at r' e' hos ⊢
  have hout : ∀ (g : Nat) (vs : List (List WVal)), vs[g]? = some (res.1.map .w64) →
      ((List.range m).map (.out g)).mapM (getWVal ins vs) = some (res.1.map .w64) := fun g vs hg => by
    have := outs_eval ins vs g res.1 hg id m fun i hi => by rw [hos]; exact hi
    simp only [id] at this
    rw [this]
    congr 1
    apply List.ext_getElem (by simp [hos])
    intro i h1 h2
    simp at h1 h2
    simp [h2]
  unfold armChain
  by_cases hk0 : k = 0
  · subst hk0
    refine eval_mk (vs := [res.1.map .w64]) (by simp [sorts, hil]) ?_ (hout 0 _ rfl)
    have hx : sel ≠ 0#64 ↔ sel.toNat ≠ 0 := not_congr ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    rw [ite_eq_left rfl, ite_eq_left rfl, List.nil_append]
    exact nodes_cons ((gamma_eval (hsel _) (hargs _)).trans (by simp only [hx]; exact e'))
  · refine eval_mk (vs := [[.w64 (BitVec.ofNat 64 k)], [.w64 (if WCmpOp.eval .ne sel (BitVec.ofNat 64 k) then 1#64 else 0#64)],
      res.1.map .w64]) (by simp [sorts, hil]) ?_ (by simp only [hk0, ↓reduceIte]; exact hout 2 _ rfl)
    have hne : WCmpOp.eval .ne sel (BitVec.ofNat 64 k) = decide (sel.toNat ≠ k) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, WCmpOp.eval, bne_iff_ne]
      refine not_congr ⟨fun h => by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk], fun h => BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, h]
    have hx : (if WCmpOp.eval .ne sel (BitVec.ofNat 64 k) then 1#64 else 0#64 : Word64) ≠ 0#64 ↔ sel.toNat ≠ k := by
      rw [hne]
      by_cases he : sel.toNat = k <;> simp [he]
    rw [ite_eq_right hk0, ite_eq_right hk0, List.cons_append, List.cons_append, List.nil_append]
    refine (nodes_cons (o := [.w64 (BitVec.ofNat 64 k)]) (w' := w) (by simp only [evalWNode])).trans ?_
    refine (nodes_cons (o := [.w64 (if WCmpOp.eval .ne sel (BitVec.ofNat 64 k) then 1#64 else 0#64)]) (w' := w) (by
      simp only [evalWNode, hsel, show getWVal ins ([] ++ [[.w64 (BitVec.ofNat 64 k)]]) (.out 0 0) =
        some (.w64 (BitVec.ofNat 64 k)) from rfl, WVal.asWord64]; rfl)).trans ?_
    exact nodes_cons ((gamma_eval (p := .out 1 0) rfl (hargs _)).trans (by simp only [hx]; exact e'))

/-- The loop state: the variables and the flag. -/
theorem round_run {n : Nat} {body : RvsdgRegion Word64} {g : WRegion} (hn : body.numInputs = n)
    (ho : body.outputs.length = n + 1) (h : Runs T 1 body g) :
    ∀ (k : Nat) (iv : List Word64) (x : Word64) (st : LinStore Word64) (w : WExecState), iv.length = n → Rel T st w →
      ∃ w' y, let res := if x = 0#64 then (iv, st) else evalThetaSteps (wordEnv T) body k iv st
        res.1.length = n ∧ Rel T res.2 w' ∧
        iterateW (fun xs s => (roundW n g).eval xs s true) k ((iv ++ [x]).map .w64) w = some ((res.1 ++ [y]).map .w64, w')
  | 0, iv, x, st, w, hl, hr => ⟨w, x, by
      have : (if x = 0#64 then (iv, st) else evalThetaSteps (wordEnv T) body 0 iv st) = (iv, st) := by
        split
        · rfl
        · rw [evalThetaSteps]
      simp only [this]
      exact ⟨hl, hr, rfl⟩⟩
  | k + 1, iv, x, st, w, hl, hr => by
    obtain ⟨ins, hins⟩ : ∃ y, y = (iv ++ [x]).map WVal.w64 := ⟨_, rfl⟩
    have hil : ins.length = n + 1 := by simp [hins, hl]
    have hli : (iv ++ [x]).length = n + 1 := by simp [hl]
    have hsel : ∀ vs, getWVal ins vs (.inp n) = some (.w64 x) := fun vs => by simp [getWVal, hins, ← hl]
    have hargs : ∀ vs, (inps (n + 1)).mapM (getWVal ins vs) = some ins := fun vs => by
      have := inps_eval (iv ++ [x]) [] vs
      rwa [hli, List.append_nil, ← hins] at this
    -- one round, from the results of the conditional
    have round : ∀ (c : Word64) (nx : List Word64) (w' : WExecState), nx.length = n →
        (if x ≠ 0#64 then g.eval ins w true else
          (WRegion.mk (sorts (n + 1)) [.const64 0#64] (.out 0 0 :: inps n)).eval ins w true) = some ((c :: nx).map .w64, w') →
        (roundW n g).eval ins w true = some ((nx ++ [c]).map .w64, w') := fun c nx w' hx he => by
      refine eval_mk (vs := [(c :: nx).map .w64]) (by simp [sorts, hil]) ?_ ?_
      · exact nodes_cons ((gamma_eval (hsel _) (hargs _)).trans he)
      · have h1 := outs_eval ins [(c :: nx).map .w64] 0 (c :: nx) rfl (· + 1) n fun i hi => by simp [hx, hi]
        rw [List.mapM_append, h1]
        have h2 : ([WPort.out 0 0]).mapM (getWVal ins [(c :: nx).map .w64]) = some [.w64 c] := rfl
        rw [h2]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, List.map_append, List.map_cons, List.map_nil]
        congr 1
        apply List.ext_getElem (by simp [hx])
        intro i h1 h2
        simp at h1 h2
        simp [h2]
    by_cases h0 : x = 0#64
    · have hstep := round 0#64 iv w hl (by
        rw [ite_eq_right (by simp [h0])]
        have hi := inps_eval iv [.w64 x] [[.w64 0#64]]
        rw [hl] at hi
        refine eval_mk (vs := [[.w64 0#64]]) (by simp [sorts, hil]) (by simp only [evalWNodes, evalWNode]; rfl) ?_
        simp only [List.mapM_cons]
        rw [show ins = iv.map .w64 ++ [.w64 x] by simp [hins], hi]
        rfl)
      obtain ⟨w', y, l', r', e'⟩ := round_run hn ho h k iv 0#64 st w hl hr
      refine ⟨w', y, ?_⟩
      simp only [h0, ↓reduceIte] at l' r' e' ⊢
      refine ⟨l', r', ?_⟩
      rw [iterateW, show (iv ++ [0#64]).map WVal.w64 = ins by simp [hins, h0], hstep]
      exact e'
    · obtain ⟨w1, r1, e1⟩ := h iv [x] st w (by rw [hl, hn]) rfl hr
      have hlen := evalRegion_length (wordEnv T) body iv st
      rw [ho] at hlen
      generalize hres : evalRegion (wordEnv T) body iv st = res at r1 e1 hlen
      obtain ⟨os, st1⟩ := res
      cases os with
      | nil => simp at hlen
      | cons c nx =>
        have hx : nx.length = n := by simpa using hlen
        have hstep := round c nx w1 hx (by rw [ite_eq_left h0, hins]; exact e1)
        obtain ⟨w', y, l', r', e'⟩ := round_run hn ho h k nx c st1 w1 hx r1
        have hs : evalThetaSteps (wordEnv T) body (k + 1) iv st =
            if c = 0#64 then (nx, st1) else evalThetaSteps (wordEnv T) body k nx st1 := by
          rw [evalThetaSteps, hres]
          have : ((wordEnv T).valToIndex c == 0) = decide (c = 0#64) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
            exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
          simp [this]
        refine ⟨w', y, ?_⟩
        simp only [h0, ↓reduceIte, hs]
        refine ⟨l', r', ?_⟩
        rw [iterateW, ← hins, hstep]
        exact e'

theorem evalGammaArm_length (env : RvsdgEnv Word64) {m : Nat} : ∀ (arms : List (RvsdgRegion Word64)), arms ≠ [] →
    (∀ a ∈ arms, a.outputs.length = m) → ∀ sel iv st, (evalGammaArm env sel iv st arms).1.length = m
  | [], h, _, _, _, _ => absurd rfl h
  | [a], _, h, sel, iv, st => by
    cases sel <;> rw [evalGammaArm, evalRegion_length, h a List.mem_cons_self]
  | a :: b :: as, _, h, sel, iv, st => by
    cases sel with
    | zero => rw [evalGammaArm, evalRegion_length, h a List.mem_cons_self]
    | succ j =>
      rw [evalGammaArm]
      · exact evalGammaArm_length env (b :: as) (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx)) j iv st
      · simp

theorem armsW_lengths {n m : Nat} : ∀ {k : Nat} {arms : List (RvsdgRegion Word64)} {g : WRegion}, armsW T n m k arms = some g →
    arms ≠ [] ∧ ∀ a ∈ arms, a.outputs.length = m
  | _, [], _, h => by simp [armsW] at h
  | _, [a], g, h => by
    simp only [armsW, Option.ite_none_right_eq_some] at h
    exact ⟨by simp, by simpa using h.1.2⟩
  | k, a :: b :: as, g, h => by
    simp only [armsW, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, h2, _⟩, _, _, _, h4, _⟩ := h
    exact ⟨by simp, List.forall_mem_cons.mpr ⟨h2, (armsW_lengths h4).2⟩⟩

mutual
theorem regW_run : ∀ (r : RvsdgRegion Word64) (e : Nat) (g : WRegion), regW T e r = some g → Runs T e r g
  | .mk n si ns outs so, e, g, h => by
    simp only [regW, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    intro iv ex st w hl hx hrel
    have hl : iv.length = n := hl
    subst hl
    have ha : Args iv.length ((iv ++ ex).map .w64) iv := ⟨rfl, fun i hi => by
      rw [List.map_append, List.getElem?_append_left (by simpa using hi), List.getElem?_map]⟩
    obtain ⟨vs, w', a, r', p⟩ := nodesW_run iv.length ns #[] #[] r hr iv _ w ha w [] [] st (At.start _ _) ⟨rfl, fun _ _ h => by simp at h⟩ hrel
    obtain ⟨vs', a', _, e'⟩ := portsW_spec ha outs a p
    rw [evalRegion]
    exact ⟨w', r', eval_mk (by simp [sorts, hx]) a'.run e'⟩

theorem nodesW_run : ∀ (n : Nat) (ns : List (RvsdgNode Word64)) (b : Array WNode) (ps : Array WPort)
    (r : Array WNode × Array WPort), nodesW T n ns b ps = some r → ∀ (iv : List Word64) (ins : List WVal) (w0 : WExecState),
    Args n ins iv → ∀ (w : WExecState) (vs : List (List WVal)) (nv : List Word64) (st : LinStore Word64),
    At ins w0 b vs w → Ports ins vs ps nv → Rel T st w →
    ∃ vs' w', At ins w0 r.1 vs' w' ∧ Rel T (evalNodes (wordEnv T) iv ns nv st).2 w' ∧
      Ports ins vs' r.2 (evalNodes (wordEnv T) iv ns nv st).1
  | n, [], b, ps, r, h, iv, ins, w0, _, w, vs, nv, st, a, p, hr => by
    cases h
    exact ⟨vs, w, a, by rw [evalNodes]; exact hr, by rw [evalNodes]; exact p⟩
  | n, nd :: ns, b, ps, r, h, iv, ins, w0, ha, w, vs, nv, st, a, p, hr => by
    simp only [nodesW, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    obtain ⟨v1, w1, a1, k1, p1⟩ := nodeW_run n nd b ps r1 h1 iv ins w0 ha w vs nv st a p hr
    obtain ⟨v2, w2, a2, k2, p2⟩ := nodesW_run n ns r1.1 r1.2 r h2 iv ins w0 ha w1 v1 _ _ a1 p1 k1
    exact ⟨v2, w2, a2, by rw [evalNodes]; exact k2, by rw [evalNodes]; exact p2⟩

theorem nodeW_run : ∀ (n : Nat) (nd : RvsdgNode Word64) (b : Array WNode) (ps : Array WPort)
    (r : Array WNode × Array WPort), nodeW T n nd b ps = some r → ∀ (iv : List Word64) (ins : List WVal) (w0 : WExecState),
    Args n ins iv → ∀ (w : WExecState) (vs : List (List WVal)) (nv : List Word64) (st : LinStore Word64),
    At ins w0 b vs w → Ports ins vs ps nv → Rel T st w →
    ∃ vs' w', At ins w0 r.1 vs' w' ∧ Rel T (evalNode (wordEnv T) iv nv st nd).2 w' ∧
      Ports ins vs' r.2 (nv ++ (evalNode (wordEnv T) iv nv st nd).1)
  | n, .simple op so, b, ps, r, h, iv, ins, w0, ha, w, vs, nv, st, a, p, hr => by
    simp only [nodeW, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨v1, w1, a1, g1, r1, e1⟩ := opW_spec ha a p hr op hq
    rw [evalNode]
    exact ⟨v1, w1, a1, r1, (p.grow g1).push e1⟩
  | n, .gamma pr args si arms idxs so, b, ps, r, h, iv, ins, w0, ha, w, vs, nv, st, a, p, hr => by
    simp only [nodeW, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    obtain ⟨v1, a1, g1, e1⟩ := portW_spec ha a p pr
    obtain ⟨v2, a2, g2, e2⟩ := portsW_spec ha args a1 (p.grow g1)
    obtain ⟨w', r', e'⟩ := armsW_run args.length _ 0 arms g hg (args.map (evalPortRef iv nv)) (evalPortRef iv nv pr) st w
      (by simp) (Nat.zero_le _) hr
    have hargs : ((portsW n ps (portW n b ps pr).1 args).2 ++ [(portW n b ps pr).2]).mapM (getWVal ins v2) =
        some ((args.map (evalPortRef iv nv) ++ [evalPortRef iv nv pr]).map .w64) := by
      rw [List.mapM_append, e2]
      simp only [List.mapM_cons, List.mapM_nil, g2.get e1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_append, List.map_cons, List.map_nil]
    have hit := congrArg (fun o : Option (List WVal × WExecState) => match o with
      | none => none
      | some (xs, st) => iterateW (fun xs s => g.eval xs s true) 0 xs st) e'
    have a3 := a2.push (theta_eval (k := 1) hargs hit)
    obtain ⟨hne, hlen⟩ := armsW_lengths hg
    obtain ⟨v4, a4, g4, p4⟩ := pickOuts_spec r' (evalGammaArm_length (wordEnv T) arms hne hlen
        ((evalPortRef iv nv pr).toNat - 0) (args.map (evalPortRef iv nv)) st) idxs a3
      (p.grow ((g1.trans g2).trans (Grow.push _ _))) (ex := []) (g := (portsW n ps (portW n b ps pr).1 args).1.size)
      (by rw [← a2.len]; simp)
    rw [evalNode]
    exact ⟨v4, w', a4, r', p4⟩
  | n, .theta args si k body idxs so, b, ps, r, h, iv, ins, w0, ha, w, vs, nv, st, a, p, hr => by
    simp only [nodeW, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨hn, ho⟩, g, hg, rfl⟩ := h
    obtain ⟨v2, a2, g2, e2⟩ := portsW_spec ha args a p
    obtain ⟨v3, a3, g3, e3⟩ := const_spec a2 1#64
    obtain ⟨w', y, l', r', e'⟩ := round_run hn ho (regW_run body 1 g hg) k (args.map (evalPortRef iv nv)) 1#64 st w (by simp) hr
    simp only [show ¬ (1#64 : Word64) = 0#64 by decide, ↓reduceIte] at l' r' e'
    have hargs : ((portsW n ps b args).2 ++ [(put (portsW n ps b args).1 (.const64 1#64)).2]).mapM (getWVal ins v3) =
        some ((args.map (evalPortRef iv nv) ++ [1#64]).map .w64) := by
      have : ∀ (l : List WPort) (o : List WVal), l.mapM (getWVal ins v2) = some o → l.mapM (getWVal ins v3) = some o := by
        intro l
        induction l with
        | nil => intro o h; exact h
        | cons q l ih =>
          intro o h
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
          obtain ⟨u, h1, t, h2, h3⟩ := h
          exact ⟨u, g3.get h1, t, ih t h2, h3⟩
      rw [List.mapM_append, this _ _ e2]
      simp only [List.mapM_cons, List.mapM_nil, e3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_append, List.map_cons, List.map_nil]
    have a4 := a3.push (theta_eval hargs e')
    obtain ⟨v5, a5, g5, p5⟩ := pickOuts_spec r' l' idxs a4
      (p.grow ((g2.trans g3).trans (Grow.push _ _))) (ex := [y]) (g := (put (portsW n ps b args).1 (.const64 1#64)).1.size)
      (by rw [← a3.len]; simp)
    rw [evalNode]
    exact ⟨v5, w', a5, r', p5⟩

theorem armsW_run : ∀ (n m k : Nat) (arms : List (RvsdgRegion Word64)) (g : WRegion), armsW T n m k arms = some g →
    ArmsRun T n k arms g
  | n, m, k, [], g, h => by simp [armsW] at h
  | n, m, k, [a], g, h => by
    simp only [armsW, Option.ite_none_right_eq_some] at h
    obtain ⟨⟨h1, _⟩, h⟩ := h
    intro iv sel st w hl _ hr
    obtain ⟨w', r', e'⟩ := regW_run a 1 g h iv [sel] st w (by rw [hl, h1]) rfl hr
    have : evalGammaArm (wordEnv T) (sel.toNat - k) iv st [a] = evalRegion (wordEnv T) a iv st := by
      cases sel.toNat - k <;> rw [evalGammaArm]
    rw [this]
    exact ⟨w', r', e'⟩
  | n, m, k, a :: b :: as, g, h => by
    simp only [armsW, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, here, h4, later, h5, rfl⟩ := h
    obtain ⟨l1, l2⟩ := armsW_lengths h5
    exact armChain_run h3 h1 h2 (by simp) (evalGammaArm_length _ _ l1 l2) (regW_run a 1 here h4)
      (armsW_run n m (k + 1) (b :: as) later h5)
end

/-- The lowered region returns the outputs of `r` and leaves its store as RAM, on every input. -/
theorem toWRegion_eval {r : RvsdgRegion Word64} {g : WRegion} (h : toWRegion T r = some g) (iv : List Word64)
    (hl : iv.length = r.numInputs) (st : LinStore Word64) (hr : Rel T st w) :
    ∃ w', Rel T (evalRegion (wordEnv T) r iv st).2 w' ∧
      g.eval (iv.map .w64) w true = some ((evalRegion (wordEnv T) r iv st).1.map .w64, w') := by
  have := regW_run r 0 g h iv [] st w hl rfl hr
  rwa [List.append_nil] at this

theorem toWRegion_inputs {r : RvsdgRegion Word64} {g : WRegion} (h : toWRegion T r = some g) :
    g.inputs.length = r.numInputs := by
  cases r
  simp only [toWRegion, regW, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  simp [WRegion.inputs, sorts, RvsdgRegion.numInputs]

#assert_std_axioms toWRegion_eval

end WordRvsdg
end Dsig.Compiler
