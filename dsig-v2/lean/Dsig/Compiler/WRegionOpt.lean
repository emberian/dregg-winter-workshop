import Dsig.Compiler.WRegion
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap

/-! # `Dsig.Compiler.WRegionOpt`: simplification of `WRegion`

`optimize` rewrites a region, and every region nested in its `gamma` and `theta` nodes:

* a word operation on constants becomes a constant, and operations with an identity or absorbing
  operand (`x + 0`, `x * 1`, `x & 0`, `x ^ x`, `(a < b) != 0`, ...) become their operand or a constant;
* operands of commutative operations are put in one order, and `>`, `>=` are written as `<`, `<=`;
* division, remainder and multiplication by a power of two become a shift or a mask;
* a word operation equal to an earlier one in the same region is replaced by it;
* a word operation nobody reads is dropped.

Every witness of the `Weld` circuit is allocated by a word operation, so each of these removes
witnesses. `optimize_eval`: on word inputs the result evaluates exactly as the original, in both
directions, with the same traps and the same RAM, lookup and witness traces.

A division by zero is not a trap in `WRegion.eval`, so an unread division is dropped. A frontend
whose division traps emits `assertNz` on the divisor (`CatenaLower` does); `assertNz` is kept.

The pass looks for an earlier equal node through a hash table and then compares the node it finds,
so nothing is assumed about the table. It gives up on a region with a port out of range and
returns that region unchanged.
-/

namespace Dsig.Compiler.WRegion.Opt

open Dsig.Compiler.WRegion

set_option autoImplicit false

deriving instance Hashable for WPort
deriving instance Hashable for WBinOp
deriving instance Hashable for WCmpOp
deriving instance Hashable for WShiftOp

/-! ## Word operations as keys -/

/-- A node with one word result that depends only on its operands. -/
inductive Key where
  | const (c : Word64)
  | bin (op : WBinOp) (a b : WPort)
  | cmp (op : WCmpOp) (a b : WPort)
  | shift (op : WShiftOp) (a : WPort) (k : Nat)
  deriving DecidableEq, Hashable

def Key.toNode : Key → WNode
  | .const c => .const64 c
  | .bin op a b => .binOp op a b
  | .cmp op a b => .cmpOp op a b
  | .shift op a k => .shiftConst op a k

def _root_.Dsig.Compiler.WRegion.WNode.key? : WNode → Option Key
  | .const64 c => some (.const c)
  | .binOp op a b => some (.bin op a b)
  | .cmpOp op a b => some (.cmp op a b)
  | .shiftConst op a k => some (.shift op a k)
  | _ => none

theorem key?_toNode (k : Key) : k.toNode.key? = some k := by cases k <;> rfl

theorem toNode_of_key? {n : WNode} {k : Key} (h : n.key? = some k) : n = k.toNode := by
  cases n <;> simp only [WNode.key?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def bit (b : Bool) : Word64 := if b then 1#64 else 0#64

/-- The value of a key when ports read as `g`. -/
def Key.eval (g : WPort → Option WVal) : Key → Option Word64
  | .const c => some c
  | .bin op a b => (g a).bind fun x => (g b).map fun y => op.eval x.asWord64 y.asWord64
  | .cmp op a b => (g a).bind fun x => (g b).map fun y => bit (op.eval x.asWord64 y.asWord64)
  | .shift op a k => (g a).bind fun x => if k < 64 then some (op.eval x.asWord64 k) else none

theorem evalWNode_toNode (k : Key) (ins : List WVal) (vals : List (List WVal)) (st : WExecState) (act : Bool) :
    evalWNode k.toNode ins vals st act =
      (k.eval (getWVal ins vals)).map fun w => ([.w64 w], st) := by
  cases k with
  | const c => simp [Key.toNode, Key.eval, evalWNode]
  | bin op a b =>
    simp only [Key.toNode, Key.eval, evalWNode]
    cases getWVal ins vals a <;> cases getWVal ins vals b <;> rfl
  | cmp op a b =>
    simp only [Key.toNode, Key.eval, evalWNode, bit]
    cases getWVal ins vals a <;> cases getWVal ins vals b <;> rfl
  | shift op a k =>
    simp only [Key.toNode, Key.eval, evalWNode]
    cases getWVal ins vals a with
    | none => rfl
    | some x => by_cases h : k < 64 <;> simp [h]

/-! ## Rewriting one key -/

/-- The result of rewriting a key: another key, a port that already holds the value, or the bits of a
port under a mask that still needs a node. -/
inductive Out where
  | key (k : Key)
  | port (p : WPort)
  | mask (p : WPort) (m : Word64)

def zero : Out := .key (.const 0#64)

def comm : WBinOp → Bool
  | .add | .mul | .and | .or | .xor => true
  | .sub | .udiv | .urem => false

/-- A fixed order on ports (inputs first). -/
def before : WPort → WPort → Bool
  | .inp i, .inp j => i < j
  | .inp _, .out _ _ => true
  | .out _ _, .inp _ => false
  | .out n k, .out m l => n < m || (n == m && k < l)

/-- `k` when `y = 2^k`. -/
def log2? (y : Word64) : Option Nat :=
  let k := y.toNat.log2
  if k < 64 ∧ y = 1#64 <<< k then some k else none

/-- `op a b` where `b` holds the constant `y`. -/
def binConst (op : WBinOp) (a b : WPort) (y : Word64) : Out :=
  match op with
  | .add | .sub | .or | .xor => if y = 0#64 then .port a else .key (.bin op a b)
  | .mul =>
    if y = 1#64 then .port a else if y = 0#64 then zero
    else match log2? y with
      | some k => .key (.shift .lsl a k)
      | none => .key (.bin op a b)
  | .and => if y = BitVec.allOnes 64 then .port a else if y = 0#64 then zero else .key (.bin op a b)
  | .udiv =>
    if y = 1#64 then .port a
    else match log2? y with
      | some k => .key (.shift .lsr a k)
      | none => .key (.bin op a b)
  | .urem =>
    if y = 1#64 then zero
    else match log2? y with
      | some _ => .mask a (y - 1#64)
      | none => .key (.bin op a b)

/-- `op a a`. -/
def binSame (op : WBinOp) (a : WPort) : Out :=
  match op with
  | .sub | .xor => zero
  | .and | .or => .port a
  | _ => .key (.bin op a a)

def isCmp : Option Key → Bool
  | some (.cmp ..) => true
  | _ => false

/-- `a = b` or `a ≠ b` with the operands ordered. -/
def cmpSym (op : WCmpOp) (a b : WPort) : Out :=
  .key (if before b a then .cmp op b a else .cmp op a b)

def constOf : Option Key → Option Word64
  | some (.const c) => some c
  | _ => none

/-- Rewrite `k`, given the key (if any) of the node behind each port. -/
def rewrite (kn : WPort → Option Key) : Key → Out
  | .const c => .key (.const c)
  | .bin op a b =>
    match constOf (kn a), constOf (kn b) with
    | some x, some y => .key (.const (op.eval x y))
    | some x, none => if comm op then binConst op b a x else .key (.bin op a b)
    | none, some y => binConst op a b y
    | none, none =>
      if a = b then binSame op a
      else .key (if comm op && before b a then .bin op b a else .bin op a b)
  | .cmp op a b =>
    match constOf (kn a), constOf (kn b) with
    | some x, some y => .key (.const (bit (op.eval x y)))
    | ca, cb =>
      if a = b then .key (.const (bit (op.eval 0#64 0#64)))
      else match op with
        | .ne =>
          if cb = some 0#64 && isCmp (kn a) then .port a
          else if ca = some 0#64 && isCmp (kn b) then .port b
          else cmpSym .ne a b
        | .eq => cmpSym .eq a b
        | .ugt => .key (.cmp .ult b a)
        | .uge => .key (.cmp .ule b a)
        | .sgt => .key (.cmp .slt b a)
        | .sge => .key (.cmp .sle b a)
        | op => .key (.cmp op a b)
  | .shift op a k =>
    match constOf (kn a) with
    | some x => if k < 64 then .key (.const (op.eval x k)) else .key (.shift op a k)
    | none => if k = 0 then .port a else .key (.shift op a k)

/-- `o` holds `w` when ports read as `g`. -/
def Out.Holds (g : WPort → Option WVal) (o : Out) (w : Word64) : Prop :=
  match o with
  | .key k => k.eval g = some w
  | .port p => g p = some (.w64 w)
  | .mask p m => ∃ x, g p = some (.w64 x) ∧ x &&& m = w

/-- `kn` names, for a port, a key that evaluates to the word on that port. -/
def Knows (g : WPort → Option WVal) (kn : WPort → Option Key) : Prop :=
  ∀ p k, kn p = some k → ∃ w, g p = some (.w64 w) ∧ k.eval g = some w

theorem knows_const {g : WPort → Option WVal} {kn : WPort → Option Key} (h : Knows g kn) {p : WPort}
    {c : Word64} (hc : constOf (kn p) = some c) : g p = some (.w64 c) := by
  cases hk : kn p with
  | none => simp [hk, constOf] at hc
  | some k =>
    obtain ⟨w, hw, he⟩ := h p k hk
    cases k <;> simp only [hk, constOf, Option.some.injEq, reduceCtorEq] at hc
    simp only [Key.eval, Option.some.injEq] at he
    rw [hw, ← he, hc]

theorem eval_comm (op : WBinOp) (h : comm op = true) (x y : Word64) : op.eval x y = op.eval y x := by
  cases op <;> simp only [comm, Bool.false_eq_true] at h <;> simp only [WBinOp.eval]
  · exact BitVec.add_comm x y
  · exact BitVec.mul_comm x y
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y

theorem log2?_spec {y : Word64} {k : Nat} (h : log2? y = some k) : k < 64 ∧ y = 1#64 <<< k := by
  simp only [log2?, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  exact h1

theorem toNat_pow {k : Nat} (hk : k < 64) : (1#64 <<< k).toNat = 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem mul_pow (x : Word64) {k : Nat} (hk : k < 64) : x * 1#64 <<< k = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_pow hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem div_pow (x : Word64) {k : Nat} (hk : k < 64) : x / 1#64 <<< k = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, toNat_pow hk, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem mod_pow (x : Word64) {k : Nat} (hk : k < 64) : x % 1#64 <<< k = x &&& (1#64 <<< k - 1#64) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hs : (1#64 <<< k - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, toNat_pow hk]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [BitVec.toNat_umod, toNat_pow hk, BitVec.toNat_and, hs, Nat.and_two_pow_sub_one_eq_mod]

theorem pow_ne_zero {k : Nat} (hk : k < 64) : (1#64 <<< k == 0#64) = false := by
  apply beq_false_of_ne
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_pow hk] at this
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp at this

theorem binConst_holds {g : WPort → Option WVal} (op : WBinOp) {a b : WPort} {x y : Word64}
    (ha : g a = some (.w64 x)) (hb : g b = some (.w64 y)) :
    (binConst op a b y).Holds g (op.eval x y) := by
  have hkey : ∀ o, (Out.key (.bin o a b)).Holds g (o.eval x y) := fun o => by
    simp [Out.Holds, Key.eval, ha, hb, WVal.asWord64]
  have hd : (x / 1#64 : Word64) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  have hm : (x % 1#64 : Word64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hn : x &&& BitVec.allOnes 64 = x := BitVec.and_allOnes
  have hl : ∀ k, log2? y = some k → k < 64 ∧ y = 1#64 <<< k := fun k h => log2?_spec h
  cases op <;> simp only [binConst] <;> (repeat' split) <;> (try exact hkey _)
  case h_1 k h =>
    obtain ⟨hk, rfl⟩ := hl k h
    simp [Out.Holds, Key.eval, ha, hk, WVal.asWord64, WShiftOp.eval, WBinOp.eval, mul_pow x hk]
  case h_1 k h =>
    obtain ⟨hk, rfl⟩ := hl k h
    simp [Out.Holds, Key.eval, ha, hk, WVal.asWord64, WShiftOp.eval, WBinOp.eval, pow_ne_zero hk, div_pow x hk]
  case h_1 k h =>
    obtain ⟨hk, rfl⟩ := hl k h
    exact ⟨x, ha, by simp only [WBinOp.eval, pow_ne_zero hk, Bool.false_eq_true, ↓reduceIte, mod_pow x hk]⟩
  all_goals
    rename_i h; subst h
    simp only [Out.Holds, zero, Key.eval, ha, WBinOp.eval, hn] <;> simp [hd, hm]

theorem binSame_holds {g : WPort → Option WVal} (op : WBinOp) {a : WPort} {x : Word64}
    (ha : g a = some (.w64 x)) : (binSame op a).Holds g (op.eval x x) := by
  cases op <;> simp [binSame, Out.Holds, zero, Key.eval, ha, WBinOp.eval, WVal.asWord64]

theorem cmp_self (op : WCmpOp) (x : Word64) : op.eval x x = op.eval 0#64 0#64 := by
  cases op <;> simp [WCmpOp.eval, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle]

/-- A comparison result is unchanged by `!= 0`. -/
theorem isCmp_ne_zero {g : WPort → Option WVal} {kn : WPort → Option Key} (h : Knows g kn) {p : WPort}
    {x : Word64} (hc : isCmp (kn p) = true) (hp : g p = some (.w64 x)) : bit (x != 0#64) = x := by
  cases hk : kn p with
  | none => simp [hk, isCmp] at hc
  | some k =>
    obtain ⟨w, hw, he⟩ := h p k hk
    rw [hp, Option.some.injEq, WVal.w64.injEq] at hw
    subst hw
    cases k with
    | cmp op a b =>
      simp only [Key.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨u, _, v, _, rfl⟩ := he
      cases op.eval u.asWord64 v.asWord64 <;> decide
    | _ => simp [hk, isCmp] at hc

theorem rewrite_holds {g : WPort → Option WVal} {kn : WPort → Option Key} (h : Knows g kn) (k : Key)
    {w : Word64} (hw : k.eval g = some w)
    (hp : ∀ p v, g p = some v → ∃ x, v = .w64 x) : (rewrite kn k).Holds g w := by
  cases k with
  | const c => exact hw
  | bin op a b =>
    simp only [Key.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    obtain ⟨x, rfl⟩ := hp a u hu
    obtain ⟨y, rfl⟩ := hp b v hv
    simp only [WVal.asWord64, rewrite]
    split
    · rename_i cx cy hx hy
      have h1 := knows_const h hx; have h2 := knows_const h hy
      rw [hu] at h1; rw [hv] at h2; cases h1; cases h2
      rfl
    · rename_i cx hx _
      have h1 := knows_const h hx
      rw [hu] at h1; cases h1
      split
      · rename_i hc
        rw [eval_comm op hc]
        exact binConst_holds op hv hu
      · simp [Out.Holds, Key.eval, hu, hv, WVal.asWord64]
    · rename_i cy _ hy
      have h2 := knows_const h hy
      rw [hv] at h2; cases h2
      exact binConst_holds op hu hv
    · split
      · rename_i hab
        subst hab
        rw [hu] at hv; cases hv
        exact binSame_holds op hu
      · split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rw [eval_comm op hc.1]
          simp [Out.Holds, Key.eval, hu, hv, WVal.asWord64]
        · simp [Out.Holds, Key.eval, hu, hv, WVal.asWord64]
  | cmp op a b =>
    simp only [Key.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    obtain ⟨x, rfl⟩ := hp a u hu
    obtain ⟨y, rfl⟩ := hp b v hv
    have hsym : ∀ o : WCmpOp, (o.eval x y = o.eval y x) → (cmpSym o a b).Holds g (bit (o.eval x y)) := by
      intro o ho
      simp only [cmpSym]
      split
      · simp [Out.Holds, Key.eval, hu, hv, WVal.asWord64, ho]
      · simp [Out.Holds, Key.eval, hu, hv, WVal.asWord64]
    simp only [WVal.asWord64, rewrite]
    split
    · rename_i cx cy hx hy
      have h1 := knows_const h hx; have h2 := knows_const h hy
      rw [hu] at h1; rw [hv] at h2; cases h1; cases h2
      rfl
    · split
      · rename_i hab
        subst hab
        rw [hu] at hv; cases hv
        simp only [Out.Holds, Key.eval, cmp_self op x]
      · split
        · split
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            have h2 := knows_const h hc.1
            rw [hv] at h2; cases h2
            simp only [Out.Holds, WCmpOp.eval, isCmp_ne_zero h hc.2 hu, hu]
          · split
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have h1 := knows_const h hc.1
              rw [hu] at h1; cases h1
              have hs : (0#64 != y) = (y != 0#64) := bne_comm
              simp only [Out.Holds, WCmpOp.eval, hs, isCmp_ne_zero h hc.2 hv, hv]
            · exact hsym .ne (by simp only [WCmpOp.eval]; exact bne_comm)
        · exact hsym .eq (by simp only [WCmpOp.eval]; exact Bool.beq_comm)
        all_goals simp [Out.Holds, Key.eval, hu, hv, WVal.asWord64, WCmpOp.eval]
  | shift op a k =>
    simp only [Key.eval, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hk⟩ := hw
    obtain ⟨x, rfl⟩ := hp a u hu
    split at hk
    · rename_i hlt
      simp only [Option.some.injEq, WVal.asWord64] at hk
      subst hk
      simp only [rewrite]
      split
      · rename_i c hc
        have h1 := knows_const h hc
        rw [hu] at h1; cases h1
        simp [hlt, Out.Holds, Key.eval]
      · split
        · rename_i h0
          subst h0
          cases op <;> simp [Out.Holds, WShiftOp.eval, hu]
        · simp [Out.Holds, Key.eval, hu, hlt, WVal.asWord64]
    · cases hk

/-! ## The pass -/

/-- Where the results of an already visited node went: the outputs of node `j` of the new region,
one port of it, or nowhere (its one result is a word nobody reads). -/
inductive Moved where
  | node (j : Nat)
  | port (p : WPort)
  | dropped
  deriving Inhabited

structure State where
  nodes : Array WNode := #[]
  /-- A lower bound on the number of outputs of each new node. -/
  arity : Array Nat := #[]
  /-- Where to look for a word operation; every hit is compared before it is used. -/
  seen : Std.HashMap Key Nat := {}
  moved : Array Moved := #[]

/-- The key of the new node behind a port. -/
def State.keyAt (s : State) : WPort → Option Key
  | .inp _ => none
  | .out j k => if k = 0 then s.nodes[j]? >>= WNode.key? else none

/-- The new port of an old port, when it certainly carries a value. -/
def State.rename (s : State) (nIn : Nat) : WPort → Option WPort
  | .inp i => if i < nIn then some (.inp i) else none
  | .out i k =>
    match s.moved[i]? with
    | some (.node j) => if k < s.arity.getD j 0 then some (.out j k) else none
    | some (.port p) => if k = 0 then some p else none
    | _ => none

/-- An old port carries a value, whether or not it was kept. -/
def State.carries (s : State) (nIn : Nat) : WPort → Bool
  | .inp i => i < nIn
  | .out i k =>
    match s.moved[i]? with
    | some (.node j) => k < s.arity.getD j 0
    | some _ => k = 0
    | none => false

def State.push (s : State) (n : WNode) (arity : Nat) : State :=
  { nodes := s.nodes.push n
    arity := s.arity.push arity
    seen := match n.key? with
      | some k => s.seen.insert k s.nodes.size
      | none => s.seen
    moved := s.moved.push (.node s.nodes.size) }

def State.redirect (s : State) (m : Moved) : State := { s with moved := s.moved.push m }

/-- Use an equal earlier node, or add one. -/
def State.intern (s : State) (k : Key) : State :=
  match s.seen[k]? with
  | some j => if s.keyAt (.out j 0) = some k then s.redirect (.port (.out j 0)) else s.push k.toNode 1
  | none => s.push k.toNode 1

/-- Add a node that no old node stands for. -/
def State.extra (s : State) (n : WNode) (arity : Nat) : State := { s.push n arity with moved := s.moved }

/-- A port that holds `c`. -/
def State.constPort (s : State) (c : Word64) : State × WPort :=
  match s.seen[Key.const c]? with
  | some j =>
    if s.keyAt (.out j 0) = some (.const c) then (s, .out j 0)
    else (s.extra (.const64 c) 1, .out s.nodes.size 0)
  | none => (s.extra (.const64 c) 1, .out s.nodes.size 0)

def Key.rename (s : State) (nIn : Nat) : Key → Option Key
  | .const c => some (.const c)
  | .bin op a b => (s.rename nIn a).bind fun a => (s.rename nIn b).map fun b => .bin op a b
  | .cmp op a b => (s.rename nIn a).bind fun a => (s.rename nIn b).map fun b => .cmp op a b
  | .shift op a k => if k < 64 then (s.rename nIn a).map fun a => .shift op a k else none

def Key.carries (s : State) (nIn : Nat) : Key → Bool
  | .const _ => true
  | .bin _ a b | .cmp _ a b => s.carries nIn a && s.carries nIn b
  | .shift _ a k => decide (k < 64) && s.carries nIn a

/-- One word operation; `live` says whether a later node or an output reads it. -/
def stepKey (nIn : Nat) (live : Bool) (k : Key) (s : State) : Option State :=
  if live then
    (k.rename s nIn).map fun k =>
      match rewrite s.keyAt k with
      | .key k => s.intern k
      | .port p => s.redirect (.port p)
      | .mask p m =>
        let (s, c) := s.constPort m
        s.intern (.bin .and p c)
  else if k.carries s nIn then some (s.redirect .dropped) else none

/-- The number of outputs of a loop. -/
def thetaArity (bound : Nat) (args : List WPort) (body : WRegion) : Nat :=
  if bound = 0 then args.length else body.outputs.length

/-- The ports a node reads. -/
def reads : WNode → List WPort
  | .const64 _ => []
  | .binOp _ a b | .cmpOp _ a b => [a, b]
  | .shiftConst _ a _ => [a]
  | .assertNz c => [c]
  | .gamma p args _ _ => p :: args
  | .theta _ args _ => args
  | .angelicWitness _ _ deps => deps
  | .ramLoad l a => [l, a]
  | .ramStore l a v => [l, a, v]
  | .shoutRead _ l i => [l, i]
  | .coprocCall _ i o => [i, o]

def mark (live : Array Bool) : WPort → Array Bool
  | .inp _ => live
  | .out n _ => live.setIfInBounds n true

/-- Which of the `n` nodes are read, going backwards from the outputs. The proof of the pass does not
use this: a node dropped by mistake makes a later port unusable and the pass gives up. -/
def liveSet (n : Nat) (nodes : List WNode) (outs : List WPort) : Array Bool :=
  (nodes.foldr (fun nd (i, live) =>
    let i := i - 1
    (i, if nd.key?.isNone || live.getD i true then (reads nd).foldl mark live else live))
    (n, outs.foldl mark (Array.replicate n false))).2

mutual
/-- One traversal: fold, share, and with `dce` drop the word operations nobody reads. -/
def region (dce : Bool) : WRegion → WRegion
  | .mk ins nodes outs =>
    let live := if dce then liveSet nodes.length nodes outs else #[]
    match goNodes dce ins.length live 0 nodes {} with
    | none => .mk ins nodes outs
    | some s =>
      match outs.mapM (s.rename ins.length) with
      | none => .mk ins nodes outs
      | some outs' => .mk ins s.nodes.toList outs'

def goNodes (dce : Bool) (nIn : Nat) (live : Array Bool) : Nat → List WNode → State → Option State
  | _, [], s => some s
  | i, n :: ns, s => (goNode dce nIn (live.getD i true) n s).bind (goNodes dce nIn live (i + 1) ns)

def goNode (dce : Bool) (nIn : Nat) (live : Bool) : WNode → State → Option State
  | .const64 c, s => stepKey nIn live (.const c) s
  | .binOp op a b, s => stepKey nIn live (.bin op a b) s
  | .cmpOp op a b, s => stepKey nIn live (.cmp op a b) s
  | .shiftConst op a k, s => stepKey nIn live (.shift op a k) s
  | .assertNz c, s => (s.rename nIn c).map fun c => s.push (.assertNz c) 0
  | .gamma p args t e, s =>
    (s.rename nIn p).bind fun p => (args.mapM (s.rename nIn)).map fun args =>
      s.push (.gamma p args (region dce t) (region dce e)) (min t.outputs.length e.outputs.length)
  | .theta bound args body, s =>
    (args.mapM (s.rename nIn)).map fun args' =>
      s.push (.theta bound args' (region dce body)) (thetaArity bound args body)
  | .angelicWitness w g deps, s =>
    (deps.mapM (s.rename nIn)).map fun deps => s.push (.angelicWitness w g deps) 1
  | .ramLoad l a, s =>
    (s.rename nIn l).bind fun l => (s.rename nIn a).map fun a => s.push (.ramLoad l a) 1
  | .ramStore l a v, s =>
    (s.rename nIn l).bind fun l => (s.rename nIn a).bind fun a => (s.rename nIn v).map fun v =>
      s.push (.ramStore l a v) 0
  | .shoutRead t l i, s =>
    (s.rename nIn l).bind fun l => (s.rename nIn i).map fun i => s.push (.shoutRead t l i) 1
  | .coprocCall k i o, s =>
    (s.rename nIn i).bind fun i => (s.rename nIn o).map fun o => s.push (.coprocCall k i o) 1
end

/-- Fold and share, then drop what is no longer read. -/
def optimize (r : WRegion) : WRegion := region true (region false r)

/-! ## Values are words -/

/-- Every port that carries a value carries a word. -/
def Words (ins : List WVal) (vals : List (List WVal)) : Prop :=
  ∀ p v, getWVal ins vals p = some v → ∃ w, v = .w64 w

theorem getWVal_append {ins : List WVal} {vals : List (List WVal)} (o : List WVal) {p : WPort} {v : WVal}
    (h : getWVal ins vals p = some v) : getWVal ins (vals ++ [o]) p = some v := by
  cases p with
  | inp i => exact h
  | out n k =>
    simp only [getWVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨row, hn, hk⟩ := h
    have hlt : n < vals.length := by
      rcases Nat.lt_or_ge n vals.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hn; cases hn
    exact ⟨row, by rw [List.getElem?_append_left hlt, hn], hk⟩

theorem getWVal_new (ins : List WVal) (vals : List (List WVal)) (o : List WVal) (k : Nat) :
    getWVal ins (vals ++ [o]) (.out vals.length k) = o[k]? := by
  simp [getWVal]

theorem getWVal_other (ins : List WVal) (vals : List (List WVal)) (o : List WVal) {n : Nat} (k : Nat)
    (h : n ≠ vals.length) : getWVal ins (vals ++ [o]) (.out n k) = getWVal ins vals (.out n k) := by
  simp only [getWVal]
  rcases Nat.lt_or_ge n vals.length with hn | hn
  · rw [List.getElem?_append_left hn]
  · rw [List.getElem?_eq_none hn, List.getElem?_eq_none (by simp; omega)]

theorem words_append {ins : List WVal} {vals : List (List WVal)} (h : Words ins vals) (ws : List Word64) :
    Words ins (vals ++ [ws.map .w64]) := by
  intro p v hv
  cases p with
  | inp i => exact h (.inp i) v hv
  | out n k =>
    by_cases hn : n = vals.length
    · subst hn
      rw [getWVal_new, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨w, _, rfl⟩ := hv
      exact ⟨w, rfl⟩
    · rw [getWVal_other _ _ _ _ hn] at hv
      exact h _ _ hv

theorem words_mapM {ins : List WVal} {vals : List (List WVal)} (h : Words ins vals) :
    ∀ (ps : List WPort) (vs : List WVal), ps.mapM (getWVal ins vals) = some vs →
      ∃ ws : List Word64, vs = ws.map .w64 ∧ ws.length = ps.length
  | [], vs, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv
    subst hv; exact ⟨[], rfl, rfl⟩
  | p :: ps, vs, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hv
    obtain ⟨v, hv1, vs', hv2, rfl⟩ := hv
    obtain ⟨w, rfl⟩ := h p v hv1
    obtain ⟨ws, rfl, hl⟩ := words_mapM h ps vs' hv2
    exact ⟨w :: ws, rfl, by simp [hl]⟩

theorem words_nil (ws : List Word64) : Words (ws.map .w64) [] := by
  intro p v hv
  cases p with
  | inp i =>
    simp only [getWVal, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact ⟨w, rfl⟩
  | out n k => simp [getWVal] at hv

theorem words_iterate {f : List WVal → WExecState → Option (List WVal × WExecState)} {m : Nat}
    (hf : ∀ (ws : List Word64) st o st', f (ws.map .w64) st = some (o, st') →
      ∃ us : List Word64, o = us.map .w64 ∧ us.length = m) :
    ∀ (n : Nat) (ws : List Word64) (st : WExecState) (o : List WVal) (st' : WExecState),
      iterateW f n (ws.map .w64) st = some (o, st') →
      ∃ us : List Word64, o = us.map .w64 ∧ us.length = if n = 0 then ws.length else m
  | 0, ws, st, o, st', h => by
    simp only [iterateW, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨ws, h.1.symm, rfl⟩
  | n + 1, ws, st, o, st', h => by
    simp only [iterateW] at h
    split at h
    · cases h
    · rename_i xs s1 h1
      obtain ⟨us, rfl, hl⟩ := hf ws st xs s1 h1
      obtain ⟨vs, rfl, hv⟩ := words_iterate hf n us s1 o st' h
      refine ⟨vs, rfl, ?_⟩
      rw [hv]
      by_cases hn : n = 0 <;> simp [hn, hl]

/-- The number of outputs a node has whenever it evaluates. -/
def arityOf : WNode → Nat
  | .assertNz _ | .ramStore .. => 0
  | .gamma _ _ t e => min t.outputs.length e.outputs.length
  | .theta bound args body => thetaArity bound args body
  | _ => 1

mutual
theorem region_words : ∀ (r : WRegion) (ws : List Word64) (st : WExecState) (act : Bool) (o : List WVal)
    (st' : WExecState), r.eval (ws.map .w64) st act = some (o, st') →
      ∃ us : List Word64, o = us.map .w64 ∧ us.length = r.outputs.length
  | .mk tys nodes outs, ws, st, act, o, st', h => by
    simp only [WRegion.eval] at h
    split at h
    · split at h
      · cases h
      · rename_i vals s1 h1
        split at h
        · cases h
        · rename_i res h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact words_mapM (nodes_words nodes _ [] (words_nil ws) st act vals s1 h1) outs res h2
    · cases h

theorem nodes_words : ∀ (ns : List WNode) (ins : List WVal) (vals : List (List WVal)), Words ins vals →
    ∀ (st : WExecState) (act : Bool) (vals' : List (List WVal)) (st' : WExecState),
      evalWNodes ns ins vals st act = some (vals', st') → Words ins vals'
  | [], ins, vals, hw, st, act, vals', st', h => by
    simp only [evalWNodes, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hw
  | n :: ns, ins, vals, hw, st, act, vals', st', h => by
    simp only [evalWNodes] at h
    split at h
    · cases h
    · rename_i o s1 h1
      obtain ⟨us, rfl, _⟩ := node_words n ins vals hw st act o s1 h1
      exact nodes_words ns ins _ (words_append hw us) s1 act vals' st' h

theorem node_words : ∀ (n : WNode) (ins : List WVal) (vals : List (List WVal)), Words ins vals →
    ∀ (st : WExecState) (act : Bool) (o : List WVal) (st' : WExecState),
      evalWNode n ins vals st act = some (o, st') →
      ∃ us : List Word64, o = us.map .w64 ∧ arityOf n ≤ us.length
  | .const64 c, _, _, _, _, _, o, _, h => by
    simp only [evalWNode, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[c], h.1.symm, Nat.le_refl _⟩
  | .binOp op a b, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[_], h.1.symm, Nat.le_refl _⟩
    · cases h
  | .cmpOp op a b, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[_], h.1.symm, Nat.le_refl _⟩
    · cases h
  | .shiftConst op a k, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[_], h.1.symm, Nat.le_refl _⟩
      · cases h
    · cases h
  | .assertNz c, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[], h.1.symm, Nat.le_refl _⟩
    · cases h
  | .gamma p args t e, ins, vals, hw, st, act, o, st', h => by
    simp only [evalWNode] at h
    split at h
    · rename_i pv av _ ha
      obtain ⟨ws, rfl, _⟩ := words_mapM hw args av ha
      split at h
      · obtain ⟨us, hu, hl⟩ := region_words t ws st act o st' h
        exact ⟨us, hu, by simp only [arityOf]; omega⟩
      · obtain ⟨us, hu, hl⟩ := region_words e ws st act o st' h
        exact ⟨us, hu, by simp only [arityOf]; omega⟩
    · cases h
  | .theta bound args body, ins, vals, hw, st, act, o, st', h => by
    simp only [evalWNode] at h
    split at h
    · rename_i av ha
      obtain ⟨ws, rfl, hl⟩ := words_mapM hw args av ha
      obtain ⟨us, hu, hn⟩ := words_iterate
        (fun ws st o st' h => region_words body ws st act o st' h) bound ws st o st' h
      exact ⟨us, hu, by simp only [arityOf, thetaArity, hn, hl]; exact Nat.le_refl _⟩
    · cases h
  | .angelicWitness w g deps, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[_], h.1.symm, Nat.le_refl _⟩
      · split at h
        · cases h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨[_], h.1.symm, Nat.le_refl _⟩
          · cases h
  | .ramLoad l a, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[_], h.1.symm, Nat.le_refl _⟩
    · cases h
  | .ramStore l a v, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], h.1.symm, Nat.le_refl _⟩
    · cases h
  | .shoutRead t l i, _, _, _, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[_], h.1.symm, Nat.le_refl _⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨[_], h.1.symm, Nat.le_refl _⟩
    · cases h
  | .coprocCall k i out, ins, vals, hw, _, _, o, _, h => by
    simp only [evalWNode] at h
    split at h
    · rename_i v hv
      obtain ⟨w, rfl⟩ := hw _ _ hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[w], h.1.symm, Nat.le_refl _⟩
    · cases h
end

/-! ## The simulation -/

/-- What the record of old node `i` says about its results `ov` and the new results `nv`. -/
def Moved.Ok (ins : List WVal) (s : State) (ov nv : List (List WVal)) (i : Nat) : Moved → Prop
  | .node j => j < s.nodes.size ∧ ∀ k, getWVal ins ov (.out i k) = getWVal ins nv (.out j k)
  | .port p => ∃ w, getWVal ins ov (.out i 0) = some (.w64 w) ∧ getWVal ins nv p = some (.w64 w)
  | .dropped => ∃ w, getWVal ins ov (.out i 0) = some (.w64 w)

/-- After the same nodes, `ov` are the results in the old region and `nv` those in the new one. -/
structure Tracks (ins : List WVal) (s : State) (ov nv : List (List WVal)) : Prop where
  ow : Words ins ov
  nw : Words ins nv
  olen : ov.length = s.moved.size
  nlen : nv.length = s.nodes.size
  alen : s.arity.size = s.nodes.size
  arity : ∀ j k, k < s.arity.getD j 0 → ∃ w, getWVal ins nv (.out j k) = some (.w64 w)
  knows : Knows (getWVal ins nv) s.keyAt
  moved : ∀ (i : Nat) (m : Moved), s.moved[i]? = some m → m.Ok ins s ov nv i

theorem Tracks.start (ws : List Word64) : Tracks (ws.map .w64) {} [] [] where
  ow := words_nil ws
  nw := words_nil ws
  olen := rfl
  nlen := rfl
  alen := rfl
  arity := by intro j k h; simp at h
  knows := by
    intro p k h
    cases p <;> simp [State.keyAt] at h
  moved := by intro i m h; simp at h

variable {ins : List WVal} {s : State} {ov nv : List (List WVal)}

theorem inp_some (hw : Words ins ov) {nIn i : Nat} (hn : ins.length = nIn) (hi : i < nIn) :
    ∃ w, ∀ vals, getWVal ins vals (.inp i) = some (.w64 w) := by
  have hl : i < ins.length := by omega
  obtain ⟨w, hv⟩ := hw (.inp i) ins[i] (by simp [getWVal, hl])
  exact ⟨w, fun vals => by simp [getWVal, hl, hv]⟩

theorem Tracks.rename (h : Tracks ins s ov nv) {nIn : Nat} (hn : ins.length = nIn) {p q : WPort}
    (hp : s.rename nIn p = some q) :
    ∃ w, getWVal ins ov p = some (.w64 w) ∧ getWVal ins nv q = some (.w64 w) := by
  cases p with
  | inp i =>
    simp only [State.rename, Option.ite_none_right_eq_some, Option.some.injEq] at hp
    obtain ⟨hi, rfl⟩ := hp
    obtain ⟨w, hw⟩ := inp_some h.ow hn hi
    exact ⟨w, hw _, hw _⟩
  | out i k =>
    cases hm : s.moved[i]? with
    | none => simp [State.rename, hm] at hp
    | some m =>
      have hok := h.moved i m hm
      cases m with
      | node j =>
        simp only [State.rename, hm, Option.ite_none_right_eq_some, Option.some.injEq] at hp
        obtain ⟨hk, rfl⟩ := hp
        obtain ⟨w, hw⟩ := h.arity j k hk
        exact ⟨w, by rw [hok.2 k]; exact hw, hw⟩
      | port r =>
        simp only [State.rename, hm, Option.ite_none_right_eq_some, Option.some.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact hok
      | dropped => simp [State.rename, hm] at hp

theorem Tracks.carries (h : Tracks ins s ov nv) {nIn : Nat} (hn : ins.length = nIn) {p : WPort}
    (hp : s.carries nIn p = true) : ∃ w, getWVal ins ov p = some (.w64 w) := by
  cases p with
  | inp i =>
    simp only [State.carries, decide_eq_true_eq] at hp
    obtain ⟨w, hw⟩ := inp_some h.ow hn hp
    exact ⟨w, hw _⟩
  | out i k =>
    cases hm : s.moved[i]? with
    | none => simp [State.carries, hm] at hp
    | some m =>
      have hok := h.moved i m hm
      cases m with
      | node j =>
        simp only [State.carries, hm, decide_eq_true_eq] at hp
        obtain ⟨w, hw⟩ := h.arity j k hp
        exact ⟨w, by rw [hok.2 k]; exact hw⟩
      | port r =>
        simp only [State.carries, hm, decide_eq_true_eq] at hp
        subst hp
        obtain ⟨w, hw, _⟩ := hok
        exact ⟨w, hw⟩
      | dropped =>
        simp only [State.carries, hm, decide_eq_true_eq] at hp
        subst hp
        exact hok

theorem Tracks.renameAll (h : Tracks ins s ov nv) {nIn : Nat} (hn : ins.length = nIn) :
    ∀ {ps qs : List WPort}, ps.mapM (s.rename nIn) = some qs →
      ∃ ws : List Word64, ps.mapM (getWVal ins ov) = some (ws.map .w64) ∧
        qs.mapM (getWVal ins nv) = some (ws.map .w64)
  | [], qs, hq => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hq
    subst hq; exact ⟨[], rfl, rfl⟩
  | p :: ps, qs, hq => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hq
    obtain ⟨q, h1, qs', h2, rfl⟩ := hq
    obtain ⟨w, ho, hn'⟩ := h.rename hn h1
    obtain ⟨ws, ho', hn''⟩ := h.renameAll hn h2
    exact ⟨w :: ws, by simp [ho, ho'], by simp [hn', hn'']⟩

theorem Key.eval_append {vals : List (List WVal)} (o : List WVal) {k : Key} {w : Word64}
    (h : k.eval (getWVal ins vals) = some w) : k.eval (getWVal ins (vals ++ [o])) = some w := by
  cases k <;> simp only [Key.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  · exact h
  · obtain ⟨x, hx, y, hy, h⟩ := h
    exact ⟨x, getWVal_append o hx, y, getWVal_append o hy, h⟩
  · obtain ⟨x, hx, y, hy, h⟩ := h
    exact ⟨x, getWVal_append o hx, y, getWVal_append o hy, h⟩
  · obtain ⟨x, hx, h⟩ := h
    exact ⟨x, getWVal_append o hx, h⟩

/-- Adding a node whose results are those of the old one. -/
theorem Tracks.push (h : Tracks ins s ov nv) (n : WNode) (a : Nat) (us : List Word64) (ha : a ≤ us.length)
    (hk : ∀ k, n.key? = some k → ∃ w, us = [w] ∧ k.eval (getWVal ins nv) = some w) :
    Tracks ins (s.push n a) (ov ++ [us.map .w64]) (nv ++ [us.map .w64]) := by
  refine ⟨words_append h.ow us, words_append h.nw us, by simp [State.push, h.olen],
    by simp [State.push, h.nlen], by simp [State.push, h.alen], ?_, ?_, ?_⟩
  · intro j k hlt
    by_cases hj : j = nv.length
    · subst hj
      have hsz : nv.length = s.arity.size := by rw [h.nlen, h.alen]
      have hka : k < a := by simpa [State.push, hsz, Array.getD_eq_getD_getElem?] using hlt
      rw [getWVal_new]
      exact ⟨us[k]'(by omega), by simp [show k < us.length by omega]⟩
    · have hj' : j ≠ s.arity.size := by rw [h.alen, ← h.nlen]; exact hj
      rw [getWVal_other _ _ _ _ hj]
      apply h.arity
      simpa [State.push, Array.getD_eq_getD_getElem?, Array.getElem?_push, hj'] using hlt
  · intro p k hp
    cases p with
    | inp i => simp [State.keyAt] at hp
    | out j l =>
      by_cases hl : l = 0
      · subst hl
        by_cases hj : j = s.nodes.size
        · subst hj
          have hp' : n.key? = some k := by simpa [State.keyAt, State.push] using hp
          obtain ⟨w, rfl, hw⟩ := hk k hp'
          refine ⟨w, ?_, Key.eval_append _ hw⟩
          rw [← h.nlen, getWVal_new]; rfl
        · have hp' : s.keyAt (.out j 0) = some k := by
            simpa [State.keyAt, State.push, Array.getElem?_push, hj] using hp
          obtain ⟨w, h1, h2⟩ := h.knows _ _ hp'
          exact ⟨w, getWVal_append _ h1, Key.eval_append _ h2⟩
      · simp [State.keyAt, hl] at hp
  · intro i m hm
    by_cases hi : i = s.moved.size
    · subst hi
      have hm' : Moved.node s.nodes.size = m := by simpa [State.push] using hm
      subst hm'
      exact ⟨by simp [State.push], fun k => by rw [← h.olen, ← h.nlen, getWVal_new, getWVal_new]⟩
    · have hok := h.moved i m (by simpa [State.push, Array.getElem?_push, hi] using hm)
      cases m with
      | node j =>
        refine ⟨by have := hok.1; simp only [State.push, Array.size_push]; omega, fun k => ?_⟩
        rw [getWVal_other _ _ _ _ (by rw [h.olen]; exact hi),
          getWVal_other _ _ _ _ (by rw [h.nlen]; exact Nat.ne_of_lt hok.1)]
        exact hok.2 k
      | port p =>
        obtain ⟨w, h1, h2⟩ := hok
        exact ⟨w, getWVal_append _ h1, getWVal_append _ h2⟩
      | dropped =>
        obtain ⟨w, h1⟩ := hok
        exact ⟨w, getWVal_append _ h1⟩

/-- Adding a node that no old node stands for. -/
theorem Tracks.extra (h : Tracks ins s ov nv) (n : WNode) (a : Nat) (us : List Word64) (ha : a ≤ us.length)
    (hk : ∀ k, n.key? = some k → ∃ w, us = [w] ∧ k.eval (getWVal ins nv) = some w) :
    Tracks ins (s.extra n a) ov (nv ++ [us.map .w64]) := by
  have hp := h.push n a us ha hk
  refine ⟨h.ow, hp.nw, h.olen, hp.nlen, hp.alen, hp.arity, hp.knows, fun i m hm => ?_⟩
  have hok := h.moved i m hm
  cases m with
  | node j =>
    refine ⟨by have := hok.1; simp only [State.extra, State.push, Array.size_push]; omega, fun k => ?_⟩
    rw [getWVal_other _ _ _ _ (by rw [h.nlen]; exact Nat.ne_of_lt hok.1)]
    exact hok.2 k
  | port p =>
    obtain ⟨w, h1, h2⟩ := hok
    exact ⟨w, h1, getWVal_append _ h2⟩
  | dropped => exact hok

/-- Recording an old word node without adding a new one. -/
theorem Tracks.redirect (h : Tracks ins s ov nv) (m : Moved) (w : Word64)
    (hm : match m with
      | .node _ => False
      | .port p => getWVal ins nv p = some (.w64 w)
      | .dropped => True) :
    Tracks ins (s.redirect m) (ov ++ [[.w64 w]]) nv := by
  refine ⟨words_append h.ow [w], h.nw, by simp [State.redirect, h.olen], h.nlen, h.alen, h.arity,
    h.knows, ?_⟩
  intro i m' hm'
  by_cases hi : i = s.moved.size
  · subst hi
    have he : m = m' := by simpa [State.redirect] using hm'
    subst he
    cases m with
    | node j => exact hm.elim
    | port p => exact ⟨w, by rw [← h.olen, getWVal_new]; rfl, hm⟩
    | dropped => exact ⟨w, by rw [← h.olen, getWVal_new]; rfl⟩
  · have hok := h.moved i m' (by simpa [State.redirect, Array.getElem?_push, hi] using hm')
    cases m' with
    | node j =>
      exact ⟨hok.1, fun k => by rw [getWVal_other _ _ _ _ (by rw [h.olen]; exact hi)]; exact hok.2 k⟩
    | port p =>
      obtain ⟨u, h1, h2⟩ := hok
      exact ⟨u, getWVal_append _ h1, h2⟩
    | dropped =>
      obtain ⟨u, h1⟩ := hok
      exact ⟨u, getWVal_append _ h1⟩

theorem evalWNodes_append (ins : List WVal) (act : Bool) :
    ∀ (a b : List WNode) (vals : List (List WVal)) (st : WExecState),
      evalWNodes (a ++ b) ins vals st act =
        (evalWNodes a ins vals st act).bind fun r => evalWNodes b ins r.1 r.2 act
  | [], b, vals, st => rfl
  | n :: a, b, vals, st => by
    simp only [List.cons_append, evalWNodes]
    cases evalWNode n ins vals st act with
    | none => rfl
    | some r => exact evalWNodes_append ins act a b _ _

/-- The old nodes `old` and the new nodes `new` do the same: both stop, or both go on in the same
state with results related by `s'`. -/
def Same (ins : List WVal) (act : Bool) (s' : State) (ov nv : List (List WVal)) (old new : List WNode) : Prop :=
  ∀ st, match evalWNodes old ins ov st act with
    | none => evalWNodes new ins nv st act = none
    | some (ov', st') => ∃ nv', evalWNodes new ins nv st act = some (nv', st') ∧ Tracks ins s' ov' nv'

/-- `s'` extends `s` by new nodes that do what `old` does. -/
def Step (ins : List WVal) (act : Bool) (s s' : State) (old : List WNode) : Prop :=
  ∃ new, s'.nodes.toList = s.nodes.toList ++ new ∧
    ∀ ov nv, Tracks ins s ov nv → Same ins act s' ov nv old new

/-- A step that adds one node with the same evaluation as the old one. -/
theorem Step.push {act : Bool} (n m : WNode) (a : Nat) (hkey : m.key? = none) (ha : a ≤ arityOf n)
    (hev : ∀ ov nv, Tracks ins s ov nv → ∀ st, evalWNode m ins nv st act = evalWNode n ins ov st act) :
    Step ins act s (s.push m a) [n] := by
  refine ⟨[m], by simp [State.push], fun ov nv h st => ?_⟩
  simp only [evalWNodes, hev ov nv h st]
  cases he : evalWNode n ins ov st act with
  | none => rfl
  | some r =>
    obtain ⟨us, hu, hl⟩ := node_words n ins ov h.ow st act r.1 r.2 he
    refine ⟨_, rfl, ?_⟩
    rw [hu]
    exact h.push m a us (by omega) (fun k hk => by rw [hkey] at hk; cases hk)

theorem rename_key (h : Tracks ins s ov nv) {nIn : Nat} (hn : ins.length = nIn) {k k' : Key}
    (hk : k.rename s nIn = some k') :
    ∃ w, k.eval (getWVal ins ov) = some w ∧ k'.eval (getWVal ins nv) = some w := by
  cases k with
  | const c =>
    simp only [Key.rename, Option.some.injEq] at hk
    subst hk; exact ⟨c, rfl, rfl⟩
  | bin op a b =>
    simp only [Key.rename, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨a', ha, b', hb, rfl⟩ := hk
    obtain ⟨x, h1, h2⟩ := h.rename hn ha
    obtain ⟨y, h3, h4⟩ := h.rename hn hb
    exact ⟨op.eval x y, by simp [Key.eval, h1, h3, WVal.asWord64], by simp [Key.eval, h2, h4, WVal.asWord64]⟩
  | cmp op a b =>
    simp only [Key.rename, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨a', ha, b', hb, rfl⟩ := hk
    obtain ⟨x, h1, h2⟩ := h.rename hn ha
    obtain ⟨y, h3, h4⟩ := h.rename hn hb
    exact ⟨bit (op.eval x y), by simp [Key.eval, h1, h3, WVal.asWord64],
      by simp [Key.eval, h2, h4, WVal.asWord64]⟩
  | shift op a k =>
    simp only [Key.rename, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hk
    obtain ⟨hlt, a', ha, rfl⟩ := hk
    obtain ⟨x, h1, h2⟩ := h.rename hn ha
    exact ⟨op.eval x k, by simp [Key.eval, h1, hlt, WVal.asWord64], by simp [Key.eval, h2, hlt, WVal.asWord64]⟩

theorem carries_key (h : Tracks ins s ov nv) {nIn : Nat} (hn : ins.length = nIn) {k : Key}
    (hk : k.carries s nIn = true) : ∃ w, k.eval (getWVal ins ov) = some w := by
  cases k with
  | const c => exact ⟨c, rfl⟩
  | bin op a b =>
    simp only [Key.carries, Bool.and_eq_true] at hk
    obtain ⟨x, h1⟩ := h.carries hn hk.1
    obtain ⟨y, h2⟩ := h.carries hn hk.2
    exact ⟨op.eval x y, by simp [Key.eval, h1, h2, WVal.asWord64]⟩
  | cmp op a b =>
    simp only [Key.carries, Bool.and_eq_true] at hk
    obtain ⟨x, h1⟩ := h.carries hn hk.1
    obtain ⟨y, h2⟩ := h.carries hn hk.2
    exact ⟨bit (op.eval x y), by simp [Key.eval, h1, h2, WVal.asWord64]⟩
  | shift op a k =>
    simp only [Key.carries, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨x, h1⟩ := h.carries hn hk.2
    exact ⟨op.eval x k, by simp [Key.eval, h1, hk.1, WVal.asWord64]⟩

/-- `constPort` adds nodes that run and leave a port holding `c`. -/
theorem constPort_step (act : Bool) (c : Word64) :
    ∃ new, (s.constPort c).1.nodes.toList = s.nodes.toList ++ new ∧
      ∀ ov nv, Tracks ins s ov nv → ∃ nv', (∀ st, evalWNodes new ins nv st act = some (nv', st)) ∧
        Tracks ins (s.constPort c).1 ov nv' ∧ getWVal ins nv' (s.constPort c).2 = some (.w64 c) ∧
        ∀ p v, getWVal ins nv p = some v → getWVal ins nv' p = some v := by
  have hadd : ∃ new, (s.extra (.const64 c) 1).nodes.toList = s.nodes.toList ++ new ∧
      ∀ ov nv, Tracks ins s ov nv → ∃ nv', (∀ st, evalWNodes new ins nv st act = some (nv', st)) ∧
        Tracks ins (s.extra (.const64 c) 1) ov nv' ∧
        getWVal ins nv' (.out s.nodes.size 0) = some (.w64 c) ∧
        ∀ p v, getWVal ins nv p = some v → getWVal ins nv' p = some v := by
    refine ⟨[.const64 c], by simp [State.extra, State.push], fun ov nv h => ⟨nv ++ [[.w64 c]], fun st => rfl, ?_, ?_, ?_⟩⟩
    · refine h.extra (.const64 c) 1 [c] (Nat.le_refl _) (fun k hk => ⟨c, rfl, ?_⟩)
      simp only [WNode.key?, Option.some.injEq] at hk
      subst hk; rfl
    · rw [← h.nlen, getWVal_new]; rfl
    · exact fun p v hv => getWVal_append _ hv
  simp only [State.constPort]
  split
  · split
    · rename_i j _ hj
      refine ⟨[], by simp, fun ov nv h => ⟨nv, fun st => rfl, h, ?_, fun p v hv => hv⟩⟩
      obtain ⟨w, h1, h2⟩ := h.knows _ _ hj
      simp only [Key.eval, Option.some.injEq] at h2
      rw [h1, h2]
    · exact hadd
  · exact hadd

/-- `intern k` records the old node as holding what `k` evaluates to. -/
theorem intern_step (act : Bool) (k : Key) :
    ∃ new, (s.intern k).nodes.toList = s.nodes.toList ++ new ∧
      ∀ ov nv, Tracks ins s ov nv → ∀ w, k.eval (getWVal ins nv) = some w →
        ∃ nv', (∀ st, evalWNodes new ins nv st act = some (nv', st)) ∧
          Tracks ins (s.intern k) (ov ++ [[.w64 w]]) nv' := by
  have hpush : ∃ new, (s.push k.toNode 1).nodes.toList = s.nodes.toList ++ new ∧
      ∀ ov nv, Tracks ins s ov nv → ∀ w, k.eval (getWVal ins nv) = some w →
        ∃ nv', (∀ st, evalWNodes new ins nv st act = some (nv', st)) ∧
          Tracks ins (s.push k.toNode 1) (ov ++ [[.w64 w]]) nv' := by
    refine ⟨[k.toNode], by simp [State.push], fun ov nv hi w hw => ⟨nv ++ [[.w64 w]], fun st => ?_, ?_⟩⟩
    · simp only [evalWNodes, evalWNode_toNode, hw, Option.map_some]
    · refine hi.push k.toNode 1 [w] (Nat.le_refl _) (fun k' hk' => ?_)
      rw [key?_toNode, Option.some.injEq] at hk'
      subst hk'
      exact ⟨w, rfl, hw⟩
  simp only [State.intern]
  split
  · split
    · rename_i j _ hj
      refine ⟨[], by simp [State.redirect], fun ov nv hi w hw => ⟨nv, fun st => rfl, hi.redirect _ w ?_⟩⟩
      obtain ⟨u, h3, h4⟩ := hi.knows _ _ hj
      rw [hw, Option.some.injEq] at h4
      simp only [h3, h4]
    · exact hpush
  · exact hpush

theorem Step.key {act : Bool} {nIn : Nat} (hn : ins.length = nIn) {live : Bool} {k : Key} {s' : State}
    (h : stepKey nIn live k s = some s') : Step ins act s s' [k.toNode] := by
  -- a state that records the old node without adding one
  have hred : ∀ m, (∀ ov nv, Tracks ins s ov nv → ∃ w, k.eval (getWVal ins ov) = some w ∧
      (match m with
        | .node _ => False
        | .port p => getWVal ins nv p = some (.w64 w)
        | .dropped => True)) → Step ins act s (s.redirect m) [k.toNode] := by
    intro m hm
    refine ⟨[], by simp [State.redirect], fun ov nv hi st => ?_⟩
    obtain ⟨w, hw, hmw⟩ := hm ov nv hi
    simp only [evalWNodes, evalWNode_toNode, hw, Option.map_some]
    exact ⟨nv, rfl, hi.redirect m w hmw⟩
  simp only [stepKey] at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨k1, hk1, rfl⟩ := h
    have hrw : ∀ ov nv, Tracks ins s ov nv → ∃ w, k.eval (getWVal ins ov) = some w ∧
        (rewrite s.keyAt k1).Holds (getWVal ins nv) w := by
      intro ov nv hi
      obtain ⟨w, h1, h2⟩ := rename_key hi hn hk1
      exact ⟨w, h1, rewrite_holds hi.knows k1 h2 hi.nw⟩
    split
    · rename_i k2 he
      obtain ⟨new, h1, h2⟩ := intern_step (ins := ins) (s := s) act k2
      refine ⟨new, h1, fun ov nv hi st => ?_⟩
      obtain ⟨w, h3, h4⟩ := hrw ov nv hi
      rw [he] at h4
      obtain ⟨nv', h5, h6⟩ := h2 ov nv hi w h4
      simp only [evalWNodes, evalWNode_toNode, h3, Option.map_some]
      exact ⟨nv', h5 st, h6⟩
    · rename_i p he
      refine hred _ (fun ov nv hi => ?_)
      obtain ⟨w, h1, h2⟩ := hrw ov nv hi
      rw [he] at h2
      exact ⟨w, h1, h2⟩
    · rename_i p m he
      obtain ⟨n1, a1, a2⟩ := constPort_step (ins := ins) (s := s) act m
      obtain ⟨n2, b1, b2⟩ := intern_step (ins := ins) (s := (s.constPort m).1) act (.bin .and p (s.constPort m).2)
      refine ⟨n1 ++ n2, by rw [b1, a1, List.append_assoc], fun ov nv hi st => ?_⟩
      obtain ⟨w, h3, h4⟩ := hrw ov nv hi
      rw [he] at h4
      obtain ⟨x, hx, hxw⟩ := h4
      obtain ⟨nv1, c1, c2, c3, c4⟩ := a2 ov nv hi
      obtain ⟨nv2, d1, d2⟩ := b2 ov nv1 c2 w
        (by simp [Key.eval, c4 p _ hx, c3, WVal.asWord64, WBinOp.eval, hxw])
      simp only [evalWNodes, evalWNode_toNode, h3, Option.map_some]
      exact ⟨nv2, by rw [evalWNodes_append, c1 st]; exact d1 st, d2⟩
  · split at h
    · rename_i hc
      cases h
      refine hred _ (fun ov nv hi => ?_)
      obtain ⟨w, hw⟩ := carries_key hi hn hc
      exact ⟨w, hw, trivial⟩
    · cases h

theorem iterateW_eq {f g : List WVal → WExecState → Option (List WVal × WExecState)} {m : Nat}
    (hfg : ∀ (ws : List Word64) st, f (ws.map .w64) st = g (ws.map .w64) st)
    (hf : ∀ (ws : List Word64) st o st', g (ws.map .w64) st = some (o, st') →
      ∃ us : List Word64, o = us.map .w64 ∧ us.length = m) :
    ∀ (n : Nat) (ws : List Word64) (st : WExecState),
      iterateW f n (ws.map .w64) st = iterateW g n (ws.map .w64) st
  | 0, _, _ => rfl
  | n + 1, ws, st => by
    simp only [iterateW, hfg]
    cases h : g (ws.map .w64) st with
    | none => rfl
    | some r =>
      obtain ⟨us, hu, _⟩ := hf ws st r.1 r.2 h
      simp only [hu]
      exact iterateW_eq hfg hf n us r.2

mutual
theorem region_eval (dce : Bool) : ∀ (r : WRegion) (ws : List Word64) (st : WExecState) (act : Bool),
    (region dce r).eval (ws.map .w64) st act = r.eval (ws.map .w64) st act
  | .mk tys nodes outs, ws, st, act => by
    simp only [region]
    split
    · rfl
    · rename_i s hs
      split
      · rfl
      · rename_i outs' ho
        simp only [WRegion.eval]
        split
        · rename_i hlen
          obtain ⟨new, hnew, hsame⟩ := goNodes_step dce _ nodes (ins := ws.map .w64) hlen act 0 {} s hs
          have h := hsame [] [] (Tracks.start ws) st
          have hl : s.nodes.toList = new := by simpa using hnew
          rw [hl]
          cases he : evalWNodes nodes (ws.map .w64) [] st act with
          | none => rw [he] at h; simp only at h; rw [h]
          | some r =>
            rw [he] at h
            obtain ⟨nv', h1, h2⟩ := h
            obtain ⟨us, h3, h4⟩ := h2.renameAll hlen ho
            simp only [h1, h3, h4]
        · rfl

theorem goNodes_step (dce : Bool) (live : Array Bool) : ∀ (ns : List WNode) {ins : List WVal} {nIn : Nat}
    (_ : ins.length = nIn) (act : Bool) (i : Nat) (s s' : State),
    goNodes dce nIn live i ns s = some s' → Step ins act s s' ns
  | [], ins, nIn, hn, act, i, s, s', h => by
    simp only [goNodes, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, fun ov nv hi st => ⟨nv, rfl, hi⟩⟩
  | n :: ns, ins, nIn, hn, act, i, s, s', h => by
    simp only [goNodes, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨a, ha, hsa⟩ := goNode_step dce n hn act (live.getD i true) s s1 h1
    obtain ⟨b, hb, hsb⟩ := goNodes_step dce live ns hn act (i + 1) s1 s' h2
    refine ⟨a ++ b, by rw [hb, ha, List.append_assoc], fun ov nv hi st => ?_⟩
    have h1 := hsa ov nv hi st
    rw [show n :: ns = [n] ++ ns from rfl, evalWNodes_append, evalWNodes_append]
    cases he : evalWNodes [n] ins ov st act with
    | none => rw [he] at h1; simp only at h1; simp [h1]
    | some r =>
      rw [he] at h1
      obtain ⟨nv1, h3, h4⟩ := h1
      simp only [h3, Option.bind_some]
      exact hsb r.1 nv1 h4 r.2

theorem goNode_step (dce : Bool) : ∀ (n : WNode) {ins : List WVal} {nIn : Nat} (_ : ins.length = nIn)
    (act live : Bool) (s s' : State), goNode dce nIn live n s = some s' → Step ins act s s' [n]
  | .const64 c, _, _, hn, act, live, s, s', h => Step.key hn h
  | .binOp op a b, _, _, hn, act, live, s, s', h => Step.key hn h
  | .cmpOp op a b, _, _, hn, act, live, s, s', h => Step.key hn h
  | .shiftConst op a k, _, _, hn, act, live, s, s', h => Step.key hn h
  | .assertNz c, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.map_eq_some_iff] at h
    obtain ⟨c', hc, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨w, h1, h2⟩ := hi.rename hn hc
    simp only [evalWNode, h1, h2]
  | .gamma p args t e, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p', hp, args', ha, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨w, h1, h2⟩ := hi.rename hn hp
    obtain ⟨ws, h3, h4⟩ := hi.renameAll hn ha
    simp only [evalWNode, h1, h2, h3, h4, region_eval dce t, region_eval dce e]
  | .theta bound args body, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.map_eq_some_iff] at h
    obtain ⟨args', ha, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨ws, h3, h4⟩ := hi.renameAll hn ha
    simp only [evalWNode, h3, h4]
    exact iterateW_eq (fun ws st => region_eval dce body ws st act)
      (fun ws st o st' h => region_words body ws st act o st' h) bound ws st
  | .angelicWitness w g deps, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.map_eq_some_iff] at h
    obtain ⟨deps', ha, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨ws, h3, h4⟩ := hi.renameAll hn ha
    simp only [evalWNode, h3, h4]
  | .ramLoad l a, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l', hl, a', ha, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨w, h1, h2⟩ := hi.rename hn hl
    obtain ⟨u, h3, h4⟩ := hi.rename hn ha
    simp only [evalWNode, h1, h2, h3, h4]
  | .ramStore l a v, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l', hl, a', ha, v', hv, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨w, h1, h2⟩ := hi.rename hn hl
    obtain ⟨u, h3, h4⟩ := hi.rename hn ha
    obtain ⟨x, h5, h6⟩ := hi.rename hn hv
    simp only [evalWNode, h1, h2, h3, h4, h5, h6]
  | .shoutRead t l i, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l', hl, a', ha, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨w, h1, h2⟩ := hi.rename hn hl
    obtain ⟨u, h3, h4⟩ := hi.rename hn ha
    simp only [evalWNode, h1, h2, h3, h4]
  | .coprocCall k i o, _, _, hn, act, live, s, s', h => by
    simp only [goNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l', hl, a', ha, rfl⟩ := h
    refine Step.push _ _ _ rfl (Nat.le_refl _) (fun ov nv hi st => ?_)
    obtain ⟨u, h3, h4⟩ := hi.rename hn ha
    simp only [evalWNode, h3, h4]
end

/-- On word inputs, from any state and whether or not the region is active, `optimize r` stops
exactly when `r` does and otherwise gives the same outputs, memory and traces. -/
theorem optimize_eval (r : WRegion) (ws : List Word64) (st : WExecState) (act : Bool) :
    (optimize r).eval (ws.map .w64) st act = r.eval (ws.map .w64) st act := by
  rw [optimize, region_eval, region_eval]

#assert_std_axioms optimize_eval


/-- Run a prefix from the input ports. Every key recorded by the optimizer
describes the word in the optimized trace, even after redirects and CSE. -/
theorem goNodes_knows {dce act : Bool} {live : Array Bool} {ns : List WNode}
    {ws : List Word64} {out : State} {st st' : WExecState} {vals : List (List WVal)}
    (hg : goNodes dce ws.length live 0 ns {} = some out)
    (he : evalWNodes ns (ws.map .w64) [] st act = some (vals, st')) :
    ∃ nv, evalWNodes out.nodes.toList (ws.map .w64) [] st act = some (nv, st') ∧
      Knows (getWVal (ws.map .w64) nv) out.keyAt ∧ Words (ws.map .w64) nv := by
  obtain ⟨new, hn, same⟩ := goNodes_step dce live ns (ins := ws.map .w64)
    (nIn := ws.length) (List.length_map _) act 0 {} out hg
  have h := same [] [] (Tracks.start ws) st
  rw [he] at h
  obtain ⟨nv, hn', track⟩ := h
  have eq : out.nodes.toList = new := by simpa using hn
  exact ⟨nv, by rw [eq]; exact hn', track.knows, track.nw⟩

/-- The next rewrite after a successful prefix has the value of the original key. -/
theorem rewrite_after_goNodes {dce act : Bool} {live : Array Bool} {ns : List WNode}
    {ws : List Word64} {out : State} {st st' : WExecState} {vals : List (List WVal)}
    (hg : goNodes dce ws.length live 0 ns {} = some out)
    (he : evalWNodes ns (ws.map .w64) [] st act = some (vals, st')) (k : Key) :
    ∃ nv, evalWNodes out.nodes.toList (ws.map .w64) [] st act = some (nv, st') ∧
      ∀ w, k.eval (getWVal (ws.map .w64) nv) = some w →
        (rewrite out.keyAt k).Holds (getWVal (ws.map .w64) nv) w := by
  obtain ⟨nv, hn, knows, words⟩ := goNodes_knows hg he
  exact ⟨nv, hn, fun _ hw => rewrite_holds knows k hw words⟩

end Dsig.Compiler.WRegion.Opt
