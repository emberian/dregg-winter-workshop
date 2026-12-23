import Dsig.Compiler.WRegionOpt
import Dsig.Compiler.PanCatenaWeld

/-! # `Dsig.Compiler.WRegionWord`: `WRegion` to the typed regions of `PanCatenaWeld`

`toPan r` is a `PanCatenaWeld.Region` with the inputs of `r` and one output more: the last output is
`1` when no assertion of `r` failed and `0` when one did, assertions inside conditionals and loops
included. `toPan_spec` says so for every word input, together with the agreement of the other outputs.

The typed regions have two proved backends: Pancake code (`emitRegionToPan_sound`), and rows over whole
64-bit words (`PanZk.Zkvm.WordCompile.compileWordRegion` for regions with `Region.IsWord`, that is
without `div` and `rem`), where an addition, subtraction or bitwise operation takes one row. Words keep
all 64 bits there, where the circuits of `Weld.Region` stop at 59.

Refused (`none`): nodes with effects other than `assertNz`, signed comparisons, a port out of range,
and conditionals or loops whose operand and result counts do not match.
-/

namespace Dsig.Compiler.WRegion.Word

open Dsig.Compiler.WRegion
open Dsig.Compiler.PanCatenaWeld (Region BOp evalBOp W64 iterate)
open Dsig.Category (appendVec)

set_option autoImplicit false

/-- The values computed so far, as a region from the `n` inputs to all of them. -/
structure Acc (n : Nat) where
  k : Nat
  reg : Region n k
  /-- For each node, the position of its first output and how many it has. -/
  rows : Array (Nat × Nat)
  /-- The position of the word that says no assertion has failed. -/
  ok : Fin k

def Acc.pos {n : Nat} (a : Acc n) : WPort → Option (Fin a.k)
  | .inp i => if h : i < n ∧ i < a.k then some ⟨i, h.2⟩ else none
  | .out j l =>
    match a.rows[j]? with
    | some (s, len) => if h : l < len ∧ s + l < a.k then some ⟨s + l, h.2⟩ else none
    | none => none

/-- The ports `l`, in order. -/
def pick {k : Nat} (l : List (Fin k)) : Region k l.length := .wire fun j => l[j]

def prim2 {k : Nat} (op : BOp) (x y : Fin k) : Region k 1 := .seq (pick [x, y]) (.prim op)

/-- `g` with its first `a'` inputs and first `b'` outputs, for equal counts written differently. -/
def resize {a b a' b' : Nat} (g : Region a b) (ha : a = a') (hb : b = b') : Region a' b' :=
  .seq (.wire fun i => ⟨i.1, ha ▸ i.2⟩) (.seq g (.wire fun j => ⟨j.1, hb ▸ j.2⟩))

/-- The inputs, followed by the results of `g` on them. -/
def beside {k c : Nat} (g : Region k c) : Region k (k + c) :=
  .seq (.wire (appendVec id id)) (.par (.idR k) g)

/-- Compute `g` from the values so far and keep both. -/
def Acc.grow {n c : Nat} (a : Acc n) (g : Region a.k c) : Acc n :=
  ⟨a.k + c, .seq a.reg (beside g), a.rows, a.ok.castAdd c⟩

/-- The values from position `s` on are the `len` outputs of the next node. -/
def Acc.row {n : Nat} (a : Acc n) (s len : Nat) : Acc n := { a with rows := a.rows.push (s, len) }

/-- The outputs of the next node are those of `g`. -/
def Acc.node {n c : Nat} (a : Acc n) (g : Region a.k c) : Acc n := (a.grow g).row a.k c

/-- `ok` becomes `ok & q`. -/
def Acc.require {n : Nat} (a : Acc n) (q : Fin a.k) : Acc n :=
  { a.grow (prim2 .and a.ok q) with ok := Fin.natAdd a.k 0 }

def bopOf : WBinOp → BOp
  | .add => .add | .sub => .sub | .mul => .mul | .udiv => .div
  | .urem => .rem | .and => .and | .or => .or | .xor => .xor

def shiftOf : WShiftOp → Nat → BOp
  | .lsl => .shl | .lsr => .lsr | .asr => .asr

/-- An unsigned comparison, and whether its operands are exchanged. -/
def cmpOf : WCmpOp → Option (BOp × Bool)
  | .eq => some (.eq, false) | .ne => some (.ne, false)
  | .ult => some (.ltu, false) | .ugt => some (.ltu, true)
  | .uge => some (.notLower, false) | .ule => some (.notLower, true)
  | _ => none

/-- One round of a loop on `m` carried words and `ok`: the results of `body`, and `ok` with the
assertions of `body`. -/
def round {m : Nat} (body : Region m (m + 1)) : Region (m + 1) (m + 1) :=
  .seq (beside (.seq (.wire Fin.castSucc) body)) <|
    .seq (.wire fun j : Fin (m + 2) =>
      if h : j.1 < m then ⟨m + 1 + j.1, by omega⟩
      else if j.1 = m then ⟨m, by omega⟩ else ⟨m + 1 + m, by omega⟩)
      (.par (c := 2) (.idR m) (.prim .and))

mutual
/-- `r` as a typed region, with the word that says no assertion failed as its last output. -/
def toPan : (r : WRegion) → Option (Region r.inputs.length (r.outputs.length + 1))
  | .mk ins nodes outs =>
    let start : Acc ins.length := ⟨ins.length + 1, .par (.idR _) (.const 1), #[], Fin.last _⟩
    (toPanNodes nodes start).bind fun a =>
      if h : ((outs.mapM a.pos).map List.length) = some outs.length then
        some (.seq a.reg (.wire fun j =>
          (((outs.mapM a.pos).getD []) ++ [a.ok])[j.1]'(by
            obtain ⟨ps, hp, hl⟩ := Option.map_eq_some_iff.mp h
            simp only [hp, Option.getD_some, List.length_append, List.length_singleton, hl]
            exact j.2)))
      else none

def toPanNodes {n : Nat} : List WNode → Acc n → Option (Acc n)
  | [], a => some a
  | nd :: ns, a => (toPanNode nd a).bind (toPanNodes ns)

def toPanNode {n : Nat} : WNode → Acc n → Option (Acc n)
  | .const64 c, a => some (a.node (.seq (pick []) (.const c.toNat)))
  | .binOp op x y, a =>
    (a.pos x).bind fun x => (a.pos y).map fun y => a.node (prim2 (bopOf op) x y)
  | .cmpOp op x y, a =>
    (cmpOf op).bind fun (b, swap) => (a.pos x).bind fun x => (a.pos y).map fun y =>
      a.node (if swap then prim2 b y x else prim2 b x y)
  | .shiftConst op x k, a =>
    if k < 64 then (a.pos x).map fun x => a.node (prim2 (shiftOf op k) x x) else none
  | .assertNz c, a =>
    (a.pos c).map fun c =>
      let z := a.grow (.seq (pick []) (.const 0))
      let t := z.grow (prim2 .ne (c.castAdd 1) (Fin.natAdd a.k 0))
      (t.require (Fin.natAdd z.k 0)).row 0 0
  | .gamma p args t e, a =>
    (a.pos p).bind fun p => (args.mapM a.pos).bind fun args =>
      (toPan t).bind fun gt => (toPan e).bind fun ge =>
        if h : t.inputs.length = args.length ∧ e.inputs.length = args.length ∧
            e.outputs.length = t.outputs.length then
          let g : Region (args.length + 1) (t.outputs.length + 1) :=
            .gamma (resize gt h.1 rfl) (resize ge h.2.1 (by rw [h.2.2]))
          let b := a.grow (.seq (.wire (appendVec (fun j => args[j]) (fun _ : Fin 1 => p))) g)
          some ((b.require (Fin.natAdd a.k (Fin.last _))).row a.k t.outputs.length)
        else none
  | .theta bound args body, a =>
    (args.mapM a.pos).bind fun args =>
      (toPan body).bind fun g =>
        if h : body.inputs.length = args.length ∧ body.outputs.length = args.length then
          let g : Region args.length (args.length + 1) := resize g h.1 (by rw [h.2])
          let b := a.grow (.seq (.wire (appendVec (fun j => args[j]) (fun _ : Fin 1 => a.ok)))
            (.theta bound (round g)))
          some (({ b with ok := Fin.natAdd a.k (Fin.last _) } : Acc n).row a.k args.length)
        else none
  | _, _ => none
end

/-! ## Agreement -/

/-- Words as the input of a typed region. -/
def vec (ws : List Word64) (n : Nat) : Fin n → Nat := fun i => (ws.getD i.1 0#64).toNat

def Acc.val {n : Nat} (a : Acc n) (x : Fin n → Nat) : Fin a.k → Nat := a.reg.eval x

theorem append_lt {m n : Nat} (u : Fin m → Nat) (v : Fin n → Nat) (i : Fin (m + n)) (h : i.1 < m) :
    appendVec u v i = u ⟨i.1, h⟩ := by simp [appendVec, h]

theorem append_ge {m n : Nat} (u : Fin m → Nat) (v : Fin n → Nat) (j : Fin n) :
    appendVec u v (Fin.natAdd m j) = v j := by
  have h : ¬ (m + j.1 < m) := by omega
  simp [appendVec, h]

theorem beside_eval {k c : Nat} (g : Region k c) (v : Fin k → Nat) :
    (beside g).eval v = appendVec v (g.eval v) := by
  have h1 : Dsig.Category.fstVec (m := k) (n := k) (fun j => v (appendVec id id j)) = v := by
    funext i; simp [Dsig.Category.fstVec, appendVec, i.2]
  have h2 : Dsig.Category.sndVec (m := k) (n := k) (fun j => v (appendVec id id j)) = v := by
    funext i
    have h : ¬ (k + i.1 < k) := by omega
    simp [Dsig.Category.sndVec, appendVec, h]
  simp only [beside, Region.eval, Region.idR, h1, h2]
  rfl

theorem grow_val {n c : Nat} (a : Acc n) (g : Region a.k c) (x : Fin n → Nat) :
    (a.grow g).val x = appendVec (a.val x) (g.eval (a.val x)) :=
  beside_eval g (a.val x)

theorem prim2_eval {k : Nat} (op : BOp) (u v : Fin k) (x : Fin k → Nat) (j : Fin 1) :
    (prim2 op u v).eval x j = evalBOp op (x u) (x v) := rfl

theorem grow_old {n c : Nat} (a : Acc n) (g : Region a.k c) (x : Fin n → Nat) (q : Fin a.k) :
    (a.grow g).val x (q.castAdd c) = a.val x q := by
  rw [grow_val]; exact append_lt _ _ _ q.2

theorem grow_new {n c : Nat} (a : Acc n) (g : Region a.k c) (x : Fin n → Nat) (j : Fin c) :
    (a.grow g).val x (Fin.natAdd a.k j) = g.eval (a.val x) j := by
  rw [grow_val]; exact append_ge _ _ j

/-- `ok & q` is `ok` when `q` is one and `0` when either is zero. -/
theorem and_one (a : Nat) (ha : a ≤ 1) : evalBOp .and a 1 = a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> decide
theorem and_zero (a : Nat) : evalBOp .and a 0 = 0 := by simp [evalBOp]
theorem zero_and (a : Nat) : evalBOp .and 0 a = 0 := by simp [evalBOp]

theorem require_val {n : Nat} (a : Acc n) (q : Fin a.k) (x : Fin n → Nat) :
    (a.require q).val x (a.require q).ok = evalBOp .and (a.val x a.ok) (a.val x q) :=
  grow_new a _ x 0

theorem toNat_W64 (w : Word64) : w.toNat % W64 = w.toNat := Nat.mod_eq_of_lt w.isLt

theorem bopOf_eval (op : WBinOp) (x y : Word64) :
    evalBOp (bopOf op) x.toNat y.toNat = (op.eval x y).toNat := by
  have hx := x.isLt; have hy := y.isLt
  have h64 : (2 : Nat) ^ 64 = W64 := by decide
  cases op <;> simp only [bopOf, evalBOp, WBinOp.eval, toNat_W64]
  · rw [BitVec.toNat_add, h64]
  · rw [BitVec.toNat_sub, h64, Nat.add_comm]
  · rw [BitVec.toNat_mul, h64]
  · by_cases h : y = 0#64
    · subst h; simp [W64]
    · have : y.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
      simp [h, this]
  · by_cases h : y = 0#64
    · subst h; simp
    · have : y.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
      simp [h, this]
  · rw [BitVec.toNat_and]; exact Nat.mod_eq_of_lt (h64 ▸ Nat.and_lt_two_pow _ hy)
  · rw [BitVec.toNat_or]; exact Nat.mod_eq_of_lt (h64 ▸ Nat.or_lt_two_pow hx hy)
  · rw [BitVec.toNat_xor]; exact Nat.mod_eq_of_lt (h64 ▸ Nat.xor_lt_two_pow hx hy)

theorem shiftOf_eval (op : WShiftOp) (x : Word64) (k y : Nat) (hk : k < 64) :
    evalBOp (shiftOf op k) x.toNat y = (op.eval x k).toNat := by
  have h64 : (2 : Nat) ^ 64 = W64 := by decide
  rw [wshiftOp_matches_weld op x k hk]
  cases op <;> simp only [shiftOf, evalBOp, wshiftToWeld, Dsig.Hypergraph.Weld.PShift.eval, toNat_W64,
    Dsig.Hypergraph.Weld.w64, h64]
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  rw [h63]
  split
  · rfl
  · exact (Nat.mod_eq_of_lt (Dsig.Compiler.PanCatenaWeld.asr_neg_lt _ _ x.isLt)).symm

theorem cmpOf_eval (op : WCmpOp) (b : BOp) (swap : Bool) (h : cmpOf op = some (b, swap)) (x y : Word64) :
    (if swap then evalBOp b y.toNat x.toNat else evalBOp b x.toNat y.toNat) =
      (if op.eval x y then 1#64 else 0#64 : Word64).toNat := by
  have hb : ∀ c : Bool, (if c then 1#64 else 0#64 : Word64).toNat = if c then 1 else 0 := by decide
  rw [hb]
  cases op <;> simp only [cmpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    simp [evalBOp, WCmpOp.eval, toNat_W64, BitVec.ult, BitVec.ule, BitVec.toNat_inj]

/-- `a` has one row for each of the `m` nodes behind it, and every row lies in its values. -/
structure Shape {n : Nat} (a : Acc n) (m : Nat) : Prop where
  size : a.rows.size = m
  inp : n ≤ a.k
  fits : ∀ (j s l : Nat), a.rows[j]? = some (s, l) → s + l ≤ a.k

/-- On input `x`, `a` holds the results `vals` of a run on `ins` in which no assertion failed. -/
structure Live {n : Nat} (a : Acc n) (x : Fin n → Nat) (ins : List WVal) (vals : List (List WVal)) : Prop where
  read : ∀ p q, a.pos p = some q → ∃ w, getWVal ins vals p = some (.w64 w) ∧ a.val x q = w.toNat
  ok : a.val x a.ok = 1

/-- `b` keeps the values of `a` where they are. -/
def Keeps {n : Nat} (a b : Acc n) : Prop :=
  b.rows = a.rows ∧ ∃ h : a.k ≤ b.k, ∀ x q, b.val x (q.castLE h) = a.val x q

theorem Keeps.grow {n c : Nat} (a : Acc n) (g : Region a.k c) : Keeps a (a.grow g) :=
  ⟨rfl, Nat.le_add_right _ _, fun x q => grow_old a g x q⟩

theorem Keeps.trans {n : Nat} {a b c : Acc n} (h : Keeps a b) (k : Keeps b c) : Keeps a c := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k
  exact ⟨k1.trans h1, Nat.le_trans h2 k2, fun x q => (k3 x (q.castLE h2)).trans (h3 x q)⟩

theorem Keeps.setOk {n : Nat} {a b : Acc n} (h : Keeps a b) (q : Fin b.k) :
    Keeps a { b with ok := q } := h

theorem Keeps.require {n : Nat} (a : Acc n) (q : Fin a.k) : Keeps a (a.require q) :=
  (Keeps.grow a _).setOk _

theorem Shape.row {n m : Nat} {a b : Acc n} (h : Shape a m) (hk : Keeps a b) (s len : Nat)
    (hs : s + len ≤ b.k) : Shape (b.row s len) (m + 1) := by
  obtain ⟨h1, h2, _⟩ := hk
  refine ⟨by simp [Acc.row, h1, h.size], Nat.le_trans h.inp h2, fun j s' l hj => ?_⟩
  by_cases hj' : j = m
  · subst hj'
    rw [← h.size, ← h1] at hj
    simp only [Acc.row, Array.getElem?_push_size, Option.some.injEq, Prod.mk.injEq] at hj
    simp only [Acc.row]; omega
  · have : a.rows[j]? = some (s', l) := by
      rw [← h1]
      simpa [Acc.row, Array.getElem?_push, h1, h.size, hj'] using hj
    exact Nat.le_trans (h.fits j s' l this) h2

/-- The next node's results `us` are at `s`. -/
theorem Live.row {n : Nat} {a b : Acc n} {x : Fin n → Nat} {ins : List WVal} {vals : List (List WVal)}
    (h : Live a x ins vals) (hsh : Shape a vals.length) (hk : Keeps a b) (s : Nat) (us : List Word64)
    (hs : s + us.length ≤ b.k)
    (hv : ∀ (l : Nat) (hl : l < us.length), b.val x ⟨s + l, by omega⟩ = us[l].toNat)
    (hok : b.val x b.ok = 1) :
    Live (b.row s us.length) x ins (vals ++ [us.map .w64]) := by
  obtain ⟨h1, h2, h3⟩ := hk
  refine ⟨fun p q hp => ?_, hok⟩
  have old : ∀ (q' : Fin a.k), a.pos p = some q' → q.1 = q'.1 →
      ∃ w, getWVal ins (vals ++ [us.map .w64]) p = some (.w64 w) ∧ (b.row s us.length).val x q = w.toNat := by
    intro q' hq' he
    obtain ⟨w, hw, hx⟩ := h.read p q' hq'
    refine ⟨w, Opt.getWVal_append _ hw, ?_⟩
    rw [← hx, ← h3 x q']
    exact congrArg (b.val x) (Fin.ext he)
  cases p with
  | inp i =>
    simp only [Acc.pos, Option.dite_none_right_eq_some, Option.some.injEq] at hp
    obtain ⟨hi, rfl⟩ := hp
    exact old ⟨i, Nat.lt_of_lt_of_le hi.1 hsh.inp⟩
      (by simp [Acc.pos, hi.1, Nat.lt_of_lt_of_le hi.1 hsh.inp]) rfl
  | out j l =>
    simp only [Acc.pos] at hp
    split at hp
    · rename_i s' len hr
      simp only [Option.dite_none_right_eq_some, Option.some.injEq] at hp
      obtain ⟨hl, rfl⟩ := hp
      by_cases hj : j = vals.length
      · subst hj
        rw [← hsh.size, ← h1] at hr
        simp only [Acc.row, Array.getElem?_push_size, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨us[l], by rw [Opt.getWVal_new]; simp [hl.1], hv l hl.1⟩
      · have hr' : a.rows[j]? = some (s', len) := by
          rw [← h1]
          simpa [Acc.row, Array.getElem?_push, h1, hsh.size, hj] using hr
        have hb := hsh.fits j s' len hr'
        exact old ⟨s' + l, by omega⟩ (by simp [Acc.pos, hr', hl.1, show s' + l < a.k by omega]) rfl
    · cases hp

theorem Live.readAll {n : Nat} {a : Acc n} {x : Fin n → Nat} {ins : List WVal} {vals : List (List WVal)}
    (h : Live a x ins vals) : ∀ {ps : List WPort} {qs : List (Fin a.k)}, ps.mapM a.pos = some qs →
      ∃ ws : List Word64, ps.mapM (getWVal ins vals) = some (ws.map .w64) ∧ ws.length = qs.length ∧
        ∀ (j : Nat) (hj : j < qs.length), a.val x qs[j] = (ws.getD j 0#64).toNat
  | [], qs, hq => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hq
    subst hq
    exact ⟨[], rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | p :: ps, qs, hq => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hq
    obtain ⟨q, h1, qs', h2, rfl⟩ := hq
    obtain ⟨w, hw, hx⟩ := h.read p q h1
    obtain ⟨ws, h3, h4, h5⟩ := h.readAll h2
    refine ⟨w :: ws, by simp [hw, h3], by simp [h4], fun j hj => ?_⟩
    cases j with
    | zero => simpa using hx
    | succ j => simpa using h5 j (by simpa using hj)

/-- What `toPan r = some g` promises on the words `ws`. -/
def Agrees (r : WRegion) (g : Region r.inputs.length (r.outputs.length + 1)) : Prop :=
  ∀ (ws : List Word64), ws.length = r.inputs.length → ∀ st,
    match r.eval (ws.map .w64) st true with
    | none => g.eval (vec ws _) (Fin.last _) = 0
    | some (o, st') => st' = st ∧ g.eval (vec ws _) (Fin.last _) = 1 ∧
        ∃ us : List Word64, o = us.map .w64 ∧ us.length = r.outputs.length ∧
          ∀ j : Fin r.outputs.length, g.eval (vec ws _) j.castSucc = (us.getD j.1 0#64).toNat

/-- What a step from `a` to `b` promises when `a` has `m` nodes behind it. -/
def Follows {n : Nat} (nodes : List WNode) (a b : Acc n) : Prop :=
  ∀ m, Shape a m → Shape b (m + nodes.length) ∧
    ∀ (x : Fin n → Nat), (a.val x a.ok = 0 → b.val x b.ok = 0) ∧
      ∀ (ins : List WVal) (vals : List (List WVal)), vals.length = m → Live a x ins vals → ∀ st,
        match evalWNodes nodes ins vals st true with
        | none => b.val x b.ok = 0
        | some (vals', st') => st' = st ∧ vals'.length = m + nodes.length ∧ Live b x ins vals'

/-- A node that always runs and returns `us`. -/
theorem Follows.pure {n : Nat} {a : Acc n} {nd : WNode} (g : Region a.k 1)
    (h : ∀ x ins vals, Live a x ins vals → ∃ w : Word64, g.eval (a.val x) 0 = w.toNat ∧
      ∀ st, evalWNode nd ins vals st true = some ([.w64 w], st)) :
    Follows [nd] a (a.node g) := by
  intro m hsh
  refine ⟨hsh.row (Keeps.grow a g) _ _ (Nat.le_refl _), fun x => ⟨fun h0 => ?_, ?_⟩⟩
  · exact (grow_old a g x a.ok).trans h0
  · intro ins vals hlen hl st
    obtain ⟨w, hg, he⟩ := h x ins vals hl
    simp only [evalWNodes, he]
    refine ⟨trivial, by simp [hlen], ?_⟩
    exact hl.row (hlen ▸ hsh) (Keeps.grow a g) a.k [w] (Nat.le_refl _)
      (fun l hl' => by
        have h0 : l = 0 := by simpa using hl'
        subst h0
        exact (grow_new a g x 0).trans hg)
      ((grow_old a g x a.ok).trans hl.ok)

theorem resize_eval {a b a' b' : Nat} (g : Region a b) (ha : a = a') (hb : b = b') (v : Fin a' → Nat)
    (j : Fin b') : (resize g ha hb).eval v j = g.eval (fun i => v ⟨i.1, ha ▸ i.2⟩) ⟨j.1, hb ▸ j.2⟩ := rfl

/-- `Agrees`, for a region whose counts are written `a` and `b`. -/
def AgreesAt (r : WRegion) (a b : Nat) (g : Region a (b + 1)) : Prop :=
  ∀ (ws : List Word64), ws.length = a → ∀ st,
    match r.eval (ws.map .w64) st true with
    | none => g.eval (vec ws a) (Fin.last _) = 0
    | some (o, st') => st' = st ∧ g.eval (vec ws a) (Fin.last _) = 1 ∧
        ∃ us : List Word64, o = us.map .w64 ∧ us.length = b ∧
          ∀ j : Fin b, g.eval (vec ws a) j.castSucc = (us.getD j.1 0#64).toNat

theorem Agrees.at {r : WRegion} {g : Region r.inputs.length (r.outputs.length + 1)} (h : Agrees r g)
    {a b : Nat} (ha : r.inputs.length = a) (hb : r.outputs.length = b) :
    AgreesAt r a b (resize g ha (by rw [hb])) := by
  subst ha; subst hb
  exact h

theorem round_last {m : Nat} (g : Region m (m + 1)) (v : Fin (m + 1) → Nat) :
    (round g).eval v (Fin.last m) =
      evalBOp .and (v (Fin.last m)) (g.eval (fun i => v i.castSucc) (Fin.last m)) := by
  have h1 : ¬ (m + 1 + m < m + 1) := by omega
  have h4 : ¬ (m + 1 < m) := by omega
  simp only [round, Region.eval, beside_eval]
  simp [appendVec, Dsig.Category.sndVec, Fin.last, h1, h4]

theorem round_cast {m : Nat} (g : Region m (m + 1)) (v : Fin (m + 1) → Nat) (j : Fin m) :
    (round g).eval v j.castSucc = g.eval (fun i => v i.castSucc) j.castSucc := by
  have h1 : ¬ (m + 1 + j.1 < m + 1) := by omega
  simp only [round, Region.eval, beside_eval]
  simp [appendVec, Dsig.Category.fstVec, Region.idR, Region.eval, j.2, h1]
  rfl

theorem rounds_dead {m : Nat} (g : Region m (m + 1)) : ∀ (n : Nat) (v : Fin (m + 1) → Nat),
    v (Fin.last m) = 0 → iterate (round g).eval n v (Fin.last m) = 0
  | 0, _, h => h
  | n + 1, v, h => rounds_dead g n _ (by rw [round_last, h, zero_and])

theorem rounds_live {r : WRegion} {m : Nat} {g : Region m (m + 1)} (h : AgreesAt r m m g) :
    ∀ (n : Nat) (ws : List Word64) (st : WExecState) (v : Fin (m + 1) → Nat), ws.length = m →
      (fun i => v i.castSucc) = vec ws m → v (Fin.last m) = 1 →
      match iterateW (fun xs s => r.eval xs s true) n (ws.map .w64) st with
      | none => iterate (round g).eval n v (Fin.last m) = 0
      | some (o, st') => st' = st ∧ iterate (round g).eval n v (Fin.last m) = 1 ∧
          ∃ us : List Word64, o = us.map .w64 ∧ us.length = m ∧
            ∀ j : Fin m, iterate (round g).eval n v j.castSucc = (us.getD j.1 0#64).toNat
  | 0, ws, st, v, hl, hv, h1 => ⟨rfl, h1, ws, rfl, hl, fun j => congrFun hv j⟩
  | n + 1, ws, st, v, hl, hv, h1 => by
    have hb := h ws hl st
    simp only [iterateW]
    cases he : r.eval (ws.map .w64) st true with
    | none =>
      rw [he] at hb
      simp only at hb ⊢
      exact rounds_dead g n _ (by rw [round_last, hv, hb, and_zero])
    | some p =>
      rw [he] at hb
      obtain ⟨h2, h3, us, h4, h5, h6⟩ := hb
      have := rounds_live h n us st ((round g).eval v) h5
        (by funext i; rw [round_cast, hv, h6 i]; rfl)
        (by rw [round_last, hv, h3, h1]; decide)
      simp only [h2, h4]
      exact this

/-- A region that runs `nd` and tells in its last output whether an assertion failed. The case of
conditionals and loops: `b` is `a` followed by `g`, with `ok` replaced. -/
theorem Follows.nested {n c : Nat} {a : Acc n} {nd : WNode} (g : Region a.k (c + 1)) (b : Acc n)
    (hk : Keeps (a.grow g) b)
    (hdead : ∀ x, a.val x a.ok = 0 → b.val x b.ok = 0)
    (hlive : ∀ x ins vals, Live a x ins vals → ∀ st,
      match evalWNode nd ins vals st true with
      | none => b.val x b.ok = 0
      | some (o, st') => st' = st ∧ b.val x b.ok = 1 ∧ ∃ us : List Word64, o = us.map .w64 ∧ us.length = c ∧
          ∀ j : Fin c, g.eval (a.val x) j.castSucc = (us.getD j.1 0#64).toNat) :
    Follows [nd] a (b.row a.k c) := by
  intro m hsh
  have hk' := (Keeps.grow a g).trans hk
  obtain ⟨_, hle, hval⟩ := hk
  have hsz : a.k + c ≤ b.k := Nat.le_trans (Nat.add_le_add_left (Nat.le_succ c) _) hle
  refine ⟨hsh.row hk' _ _ hsz, fun x => ⟨hdead x, ?_⟩⟩
  intro ins vals hlen hl st
  have h := hlive x ins vals hl st
  simp only [evalWNodes]
  cases he : evalWNode nd ins vals st true with
  | none => rw [he] at h; exact h
  | some p =>
    rw [he] at h
    obtain ⟨h1, h2, us, h3, h4, h5⟩ := h
    simp only [h3]
    subst h4
    refine ⟨h1, by simp [hlen], ?_⟩
    refine hl.row (hlen ▸ hsh) hk' a.k us hsz (fun l hl' => ?_) h2
    have h6 := ((hval x _).trans (grow_new a g x (Fin.castSucc ⟨l, hl'⟩))).trans (h5 ⟨l, hl'⟩)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', Option.getD_some] at h6
    exact h6

mutual
theorem toPan_agrees : ∀ (r : WRegion) (g : Region r.inputs.length (r.outputs.length + 1)),
    toPan r = some g → Agrees r g
  | .mk tys nodes outs, g, h => by
    simp only [toPan, Option.bind_eq_some_iff, Option.dite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨a, ha, hout, rfl⟩ := h
    obtain ⟨ps, hp, hpl⟩ := Option.map_eq_some_iff.mp hout
    intro ws hl st
    have hl' : ws.length = tys.length := hl
    let start : Acc tys.length := ⟨tys.length + 1, .par (.idR _) (.const 1), #[], Fin.last _⟩
    have hsh : Shape start 0 :=
      ⟨rfl, Nat.le_succ _, fun j s l hj => by simp [start] at hj⟩
    have hsv : ∀ x : Fin tys.length → Nat, start.val x = appendVec x (fun _ : Fin 1 => 1) := by
      intro x; rfl
    have hstart : Live start (vec ws tys.length) (ws.map .w64) [] := by
      refine ⟨fun p q hq => ?_, by rw [hsv]; simp [appendVec, start, Fin.last]⟩
      cases p with
      | inp i =>
        simp only [Acc.pos, Option.dite_none_right_eq_some, Option.some.injEq] at hq
        obtain ⟨hi, rfl⟩ := hq
        have hi' : i < ws.length := by omega
        exact ⟨ws[i], by simp [getWVal, hi'], by rw [hsv]; simp [appendVec, hi.1, vec, hi']⟩
      | out j l => simp [Acc.pos, start] at hq
    obtain ⟨_, hrun⟩ := toPanNodes_follows nodes start a ha 0 hsh
    have hx := (hrun (vec ws tys.length)).2 (ws.map .w64) [] rfl hstart st
    -- the last output is `ok`, the others are the ports of `outs`
    have hlast : ∀ (x : Fin tys.length → Nat) (j : Fin (outs.length + 1)),
        Region.eval (.seq a.reg (.wire fun j : Fin (outs.length + 1) =>
          (((outs.mapM a.pos).getD []) ++ [a.ok])[j.1]'(by
            simp only [hp, Option.getD_some, List.length_append, List.length_singleton, hpl]
            exact j.2))) x j =
        a.val x ((ps ++ [a.ok])[j.1]'(by simp only [List.length_append, List.length_singleton, hpl]; exact j.2)) := by
      intro x j
      simp only [Region.eval, Acc.val, hp, Option.getD_some]
    simp only [WRegion.eval, List.length_map, hl', ↓reduceIte]
    have e1 : ∀ x : Fin tys.length → Nat, a.val x ((ps ++ [a.ok])[outs.length]'(by simp [hpl])) = a.val x a.ok := by
      intro x; congr 1; simp [← hpl]
    cases he : evalWNodes nodes (ws.map .w64) [] st true with
    | none =>
      rw [he] at hx
      exact (hlast _ (Fin.last _)).trans ((e1 _).trans hx)
    | some r =>
      rw [he] at hx
      obtain ⟨h1, _, h2⟩ := hx
      obtain ⟨us, h3, h4, h5⟩ := h2.readAll hp
      simp only [h3]
      refine ⟨h1, (hlast _ (Fin.last _)).trans ((e1 _).trans h2.ok), us, rfl, h4.trans hpl, fun j => ?_⟩
      refine (hlast _ j.castSucc).trans ?_
      have hj : j.1 < ps.length := by rw [hpl]; exact j.2
      rw [← h5 j.1 hj]
      congr 1
      simp [List.getElem_append_left hj]

theorem toPanNodes_follows : ∀ {n : Nat} (ns : List WNode) (a b : Acc n), toPanNodes ns a = some b →
    Follows ns a b
  | _, [], a, b, h => by
    simp only [toPanNodes, Option.some.injEq] at h
    subst h
    intro m hsh
    exact ⟨hsh, fun x => ⟨id, fun ins vals hlen hl st => ⟨rfl, hlen, hl⟩⟩⟩
  | _, nd :: ns, a, b, h => by
    simp only [toPanNodes, Option.bind_eq_some_iff] at h
    obtain ⟨c, h1, h2⟩ := h
    intro m hsh
    obtain ⟨hc, f1⟩ := toPanNode_follows nd a c h1 m hsh
    obtain ⟨hb, f2⟩ := toPanNodes_follows ns c b h2 _ hc
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hb, fun x => ⟨fun h0 => (f2 x).1 ((f1 x).1 h0), ?_⟩⟩
    intro ins vals hlen hl st
    have hx := (f1 x).2 ins vals hlen hl st
    rw [show nd :: ns = [nd] ++ ns from rfl, Opt.evalWNodes_append]
    cases he : evalWNodes [nd] ins vals st true with
    | none => rw [he] at hx; exact (f2 x).1 hx
    | some r =>
      rw [he] at hx
      obtain ⟨h3, h4, h5⟩ := hx
      have hy := (f2 x).2 ins r.1 h4 h5 r.2
      simp only [Option.bind_some]
      cases he' : evalWNodes ns ins r.1 r.2 true with
      | none => rw [he'] at hy; exact hy
      | some r' =>
        rw [he'] at hy
        obtain ⟨h6, h7, h8⟩ := hy
        exact ⟨h6.trans h3, by rw [h7]; simp; omega, h8⟩

theorem toPanNode_follows : ∀ {n : Nat} (nd : WNode) (a b : Acc n), toPanNode nd a = some b →
    Follows [nd] a b
  | _, .const64 c, a, b, h => by
    simp only [toPanNode, Option.some.injEq] at h
    subst h
    exact Follows.pure _ fun x ins vals _ => ⟨c, rfl, fun st => rfl⟩
  | _, .binOp op p q, a, b, h => by
    simp only [toPanNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    refine Follows.pure _ fun x ins vals hl => ?_
    obtain ⟨u, h1, h2⟩ := hl.read _ _ hp
    obtain ⟨v, h3, h4⟩ := hl.read _ _ hq
    exact ⟨op.eval u v, by rw [prim2_eval, h2, h4, bopOf_eval],
      fun st => by simp only [evalWNode, h1, h3, WVal.asWord64]⟩
  | _, .cmpOp op p q, a, b, h => by
    simp only [toPanNode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨bop, swap⟩, ho, p', hp, q', hq, rfl⟩ := h
    refine Follows.pure _ fun x ins vals hl => ?_
    obtain ⟨u, h1, h2⟩ := hl.read _ _ hp
    obtain ⟨v, h3, h4⟩ := hl.read _ _ hq
    refine ⟨if op.eval u v then 1#64 else 0#64, ?_, fun st => by simp only [evalWNode, h1, h3, WVal.asWord64]; rfl⟩
    rw [← cmpOf_eval op bop swap ho]
    cases swap <;> simp [prim2_eval, h2, h4]
  | _, .shiftConst op p k, a, b, h => by
    simp only [toPanNode, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨hk, p', hp, rfl⟩ := h
    refine Follows.pure _ fun x ins vals hl => ?_
    obtain ⟨u, h1, h2⟩ := hl.read _ _ hp
    exact ⟨op.eval u k, by rw [prim2_eval, h2, shiftOf_eval op u k _ hk],
      fun st => by simp only [evalWNode, h1, hk, ↓reduceIte, WVal.asWord64]⟩
  | _, .assertNz c, a, b, h => by
    simp only [toPanNode, Option.map_eq_some_iff] at h
    obtain ⟨c', hc, rfl⟩ := h
    let z := a.grow (.seq (pick []) (.const 0))
    let t := z.grow (prim2 .ne (c'.castAdd 1) (Fin.natAdd a.k 0))
    have hk : Keeps a (t.require (Fin.natAdd z.k 0)) :=
      ((Keeps.grow a _).trans (Keeps.grow z _)).trans (Keeps.require t _)
    have hok : ∀ x, (t.require (Fin.natAdd z.k 0)).val x (t.require (Fin.natAdd z.k 0)).ok =
        evalBOp .and (a.val x a.ok) (evalBOp .ne (a.val x c') 0) := by
      intro x
      refine (require_val t (Fin.natAdd z.k 0) x).trans ?_
      congr 1
      · exact (grow_old z _ x _).trans (grow_old a _ x _)
      · refine (grow_new z _ x 0).trans ?_
        exact congr (congrArg (evalBOp .ne) (grow_old a _ x c')) (grow_new a _ x 0)
    intro m hsh
    refine ⟨hsh.row hk 0 0 (Nat.zero_le _), fun x => ⟨fun h0 => ?_, ?_⟩⟩
    · exact (hok x).trans (by rw [h0, zero_and])
    · intro ins vals hlen hl st
      obtain ⟨u, h1, h2⟩ := hl.read _ _ hc
      have hne : evalBOp .ne u.toNat 0 = if u == 0#64 then 0 else 1 := by
        simp [evalBOp, toNat_W64, ← BitVec.toNat_inj]
      simp only [evalWNodes, evalWNode, h1, WVal.asWord64, Bool.true_and]
      by_cases hu : (u == 0#64) = true
      · simp only [hu, ↓reduceIte]
        exact (hok x).trans (by rw [h2, hne, ite_eq_left hu, and_zero])
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, by simp [hlen], ?_⟩
        refine hl.row (hlen ▸ hsh) hk 0 [] (Nat.zero_le _) (fun l hl' => absurd hl' (Nat.not_lt_zero _)) ?_
        exact (hok x).trans (by rw [h2, hne, ite_eq_right hu, hl.ok]; decide)
  | _, .gamma p args t e, a, b, h => by
    simp only [toPanNode, Option.bind_eq_some_iff, Option.dite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨p', hp, args', hargs, gt, ht, ge, he, hc, rfl⟩ := h
    have At := (toPan_agrees t gt ht).at hc.1 rfl
    have Ae := (toPan_agrees e ge he).at hc.2.1 hc.2.2
    refine Follows.nested _ _ (Keeps.require _ _) (fun x h0 => ?_) (fun x ins vals hl st => ?_)
    · refine (require_val _ _ x).trans ?_
      refine (congrArg (evalBOp .and · _) ((grow_old a _ x a.ok).trans h0)).trans (zero_and _)
    · obtain ⟨u, h1, h2⟩ := hl.read _ _ hp
      obtain ⟨ws, h3, h4, h5⟩ := hl.readAll hargs
      have hvec : (fun i : Fin args'.length => a.val x args'[i]) = vec ws args'.length := by
        funext i; exact h5 i.1 i.2
      let g := Region.seq (.wire (appendVec (fun j => args'[j]) (fun _ : Fin 1 => p')))
          (.gamma (resize gt hc.1 rfl) (resize ge hc.2.1 (by rw [hc.2.2])))
      have hg : ∀ j, g.eval (a.val x) j =
          if u.toNat ≠ 0 then (resize gt hc.1 rfl).eval (vec ws _) j
          else (resize ge hc.2.1 (by rw [hc.2.2])).eval (vec ws _) j := by
        intro j
        have e1 : (fun i : Fin args'.length => a.val x
            (appendVec (fun j => args'[j]) (fun _ : Fin 1 => p') i.castSucc)) = vec ws _ := by
          rw [← hvec]; funext i; simp [appendVec]
        have e2 : a.val x (appendVec (fun j => args'[j]) (fun _ : Fin 1 => p') (Fin.last args'.length)) =
            u.toNat := by
          rw [← h2]; simp [appendVec, Fin.last]
        simp only [g, Region.eval, e1, e2]
        split <;> rfl
      have hok : ∀ y, g.eval (a.val x) (Fin.last _) = y →
          ((a.grow g).require (Fin.natAdd a.k (Fin.last _))).val x
            ((a.grow g).require (Fin.natAdd a.k (Fin.last _))).ok = evalBOp .and 1 y := by
        intro y hy
        refine (require_val _ _ x).trans ?_
        congr 1
        · exact (grow_old a g x a.ok).trans hl.ok
        · exact (grow_new a g x _).trans hy
      have arm : ∀ (r : WRegion) (gr : Region args'.length (t.outputs.length + 1)),
          AgreesAt r args'.length t.outputs.length gr →
          (∀ j, g.eval (a.val x) j = gr.eval (vec ws _) j) →
          match r.eval (ws.map .w64) st true with
          | none => ((a.grow g).require (Fin.natAdd a.k (Fin.last _))).val x
              ((a.grow g).require (Fin.natAdd a.k (Fin.last _))).ok = 0
          | some (o, st') => st' = st ∧ ((a.grow g).require (Fin.natAdd a.k (Fin.last _))).val x
              ((a.grow g).require (Fin.natAdd a.k (Fin.last _))).ok = 1 ∧
              ∃ us : List Word64, o = us.map .w64 ∧ us.length = t.outputs.length ∧
                ∀ j : Fin t.outputs.length, g.eval (a.val x) j.castSucc = (us.getD j.1 0#64).toNat := by
        intro r gr hr hj
        have := hr ws h4 st
        cases he : r.eval (ws.map .w64) st true with
        | none =>
          rw [he] at this
          exact (hok _ ((hj _).trans this)).trans (by decide)
        | some o =>
          rw [he] at this
          obtain ⟨k1, k2, us, k3, k4, k5⟩ := this
          exact ⟨k1, (hok _ ((hj _).trans k2)).trans (by decide), us, k3, k4, fun j => (hj _).trans (k5 j)⟩
      simp only [evalWNode, h1, h3, WVal.asWord64]
      by_cases hu : u = 0#64
      · have h0 : (u != 0#64) = false := by simp [hu]
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact arm e _ Ae (fun j => (hg j).trans (ite_eq_right (by simp [hu])))
      · have h0 : (u != 0#64) = true := by simp [hu]
        have hn : u.toNat ≠ 0 := fun h => hu (BitVec.eq_of_toNat_eq h)
        simp only [h0, ↓reduceIte]
        exact arm t _ At (fun j => (hg j).trans (ite_eq_left hn))
  | _, .theta bound args body, a, b, h => by
    simp only [toPanNode, Option.bind_eq_some_iff, Option.dite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨args', hargs, g0, hg, hc, rfl⟩ := h
    have A := (toPan_agrees body g0 hg).at hc.1 hc.2
    have ev : ∀ x, Region.eval (.seq (.wire (appendVec (fun j => args'[j]) (fun _ : Fin 1 => a.ok)))
        (.theta bound (round (resize g0 hc.1 (by rw [hc.2]))))) (a.val x) =
        iterate (round (resize g0 hc.1 (by rw [hc.2]))).eval bound
          (fun i => a.val x (appendVec (fun j => args'[j]) (fun _ : Fin 1 => a.ok) i)) := fun x => rfl
    have vl : ∀ x, a.val x (appendVec (fun j => args'[j]) (fun _ : Fin 1 => a.ok) (Fin.last args'.length)) =
        a.val x a.ok := fun x => by simp [appendVec, Fin.last]
    refine Follows.nested _ _ (Keeps.setOk ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩ _)
      (fun x h0 => ?_) (fun x ins vals hl st => ?_)
    · refine (grow_new a _ x (Fin.last _)).trans ?_
      rw [ev]
      exact rounds_dead _ bound _ ((vl x).trans h0)
    · obtain ⟨ws, h3, h4, h5⟩ := hl.readAll hargs
      have hv : (fun i : Fin args'.length => a.val x
          (appendVec (fun j => args'[j]) (fun _ : Fin 1 => a.ok) i.castSucc)) = vec ws _ := by
        funext i
        have := h5 i.1 i.2
        simpa [appendVec, vec] using this
      have := rounds_live A bound ws st
        (fun i => a.val x (appendVec (fun j => args'[j]) (fun _ : Fin 1 => a.ok) i)) h4 hv ((vl x).trans hl.ok)
      simp only [evalWNode, h3]
      cases he : iterateW (fun xs s => body.eval xs s true) bound (ws.map .w64) st with
      | none =>
        rw [he] at this
        exact (grow_new a _ x (Fin.last _)).trans ((congrFun (ev x) _).trans this)
      | some o =>
        rw [he] at this
        obtain ⟨k1, k2, us, k3, k4, k5⟩ := this
        exact ⟨k1, (grow_new a _ x (Fin.last _)).trans ((congrFun (ev x) _).trans k2), us, k3, k4,
          fun j => (congrFun (ev x) _).trans (k5 j)⟩
  | _, .angelicWitness .., _, _, h => by simp [toPanNode] at h
  | _, .ramLoad .., _, _, h => by simp [toPanNode] at h
  | _, .ramStore .., _, _, h => by simp [toPanNode] at h
  | _, .shoutRead .., _, _, h => by simp [toPanNode] at h
  | _, .coprocCall .., _, _, h => by simp [toPanNode] at h
end

/-- If `toPan r = some g` then on any words `ws`, one per input of `r`: when `r` runs, it leaves the
state alone, the last output of `g` is `1` and the others are the outputs of `r`; when `r` stops, the
last output of `g` is `0`. -/
theorem toPan_spec (r : WRegion) (g : Region r.inputs.length (r.outputs.length + 1)) (h : toPan r = some g)
    (ws : List Word64) (hl : ws.length = r.inputs.length) (st : WExecState) :
    match r.eval (ws.map .w64) st true with
    | none => g.eval (vec ws _) (Fin.last _) = 0
    | some (o, st') => st' = st ∧ g.eval (vec ws _) (Fin.last _) = 1 ∧
        ∃ us : List Word64, o = us.map .w64 ∧ us.length = r.outputs.length ∧
          ∀ j : Fin r.outputs.length, g.eval (vec ws _) j.castSucc = (us.getD j.1 0#64).toNat :=
  toPan_agrees r g h ws hl st

#assert_std_axioms toPan_spec

end Dsig.Compiler.WRegion.Word
