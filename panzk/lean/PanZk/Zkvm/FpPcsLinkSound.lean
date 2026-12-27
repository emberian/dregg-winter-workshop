-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.FpPcsLink
import Dsig.Tactics.StdAxioms

/-!
# A record of a relocated region is a record of the region over the shifted heap

`FpPcsLink.relocate offset b` numbers the regions of `b` from `offset` and gives each one more carried word, the base
of the part of the heap it works in. `relocate_sound` states what such a copy means: a record of it that derives in a
book over a heap is, without the base and under the region's own number, a record that derives in `b` over the heap
shifted by the base.

`region` is not reasoned about. `checks` compares a region with its copy operation by operation, keeping where the
copy holds each value (`Ctx.ids`), the base plus the value (`Ctx.addr`) and which values are constants (`Ctx.ks`), and
`checks_sound` says what a pair it accepts means. `relocatable` runs it on every region of the book.

The two runs hold the same values up to an allocation that a nonzero status disabled: the region then has `0` and the
copy, whose condition word is still set, `0 - base`. From there on the status stays nonzero, so both return `0` and
neither asks anything but the hashes, hosted circuits and memory writes that are asked in every lane; `tame` says that
none of those comes after an allocation.
-/

namespace PanZk.Zkvm.FpPcsLink

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.ExecLookup (Derives)
open Dsig.BinField (BinExt320)

set_option autoImplicit false

/-! ## `NatMap` lookup lemmas (definition lives in `FpPcsLink`) -/

private theorem NatMap.get_empty {α : Type} (j : Nat) : (NatMap.empty : NatMap α).get j = none := rfl

private theorem NatMap.get_singleton {α : Type} :
    ∀ (fuel k j : Nat) (x : α), k < fuel →
      (NatMap.singleton fuel k x).get j = if k == j then some x else none
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, 0, 0, _, _ => rfl
  | _ + 1, 0, j + 1, _, _ => by
    simp only [NatMap.singleton, NatMap.get]
    split <;> rfl
  | _ + 1, i + 1, 0, _, _ => by
    simp only [NatMap.singleton]
    split <;> rfl
  | fuel + 1, i + 1, j + 1, x, hk => by
    have hi : i / 2 < fuel := by omega
    have hmod : ∀ n, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
    rcases hmod i with hi0 | hi1 <;> rcases hmod j with hj0 | hj1
    · have hiff : (i + 1 == j + 1) = (i / 2 == j / 2) := by
        cases h : (i / 2 == j / 2) <;> simp_all <;> omega
      simp only [NatMap.singleton, hi0, NatMap.get, hj0, hiff]
      exact NatMap.get_singleton fuel (i / 2) (j / 2) x hi
    · have hne : (i + 1 == j + 1) = false := by simp; omega
      simp only [NatMap.singleton, hi0, NatMap.get, hj1, hne]; rfl
    · have hne : (i + 1 == j + 1) = false := by simp; omega
      simp only [NatMap.singleton, hi1, NatMap.get, hj0, hne]; rfl
    · have hiff : (i + 1 == j + 1) = (i / 2 == j / 2) := by
        cases h : (i / 2 == j / 2) <;> simp_all <;> omega
      simp only [NatMap.singleton, hi1, NatMap.get, hj1, hiff]
      exact NatMap.get_singleton fuel (i / 2) (j / 2) x hi

theorem NatMap.get_insert {α : Type} :
    ∀ (m : NatMap α) (k j : Nat) (x : α),
      (m.insert k x).get j = if k == j then some x else m.get j
  | .empty, k, j, x => NatMap.get_singleton (k + 1) k j x (Nat.lt_succ_self k)
  | .node _ _ _, 0, 0, _ => rfl
  | .node _ _ _, 0, _ + 1, _ => rfl
  | .node _ _ _, i + 1, 0, _ => by
    simp only [NatMap.insert]
    split <;> rfl
  | .node v l r, i + 1, j + 1, x => by
    have hmod : ∀ n, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
    rcases hmod i with hi0 | hi1 <;> rcases hmod j with hj0 | hj1
    · have hiff : (i + 1 == j + 1) = (i / 2 == j / 2) := by
        cases h : (i / 2 == j / 2) <;> simp_all <;> omega
      simp only [NatMap.insert, hi0, NatMap.get, hj0, hiff]
      exact NatMap.get_insert l (i / 2) (j / 2) x
    · have hne : (i + 1 == j + 1) = false := by simp; omega
      simp only [NatMap.insert, hi0, NatMap.get, hj1, hne]; rfl
    · have hne : (i + 1 == j + 1) = false := by simp; omega
      simp only [NatMap.insert, hi1, NatMap.get, hj0, hne]; rfl
    · have hiff : (i + 1 == j + 1) = (i / 2 == j / 2) := by
        cases h : (i / 2 == j / 2) <;> simp_all <;> omega
      simp only [NatMap.insert, hi1, NatMap.get, hj1, hiff]
      exact NatMap.get_insert r (i / 2) (j / 2) x

@[simp] theorem NatMap.getElem?_empty {α : Type} (j : Nat) : (∅ : NatMap α)[j]? = none := rfl

theorem NatMap.getElem?_insert {α : Type} (m : NatMap α) (k j : Nat) (x : α) :
    (m.insert k x)[j]? = if k == j then some x else m[j]? :=
  NatMap.get_insert m k j x

/-! ## The checker -/

/-- What is known after a prefix of a region and of its copy: how many values each has, and by value id of the region
the copy's value equal to it, the copy's value equal to the base plus it, and the constant it is. -/
structure Ctx where
  /-- The copy's value id of the base. -/
  base : Nat
  /-- Values of the region. -/
  n : Nat
  /-- Values of the copy. -/
  m : Nat
  ids : NatMap Nat
  addr : NatMap Nat
  ks : NatMap (BitVec 64)

/-- `ids` with the region's values `n ..< n + k` at the copy's `m ..< m + k`. -/
def bindIds (ids : NatMap Nat) (n m : Nat) : Nat → NatMap Nat
  | 0 => ids
  | k + 1 => (bindIds ids n m k).insert (n + k) (m + k)

namespace Ctx

/-- Both append `k` equal values. -/
def bind (c : Ctx) (k : Nat) : Ctx := { c with n := c.n + k, m := c.m + k, ids := bindIds c.ids c.n c.m k }

/-- The copy alone appends `k` values. -/
def skip (c : Ctx) (k : Nat) : Ctx := { c with m := c.m + k }

/-- Value `i` of the region is the constant `k`, if there is one. -/
def learn (c : Ctx) (i : Nat) : Option (BitVec 64) → Ctx
  | some k => { c with ks := c.ks.insert i k }
  | none => c

/-- The region appends a value and the copy the base plus it. -/
def moved (c : Ctx) : Ctx := { c with n := c.n + 1, m := c.m + 1, addr := c.addr.insert c.n c.m }

/-- The copy's ids of a list of values. -/
def all (c : Ctx) : List Nat → Option (List Nat)
  | [] => some []
  | a :: as => do
    let x ← c.ids[a]?
    let xs ← c.all as
    some (x :: xs)

/-- `f` of two constants. -/
def fold (c : Ctx) (f : BitVec 64 → BitVec 64 → BitVec 64) (a b : Nat) : Option (BitVec 64) := do
  let x ← c.ks[a]?
  let y ← c.ks[b]?
  some (f x y)

/-- The copy's operation for one that has no address, allocates nothing and calls no region through a word. A read of a
lane by position and the accesses of a memory port have none. -/
def plain (offset len : Nat) (c : Ctx) : SOp → Option SOp
  | .xor a b => do some (.xor (← c.ids[a]?) (← c.ids[b]?))
  | .not a => do some (.not (← c.ids[a]?))
  | .and a b => do some (.and (← c.ids[a]?) (← c.ids[b]?))
  | .or a b => do some (.or (← c.ids[a]?) (← c.ids[b]?))
  | .shift a s => do some (.shift (← c.ids[a]?) s)
  | .mul a b => do some (.mul (← c.ids[a]?) (← c.ids[b]?))
  | .ltu a b => do some (.ltu (← c.ids[a]?) (← c.ids[b]?))
  | .isZero a => do some (.isZero (← c.ids[a]?))
  | .neZero a => do some (.neZero (← c.ids[a]?))
  | .bit0 a => do some (.bit0 (← c.ids[a]?))
  | .mux k t f => do some (.mux (← c.ids[k]?) (← c.ids[t]?) (← c.ids[f]?))
  | .trap k => do some (.trap (← c.ids[k]?))
  | .hash k ws => do some (.hash (← c.ids[k]?) (← c.all ws))
  | .hashAl ws n => do some (.hashAl (← c.all ws) n)
  | .callRow0 k src a b cs =>
    if src < len then do
      some (.callRow0 (← c.ids[k]?) (src + offset) (← c.ids[a]?) (← c.ids[b]?) ((← c.all cs) ++ [c.base]))
    else none
  | .look k src pos a b cs =>
    if src < len then do
      some (.look (← c.ids[k]?) (src + offset) pos (← c.ids[a]?) (← c.ids[b]?) ((← c.all cs) ++ [c.base]))
    else none
  | .tread k key tbl pos n => do some (.tread (← c.ids[k]?) (← c.ids[key]?) tbl pos n)
  | .extLin k ts => some (.extLin k ts)
  | .extMul a b => some (.extMul a b)
  | .extFromWords ws => do some (.extFromWords (← c.all ws))
  | .extToWords a => some (.extToWords a)
  | .block k ws => do some (.block k (← c.all ws))
  | .reserve n => some (.reserve n)
  | _ => none

end Ctx

/-- `l` without its first operations `es`. -/
def strip : List SOp → List SOp → Option (List SOp)
  | [], l => some l
  | e :: es, a :: l => if e = a then strip es l else none
  | _ :: _, [] => none

/-- The copy's value that is the base plus value `p` of the region: one it has, or the sum it makes next. -/
def locate (c : Ctx) (p : Nat) (l : List SOp) : Option (Nat × Ctx × List SOp) :=
  match c.addr[p]? with
  | some q => some (q, c, l)
  | none => do
    let j ← c.ids[p]?
    let r ← strip [.add c.base j] l
    some (c.m, { c with m := c.m + 1, addr := c.addr.insert p c.m }, r)

/-- The copy of a sum or difference `mk` of two values: the same of the copy's values, or, for one used as an address,
with the base plus the left one in its place. -/
def matchSum (mk : Nat → Nat → SOp) (f : BitVec 64 → BitVec 64 → BitVec 64) (c : Ctx) (a b : Nat) (l : List SOp) :
    Option (Ctx × List SOp) :=
  match (do
    let a' ← c.ids[a]?
    let b' ← c.ids[b]?
    let r ← strip [mk a' b'] l
    some ((c.bind 1).learn c.n (c.fold f a b), r)) with
  | some x => some x
  | none => do
    let x ← locate c a l
    let b' ← x.2.1.ids[b]?
    let r ← strip [mk x.1 b'] x.2.2
    some (x.2.1.moved, r)

/-- An allocation in the copy, its pointer then made relative to the base. -/
def allocOps (c : Ctx) (k' : Nat) (op : SOp) : List SOp :=
  [op, .sub c.m c.base, .const 0#64, .mux k' (c.m + 1) (c.m + 2)]

/-- What is known after operation `o` of the region and its copy at the head of `l`, and the rest of `l`.
When `offset = 0`, dynamic calls whose carry count is listed in `dyn` are also accepted (their closure within
the relocated slice is discharged by `ncarry` disjointness in `relocate_zero_sound`). -/
def matchOpD (dyn : List Nat) (offset len : Nat) (c : Ctx) (o : SOp) (l : List SOp) : Option (Ctx × List SOp) :=
  match o with
  | .const k => do
    let r ← strip [.const k] l
    some ((c.bind 1).learn c.n (some k), r)
  | .add a b => matchSum .add (· + ·) c a b l
  | .sub a b => matchSum .sub (· - ·) c a b l
  | .consRead k p => do
    let x ← locate c p l
    let k' ← x.2.1.ids[k]?
    let r ← strip [.consRead k' x.1] x.2.2
    some (x.2.1.bind 2, r)
  | .hashRead k p => do
    let x ← locate c p l
    let k' ← x.2.1.ids[k]?
    let r ← strip [.hashRead k' x.1] x.2.2
    some (x.2.1.bind 4, r)
  | .consAlloc k f s => do
    let k' ← c.ids[k]?
    let f' ← c.ids[f]?
    let s' ← c.ids[s]?
    let r ← strip (allocOps c k' (.consAlloc k' f' s')) l
    some ((c.skip 3).bind 1, r)
  | .hashAlloc k x y z w => do
    let k' ← c.ids[k]?
    let x' ← c.ids[x]?
    let y' ← c.ids[y]?
    let z' ← c.ids[z]?
    let w' ← c.ids[w]?
    let r ← strip (allocOps c k' (.hashAlloc k' x' y' z' w')) l
    some ((c.skip 3).bind 1, r)
  | .call k d a b cs adj => do
    let k' ← c.ids[k]?
    let d' ← c.ids[d]?
    let a' ← c.ids[a]?
    let b' ← c.ids[b]?
    let cs' ← c.all cs
    let ok := (c.ks[d]?.any fun j => decide (j.toNat < len)) || (offset == 0 && dyn.contains cs.length)
    if ok then do
      let r ← strip [.const (BitVec.ofNat 64 offset), .add d' c.m, .call k' (c.m + 1) a' b' (cs' ++ [c.base]) adj] l
      some ((c.skip 2).bind 1, r)
    else none
  | o => do
    let o' ← c.plain offset len o
    let r ← strip [o'] l
    some (c.bind o.outs, r)

abbrev matchOp (offset len : Nat) := matchOpD [] offset len

/-- `matchOpD` over the region's operations; the copy has none left at the end. -/
def matchOpsD (dyn : List Nat) (offset len : Nat) : Ctx → List SOp → List SOp → Option Ctx
  | c, [], l => if l.isEmpty then some c else none
  | c, o :: os, l =>
    match matchOpD dyn offset len c o l with
    | some x => matchOpsD dyn offset len x.1 os x.2
    | none => none

abbrev matchOps (offset len : Nat) := matchOpsD [] offset len

/-- Not asked in every lane whatever the status. -/
def quiet : SOp → Bool
  | .hashAl .. | .block .. | .twistWr .. => false
  | _ => true

def allocates : SOp → Bool
  | .consAlloc .. | .hashAlloc .. => true
  | _ => false

/-- After the first allocation every operation is quiet. -/
def tame : List SOp → Bool
  | [] => true
  | o :: os => if allocates o then os.all quiet else tame os

/-- Before a region with `ncarry` carried words and its copy, whose last carried word is the base. -/
def start (ncarry : Nat) : Ctx :=
  { base := 2 + ncarry, n := 2 + ncarry, m := 2 + ncarry + 1, ids := bindIds {} 0 0 (2 + ncarry), addr := {}, ks := {} }

/-- `t` is region `s` of a book of `len` regions, relocated by `offset`. -/
def checksD (dyn : List Nat) (offset len : Nat) (s t : SemSrc) : Bool :=
  t.regionId == offset + s.regionId && t.cost == s.cost && t.ncarry == s.ncarry + 1 && tame s.ops && tame t.ops &&
    match matchOpsD dyn offset len (start s.ncarry) s.ops t.ops with
    | some c => c.ids[s.ret]? == some t.ret
    | none => false

abbrev checks (offset len : Nat) := checksD [] offset len

/-- What the emitter decides of a book before it relocates it by `offset`: `checks` accepts each region's copy. In
particular every callee is a constant below the number of the book's regions, no lane is read by position, there is no
memory port, and no hash or hosted circuit asked in every lane comes after an allocation. -/
def relocatable (offset : Nat) (b : SemBook) : Bool :=
  b.srcs.all fun s => checks offset b.srcs.length s (region offset s)

/-- Zero-offset variant allowing dynamic calls whose carry count lies in `dyn`. -/
def relocatableZero (dyn : List Nat) (b : SemBook) : Bool :=
  b.srcs.all fun s => checksD dyn 0 b.srcs.length s (region 0 s)

/-! ## The two heaps and the two records -/

/-- The heap a relocated region's own addresses name. -/
def shifted (heap : BitVec 64 → BitVec 64 × BitVec 64) (base : BitVec 64) : BitVec 64 → BitVec 64 × BitVec 64 :=
  fun c => heap (base + c)

/-- The record of a region that a record of its relocated copy stands for: the region's own number, and the carried
words without the base. -/
def unmoved (offset : Nat) (r : SRec) : SRec :=
  { r with region := r.region - BitVec.ofNat 64 offset, carry := r.carry.dropLast }

/-- What the runs of a region and of its copy are compared under: the relocation, the copy's heap, and the base. -/
structure Env where
  offset : Nat
  len : Nat
  size : offset + len < 2 ^ 64
  heap : BitVec 64 → BitVec 64 × BitVec 64
  sponge : List (BitVec 64) → Prop
  base : BitVec 64
  even : base.getLsbD 0 = false
  dyn : List Nat := []

/-- A record of a relocated region with the same base. -/
def CallOk (E : Env) (r : SRec) : Prop :=
  ((E.offset ≤ r.region.toNat ∧ r.region.toNat < E.offset + E.len) ∨
    (E.offset = 0 ∧ ∃ k ∈ E.dyn, r.carry.length = k + 1)) ∧
  r.carry.getLastD 0#64 = E.base

/-- A query of the region with its reply, and the copy's. -/
structure QRel (E : Env) (q q' : Query × Reply) : Prop where
  rec_ : callRec q = (callRec q').map (unmoved E.offset)
  ok : ∀ r, callRec q' = some r → CallOk E r
  reply : ReplyOk E.heap E.sponge q' → ReplyOk (shifted E.heap E.base) E.sponge q

/-- The region's log and the copy's. -/
structure LogRel (E : Env) (log log' : List (Query × Reply)) : Prop where
  recs : log.filterMap callRec = (log'.filterMap callRec).map (unmoved E.offset)
  ok : ∀ r ∈ log'.filterMap callRec, CallOk E r
  reply : (∀ q ∈ log', ReplyOk E.heap E.sponge q) → ∀ q ∈ log, ReplyOk (shifted E.heap E.base) E.sponge q

theorem LogRel.snoc {E : Env} {log log' : List (Query × Reply)} {q q' : Query × Reply} (h : LogRel E log log')
    (hq : QRel E q q') : LogRel E (log ++ [q]) (log' ++ [q']) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filterMap_append, List.filterMap_append, List.map_append, h.recs]
    congr 1
    have := hq.rec_
    cases h' : callRec q' <;> rw [h'] at this <;> simp only [Option.map_none, Option.map_some] at this <;>
      simp [this, h']
  · intro r hr
    rw [List.filterMap_append, List.mem_append] at hr
    rcases hr with hr | hr
    · exact h.ok r hr
    · refine hq.ok r ?_
      cases h' : callRec q' with
      | none => simp [h'] at hr
      | some x => simp [h'] at hr; rw [hr]
  · intro ha q0 hq0
    rcases List.mem_append.mp hq0 with h0 | h0
    · exact h.reply (fun q1 h1 => ha q1 (List.mem_append_left _ h1)) q0 h0
    · rw [List.mem_singleton.mp h0]
      exact hq.reply (ha q' (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

/-! ## Address arithmetic -/

/-- Flipping the low bit of an address commutes with adding an even base. -/
theorem even_xor (B x : BitVec 64) (hB : B.getLsbD 0 = false) : B + (x ^^^ 1#64) = (B + x) ^^^ 1#64 := by
  have one : ∀ y : BitVec 64, (y ^^^ 1#64).toNat = 2 * (y.toNat / 2) + (1 - y.toNat % 2) := by
    intro y
    rw [BitVec.toNat_xor]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have h0 : (2 * (y.toNat / 2) + (1 - y.toNat % 2)) % 2 = 1 - y.toNat % 2 := by omega
      rw [h0]
      rcases Nat.mod_two_eq_zero_or_one y.toNat with h | h <;> simp [h]
    | succ i =>
      simp only [Nat.testBit_succ]
      have h2 : (2 * (y.toNat / 2) + (1 - y.toNat % 2)) / 2 = y.toNat / 2 := by omega
      rw [h2]; simp
  have hb : B.toNat % 2 = 0 := by
    have : B.toNat.testBit 0 = false := hB
    rw [Nat.testBit_zero] at this
    have := of_decide_eq_false this
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, one, one, BitVec.toNat_add]
  have := B.isLt; have := x.isLt
  omega

theorem add_sub_cancel' (B p : BitVec 64) : B + (p - B) = p := by
  apply BitVec.eq_of_toNat_eq
  have := B.isLt; have := p.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- The two cells of an allocation. -/
theorem cell_shift (B p : BitVec 64) (hB : B.getLsbD 0 = false) (i : Nat) (hi : i < 2) :
    B + ((p - B) ^^^ BitVec.ofNat 64 i) = p ^^^ BitVec.ofNat 64 i := by
  match i, hi with
  | 0, _ => show B + ((p - B) ^^^ 0#64) = p ^^^ 0#64; rw [BitVec.xor_zero, BitVec.xor_zero, add_sub_cancel']
  | 1, _ => show B + ((p - B) ^^^ 1#64) = p ^^^ 1#64; rw [even_xor _ _ hB, add_sub_cancel']

/-! ## The invariant -/

theorem v_old {es es1 : ESt} {vs : List (BitVec 64)} (h : es1.vals = es.vals ++ vs) {i : Nat}
    (hi : i < es.vals.length) : es1.v i = es.v i := by
  simp only [ESt.v, h, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem v_new {es es1 : ESt} {vs : List (BitVec 64)} (h : es1.vals = es.vals ++ vs) {m : Nat}
    (hm : es.vals.length = m) (a : Nat) : es1.v (m + a) = vs.getD a 0#64 := by
  subst hm
  simp only [ESt.v, h, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem v_push (es : ESt) (vs : List (BitVec 64)) {m : Nat} (hm : es.vals.length = m) (a : Nat) :
    (es.pushAll vs).v (m + a) = vs.getD a 0#64 := v_new rfl hm a

/-- The states of the region and of its copy after prefixes of which `c` is known. -/
structure Inv (E : Env) (c : Ctx) (es es' : ESt) : Prop where
  n : es.vals.length = c.n
  m : es'.vals.length = c.m
  baseLt : c.base < c.m
  base : es'.v c.base = E.base
  ids : ∀ i j, c.ids[i]? = some j → i < c.n ∧ j < c.m ∧ es'.v j = es.v i
  addr : ∀ i j, c.addr[i]? = some j → i < c.n ∧ j < c.m ∧ es'.v j = E.base + es.v i
  ks : ∀ i k, c.ks[i]? = some k → i < c.n ∧ es.v i = k
  status : es'.status = es.status
  fuel : es'.fuel = es.fuel
  log : LogRel E es.log es'.log

/-- Both states grow, and what the new context says beyond the old one holds of the new states. -/
theorem Inv.ext {E : Env} {c c1 : Ctx} {es es' es1 es1' : ESt} {vs vs' : List (BitVec 64)} (h : Inv E c es es')
    (hv : es1.vals = es.vals ++ vs) (hv' : es1'.vals = es'.vals ++ vs') (hn : c1.n = c.n + vs.length)
    (hm : c1.m = c.m + vs'.length) (hb : c1.base = c.base)
    (hi : ∀ i j, c1.ids[i]? = some j → c.ids[i]? = some j ∨ (i < c1.n ∧ j < c1.m ∧ es1'.v j = es1.v i))
    (ha : ∀ i j, c1.addr[i]? = some j → c.addr[i]? = some j ∨ (i < c1.n ∧ j < c1.m ∧ es1'.v j = E.base + es1.v i))
    (hk : ∀ i k, c1.ks[i]? = some k → c.ks[i]? = some k ∨ (i < c1.n ∧ es1.v i = k))
    (hs : es1'.status = es1.status) (hf : es1'.fuel = es1.fuel) (hl : LogRel E es1.log es1'.log) :
    Inv E c1 es1 es1' := by
  have old : ∀ i, i < c.n → es1.v i = es.v i := fun i hi => v_old hv (h.n ▸ hi)
  have old' : ∀ i, i < c.m → es1'.v i = es'.v i := fun i hi => v_old hv' (h.m ▸ hi)
  refine ⟨by rw [hv, List.length_append, h.n, hn], by rw [hv', List.length_append, h.m, hm], ?_, ?_, ?_, ?_, ?_,
    hs, hf, hl⟩
  · rw [hb, hm]; exact Nat.lt_of_lt_of_le h.baseLt (Nat.le_add_right _ _)
  · rw [hb, old' _ h.baseLt, h.base]
  · intro i j hij
    rcases hi i j hij with h0 | h0
    · obtain ⟨h1, h2, h3⟩ := h.ids i j h0
      exact ⟨by omega, by omega, by rw [old _ h1, old' _ h2, h3]⟩
    · exact h0
  · intro i j hij
    rcases ha i j hij with h0 | h0
    · obtain ⟨h1, h2, h3⟩ := h.addr i j h0
      exact ⟨by omega, by omega, by rw [old _ h1, old' _ h2, h3]⟩
    · exact h0
  · intro i k hik
    rcases hk i k hik with h0 | h0
    · obtain ⟨h1, h2⟩ := h.ks i k h0
      exact ⟨by omega, by rw [old _ h1, h2]⟩
    · exact h0

theorem bindIds_get (ids : NatMap Nat) (n m : Nat) : ∀ (k i j : Nat), (bindIds ids n m k)[i]? = some j →
    ids[i]? = some j ∨ ∃ a < k, i = n + a ∧ j = m + a
  | 0, _, _, h => .inl h
  | k + 1, i, j, h => by
    rw [bindIds, NatMap.getElem?_insert] at h
    split at h
    · rename_i he
      exact .inr ⟨k, Nat.lt_succ_self k, (beq_iff_eq.mp he).symm, (Option.some.inj h).symm⟩
    · rcases bindIds_get ids n m k i j h with h0 | ⟨a, ha, h1⟩
      · exact .inl h0
      · exact .inr ⟨a, Nat.lt_succ_of_lt ha, h1⟩

/-- Both append the same values. -/
theorem Inv.bind {E : Env} {c : Ctx} {es es' es1 es1' : ESt} {k : Nat} (vs : List (BitVec 64)) (h : Inv E c es es')
    (hk : vs.length = k) (hv : es1.vals = es.vals ++ vs) (hv' : es1'.vals = es'.vals ++ vs)
    (hs : es1'.status = es1.status) (hf : es1'.fuel = es1.fuel) (hl : LogRel E es1.log es1'.log) :
    Inv E (c.bind k) es1 es1' := by
  subst hk
  refine h.ext hv hv' rfl rfl rfl ?_ (fun _ _ h => .inl h) (fun _ _ h => .inl h) hs hf hl
  intro i j hij
  rcases bindIds_get _ _ _ _ _ _ hij with h0 | ⟨a, ha, rfl, rfl⟩
  · exact .inl h0
  · exact .inr ⟨Nat.add_lt_add_left ha _, Nat.add_lt_add_left ha _, by rw [v_new hv h.n, v_new hv' h.m]⟩

/-- The copy alone appends values. -/
theorem Inv.skip {E : Env} {c : Ctx} {es es' es1' : ESt} {k : Nat} (vs : List (BitVec 64)) (h : Inv E c es es')
    (hk : vs.length = k) (hv : es1'.vals = es'.vals ++ vs) (hs : es1'.status = es'.status)
    (hf : es1'.fuel = es'.fuel) (hl : es1'.log = es'.log) : Inv E (c.skip k) es es1' := by
  subst hk
  exact h.ext (vs := []) (List.append_nil _).symm hv rfl rfl rfl (fun _ _ h => .inl h) (fun _ _ h => .inl h)
    (fun _ _ h => .inl h) (hs.trans h.status) (hf.trans h.fuel) (hl ▸ h.log)

theorem Inv.learn {E : Env} {c : Ctx} {es es' : ESt} (h : Inv E c es es') (i : Nat) (k : Option (BitVec 64))
    (hk : ∀ x, k = some x → i < c.n ∧ es.v i = x) : Inv E (c.learn i k) es es' := by
  cases k with
  | none => exact h
  | some x =>
    refine h.ext (vs := []) (vs' := []) (List.append_nil _).symm (List.append_nil _).symm rfl rfl rfl
      (fun _ _ h => .inl h) (fun _ _ h => .inl h) ?_ h.status h.fuel h.log
    intro j y hj
    simp only [Ctx.learn, NatMap.getElem?_insert] at hj
    split at hj
    · rename_i he
      have := beq_iff_eq.mp he
      subst this
      exact .inr (Option.some.inj hj ▸ hk x rfl)
    · exact .inl hj

/-- The replies the region has not read are not part of what is known. -/
theorem Inv.setRs {E : Env} {c : Ctx} {es es' : ESt} (h : Inv E c es es') (rs : List Reply) :
    Inv E c { es with rs := rs } es' :=
  ⟨h.n, h.m, h.baseLt, h.base, h.ids, h.addr, h.ks, h.status, h.fuel, h.log⟩

theorem Inv.id {E : Env} {c : Ctx} {es es' : ESt} (h : Inv E c es es') {i j : Nat} (hi : c.ids[i]? = some j) :
    es'.v j = es.v i := (h.ids i j hi).2.2

theorem Inv.all {E : Env} {c : Ctx} {es es' : ESt} (h : Inv E c es es') :
    ∀ {ws ws' : List Nat}, c.all ws = some ws' → ws'.map es'.v = ws.map es.v
  | [], ws', hw => by cases Option.some.inj hw; rfl
  | w :: ws, ws', hw => by
    simp only [Ctx.all, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hw
    obtain ⟨x, hx, xs, hxs, rfl⟩ := hw
    rw [List.map_cons, List.map_cons, h.id hx, h.all hxs]

theorem Inv.runs {E : Env} {c : Ctx} {es es' : ESt} (h : Inv E c es es') (x : BitVec 64) : es'.runs x = es.runs x := by
  rw [ESt.runs, ESt.runs, h.status]

/-- A status other than `0`, and the same outcome so far; the values may differ. -/
structure Dead (E : Env) (es es' : ESt) : Prop where
  ne : es.status ≠ 0#64
  status : es'.status = es.status
  fuel : es'.fuel = es.fuel
  log : LogRel E es.log es'.log

/-- The region's step on `o`, for some replies read by it and any after them. -/
def Goes (es : ESt) (xs : List BinExt320) (o : SOp) (es1 : ESt) (xs1 : List BinExt320) : Prop :=
  ∃ pre : List Reply, ∀ rest, estepX ({ es with rs := pre ++ rest }, xs) o = ({ es1 with rs := rest }, xs1)

/-- The region steps on `o` and the copy on `used` to states of which `c1` is known, the field values equal. -/
def Step (E : Env) (es : ESt) (xs : List BinExt320) (o : SOp) (es' : ESt) (used : List SOp) (c1 : Ctx) : Prop :=
  ∃ es1 xs1 es1', Goes es xs o es1 xs1 ∧ used.foldl estepX (es', xs) = (es1', xs1) ∧ Inv E c1 es1 es1'

/-- An allocation that a nonzero status disabled. -/
def Dies (E : Env) (es : ESt) (xs : List BinExt320) (o : SOp) (es' : ESt) (used : List SOp) : Prop :=
  allocates o = true ∧ used.any allocates = true ∧
    ∃ es1 xs1 es1' xs1', Goes es xs o es1 xs1 ∧ used.foldl estepX (es', xs) = (es1', xs1') ∧ Dead E es1 es1'

/-! ## One operation -/

section Steps

variable {E : Env} {c : Ctx} {es es' : ESt} {xs : List BinExt320}

/-- An operation that asks nothing and appends the same words in both. -/
theorem pure_sound (h : Inv E c es es') {o o' : SOp} {k : Nat} (vs : List (BitVec 64)) (hk : vs.length = k)
    (h1 : ∀ rs, estepX ({ es with rs := rs }, xs) o = (({ es with rs := rs } : ESt).pushAll vs, xs))
    (h2 : estepX (es', xs) o' = (es'.pushAll vs, xs)) : Step E es xs o es' [o'] (c.bind k) :=
  ⟨es.pushAll vs, xs, es'.pushAll vs, ⟨[], h1⟩, h2, h.bind vs hk rfl rfl h.status h.fuel h.log⟩

/-- An operation on field values alone. -/
theorem field_sound (h : Inv E c es es') {o o' : SOp} (xs1 : List BinExt320)
    (h1 : ∀ rs, estepX ({ es with rs := rs }, xs) o = ({ es with rs := rs }, xs1))
    (h2 : estepX (es', xs) o' = (es', xs1)) : Step E es xs o es' [o'] (c.bind 0) :=
  ⟨es, xs1, es', ⟨[], h1⟩, h2, h.bind [] rfl (List.append_nil _).symm (List.append_nil _).symm h.status h.fuel h.log⟩

/-- Ask `q` when `en` is set and append words of the reply, else the words `z`. -/
def askIf (en : Bool) (q : Query) (f : Reply → List (BitVec 64)) (z : List (BitVec 64)) (es : ESt) : ESt :=
  if en then (es.ask q).pushAll (f es.reply) else es.pushAll z

/-- An operation that asks at most one query and appends words of its reply. -/
theorem ask_sound (h : Inv E c es es') {o o' : SOp} {k : Nat} (en : Bool) (q q' : Query)
    (f : Reply → List (BitVec 64)) (z : List (BitVec 64)) (hf : ∀ r, (f r).length = k) (hz : z.length = k)
    (hq : ∀ r, QRel E (q, r) (q', r))
    (h1 : ∀ rs, estepX ({ es with rs := rs }, xs) o = (askIf en q f z { es with rs := rs }, xs))
    (h2 : estepX (es', xs) o' = (askIf en q' f z es', xs)) : Step E es xs o es' [o'] (c.bind k) := by
  cases en with
  | false =>
    exact ⟨es.pushAll z, xs, es'.pushAll z, ⟨[], h1⟩, h2, h.bind z hz rfl rfl h.status h.fuel h.log⟩
  | true =>
    exact ⟨⟨es.vals ++ f es'.reply, es.status, es.fuel, [], es.log ++ [(q, es'.reply)]⟩, xs,
      (es'.ask q').pushAll (f es'.reply), ⟨[es'.reply], fun rest => h1 _⟩, h2,
      h.bind (f es'.reply) (hf _) rfl rfl h.status h.fuel (h.log.snoc (hq _))⟩

/-- A query of the same words that names no record. -/
theorem QRel.same {q : Query} (r : Reply) (h0 : callRec (q, r) = none)
    (hr : ReplyOk E.heap E.sponge (q, r) → ReplyOk (shifted E.heap E.base) E.sponge (q, r)) : QRel E (q, r) (q, r) :=
  ⟨by rw [h0]; rfl, fun _ h => by rw [h0] at h; exact absurd h (by simp), hr⟩

/-- The record of a relocated callee. -/
theorem callee_ok (E : Env) {j : Nat} (hj : j < E.len) {a0 a1 f ret fo st : BitVec 64} {cs : List (BitVec 64)} :
    CallOk E ⟨BitVec.ofNat 64 j + BitVec.ofNat 64 E.offset, a0, a1, f, ret, fo, st, cs ++ [E.base]⟩ ∧
    unmoved E.offset ⟨BitVec.ofNat 64 j + BitVec.ofNat 64 E.offset, a0, a1, f, ret, fo, st, cs ++ [E.base]⟩ =
      ⟨BitVec.ofNat 64 j, a0, a1, f, ret, fo, st, cs⟩ := by
  have hs := E.size
  have hn : (BitVec.ofNat 64 j + BitVec.ofNat 64 E.offset).toNat = j + E.offset := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨.inl ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · show E.offset ≤ (BitVec.ofNat 64 j + BitVec.ofNat 64 E.offset).toNat; omega
  · show (BitVec.ofNat 64 j + BitVec.ofNat 64 E.offset).toNat < _; omega
  · simp
  · simp [unmoved, BitVec.add_sub_cancel]

/-- The record of a dynamic zero-offset callee whose carry count is in `E.dyn`. -/
theorem callee_ok_dyn (E : Env) (hz : E.offset = 0) {d a0 a1 f ret fo st : BitVec 64}
    {cs : List (BitVec 64)} (hd : cs.length ∈ E.dyn) :
    CallOk E ⟨d + BitVec.ofNat 64 E.offset, a0, a1, f, ret, fo, st, cs ++ [E.base]⟩ ∧
    unmoved E.offset ⟨d + BitVec.ofNat 64 E.offset, a0, a1, f, ret, fo, st, cs ++ [E.base]⟩ =
      ⟨d, a0, a1, f, ret, fo, st, cs⟩ := by
  refine ⟨⟨.inr ⟨hz, cs.length, hd, by simp⟩, by simp⟩, by simp [unmoved, BitVec.add_sub_cancel]⟩

/-- Dynamic zero-offset call whose carry count is in `E.dyn`. -/
theorem call_sound_dyn (h : Inv E c es es') {o o' : SOp} (en : Bool) (hz : E.offset = 0) (d a0 a1 : BitVec 64)
    (cs : List (BitVec 64)) (hd : cs.length ∈ E.dyn)
    (h1 : ∀ rs, estepX ({ es with rs := rs }, xs) o = (callOp en d a0 a1 cs { es with rs := rs }, xs))
    (h2 : estepX (es', xs) o' =
      (callOp en (d + BitVec.ofNat 64 E.offset) a0 a1 (cs ++ [E.base]) es', xs)) :
    Step E es xs o es' [o'] (c.bind 1) := by
  cases en with
  | false =>
    exact ⟨es.pushAll [0#64], xs, es'.pushAll [0#64], ⟨[], h1⟩, h2, h.bind [0#64] rfl rfl rfl h.status h.fuel h.log⟩
  | true =>
    refine ⟨⟨es.vals ++ [es'.reply.getD 0 0#64], es'.reply.getD 2 0#64, es'.reply.getD 1 0#64, [],
        es.log ++ [(.call d a0 a1 es.fuel cs, es'.reply)]⟩, xs, _, ⟨[es'.reply], fun rest => h1 _⟩, h2,
      h.bind [es'.reply.getD 0 0#64] rfl rfl rfl rfl rfl (h.log.snoc ⟨?_, ?_, ?_⟩)⟩
    rotate_left 2
    · exact fun _ => trivial
    · show some _ = some _
      rw [(callee_ok_dyn E hz hd).2, h.fuel]
    · intro r hr
      cases Option.some.inj hr
      exact (callee_ok_dyn E hz hd).1

/-- A call, `d` the callee's number in the region and `d'` in the copy. -/
theorem call_sound (h : Inv E c es es') {o o' : SOp} (en : Bool) {j : Nat} (hj : j < E.len) (a0 a1 : BitVec 64)
    (cs : List (BitVec 64))
    (h1 : ∀ rs, estepX ({ es with rs := rs }, xs) o =
      (callOp en (BitVec.ofNat 64 j) a0 a1 cs { es with rs := rs }, xs))
    (h2 : estepX (es', xs) o' =
      (callOp en (BitVec.ofNat 64 j + BitVec.ofNat 64 E.offset) a0 a1 (cs ++ [E.base]) es', xs)) :
    Step E es xs o es' [o'] (c.bind 1) := by
  cases en with
  | false =>
    exact ⟨es.pushAll [0#64], xs, es'.pushAll [0#64], ⟨[], h1⟩, h2, h.bind [0#64] rfl rfl rfl h.status h.fuel h.log⟩
  | true =>
    refine ⟨⟨es.vals ++ [es'.reply.getD 0 0#64], es'.reply.getD 2 0#64, es'.reply.getD 1 0#64, [],
        es.log ++ [(.call (BitVec.ofNat 64 j) a0 a1 es.fuel cs, es'.reply)]⟩, xs, _, ⟨[es'.reply], fun rest => h1 _⟩, h2,
      h.bind [es'.reply.getD 0 0#64] rfl rfl rfl rfl rfl (h.log.snoc ⟨?_, ?_, ?_⟩)⟩
    rotate_left 2
    · exact fun _ => trivial
    · show some _ = some _
      rw [(callee_ok E hj).2, h.fuel]
    · intro r hr
      cases Option.some.inj hr
      exact (callee_ok E hj).1

theorem strip_eq : ∀ {es l r : List SOp}, strip es l = some r → l = es ++ r
  | [], _, _, h => Option.some.inj h
  | e :: es, [], _, h => by simp [strip] at h
  | e :: es, a :: l, r, h => by
    simp only [strip] at h
    split at h
    · rename_i he
      rw [he, strip_eq h]; rfl
    · cases h

/-- The operations `Ctx.plain` renames. -/
theorem plain_sound (h : Inv E c es es') {o o' : SOp} (ho : c.plain E.offset E.len o = some o') :
    Step E es xs o es' [o'] (c.bind o.outs) := by
  cases o <;>
    simp only [Ctx.plain, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq,
      Option.ite_none_right_eq_some] at ho
  case xor a b =>
    obtain ⟨a', ha, b', hb, rfl⟩ := ho
    refine pure_sound h [es.v a ^^^ es.v b] rfl (fun _ => rfl) ?_
    rw [← h.id ha, ← h.id hb]; rfl
  case not a =>
    obtain ⟨a', ha, rfl⟩ := ho
    refine pure_sound h [~~~es.v a] rfl (fun _ => rfl) ?_
    rw [← h.id ha]; rfl
  case and a b =>
    obtain ⟨a', ha, b', hb, rfl⟩ := ho
    refine pure_sound h [es.v a &&& es.v b] rfl (fun _ => rfl) ?_
    rw [← h.id ha, ← h.id hb]; rfl
  case or a b =>
    obtain ⟨a', ha, b', hb, rfl⟩ := ho
    refine pure_sound h [es.v a ||| es.v b] rfl (fun _ => rfl) ?_
    rw [← h.id ha, ← h.id hb]; rfl
  case shift a s =>
    obtain ⟨a', ha, rfl⟩ := ho
    refine pure_sound h [s.eval (es.v a)] rfl (fun _ => rfl) ?_
    rw [← h.id ha]; rfl
  case mul a b =>
    obtain ⟨a', ha, b', hb, rfl⟩ := ho
    refine pure_sound h [BitVec.ofNat 64 ((es.v a).toNat * (es.v b).toNat),
      BitVec.ofNat 64 ((es.v a).toNat * (es.v b).toNat / 2 ^ 64)] rfl (fun _ => rfl) ?_
    rw [← h.id ha, ← h.id hb]; rfl
  case ltu a b =>
    obtain ⟨a', ha, b', hb, rfl⟩ := ho
    refine pure_sound h [maskOf (decide ((es.v a).toNat < (es.v b).toNat))] rfl (fun _ => rfl) ?_
    rw [← h.id ha, ← h.id hb]; rfl
  case isZero a =>
    obtain ⟨a', ha, rfl⟩ := ho
    refine pure_sound h [maskOf (decide (es.v a = 0#64))] rfl (fun _ => rfl) ?_
    rw [← h.id ha]; rfl
  case neZero a =>
    obtain ⟨a', ha, rfl⟩ := ho
    refine pure_sound h [maskOf (decide (es.v a ≠ 0#64))] rfl (fun _ => rfl) ?_
    rw [← h.id ha]; rfl
  case bit0 a =>
    obtain ⟨a', ha, rfl⟩ := ho
    refine pure_sound h [maskOf ((es.v a).getLsbD 0)] rfl (fun _ => rfl) ?_
    rw [← h.id ha]; rfl
  case mux k t f =>
    obtain ⟨k', hk, t', ht, f', hf, rfl⟩ := ho
    refine pure_sound h [if (es.v k).getLsbD 0 then es.v t else es.v f] rfl (fun _ => rfl) ?_
    rw [← h.id hk, ← h.id ht, ← h.id hf]; rfl
  case trap k =>
    obtain ⟨k', hk, rfl⟩ := ho
    refine ⟨trapOp (es.runs (es.v k)) es, xs, trapOp (es.runs (es.v k)) es', ⟨[], fun rest => ?_⟩, ?_, ?_⟩
    · show (trapOp (es.runs (es.v k)) _, xs) = _
      cases es.runs (es.v k) <;> rfl
    · show (trapOp (es'.runs (es'.v k')) es', xs) = _
      rw [h.runs, h.id hk]
    · cases es.runs (es.v k)
      · exact h.bind [] rfl (List.append_nil _).symm (List.append_nil _).symm h.status h.fuel h.log
      · exact h.bind [] rfl (List.append_nil _).symm (List.append_nil _).symm rfl h.fuel h.log
  case hash k ws =>
    obtain ⟨k', hk, ws', hw, rfl⟩ := ho
    refine ask_sound h (es.runs (es.v k)) (.hash (ws.map es.v) 4) (.hash (ws.map es.v) 4)
      (fun r => [r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, r.getD 3 0#64]) [0#64, 0#64, 0#64, 0#64]
      (fun _ => rfl) rfl (fun r => QRel.same r rfl id) (fun _ => rfl) ?_
    rw [← h.runs, ← h.id hk, ← h.all hw]; rfl
  case hashAl ws n =>
    obtain ⟨ws', hw, rfl⟩ := ho
    refine ask_sound h true (.hash (ws.map es.v) n) (.hash (ws.map es.v) n)
      (fun r => (List.range n).map fun i => r.getD i 0#64) ((List.range n).map fun _ => 0#64)
      (fun _ => by simp [SOp.outs]) (by simp [SOp.outs]) (fun r => QRel.same r rfl id) (fun _ => rfl) ?_
    rw [← h.all hw]; rfl
  case callRow0 k src a b cs =>
    obtain ⟨hs, k', hk, a', ha, b', hb, cs', hc, rfl⟩ := ho
    refine call_sound h (es.runs (es.v k)) hs (es.v a) (es.v b) (cs.map es.v) (fun _ => rfl) ?_
    rw [← h.runs, ← h.id hk, ← h.id ha, ← h.id hb, ← h.all hc, ← BitVec.ofNat_add, ← h.base]
    show (callOp _ _ _ _ ((cs' ++ [c.base]).map es'.v) es', xs) = _
    rw [List.map_append]; rfl
  case look k src pos a b cs =>
    obtain ⟨hs, k', hk, a', ha, b', hb, cs', hc, rfl⟩ := ho
    refine ask_sound h (es.runs (es.v k)) (.look (BitVec.ofNat 64 src) (es.v a) (es.v b) (cs.map es.v))
      (.look (BitVec.ofNat 64 src + BitVec.ofNat 64 E.offset) (es.v a) (es.v b) (cs.map es.v ++ [E.base]))
      (fun r => [r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, r.getD 3 0#64]) [0#64, 0#64, 0#64, 0#64]
      (fun _ => rfl) rfl (fun r => ⟨?_, ?_, fun _ => trivial⟩) (fun _ => rfl) ?_
    · show some _ = some _
      rw [(callee_ok E hs).2]
    · intro r hr
      cases Option.some.inj hr
      exact (callee_ok E hs).1
    · rw [← h.runs, ← h.id hk, ← h.id ha, ← h.id hb, ← h.all hc, ← BitVec.ofNat_add, ← h.base]
      show (lookOp _ _ _ _ ((cs' ++ [c.base]).map es'.v) es', xs) = _
      rw [List.map_append]; rfl
  case tread k key tbl pos n =>
    obtain ⟨k', hk, key', hkey, rfl⟩ := ho
    refine ask_sound h (es.runs (es.v k)) (.table (normTbl n tbl) (es.v key)) (.table (normTbl n tbl) (es.v key))
      (fun r => (List.range n).map fun i => r.getD i 0#64) ((List.range n).map fun _ => 0#64)
      (fun _ => by simp [SOp.outs]) (by simp [SOp.outs]) (fun r => QRel.same r rfl id) (fun _ => rfl) ?_
    rw [← h.runs, ← h.id hk, ← h.id hkey]; rfl
  case extLin k ts =>
    subst ho
    exact field_sound h _ (fun _ => rfl) rfl
  case extMul a b =>
    subst ho
    exact field_sound h _ (fun _ => rfl) rfl
  case extFromWords ws =>
    obtain ⟨ws', hw, rfl⟩ := ho
    refine field_sound h (xs ++ [BinExt320.ofWords ((ws.map es.v).getD 0 0#64).toNat ((ws.map es.v).getD 1 0#64).toNat
      ((ws.map es.v).getD 2 0#64).toNat ((ws.map es.v).getD 3 0#64).toNat ((ws.map es.v).getD 4 0#64).toNat])
      (fun _ => rfl) ?_
    rw [← h.all hw]; rfl
  case extToWords a =>
    subst ho
    exact pure_sound h (limbs (xv xs a)) (by simp [limbs, SOp.outs]) (fun _ => rfl) rfl
  case block k ws =>
    obtain ⟨ws', hw, rfl⟩ := ho
    refine ask_sound h true (.block k.val ((List.range k.val.inputWords).map fun i => (ws.map es.v).getD i 0#64))
      (.block k.val ((List.range k.val.inputWords).map fun i => (ws.map es.v).getD i 0#64))
      (fun r => (List.range k.val.outputWords).map fun i => r.getD i 0#64)
      ((List.range k.val.outputWords).map fun _ => 0#64)
      (fun _ => by simp [SOp.outs]) (by simp [SOp.outs]) (fun r => QRel.same r rfl id) (fun _ => rfl) ?_
    rw [← h.all hw]; rfl
  case reserve n =>
    subst ho
    exact field_sound h xs (fun _ => rfl) rfl

/-- Where the copy holds the base plus value `p`, after the sum it may make for it. -/
theorem locate_sound (h : Inv E c es es') {p : Nat} {l : List SOp} {x : Nat × Ctx × List SOp}
    (hx : locate c p l = some x) : ∃ used es1', l = used ++ x.2.2 ∧ used.foldl estepX (es', xs) = (es1', xs) ∧
      Inv E x.2.1 es es1' ∧ es1'.v x.1 = E.base + es.v p := by
  unfold locate at hx
  split at hx
  · rename_i q hq
    cases Option.some.inj hx
    exact ⟨[], es', rfl, rfl, h, (h.addr p q hq).2.2⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨j, hj, r, hr, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := h.ids p j hj
    have hv : (es'.pushAll [es'.v c.base + es'.v j]).v c.m = E.base + es.v p := by
      rw [← h.base, ← h3]; exact v_push _ _ h.m 0
    refine ⟨_, es'.pushAll [es'.v c.base + es'.v j], strip_eq hr, rfl, ?_, hv⟩
    refine h.ext (vs := []) (vs' := [es'.v c.base + es'.v j]) (List.append_nil _).symm rfl rfl rfl rfl
      (fun _ _ h => .inl h) ?_ (fun _ _ h => .inl h) h.status h.fuel h.log
    intro i k hik
    simp only [NatMap.getElem?_insert] at hik
    split at hik
    · rename_i he
      have := beq_iff_eq.mp he
      subst this
      cases Option.some.inj hik
      exact .inr ⟨h1, Nat.lt_succ_self _, hv⟩
    · exact .inl hik

/-- After the operations `u` of the copy, which change nothing the region holds, `Step` on the rest. -/
theorem Step.after {o : SOp} {u used : List SOp} {es1' : ESt} {c1 : Ctx}
    (hu : u.foldl estepX (es', xs) = (es1', xs)) (h : Step E es xs o es1' used c1) :
    Step E es xs o es' (u ++ used) c1 := by
  obtain ⟨es1, xs1, es2', h1, h2, h3⟩ := h
  exact ⟨es1, xs1, es2', h1, by rw [List.foldl_append, hu, h2], h3⟩

theorem Step.learn {o : SOp} {used : List SOp} {c1 : Ctx} {i : Nat} {k : Option (BitVec 64)}
    (h : Step E es xs o es' used c1)
    (hk : ∀ es1 xs1, Goes es xs o es1 xs1 → ∀ x, k = some x → i < c1.n ∧ es1.v i = x) :
    Step E es xs o es' used (c1.learn i k) := by
  obtain ⟨es1, xs1, es2', h1, h2, h3⟩ := h
  exact ⟨es1, xs1, es2', h1, h2, h3.learn i k (hk es1 xs1 h1)⟩

/-- A sum or difference, moved by the base or not. -/
theorem sum_sound (h : Inv E c es es') (mk : Nat → Nat → SOp) (f : BitVec 64 → BitVec 64 → BitVec 64)
    (hmk : ∀ (e : ESt) (ys : List BinExt320) (a b : Nat), estepX (e, ys) (mk a b) = (e.pushAll [f (e.v a) (e.v b)], ys))
    (hf : ∀ x y, f (E.base + x) y = E.base + f x y) {a b : Nat} {l : List SOp} {x : Ctx × List SOp}
    (hx : matchSum mk f c a b l = some x) : ∃ used, l = used ++ x.2 ∧ Step E es xs (mk a b) es' used x.1 := by
  unfold matchSum at hx
  split at hx
  · rename_i y hy
    cases Option.some.inj hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hy
    obtain ⟨a', ha, b', hb, r, hr, rfl⟩ := hy
    refine ⟨_, strip_eq hr, ?_⟩
    have hb1 : Inv E (c.bind 1) (es.pushAll [f (es.v a) (es.v b)]) (es'.pushAll [f (es.v a) (es.v b)]) :=
      h.bind _ rfl rfl rfl h.status h.fuel h.log
    refine ⟨es.pushAll [f (es.v a) (es.v b)], xs, es'.pushAll [f (es.v a) (es.v b)], ⟨[], fun rest => hmk _ _ _ _⟩, ?_,
      hb1.learn _ _ ?_⟩
    · show estepX (es', xs) (mk a' b') = _
      rw [hmk, h.id ha, h.id hb]
    · intro z hz
      simp only [Ctx.fold, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hz
      obtain ⟨p, hp, q, hq, rfl⟩ := hz
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [← (h.ks a p hp).2, ← (h.ks b q hq).2]
      exact v_push _ _ h.n 0
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨y, hy, b', hb, r, hr, rfl⟩ := hx
    obtain ⟨u, es1', hl, hu, hi, hq⟩ := locate_sound (xs := xs) h hy
    refine ⟨u ++ [mk y.1 b'], by rw [hl, strip_eq hr, List.append_assoc], Step.after hu ?_⟩
    have hv : (es1'.pushAll [f (E.base + es.v a) (es.v b)]).v y.2.1.m =
        E.base + (es.pushAll [f (es.v a) (es.v b)]).v y.2.1.n := by
      rw [show (es1'.pushAll [f (E.base + es.v a) (es.v b)]).v y.2.1.m = _ from v_push _ _ hi.m 0,
        show (es.pushAll [f (es.v a) (es.v b)]).v y.2.1.n = _ from v_push _ _ hi.n 0]
      exact hf _ _
    refine ⟨es.pushAll [f (es.v a) (es.v b)], xs, es1'.pushAll [f (E.base + es.v a) (es.v b)],
      ⟨[], fun rest => hmk _ _ _ _⟩, ?_, ?_⟩
    · show estepX (es1', xs) (mk y.1 b') = _
      rw [hmk, hq, hi.id hb]
    · refine hi.ext (vs := [f (es.v a) (es.v b)]) (vs' := [f (E.base + es.v a) (es.v b)]) rfl rfl rfl rfl rfl
        (fun _ _ h => .inl h) ?_ (fun _ _ h => .inl h) hi.status hi.fuel hi.log
      intro i k hik
      simp only [Ctx.moved, NatMap.getElem?_insert] at hik
      split at hik
      · rename_i he
        have := beq_iff_eq.mp he
        subst this
        cases Option.some.inj hik
        exact .inr ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, hv⟩
      · exact .inl hik

/-- An allocation of the pairs `cells`, `o` and `o'` its two forms. -/
theorem alloc_sound (h : Inv E c es es') {o o' : SOp} {k k' : Nat} (hk : c.ids[k]? = some k')
    (ho : allocates o = true) (ho' : allocates o' = true) (cells : List (BitVec 64 × BitVec 64)) (hc : cells.length ≤ 2)
    (h1 : ∀ rs, estepX ({ es with rs := rs }, xs) o = (allocOp (es.runs (es.v k)) cells { es with rs := rs }, xs))
    (h2 : estepX (es', xs) o' = (allocOp (es.runs (es.v k)) cells es', xs)) :
    Step E es xs o es' (allocOps c k' o') ((c.skip 3).bind 1) ∨ Dies E es xs o es' (allocOps c k' o') := by
  -- The four operations of the copy, `x` the word the first appends.
  have run : ∀ (e : ESt) (x : BitVec 64), e.vals = es'.vals ++ [x] →
      estepX (es', xs) o' = (e, xs) → (allocOps c k' o').foldl estepX (es', xs) =
        (((e.pushAll [x - E.base]).pushAll [0#64]).pushAll [if (es.v k).getLsbD 0 then x - E.base else 0#64], xs) := by
    intro e x he hs
    have hkm := (h.ids k k' hk).2.1
    have hb := h.baseLt
    have hm := h.m
    have v0 : e.v c.m = x := v_new he hm 0
    have vb : e.v c.base = E.base := (v_old he (hm ▸ hb)).trans h.base
    have e1 : ((e.pushAll [x - E.base]).pushAll [0#64]).vals = es'.vals ++ [x, x - E.base, 0#64] := by
      simp [ESt.pushAll, he]
    have w0 := v_old e1 (i := k') (hm ▸ hkm)
    have w1 := v_new e1 hm 1
    have w2 := v_new e1 hm 2
    have s1 : estepX (e, xs) (.sub c.m c.base) = (e.pushAll [x - E.base], xs) := by
      rw [← vb, ← v0]; rfl
    show estepX (estepX (estepX (estepX (es', xs) o') (.sub c.m c.base)) (.const 0#64)) (.mux k' (c.m + 1) (c.m + 2)) = _
    rw [hs, s1]
    show (((e.pushAll [x - E.base]).pushAll [0#64]).pushAll
      [if (((e.pushAll [x - E.base]).pushAll [0#64]).v k').getLsbD 0 then
        ((e.pushAll [x - E.base]).pushAll [0#64]).v (c.m + 1)
      else ((e.pushAll [x - E.base]).pushAll [0#64]).v (c.m + 2)], xs) = _
    rw [w0, w1, w2, h.id hk]
    rfl
  cases hen : es.runs (es.v k) with
  | true =>
    simp only [hen] at h1 h2
    have hbit : (es.v k).getLsbD 0 = true := by
      simp only [ESt.runs, Bool.and_eq_true] at hen; exact hen.2
    left
    refine ⟨⟨es.vals ++ [es'.reply.getD 0 0#64 - E.base], es.status, es.fuel, [],
        es.log ++ [(.alloc cells, [es'.reply.getD 0 0#64 - E.base])]⟩, xs, _,
      ⟨[[es'.reply.getD 0 0#64 - E.base]], fun rest => h1 _⟩, run _ (es'.reply.getD 0 0#64) rfl h2, ?_⟩
    rw [hbit]
    have hq : QRel E (.alloc cells, [es'.reply.getD 0 0#64 - E.base]) (.alloc cells, es'.reply) := by
      refine ⟨rfl, fun _ h => absurd h (by simp [callRec]), ?_⟩
      rintro ⟨p, hp, hcells⟩
      refine ⟨_, rfl, fun i x hx => ?_⟩
      have hi : i < 2 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hx).1 hc
      rw [hp]
      show E.heap (E.base + ((p - E.base) ^^^ BitVec.ofNat 64 i)) = x
      rw [cell_shift _ _ E.even i hi]
      exact hcells i x hx
    -- The region's values with its new pointer after the copy's three extra ones.
    have hs : Inv E (c.skip 3) es (es'.pushAll [es'.reply.getD 0 0#64, es'.reply.getD 0 0#64 - E.base, 0#64]) :=
      h.skip _ rfl rfl rfl rfl rfl
    refine hs.bind [es'.reply.getD 0 0#64 - E.base] rfl rfl ?_ h.status h.fuel (h.log.snoc hq)
    simp [ESt.pushAll, ESt.push, ESt.ask, allocOp]
  | false =>
    simp only [hen] at h1 h2
    have r2 := run _ 0#64 (by simp [allocOp, ESt.push, ESt.pushAll]) h2
    cases hbit : (es.v k).getLsbD 0 with
    | false =>
      left
      refine ⟨es.pushAll [0#64], xs, _, ⟨[], fun rest => h1 _⟩, r2, ?_⟩
      rw [hbit]
      have hs : Inv E (c.skip 3) es (es'.pushAll [0#64, 0#64 - E.base, 0#64]) := h.skip _ rfl rfl rfl rfl rfl
      refine hs.bind [0#64] rfl rfl ?_ h.status h.fuel h.log
      simp [ESt.pushAll, ESt.push, allocOp]
    | true =>
      right
      have hne : es.status ≠ 0#64 := by
        intro h0
        rw [ESt.runs, h0, hbit] at hen
        exact absurd hen (by decide)
      exact ⟨ho, by simp [allocOps, ho'], es.pushAll [0#64], xs, _, xs, ⟨[], fun rest => h1 _⟩, r2,
        hne, h.status, h.fuel, h.log⟩

/-- `matchOp` accepts only operations of the copy that do what the region's does. -/
theorem matchOp_sound (h : Inv E c es es') {o : SOp} {l : List SOp} {x : Ctx × List SOp}
    (hx : matchOpD E.dyn E.offset E.len c o l = some x) :
    ∃ used, l = used ++ x.2 ∧ (Step E es xs o es' used x.1 ∨ Dies E es xs o es' used) := by
  unfold matchOpD at hx
  split at hx
  · -- const
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rename_i k
    have hb : Inv E (c.bind 1) (es.pushAll [k]) (es'.pushAll [k]) := h.bind _ rfl rfl rfl h.status h.fuel h.log
    refine ⟨_, strip_eq hr, .inl ⟨es.pushAll [k], xs, es'.pushAll [k], ⟨[], fun _ => rfl⟩, rfl, hb.learn c.n (some k) ?_⟩⟩
    intro z hz
    cases Option.some.inj hz
    exact ⟨Nat.lt_succ_self _, v_push _ _ h.n 0⟩
  · -- add
    obtain ⟨used, hl, hs⟩ := sum_sound (xs := xs) h .add (· + ·) (fun _ _ _ _ => rfl)
      (fun x y => BitVec.add_assoc _ _ _) hx
    exact ⟨used, hl, .inl hs⟩
  · -- sub
    obtain ⟨used, hl, hs⟩ := sum_sound (xs := xs) h .sub (· - ·) (fun _ _ _ _ => rfl)
      (fun x y => by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]) hx
    exact ⟨used, hl, .inl hs⟩
  · -- consRead
    rename_i k p
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨y, hy, k', hk, r, hr, rfl⟩ := hx
    obtain ⟨u, es1', hl, hu, hi, hq⟩ := locate_sound (xs := xs) h hy
    refine ⟨u ++ [.consRead k' y.1], by rw [hl, strip_eq hr, List.append_assoc], .inl (Step.after hu ?_)⟩
    refine ask_sound hi (es.runs (es.v k)) (.read (es.v p)) (.read (E.base + es.v p))
      (fun r => [r.getD 0 0#64, r.getD 1 0#64]) [0#64, 0#64] (fun _ => rfl) rfl
      (fun r => ⟨rfl, fun _ h => absurd h (by simp [callRec]), id⟩) (fun _ => rfl) ?_
    rw [← hi.runs, ← hi.id hk, ← hq]; rfl
  · -- hashRead
    rename_i k p
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨y, hy, k', hk, r, hr, rfl⟩ := hx
    obtain ⟨u, es1', hl, hu, hi, hq⟩ := locate_sound (xs := xs) h hy
    refine ⟨u ++ [.hashRead k' y.1], by rw [hl, strip_eq hr, List.append_assoc], .inl (Step.after hu ?_)⟩
    have h2 : estepX (es1', xs) (.hashRead k' y.1) = (hashReadOp (es.runs (es.v k)) (E.base + es.v p) es1', xs) := by
      rw [← hi.runs, ← hi.id hk, ← hq]; rfl
    have h1 : ∀ rs, estepX ({ es with rs := rs }, xs) (.hashRead k p) =
        (hashReadOp (es.runs (es.v k)) (es.v p) { es with rs := rs }, xs) := fun _ => rfl
    cases hen : es.runs (es.v k) with
    | false =>
      rw [hen] at h1 h2
      exact ⟨es.pushAll [0#64, 0#64, 0#64, 0#64], xs, _, ⟨[], fun _ => h1 _⟩, h2,
        hi.bind [0#64, 0#64, 0#64, 0#64] rfl rfl rfl hi.status hi.fuel hi.log⟩
    | true =>
      rw [hen] at h1 h2
      let r0 := es1'.reply
      let r1 := (es1'.ask (.read (E.base + es.v p))).reply
      have q0 : QRel E (.read (es.v p), r0) (.read (E.base + es.v p), r0) :=
        ⟨rfl, fun _ h => absurd h (by simp [callRec]), id⟩
      have q1 : QRel E (.read (es.v p ^^^ 1#64), r1) (.read ((E.base + es.v p) ^^^ 1#64), r1) := by
        refine ⟨rfl, fun _ h => absurd h (by simp [callRec]), fun h => ?_⟩
        rw [← even_xor _ _ E.even] at h
        exact h
      exact ⟨⟨es.vals ++ [r0.getD 0 0#64, r0.getD 1 0#64, r1.getD 0 0#64, r1.getD 1 0#64], es.status, es.fuel, [],
          es.log ++ [(.read (es.v p), r0)] ++ [(.read (es.v p ^^^ 1#64), r1)]⟩, xs, _,
        ⟨[r0, r1], fun _ => h1 _⟩, h2,
        hi.bind [r0.getD 0 0#64, r0.getD 1 0#64, r1.getD 0 0#64, r1.getD 1 0#64] rfl rfl rfl hi.status hi.fuel
          ((hi.log.snoc q0).snoc q1)⟩
  · -- consAlloc
    rename_i k f s
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨k', hk, f', hf, s', hs, r, hr, rfl⟩ := hx
    refine ⟨_, strip_eq hr, alloc_sound h hk rfl rfl [(es.v f, es.v s)] (by simp) (fun _ => rfl) ?_⟩
    rw [← h.runs, ← h.id hk, ← h.id hf, ← h.id hs]; rfl
  · -- hashAlloc
    rename_i k x y z w
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨k', hk, x', hx', y', hy, z', hz, w', hw, r, hr, rfl⟩ := hx
    refine ⟨_, strip_eq hr, alloc_sound h hk rfl rfl [(es.v x, es.v y), (es.v z, es.v w)] (by simp) (fun _ => rfl) ?_⟩
    rw [← h.runs, ← h.id hk, ← h.id hx', ← h.id hy, ← h.id hz, ← h.id hw]; rfl
  · -- call
    rename_i k d a b cs adj
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Option.ite_none_right_eq_some] at hx
    obtain ⟨k', hk, d', hd, a', ha, b', hb, cs', hc, hok, r, hr, rfl⟩ := hx
    refine ⟨_, strip_eq hr, .inl ?_⟩
    let e2 : ESt := es'.pushAll [BitVec.ofNat 64 E.offset, es.v d + BitVec.ofNat 64 E.offset]
    have hi : Inv E (c.skip 2) es e2 := h.skip _ rfl rfl rfl rfl rfl
    have hu : ([.const (BitVec.ofNat 64 E.offset), .add d' c.m] : List SOp).foldl estepX (es', xs) = (e2, xs) := by
      have e1 : (es'.pushAll [BitVec.ofNat 64 E.offset]).vals = es'.vals ++ [BitVec.ofNat 64 E.offset] := rfl
      show ((es'.pushAll [BitVec.ofNat 64 E.offset]).pushAll [(es'.pushAll [BitVec.ofNat 64 E.offset]).v d' +
        (es'.pushAll [BitVec.ofNat 64 E.offset]).v c.m], xs) = _
      rw [v_old e1 (h.m ▸ (h.ids d d' hd).2.1), h.id hd,
        show (es'.pushAll [BitVec.ofNat 64 E.offset]).v c.m = _ from v_new e1 h.m 0]
      simp [e2, ESt.pushAll]
    have hcallee : e2.v (c.m + 1) = es.v d + BitVec.ofNat 64 E.offset := v_push _ _ h.m 1
    have hall : (cs' ++ [c.base]).map e2.v = cs.map es.v ++ [E.base] := by
      rw [List.map_append]
      have hc' : (c.skip 2).all cs = some cs' := by
        have : ∀ ws, (c.skip 2).all ws = c.all ws := by
          intro ws
          induction ws with
          | nil => rfl
          | cons w ws ih => simp only [Ctx.all, ih]; rfl
        rw [this]; exact hc
      rw [hi.all hc']
      exact congrArg (fun z => cs.map es.v ++ [z]) hi.base
    refine Step.after (used := [.call k' (c.m + 1) a' b' (cs' ++ [c.base]) adj]) hu ?_
    rcases Bool.or_eq_true _ _ |>.mp hok with hks | hdyn
    · cases hj : c.ks[d]? with
      | none => simp [hj] at hks
      | some j =>
        simp only [hj, Option.any_some, decide_eq_true_eq] at hks
        have hdv : es.v d = BitVec.ofNat 64 j.toNat := by rw [(h.ks d j hj).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine call_sound hi (es.runs (es.v k)) hks (es.v a) (es.v b) (cs.map es.v) (fun rs => ?_) ?_
        · rw [← hdv]; rfl
        · rw [← hdv, ← hcallee, ← hall, ← hi.runs, ← hi.id (i := k) hk, ← hi.id (i := a) ha, ← hi.id (i := b) hb]
          rfl
    · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hdyn
      refine call_sound_dyn hi (es.runs (es.v k)) hdyn.1 (es.v d) (es.v a) (es.v b) (cs.map es.v)
        (by simpa [List.length_map] using hdyn.2) (fun _ => rfl) ?_
      rw [← hcallee, ← hall, ← hi.runs, ← hi.id (i := k) hk, ← hi.id (i := a) ha, ← hi.id (i := b) hb]
      rfl
  · -- the others
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨o', ho, r, hr, rfl⟩ := hx
    exact ⟨_, strip_eq hr, .inl (plain_sound h ho)⟩

end Steps

/-! ## A run -/

/-- While the status is not `0`, a quiet operation changes neither the status, the fuel nor the log. -/
theorem quiet_step {es : ESt} (xs : List BinExt320) (hs : es.status ≠ 0#64) {o : SOp} (ho : quiet o = true) :
    (estepX (es, xs) o).1.status = es.status ∧ (estepX (es, xs) o).1.fuel = es.fuel ∧
      (estepX (es, xs) o).1.log = es.log := by
  have hr : ∀ x, es.runs x = false := fun x => by simp [ESt.runs, hs]
  cases o <;> first
    | exact ⟨rfl, rfl, rfl⟩
    | exact Bool.noConfusion ho
    | (simp [estepX, estep, hr, trapOp, readOp, allocOp, hashReadOp, hashOp, callOp, lookOp, peekOp, treadOp,
        twistRdOp, ESt.push, ESt.pushAll])

theorem quiet_run : ∀ (os : List SOp) (p : ESt × List BinExt320), p.1.status ≠ 0#64 → os.all quiet = true →
    (os.foldl estepX p).1.status = p.1.status ∧ (os.foldl estepX p).1.fuel = p.1.fuel ∧
      (os.foldl estepX p).1.log = p.1.log
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | o :: os, (es, xs), hs, ho => by
    rw [List.all_cons, Bool.and_eq_true] at ho
    obtain ⟨h1, h2, h3⟩ := quiet_step xs hs ho.1
    obtain ⟨g1, g2, g3⟩ := quiet_run os (estepX (es, xs) o) (by rw [h1]; exact hs) ho.2
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3⟩

theorem tame_of_quiet : ∀ (l : List SOp), l.all quiet = true → tame l = true
  | [], _ => rfl
  | o :: os, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [tame]
    split
    · exact h.2
    · exact tame_of_quiet os h.2

theorem tame_append : ∀ (u l : List SOp), tame (u ++ l) = true →
    tame l = true ∧ (u.any allocates = true → l.all quiet = true)
  | [], _, h => ⟨h, fun h0 => by simp at h0⟩
  | o :: u, l, h => by
    rw [List.cons_append, tame] at h
    split at h
    · rw [List.all_append, Bool.and_eq_true] at h
      exact ⟨tame_of_quiet l h.2, fun _ => h.2⟩
    · rename_i ho
      obtain ⟨h1, h2⟩ := tame_append u l h
      refine ⟨h1, fun h0 => h2 ?_⟩
      rw [List.any_cons, Bool.or_eq_true] at h0
      exact h0.resolve_left ho

/-- For some replies the region ends as the copy does. -/
theorem matchOps_sound {E : Env} : ∀ (os : List SOp) (l : List SOp) (c c2 : Ctx) (es es' : ESt) (xs : List BinExt320),
    matchOpsD E.dyn E.offset E.len c os l = some c2 → tame os = true → tame l = true → Inv E c es es' →
    ∃ rs, Inv E c2 (os.foldl estepX ({ es with rs := rs }, xs)).1 (l.foldl estepX (es', xs)).1 ∨
      Dead E (os.foldl estepX ({ es with rs := rs }, xs)).1 (l.foldl estepX (es', xs)).1
  | [], l, c, c2, es, es', xs, hm, _, _, h => by
    rw [matchOpsD] at hm
    split at hm
    · rename_i he
      cases Option.some.inj hm
      rw [List.isEmpty_iff.mp he]
      exact ⟨[], .inl (h.setRs [])⟩
    · cases hm
  | o :: os, l, c, c2, es, es', xs, hm, ht, ht', h => by
    rw [matchOpsD] at hm
    split at hm
    · rename_i x hx
      obtain ⟨used, hl, hs⟩ := matchOp_sound (xs := xs) h hx
      rw [hl] at ht'
      obtain ⟨t1, t2⟩ := tame_append used x.2 ht'
      obtain ⟨s1, s2⟩ := tame_append [o] os ht
      rcases hs with ⟨es1, xs1, es1', ⟨pre, h1⟩, h2, h3⟩ | ⟨ho, hu, es1, xs1, es1', xs1', ⟨pre, h1⟩, h2, h3⟩
      · obtain ⟨rs, hr⟩ := matchOps_sound os x.2 x.1 c2 es1 es1' xs1 hm s1 t1 h3
        refine ⟨pre ++ rs, ?_⟩
        rw [List.foldl_cons, h1, hl, List.foldl_append, h2]
        exact hr
      · refine ⟨pre ++ [], .inr ?_⟩
        rw [List.foldl_cons, h1, hl, List.foldl_append, h2]
        obtain ⟨a1, a2, a3⟩ := quiet_run os ({ es1 with rs := [] }, xs1) h3.ne (s2 (by simp [ho]))
        obtain ⟨b1, b2, b3⟩ := quiet_run x.2 (es1', xs1') (by rw [h3.status]; exact h3.ne) (t2 hu)
        exact ⟨by rw [a1]; exact h3.ne, by rw [a1, b1]; exact h3.status, by rw [a2, b2]; exact h3.fuel,
          by rw [a3, b3]; exact h3.log⟩
    · cases hm

/-- **A region and a copy of it that `checks` accepts.** Whatever the copy's replies, the region has replies with which
it returns the same, its calls are the copy's under their own numbers and without the base, and its other queries are
answered by the shifted heap if the copy's are by the heap. -/
theorem checks_sound (E : Env) {s t : SemSrc} (hc : checksD E.dyn E.offset E.len s t = true) (a0 a1 f : BitVec 64)
    (cs : List (BitVec 64)) (hcs : cs.length = s.ncarry) (rs' : List Reply) :
    ∃ rs, (evalSrc s a0 a1 f cs rs).ret = (evalSrc t a0 a1 f (cs ++ [E.base]) rs').ret ∧
      (evalSrc s a0 a1 f cs rs).fuelOut = (evalSrc t a0 a1 f (cs ++ [E.base]) rs').fuelOut ∧
      (evalSrc s a0 a1 f cs rs).status = (evalSrc t a0 a1 f (cs ++ [E.base]) rs').status ∧
      LogRel E (evalSrc s a0 a1 f cs rs).log (evalSrc t a0 a1 f (cs ++ [E.base]) rs').log := by
  simp only [checksD, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, hcost⟩, _⟩, ht⟩, ht'⟩, hm⟩ := hc
  split at hm
  case h_2 => cases hm
  rename_i c hmatch
  have hret := beq_iff_eq.mp hm
  let es := einit s a0 a1 f cs []
  let es' := einit t a0 a1 f (cs ++ [E.base]) rs'
  have hlen : es.vals.length = 2 + s.ncarry := by simp [es, einit, hcs]; omega
  have hv : es'.vals = es.vals ++ [E.base] := by simp [es, es', einit]
  have hinv : Inv E (start s.ncarry) es es' := by
    refine ⟨hlen, by rw [hv, List.length_append, hlen]; rfl, Nat.lt_succ_self _, v_new hv hlen 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rcases bindIds_get _ _ _ _ _ _ hij with h0 | ⟨a, ha, rfl, rfl⟩
      · simp at h0
      · refine ⟨?_, ?_, v_old hv ?_⟩
        · show 0 + a < 2 + s.ncarry; omega
        · show 0 + a < 2 + s.ncarry + 1; omega
        · omega
    · intro i j hij; simp [start] at hij
    · intro i j hij; simp [start] at hij
    · simp [es, es', einit, hcost]
    · simp [es, es', einit, hcost]
    · exact ⟨rfl, fun _ h => by simp [es', einit] at h, fun _ _ h => by simp [es, einit] at h⟩
  obtain ⟨rs, hr⟩ := matchOps_sound s.ops t.ops _ c es es' [] hmatch ht ht' hinv
  refine ⟨rs, ?_⟩
  have key : ∀ (e e' : ESt), (Inv E c e e' ∨ Dead E e e') →
      (if e.status = 0#64 then e.v s.ret else 0#64) = (if e'.status = 0#64 then e'.v t.ret else 0#64) ∧
      (if f.toNat < s.cost then f else e.fuel) = (if f.toNat < t.cost then f else e'.fuel) ∧
      e.status = e'.status ∧ LogRel E e.log e'.log := by
    rintro e e' (h | h)
    · exact ⟨by rw [h.status, h.id hret], by rw [h.fuel, hcost], h.status.symm, h.log⟩
    · exact ⟨by rw [h.status, ite_eq_right h.ne, ite_eq_right h.ne], by rw [h.fuel, hcost], h.status.symm, h.log⟩
  exact key _ _ hr

/-! ## A derivation -/

theorem dropLast_getLastD {l : List (BitVec 64)} {n : Nat} (h : l.length = n + 1) :
    l = l.dropLast ++ [l.getLastD 0#64] := by
  have hne : l ≠ [] := fun h0 => by simp [h0] at h
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact (List.dropLast_concat_getLast hne).symm

/-- **Relocation is sound.** Let `big` be a book whose regions numbered from `offset` to `offset + b.srcs.length` are
those of `relocate offset b`, and `b` a book that `relocatable` accepts. A record of one of them that derives in `big`
over a heap, its base even, is a record of the region of `b` that derives in `b` over the heap shifted by that base:
of the same arguments, fuel, result and status. -/
theorem relocate_sound (b big : SemBook) (offset : Nat) (hrel : relocatable offset b = true)
    (honly : ∀ s ∈ big.srcs, offset ≤ s.regionId % 2 ^ 64 → s.regionId % 2 ^ 64 < offset + b.srcs.length →
      s ∈ relocate offset b)
    (hsize : offset + b.srcs.length < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (r : SRec) (hder : BookSem big heap sponge r)
    (hreg : offset ≤ r.region.toNat ∧ r.region.toNat < offset + b.srcs.length)
    (heven : (r.carry.getLastD 0#64).getLsbD 0 = false) :
    BookSem b (shifted heap (r.carry.getLastD 0#64)) sponge (unmoved offset r) := by
  induction hder with
  | mk r calls hrun hcalls ih =>
    obtain ⟨t, htm, htid, htc, rs', h1, h2, h3, h4, h5⟩ := hrun
    have hid : r.region.toNat = t.regionId % 2 ^ 64 := by rw [← htid, BitVec.toNat_ofNat]
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (honly t htm (hid ▸ hreg.1) (hid ▸ hreg.2))
    have hc := List.all_eq_true.mp hrel s hs
    have hc' := hc
    simp only [checks, checksD, Bool.and_eq_true, beq_iff_eq] at hc'
    obtain ⟨⟨⟨⟨⟨hrid, _⟩, hnc⟩, _⟩, _⟩, _⟩ := hc'
    let E : Env := ⟨offset, b.srcs.length, hsize, heap, sponge, r.carry.getLastD 0#64, heven, []⟩
    have hlen : r.carry.length = s.ncarry + 1 := htc.trans hnc
    have hcs : r.carry.dropLast.length = s.ncarry := by rw [List.length_dropLast, hlen]; rfl
    obtain ⟨rs, g1, g2, g3, g4⟩ := checks_sound E hc r.arg0 r.arg1 r.fuelIn r.carry.dropLast hcs rs'
    rw [show r.carry.dropLast ++ [E.base] = r.carry from (dropLast_getLastD hlen).symm] at g1 g2 g3 g4
    refine .mk _ (calls.map (unmoved offset)) ⟨s, hs, ?_, hcs, rs, g1.trans h1, g2.trans h2, g3.trans h3,
      by rw [← h4]; exact g4.recs, g4.reply h5⟩ ?_
    · show BitVec.ofNat 64 s.regionId = r.region - BitVec.ofNat 64 offset
      rw [← htid, hrid, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k12, k3⟩ := g4.ok y (by rw [h4]; exact hy)
      rcases k12 with ⟨k1, k2⟩ | ⟨_, _, hk, _⟩
      · have := ih y hy ⟨k1, k2⟩ (by rw [k3]; exact heven)
        rw [k3] at this
        exact this
      · simp [E] at hk

/-- A call of the copy's first region with the base as its one carried word, as a book that holds the copy makes it:
the record of region `0` over the heap from the base on. -/
theorem relocate_entry (b big : SemBook) (offset : Nat) (hrel : relocatable offset b = true)
    (honly : ∀ s ∈ big.srcs, offset ≤ s.regionId % 2 ^ 64 → s.regionId % 2 ^ 64 < offset + b.srcs.length →
      s ∈ relocate offset b)
    (hsize : offset + b.srcs.length < 2 ^ 64) (hne : b.srcs ≠ [])
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (a0 a1 f ret fuel status base : BitVec 64)
    (hder : BookSem big heap sponge ⟨BitVec.ofNat 64 offset, a0, a1, f, ret, fuel, status, [base]⟩)
    (heven : base.getLsbD 0 = false) :
    BookSem b (shifted heap base) sponge ⟨0#64, a0, a1, f, ret, fuel, status, []⟩ := by
  have hpos := List.length_pos_iff.mpr hne
  have ho : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h := relocate_sound b big offset hrel honly hsize heap sponge _ hder
    ⟨Nat.le_of_eq ho.symm, by show (BitVec.ofNat 64 offset).toNat < _; omega⟩ heven
  have e : unmoved offset ⟨BitVec.ofNat 64 offset, a0, a1, f, ret, fuel, status, [base]⟩ =
      ⟨0#64, a0, a1, f, ret, fuel, status, []⟩ := by simp [unmoved]
  rw [e] at h
  exact h

/-- **Zero-offset relocation with dynamic calls is sound** when every region of `big` whose carry count
is `k + 1` for some `k ∈ dyn` lies inside the relocated slice `0 ..< b.srcs.length`. -/
theorem relocate_zero_sound (dyn : List Nat) (b big : SemBook) (hrel : relocatableZero dyn b = true)
    (honly : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 < b.srcs.length → s ∈ relocate 0 b)
    (hdyn : ∀ s ∈ big.srcs, s.ncarry ∈ dyn.map (· + 1) → s.regionId % 2 ^ 64 < b.srcs.length)
    (hsize : b.srcs.length < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (r : SRec) (hder : BookSem big heap sponge r)
    (hreg : r.region.toNat < b.srcs.length ∨ ∃ k ∈ dyn, r.carry.length = k + 1)
    (heven : (r.carry.getLastD 0#64).getLsbD 0 = false) :
    BookSem b (shifted heap (r.carry.getLastD 0#64)) sponge (unmoved 0 r) := by
  induction hder with
  | mk r calls hrun hcalls ih =>
    obtain ⟨t, htm, htid, htc, rs', h1, h2, h3, h4, h5⟩ := hrun
    have hid : r.region.toNat = t.regionId % 2 ^ 64 := by rw [← htid, BitVec.toNat_ofNat]
    have hlt : t.regionId % 2 ^ 64 < b.srcs.length := by
      rcases hreg with hlt | ⟨k, hk, hlen⟩
      · exact hid ▸ hlt
      · exact hdyn t htm (List.mem_map.mpr ⟨k, hk, hlen.symm.trans htc⟩)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (honly t htm hlt)
    have hc := List.all_eq_true.mp hrel s hs
    have hc' := hc
    simp only [checksD, Bool.and_eq_true, beq_iff_eq] at hc'
    obtain ⟨⟨⟨⟨⟨hrid, _⟩, hnc⟩, _⟩, _⟩, _⟩ := hc'
    let E : Env := ⟨0, b.srcs.length, by simpa using hsize, heap, sponge, r.carry.getLastD 0#64, heven, dyn⟩
    have hlen : r.carry.length = s.ncarry + 1 := htc.trans hnc
    have hcs : r.carry.dropLast.length = s.ncarry := by rw [List.length_dropLast, hlen]; rfl
    obtain ⟨rs, g1, g2, g3, g4⟩ := checks_sound E hc r.arg0 r.arg1 r.fuelIn r.carry.dropLast hcs rs'
    rw [show r.carry.dropLast ++ [E.base] = r.carry from (dropLast_getLastD hlen).symm] at g1 g2 g3 g4
    refine .mk _ (calls.map (unmoved 0)) ⟨s, hs, ?_, hcs, rs, g1.trans h1, g2.trans h2, g3.trans h3,
      by rw [← h4]; exact g4.recs, g4.reply h5⟩ ?_
    · show BitVec.ofNat 64 s.regionId = r.region - 0#64
      rw [← htid, hrid, Nat.zero_add, BitVec.sub_zero]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k12, k3⟩ := g4.ok y (by rw [h4]; exact hy)
      have hregY : y.region.toNat < b.srcs.length ∨ ∃ k ∈ dyn, y.carry.length = k + 1 := by
        rcases k12 with ⟨_, k2⟩ | ⟨_, k, hk, hlenY⟩
        · exact .inl (by simpa [E] using k2)
        · exact .inr ⟨k, hk, hlenY⟩
      have := ih y hy hregY (by rw [k3]; exact heven)
      rw [k3] at this
      exact this

/-- Zero-offset entry call with dynamic calls in `dyn`. -/
theorem relocate_zero_entry (dyn : List Nat) (b big : SemBook) (hrel : relocatableZero dyn b = true)
    (honly : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 < b.srcs.length → s ∈ relocate 0 b)
    (hdyn : ∀ s ∈ big.srcs, s.ncarry ∈ dyn.map (· + 1) → s.regionId % 2 ^ 64 < b.srcs.length)
    (hsize : b.srcs.length < 2 ^ 64) (hne : b.srcs ≠ [])
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (a0 a1 f ret fuel status base : BitVec 64)
    (hder : BookSem big heap sponge ⟨0#64, a0, a1, f, ret, fuel, status, [base]⟩)
    (heven : base.getLsbD 0 = false) :
    BookSem b (shifted heap base) sponge ⟨0#64, a0, a1, f, ret, fuel, status, []⟩ := by
  have hpos := List.length_pos_iff.mpr hne
  have h := relocate_zero_sound dyn b big hrel honly hdyn hsize heap sponge _ hder (.inl (by simpa using hpos)) heven
  have e : unmoved 0 ⟨0#64, a0, a1, f, ret, fuel, status, [base]⟩ =
      ⟨0#64, a0, a1, f, ret, fuel, status, []⟩ := by simp [unmoved]
  rw [e] at h
  exact h

theorem checksD_region_eq (dyn : List Nat) (offset len : Nat) (s : SemSrc) :
    checksD dyn offset len s (region offset s) = checksD dyn offset len s (regionRaw offset s) := by
  unfold region regionRaw SP.regionC checksD
  dsimp only
  split <;> rfl

/-- Zero-offset relocatability with dynamic calls in `dyn`, avoiding `SemReg.runX` on the copies. -/
def relocatableZeroRaw (dyn : List Nat) (b : SemBook) : Bool :=
  b.srcs.all fun s => checksD dyn 0 b.srcs.length s (regionRaw 0 s)

theorem relocatableZero_eq_raw (dyn : List Nat) (b : SemBook) :
    relocatableZero dyn b = relocatableZeroRaw dyn b :=
  List.all_congr rfl fun s => checksD_region_eq dyn 0 b.srcs.length s

/-- Raw `SemSrc` of an `SP` program without running `SemReg.runX` to compute `slotBase`. -/
def spRaw (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) : SemSrc :=
  let r := p.run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  { regionId := rid, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }

/-- Two `SemSrc` values agree on every field read by `checksD` and `regionRaw` (all but `name` and `slotBase`). -/
def SameBody (s t : SemSrc) : Prop :=
  s.regionId = t.regionId ∧ s.cost = t.cost ∧ s.ncarry = t.ncarry ∧ s.ops = t.ops ∧ s.ret = t.ret

theorem sp_regionC_sameBody (rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat) :
    SameBody (SP.regionC rid name cost ncarry p) (spRaw rid name cost ncarry p) := by
  unfold SP.regionC spRaw SameBody; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem checksD_regionRaw_congr (dyn : List Nat) (offset len : Nat) {s t : SemSrc} (h : SameBody s t) :
    checksD dyn offset len s (regionRaw offset s) = checksD dyn offset len t (regionRaw offset t) := by
  obtain ⟨hrid, hcost, hnc, hops, hret⟩ := h
  have hp := regionProg_congr (offset := offset) hnc hops hret
  unfold checksD regionRaw
  dsimp only
  rw [hrid, hcost, hnc, hops, hret, hp]

#assert_std_axioms LogRel.snoc even_xor add_sub_cancel' cell_shift v_old v_new v_push Inv.ext bindIds_get Inv.bind
  Inv.skip Inv.learn Inv.setRs Inv.id Inv.all Inv.runs pure_sound field_sound ask_sound QRel.same callee_ok
  callee_ok_dyn call_sound call_sound_dyn strip_eq plain_sound locate_sound Step.after Step.learn sum_sound
  alloc_sound matchOp_sound quiet_step quiet_run tame_of_quiet tame_append matchOps_sound checks_sound
  dropLast_getLastD relocate_sound relocate_entry relocate_zero_sound relocate_zero_entry
  checksD_region_eq relocatableZero_eq_raw sp_regionC_sameBody checksD_regionRaw_congr

end PanZk.Zkvm.FpPcsLink
