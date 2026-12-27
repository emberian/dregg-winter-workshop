-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.Duplex
import Dsig.Tooth
import PanZk.Zkvm.SplitRangeProverMarket

/-!
# Parallel composition of Pool5 spend receipts

As in Aurora's ArbitraryVkTreePcd, distinguish a registered leaf relation from
what follows just by checking joins. Reassociation preserves the statement,
not the Fiat–Shamir transcript. A leaf verifier authenticates a particular
before/after account, the three outputs, the two nullifiers and the debits.
The reducer checks the *entire* boundary, including the rolling anchor window.
This lets a worker start in the middle without admitting an expired root or
making an anchor depend on the bracketing.

The optional 16-level Keccak tree has a different wire domain from the
native 12-level TurboSHAKE tree. Do not reinterpret roots between the two.
-/
namespace PanZk.Zkvm.ParallelPool5TreePcd
set_option autoImplicit false

open Dsig.Emit

structure Hash256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq

structure Quad where
  a : Hash256
  b : Hash256
  c : Hash256
  d : Hash256

theorem drgqn5k_single_rate_block : 7 + 4 * 32 + 1 = 136 := rfl

private def pack (x y : UInt64) : UInt64 :=
  UInt64.ofBitVec ((x.toBitVec >>> 8) ||| (y.toBitVec <<< 56))

private def unpack (x y : UInt64) : UInt64 :=
  UInt64.ofBitVec ((x.toBitVec >>> 56) ||| (y.toBitVec <<< 8))

private theorem unpack_pack (x y z : UInt64) :
    unpack (pack x y) (pack y z) = y := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack, unpack, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 8
  · simp [h, show 56 + i < 64 by omega, show ¬56 + i < 56 by omega,
      BitVec.getLsbD_of_ge x.toBitVec (8 + (56 + i)) (by omega)]
  · simp [h, hi, show ¬56 + i < 64 by omega, show i - 8 < 56 by omega,
      show 8 + (i - 8) = i by omega,
      BitVec.getLsbD_of_ge x.toBitVec (8 + (56 + i)) (by omega)]

/-- Little endian. The initial zero byte is shifted away. The final
domain bit and final rate bit occupy the same byte. Capacity stays zero. -/
def rateBlock (q : Quad) : KeccakState :=
  let ⟨a,b,c,d⟩ := q
  { a00 := pack 0x4b354e5147524400 a.w0
    a01 := pack a.w0 a.w1, a02 := pack a.w1 a.w2
    a03 := pack a.w2 a.w3, a04 := pack a.w3 b.w0
    a05 := pack b.w0 b.w1, a06 := pack b.w1 b.w2
    a07 := pack b.w2 b.w3, a08 := pack b.w3 c.w0
    a09 := pack c.w0 c.w1, a10 := pack c.w1 c.w2
    a11 := pack c.w2 c.w3, a12 := pack c.w3 d.w0
    a13 := pack d.w0 d.w1, a14 := pack d.w1 d.w2
    a15 := pack d.w2 d.w3, a16 := pack d.w3 0x81 }

private def children (s : KeccakState) : Quad :=
  ⟨⟨unpack s.a00 s.a01, unpack s.a01 s.a02, unpack s.a02 s.a03, unpack s.a03 s.a04⟩,
   ⟨unpack s.a04 s.a05, unpack s.a05 s.a06, unpack s.a06 s.a07, unpack s.a07 s.a08⟩,
   ⟨unpack s.a08 s.a09, unpack s.a09 s.a10, unpack s.a10 s.a11, unpack s.a11 s.a12⟩,
   ⟨unpack s.a12 s.a13, unpack s.a13 s.a14, unpack s.a14 s.a15, unpack s.a15 s.a16⟩⟩

theorem rateBlock_injective (x y : Quad) (eq : rateBlock x = rateBlock y) : x = y := by
  have inv (q : Quad) : children (rateBlock q) = q := by
    cases q
    simp only [children, rateBlock, unpack_pack]
  exact (inv x).symm.trans ((congrArg children eq).trans (inv y))

def squeeze (block : KeccakState) : Hash256 :=
  let s := keccakF1600 block
  ⟨s.a00, s.a01, s.a02, s.a03⟩

def drgqn5kQuadHash (q : Quad) : Hash256 := squeeze (rateBlock q)

/-- The reduction is to two *distinct permutation inputs* with equal
truncated outputs. No global injectivity assumption on a 256-bit digest. -/
def Collision (x y : KeccakState) : Prop := x ≠ y ∧ squeeze x = squeeze y

theorem drgqn5k_binding (x y : Quad) (h : drgqn5kQuadHash x = drgqn5kQuadHash y) :
    x = y ∨ Collision (rateBlock x) (rateBlock y) := by
  by_cases he : rateBlock x = rateBlock y
  · exact .inl (rateBlock_injective x y he)
  · exact .inr ⟨he,h⟩

set_option maxRecDepth 4096 in
/-- Aurora.Protocol.CustodyAndSettlement.pool5_quad_wire_vector, bytes 0..127. -/
theorem drgqn5k_wire_vector :
    drgqn5kQuadHash
      ⟨⟨0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918⟩,
       ⟨0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130, 0x3f3e3d3c3b3a3938⟩,
       ⟨0x4746454443424140, 0x4f4e4d4c4b4a4948, 0x5756555453525150, 0x5f5e5d5c5b5a5958⟩,
       ⟨0x6766656463626160, 0x6f6e6d6c6b6a6968, 0x7776757473727170, 0x7f7e7d7c7b7a7978⟩⟩ =
      ⟨0x52c865927d6fa47f, 0xf435b3f0c9c8a89e, 0x4aa320ea02a7d102, 0xc507f2d565d9a604⟩ := by
  rfl

#assert_std_axioms drgqn5k_single_rate_block drgqn5k_wire_vector rateBlock_injective drgqn5k_binding

/-! ## The public boundary of a registered two-input, three-output leg

Use unsigned big-endian integers for nullifiers (Rust byte-lexicographic order).
`state` includes the global spent commitment, frontier and pending escrows.
`scope` fixes the ledger, account and its key. `atLeg` numbers spend jobs,
whereas `next` counts notes. Anchors are oldest first, like shielded_amm::View.
-/
structure Boundary where
  scope : Nat
  atLeg : Nat
  next : Nat
  state : Nat
  anchors : List Nat
  deriving DecidableEq

def remember (roots : List Nat) (root : Nat) : List Nat :=
  (roots ++ [root]).drop (roots.length + 1 - 256)

structure Pool5LeafSummary where
  pre : Boundary
  post : Boundary
  newRoot : Nat
  reqAnchor : Nat
  nfs : List Nat
  Δflow : Nat
  Δtoken : Nat
  Δfee : Nat
  deriving DecidableEq

def Pool5LeafSummary.idxStart (l : Pool5LeafSummary) := l.pre.next
def Pool5LeafSummary.idxEnd (l : Pool5LeafSummary) := l.post.next

/-- Debits are magnitudes. The native debit includes the explicit exit fee.
Pay legs do not on their own establish a transaction fee. -/
def Pool5LeafSummary.Legal (l : Pool5LeafSummary) : Prop :=
  l.pre.scope = l.post.scope ∧ l.post.atLeg = l.pre.atLeg + 1 ∧
  l.idxEnd = l.idxStart + 3 ∧ l.idxEnd ≤ 2^32 ∧
  l.pre.anchors.length ≤ 256 ∧ l.reqAnchor ≠ 0 ∧ l.reqAnchor ∈ l.pre.anchors ∧
  l.post.anchors = remember l.pre.anchors l.newRoot ∧
  l.nfs.length = 2 ∧ 0 ∉ l.nfs ∧ l.nfs.Pairwise (· < ·) ∧
  l.Δflow < 2^62 ∧ l.Δtoken < 2^62 ∧ (l.Δflow = 0 ∨ l.Δtoken = 0) ∧ l.Δfee ≤ l.Δflow ∧ l.post.atLeg < 2^64

instance (l : Pool5LeafSummary) : Decidable l.Legal := by
  unfold Pool5LeafSummary.Legal
  infer_instance

structure Pool5SubtreeSummary where
  pre : Boundary
  post : Boundary
  nfs : List Nat
  Δflow : Nat
  Δtoken : Nat
  Δfee : Nat
  deriving DecidableEq

def Pool5LeafSummary.summary (l : Pool5LeafSummary) : Pool5SubtreeSummary :=
  ⟨l.pre, l.post, l.nfs, l.Δflow, l.Δtoken, l.Δfee⟩

def leNF (a b : Nat) := decide (a ≤ b)

def Pool5SubtreeSummary.combine (l r : Pool5SubtreeSummary) : Pool5SubtreeSummary :=
  ⟨l.pre, r.post, List.merge l.nfs r.nfs leNF, l.Δflow + r.Δflow,
    l.Δtoken + r.Δtoken, l.Δfee + r.Δfee⟩

/-- In particular the right worker must have used exactly the ring left by
the left worker. No search in the union of historical and future roots. -/
def Pool5SubtreeSummary.join (l r : Pool5SubtreeSummary) : Option Pool5SubtreeSummary :=
  if l.post = r.pre ∧ (l.nfs ++ r.nfs).Nodup ∧
      l.Δflow + r.Δflow < 2^64 ∧ l.Δtoken + r.Δtoken < 2^64 ∧ l.Δfee + r.Δfee < 2^64
  then some (l.combine r) else none

inductive Tree where
  | leaf (l : Pool5LeafSummary)
  | node (left right : Tree)

def Tree.leaves : Tree → List Pool5LeafSummary
  | .leaf l => [l]
  | .node a b => a.leaves ++ b.leaves

def Tree.fold : Tree → Option Pool5SubtreeSummary
  | .leaf l => if l.Legal then some l.summary else none
  | .node a b => do
    let x ← a.fold
    let y ← b.fold
    x.join y

abbrev Legs := List Pool5LeafSummary

/-- Sequential specification, independent of sorting and the split scheduler. -/
def Walk (p : Boundary) : Legs → Boundary → Prop
  | [], q => p = q
  | l :: ls, q => p = l.pre ∧ l.Legal ∧ Walk l.post ls q

private theorem walk_append (xs ys : Legs) (p q : Boundary) :
    Walk p (xs ++ ys) q ↔ ∃ m, Walk p xs m ∧ Walk m ys q := by
  induction xs generalizing p with
  | nil => simp [Walk]
  | cons l ls ih =>
    simp only [List.cons_append, Walk, ih]
    exact ⟨fun ⟨e,h,m,r,s⟩ => ⟨m,⟨e,h,r⟩,s⟩, fun ⟨m,⟨e,h,r⟩,s⟩ => ⟨e,h,m,r,s⟩⟩

def allNfs (xs : Legs) := xs.flatMap Pool5LeafSummary.nfs
def flow (xs : Legs) := (xs.map Pool5LeafSummary.Δflow).sum
def token (xs : Legs) := (xs.map Pool5LeafSummary.Δtoken).sum
def fees (xs : Legs) := (xs.map Pool5LeafSummary.Δfee).sum

private structure Exact (xs : Legs) (s : Pool5SubtreeSummary) : Prop where
  walk : Walk s.pre xs s.post
  perm : s.nfs.Perm (allNfs xs)
  sorted : s.nfs.Pairwise (fun x y => leNF x y = true)
  fresh : (allNfs xs).Nodup
  native : s.Δflow = flow xs
  other : s.Δtoken = token xs
  fee : s.Δfee = fees xs
  fits : flow xs < 2^64 ∧ token xs < 2^64 ∧ fees xs < 2^64

private theorem exact_fold {t : Tree} {s : Pool5SubtreeSummary} (ok : t.fold = some s) :
    Exact t.leaves s := by
  induction t generalizing s with
  | leaf l =>
    rw [Tree.fold] at ok
    split at ok
    · rename_i legal
      cases ok
      have ⟨_,_,_,_,_,_,_,_,_,_,lt,f,g,_,e,_⟩ := legal
      refine ⟨⟨rfl,legal,rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Tree.leaves, Pool5LeafSummary.summary, allNfs]
      · exact lt.imp fun {_ _} h => decide_eq_true (Nat.le_of_lt h)
      · simp only [Tree.leaves, allNfs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact lt.imp fun {_ _} h => Nat.ne_of_lt h
      · simp [Tree.leaves, Pool5LeafSummary.summary, flow]
      · simp [Tree.leaves, Pool5LeafSummary.summary, token]
      · simp [Tree.leaves, Pool5LeafSummary.summary, fees]
      · simp [Tree.leaves, flow, token, fees]
        omega
    · contradiction
  | node a b ia ib =>
    rw [Tree.fold] at ok
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    have l := ia hx
    have r := ib hy
    unfold Pool5SubtreeSummary.join at h
    split at h
    · rename_i cond
      obtain ⟨adj,nd,f,g,e⟩ := cond
      cases h
      have perm := l.perm.append r.perm
      rw [l.native, r.native] at f
      rw [l.other, r.other] at g
      rw [l.fee, r.fee] at e
      rw [Tree.leaves]
      refine ⟨(walk_append ..).2 ⟨y.pre, adj ▸ l.walk, r.walk⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [allNfs, List.flatMap_append]
        exact (List.merge_perm_append leNF).trans perm
      · apply List.pairwise_merge (le := leNF) _ _ _ _ l.sorted r.sorted
        · simp only [leNF, decide_eq_true_eq]
          exact fun _ _ _ => Nat.le_trans
        · simp only [leNF, Bool.or_eq_true, decide_eq_true_eq]
          exact Nat.le_total
      · rw [allNfs, List.flatMap_append]
        exact perm.nodup nd
      · simp [Pool5SubtreeSummary.combine, l.native, r.native, flow]
      · simp [Pool5SubtreeSummary.combine, l.other, r.other, token]
      · simp [Pool5SubtreeSummary.combine, l.fee, r.fee, fees]
      · simpa [flow,token,fees] using And.intro f (And.intro g e)
    · contradiction

/-- A legal sequence can always be cut at the worker's chosen boundary.
Nonnegative counters make *every* subrange fit if the total fits. -/
private theorem fold_complete (t : Tree) (a b : Boundary)
    (run : Walk a t.leaves b) (nd : (allNfs t.leaves).Nodup)
    (f : flow t.leaves < 2^64) (g : token t.leaves < 2^64) (e : fees t.leaves < 2^64) :
    ∃ s, t.fold = some s ∧ s.pre = a ∧ s.post = b := by
  induction t generalizing a b with
  | leaf l =>
    simp only [Tree.leaves,Walk] at run
    exact ⟨l.summary, by rw [Tree.fold, ite_eq_left run.2.1], run.1.symm, run.2.2⟩
  | node l r il ir =>
    rw [Tree.leaves, walk_append] at run
    obtain ⟨m, left, right⟩ := run
    rw [Tree.leaves, allNfs, List.flatMap_append] at nd
    simp only [Tree.leaves,flow,token,fees,List.map_append,List.sum_append] at f g e
    obtain ⟨x,hx,xa,xm⟩ := il a m left (List.nodup_append.mp nd).1
      (by unfold flow; omega) (by unfold token; omega) (by unfold fees; omega)
    obtain ⟨y,hy,ym,yb⟩ := ir m b right (List.nodup_append.mp nd).2.1
      (by unfold flow; omega) (by unfold token; omega) (by unfold fees; omega)
    have X := exact_fold hx
    have Y := exact_fold hy
    have both : (x.nfs ++ y.nfs).Nodup := (X.perm.append Y.perm).symm.nodup nd
    refine ⟨x.combine y, ?_, xa, yb⟩
    rw [Tree.fold, hx, hy]
    change x.join y = some (x.combine y)
    unfold Pool5SubtreeSummary.join
    rw [ite_eq_left]
    exact ⟨xm.trans ym.symm, both, by rw [X.native,Y.native]; exact f,
      by rw [X.other,Y.other]; exact g, by rw [X.fee,Y.fee]; exact e⟩

private theorem transport_fold (t u : Tree) (same : t.leaves = u.leaves)
    (s : Pool5SubtreeSummary) (ok : t.fold = some s) : u.fold = some s := by
  have a := exact_fold ok
  rw [same] at a
  obtain ⟨v,hv,p,q⟩ := fold_complete u _ _ a.walk a.fresh a.fits.1 a.fits.2.1 a.fits.2.2
  have b := exact_fold hv
  have n : v.nfs = s.nfs := List.Perm.eq_of_pairwise
    (fun _ _ _ _ xy yx => Nat.le_antisymm (of_decide_eq_true xy) (of_decide_eq_true yx))
    b.sorted a.sorted (b.perm.trans a.perm.symm)
  have f := b.native.trans a.native.symm
  have g := b.other.trans a.other.symm
  have e := b.fee.trans a.fee.symm
  have eq : v = s := by
    cases s
    cases v
    simp only [Pool5SubtreeSummary.mk.injEq] at *
    exact ⟨p,q,n,f,g,e⟩
  exact hv.trans (congrArg some eq)

/-- Arbitrary jagged as well as dyadic cuts agree, including rejection.
No validity, sortedness or disjointness hypothesis on the input leaves. -/
theorem treePcd_associative_split_range (t u : Tree) (same : t.leaves = u.leaves) :
    t.fold = u.fold := by
  cases ht : t.fold with
  | some s => exact (transport_fold t u same s ht).symm
  | none =>
    cases hu : u.fold with
    | none => rfl
    | some s => exact ht.symm.trans (transport_fold u t same.symm s hu)

theorem join_associative (a b c : Tree) :
    (Tree.node (.node a b) c).fold = (Tree.node a (.node b c)).fold :=
  treePcd_associative_split_range _ _ (by simp [Tree.leaves])

/-- One sequential ledger state. Spent tags here are in spend order. The
authenticated global tree's prior history is represented by `prior` below. -/
structure State where
  frontier : Boundary
  spent : List Nat
  native : Nat
  other : Nat
  fees : Nat

/-- The registered child proves the account update including append and
membership. This predicate is also where the key, binding and actual
before/after commitments of the child enter. -/
def legStep (registered : Pool5LeafSummary → Prop) (s : State) (l : Pool5LeafSummary)
    (q : State) : Prop :=
  s.frontier = l.pre ∧ registered l ∧ l.Legal ∧
  (∀ n ∈ l.nfs, n ∉ s.spent) ∧
  s.native + l.Δflow < 2^64 ∧ s.other + l.Δtoken < 2^64 ∧ s.fees + l.Δfee < 2^64 ∧
  q = ⟨l.post, s.spent ++ l.nfs, s.native + l.Δflow, s.other + l.Δtoken, s.fees + l.Δfee⟩

def Sequential (registered : Pool5LeafSummary → Prop) (s : State) : Legs → State → Prop
  | [], q => s = q
  | l :: ls, q => ∃ m, legStep registered s l m ∧ Sequential registered m ls q

private theorem replay (reg : Pool5LeafSummary → Prop) (xs : Legs)
    (valid : ∀ l ∈ xs, reg l) (s : State) (q : Boundary) (run : Walk s.frontier xs q)
    (fresh : (s.spent ++ allNfs xs).Nodup)
    (f : s.native + flow xs < 2^64) (g : s.other + token xs < 2^64)
    (e : s.fees + fees xs < 2^64) :
    Sequential reg s xs ⟨q, s.spent ++ allNfs xs, s.native + flow xs,
      s.other + token xs, s.fees + fees xs⟩ := by
  induction xs generalizing s with
  | nil =>
    rw [Walk] at run
    simp [Sequential,allNfs,flow,token,fees,← run]
  | cons l ls ih =>
    rw [Walk] at run
    let m : State := ⟨l.post, s.spent ++ l.nfs, s.native + l.Δflow,
      s.other + l.Δtoken, s.fees + l.Δfee⟩
    have nd : (m.spent ++ allNfs ls).Nodup := by simpa [m, allNfs] using fresh
    have cf : m.native + flow ls < 2^64 := by simpa [m,flow,Nat.add_assoc] using f
    have cg : m.other + token ls < 2^64 := by simpa [m,token,Nat.add_assoc] using g
    have ce : m.fees + fees ls < 2^64 := by simpa [m,fees,Nat.add_assoc] using e
    refine ⟨m, ⟨run.1,valid _ (.head _),run.2.1,?_,?_,?_,?_,rfl⟩,?_⟩
    · intro n mem old
      exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 n old n mem rfl
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) cf
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) cg
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ce
    · simpa [m, allNfs,flow,token,fees,Nat.add_assoc] using
        ih (fun u h => valid u (.tail _ h)) m run.2.2 nd cf cg ce

private theorem counts (p q : Boundary) (xs : Legs) (run : Walk p xs q) :
    q.atLeg = p.atLeg + xs.length ∧ q.next = p.next + 3 * xs.length ∧
    (allNfs xs).length = 2 * xs.length := by
  induction xs generalizing p with
  | nil => rw [Walk] at run; simp [run,allNfs]
  | cons l ls ih =>
    rw [Walk] at run
    obtain ⟨rfl, legal, tail⟩ := run
    obtain ⟨_,a,b,_,_,_,_,_,n,_⟩ := legal
    unfold Pool5LeafSummary.idxStart Pool5LeafSummary.idxEnd at b
    have k := ih _ tail
    simp only [allNfs,List.flatMap_cons,List.length_append,List.length_cons] at k ⊢
    omega

/-- Tree validity means successful public joins plus registered receipts
for these exact leaves. Prior-history freshness is separate from intra-tree
uniqueness. Each cut advances by three outputs and consumes two new tags. -/
theorem treePcd_sound_implies_sequential_leg_run
    (registered : Pool5LeafSummary → Prop) (t : Tree) (s : Pool5SubtreeSummary)
    (ok : t.fold = some s) (checked : ∀ l ∈ t.leaves, registered l)
    (prior : List Nat) (old : prior.Nodup) (unused : ∀ n ∈ s.nfs, n ∉ prior) :
    Sequential registered ⟨s.pre,prior,0,0,0⟩ t.leaves
      ⟨s.post,prior ++ allNfs t.leaves,s.Δflow,s.Δtoken,s.Δfee⟩ ∧
    s.post.atLeg = s.pre.atLeg + t.leaves.length ∧
    s.post.next = s.pre.next + 3 * t.leaves.length ∧
    (allNfs t.leaves).Nodup ∧ s.nfs.Nodup ∧ s.nfs.length = 2 * t.leaves.length ∧
    s.nfs.Perm (allNfs t.leaves) ∧ s.nfs.Pairwise (· < ·) ∧
    s.Δflow < 2^64 ∧ s.Δtoken < 2^64 ∧ s.Δfee < 2^64 ∧ s.Δflow = flow t.leaves ∧
    s.Δtoken = token t.leaves ∧ s.Δfee = fees t.leaves := by
  have a := exact_fold ok
  have fresh : (prior ++ allNfs t.leaves).Nodup := List.nodup_append.mpr
    ⟨old,a.fresh,fun x hx y hy eq => unused y (a.perm.mem_iff.mpr hy) (eq ▸ hx)⟩
  obtain ⟨i,j,n⟩ := counts _ _ _ a.walk
  refine ⟨?_,i,j,a.fresh,a.perm.symm.nodup a.fresh,a.perm.length_eq.trans n,
    a.perm,?_,by rw [a.native]; exact a.fits.1,by rw [a.other]; exact a.fits.2.1,
    by rw [a.fee]; exact a.fits.2.2,a.native,a.other,a.fee⟩
  · simpa only [Nat.zero_add,a.native,a.other,a.fee] using
      replay registered t.leaves checked ⟨s.pre,prior,0,0,0⟩ s.post a.walk fresh
        (by simpa using a.fits.1) (by simpa using a.fits.2.1) (by simpa using a.fits.2.2)
  · have ne : s.nfs.Pairwise (· ≠ ·) := a.perm.symm.nodup a.fresh
    exact (a.sorted.and ne).imp fun {_ _} h => Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2

/-- Compose the registered verifier's local refinement with the tree.
The external pre-state is an input. It cannot be chosen by a worker.
The concrete interpreter can carry more state than the public boundary. -/
theorem treePcd_replay_registered {σ : Type} (project : σ → Boundary)
    (step : σ → Pool5LeafSummary → Option σ) (registered : Pool5LeafSummary → Prop)
    (localSound : ∀ st l, project st = l.pre → registered l → l.Legal →
      ∃ out, step st l = some out ∧ project out = l.post)
    (t : Tree) (s : Pool5SubtreeSummary) (ok : t.fold = some s)
    (checked : ∀ l ∈ t.leaves, registered l)
    (start : σ) (external : project start = s.pre) :
    ∃ out, t.leaves.foldlM step start = some out ∧ project out = s.post := by
  have run : Walk (project start) t.leaves s.post := external.symm ▸ (exact_fold ok).walk
  clear external ok
  generalize t.leaves = xs at run checked ⊢
  induction xs generalizing start with
  | nil => exact ⟨start,rfl,run⟩
  | cons l ls ih =>
    rw [Walk] at run
    obtain ⟨m,h,e⟩ := localSound start l run.1 (checked _ (.head _)) run.2.1
    have tail : Walk (project m) ls s.post := by rw [e]; exact run.2.2
    obtain ⟨out,rest,last⟩ := ih m tail (fun u hu => checked u (.tail _ hu))
    exact ⟨out,by simp [List.foldlM_cons,h,rest],last⟩

#tooth intra_tree_double_spend : ∀ (l r : Pool5SubtreeSummary) (n : Nat),
    n ∈ l.nfs → n ∈ r.nfs → l.join r = none := by
  intro l r n a b
  have bad : ¬(l.nfs ++ r.nfs).Nodup := fun h => (List.nodup_append.mp h).2.2 n a n b rfl
  simp [Pool5SubtreeSummary.join,bad]

#tooth non_contiguous_frontier : ∀ (l r : Pool5SubtreeSummary),
    l.post.next ≠ r.pre.next → l.join r = none := by
  intro l r gap
  have bad : l.post ≠ r.pre := fun h => gap (congrArg Boundary.next h)
  simp [Pool5SubtreeSummary.join,bad]

#tooth expired_anchor : ∀ l : Pool5LeafSummary, l.reqAnchor ∉ l.pre.anchors →
    (Tree.leaf l).fold = none := by
  intro l absent
  simp [Tree.fold,Pool5LeafSummary.Legal,absent]

private def exampleLeaf (i a b : Nat) (ring : List Nat) (anchor root : Nat) : Pool5LeafSummary :=
  ⟨⟨1,i,3*i,i,ring⟩,⟨1,i+1,3*i+3,i+1,remember ring root⟩,root,anchor,[a,b],7,0,2⟩

-- An intermediate anchor, interleaved nullifiers and an explicit fee.
#guard ((Tree.node (.leaf (exampleLeaf 0 1 4 [9] 9 10))
    (.leaf (exampleLeaf 1 2 3 [9,10] 10 11))).fold.map
    (fun s => (s.nfs,s.Δflow,s.Δfee))) == some ([1,2,3,4],14,4)

#assert_std_axioms treePcd_sound_implies_sequential_leg_run treePcd_associative_split_range treePcd_replay_registered
  join_associative intra_tree_double_spend non_contiguous_frontier expired_anchor

/-! ## Scheduling the same ordered leaves on the existing market -/
open PanZk.Zkvm.SplitRangeProverMarket (tree split tree_node tree_leaf split_bounds
  tree_depth spanJobs work pool pool_is_the_spans)

def assign (job : Nat → Pool5LeafSummary) : SplitRangeProverMarket.Tree → Tree
  | .leaf i => .leaf (job i)
  | .node _ _ _ l r => .node (assign job l) (assign job r)

theorem assigned_order (job : Nat → Pool5LeafSummary) (a b : Nat) (h : a < b) :
    (assign job (tree a b)).leaves = (List.range' a (b-a)).map job := by
  by_cases many : a + 1 < b
  · obtain ⟨x,y⟩ := split_bounds many
    rw [tree_node many, assign, Tree.leaves, assigned_order job a _ x, assigned_order job _ b y,
      ← List.map_append]
    have e := List.range'_append_1 (s := a) (m := split a b - a) (n := b - split a b)
    rw [show a + (split a b - a) = split a b by omega,
      show split a b - a + (b - split a b) = b - a by omega] at e
    rw [e]
  · rw [tree_leaf many, show b - a = 1 by omega]
    rfl
termination_by b - a

/-- One decision. At most seven joins along any path for an arbitrary
unaligned 64-batch span. Work units follow the market's 2/8/8 tariff. -/
theorem span_budget (a b : Nat) (h : a < b) (cap : b - a ≤ 64) :
    (tree a b).depth ≤ 7 ∧ ((spanJobs a b).map work.of).sum = 10 * (b-a) := by
  refine ⟨tree_depth (j := 6) h cap, ?_⟩
  rw [pool_is_the_spans work h]
  simp only [pool,work]
  omega

#assert_std_axioms assigned_order span_budget

end PanZk.Zkvm.ParallelPool5TreePcd
