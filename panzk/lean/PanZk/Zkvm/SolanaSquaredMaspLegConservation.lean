-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMaspLegSound
import PanZk.Pool.MultiAssetPoolConservation
import PanZk.Pool.PoolBanked
import PanZk.Zkvm.SolanaSquaredBook.Queries

/-!
# Accounting for an accepted MASP entry

The entry binds a public statement. Opening it uses a satisfying Pool5Spend
trace at that statement. This is an explicit witness boundary, separate
from verifying a hiding proof. The note ledger also needs the history
behind the opening when reasoning about live balances.
-/

namespace PanZk.Zkvm.SolanaSquared.MaspLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Pool.MultiAssetPoolConservation
  (noteAsset assetOfNote assetOfNote_noteAsset noteAsset_of_assetOfNote noteAsset_injective
   SpendStmt SpendOpened transferWords payWords transfer_is_masp_act pay_is_masp_act
   payDeltas payDeltas_net deltaLift deltaLift_nil deltaLift_noteAsset deltaLift_noncanonical
   FullPort runMasp maspRestsW masp_multi_asset_port_conservation)
open PanZk.Pool.Pool5Spend (pool5SpendCircuit)
open PanZk.Pool.NoteLedger (total Notes Good Break)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {C : SRec → Prop} {args pre : Dg} {r : SRec} {d : Nat} {w : Nat → Word}

def childStream (mem : Heap) : Nat → Word :=
  let base := (mem 9#64).1
  heapStream mem (base + (mem (base + 4#64)).2)

def publicWords (mem : Heap) : List Word :=
  (List.range 37).map fun i => childStream mem (nameWords + i)

def spendStmt (mem : Heap) : SpendStmt :=
  let atD := fun i => (dgS (childStream mem) (nameWords + i)).words
  ⟨atD 0, atD 8, atD 12, atD 16, atD 20, atD 24, 0⟩

theorem spendStmt_shaped : (spendStmt mem).Shaped := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def scope (P : Permutation) (mem : Heap) :=
  (Pool5Leg.scopeSpec P (recAt mem 4#64) (recAt mem 2#64)).words

def binding (P : Permutation) (mem : Heap) :=
  (Pool5Leg.bindingSpec P (recAt mem 4#64) (recAt mem 2#64) (recAt mem 10#64)
    (recAt mem 0#64) (mem 7#64).1 (mem 8#64).1 (mem 8#64).2).words

theorem EntryValid.statement (v : EntryValid H Q P C mem args pre) :
    publicWords mem = payWords (scope P mem) (binding P mem) (spendStmt mem) (asset P mem) (amount mem) ∧
    (dgS (childStream mem) (nameWords + 37)).words = binding P mem := by
  obtain ⟨_, sc, _, _, _, pa, po, b, ctx⟩ := v.childWordsOk
  refine ⟨?_, congrArg Dg.words ctx⟩
  have eq : publicWords mem =
      let a := fun j => (dgS (childStream mem) (nameWords + j)).words
      a 0 ++ a 4 ++ a 8 ++ a 12 ++ a 16 ++ a 20 ++ a 24 ++ a 28 ++
        [childStream mem (nameWords + 32)] ++ a 33 := rfl
  rw [eq]
  dsimp only [childStream]
  rw [sc, pa, po, b]
  rfl

theorem EntryValid.public_layout (v : EntryValid H Q P C mem args pre) :
    (publicWords mem).length = 37 ∧ (binding P mem).length = 4 ∧
    binding P mem = (publicWords mem).drop 33 := by
  rw [v.statement.1]
  exact ⟨rfl, rfl, rfl⟩

theorem EntryValid.outflow (v : EntryValid H Q P C mem args pre) (h : (mem 7#64).1 ≠ 0#64) :
    amount mem ≠ 0#64 ∧ (amount mem).toNat < 2 ^ 63 := by
  have pos : 0 < (amount mem).toNat ∧ (amount mem).toNat < amountLimit := by
    unfold amount
    rw [ite_eq_right h]
    split
    · rename_i e
      exact (v.exitGuards e).2.2
    · rename_i e
      have op : (mem 7#64).1 = 2#64 ∨ (mem 7#64).1 = 3#64 := by
        have h0 : (mem 7#64).1.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq z)
        have h1 : (mem 7#64).1.toNat ≠ 1 := fun z => e (BitVec.eq_of_toNat_eq z)
        have h4 := v.opKindLt
        have cases : (mem 7#64).1.toNat = 2 ∨ (mem 7#64).1.toNat = 3 := by omega
        exact cases.imp (fun z => BitVec.eq_of_toNat_eq z) (fun z => BitVec.eq_of_toNat_eq z)
      exact ⟨(v.payGuards op).1, (v.payGuards op).2.1⟩
  unfold amountLimit at pos
  refine ⟨fun z => ?_, by omega⟩
  rw [z] at pos
  simp at pos

/-- The sign convention for the pool is positive on ingress. -/
def changeOf (P : Permutation) (mem : Heap) (a : List Word) : Int :=
  if a = noteAsset (asset P mem) then -((amount mem).toNat : Int) else 0

private theorem negative_word {u : Word} (hu : u.toNat < 2 ^ 63) :
    (0#64 - u).toInt = -(u.toNat : Int) := by
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  split <;> omega

theorem EntryValid.native (v : EntryValid H Q P C mem args pre)
    (hop : (mem 7#64).1 = 1#64 ∨ (mem 7#64).1 = 2#64) :
    changeOf P mem (noteAsset 0#64) = (nativeDelta mem).toInt := by
  have ne : (mem 7#64).1 ≠ 0#64 := by rcases hop with e|e <;> rw [e] <;> decide
  have nr : (mem 7#64).1 ≠ 3#64 := by rcases hop with e|e <;> rw [e] <;> decide
  simp only [changeOf, asset, nativeDelta, ite_eq_right nr, ite_eq_left hop, ite_true,
    negative_word (v.outflow ne).2]

private theorem lift_pay (a : Word) {u : Word} (hu : u.toNat < 2 ^ 63) (x : List Word) :
    deltaLift (payDeltas a u) x = if x = noteAsset a then -(u.toNat : Int) else 0 := by
  cases h : assetOfNote x with
  | none =>
    have ne : x ≠ noteAsset a := by intro e; rw [e, assetOfNote_noteAsset] at h; cases h
    rw [deltaLift_noncanonical _ h, ite_eq_right ne]
  | some b =>
    obtain rfl := noteAsset_of_assetOfNote h
    rw [deltaLift_noteAsset, payDeltas_net hu]
    by_cases e : a = b
    · subst b; simp
    · rw [ite_eq_right e, ite_eq_right (fun eq => e (noteAsset_injective eq.symm))]

/-- The opening, the exact ledger act to use in a longer history, and its
effect on every asset, including identifiers outside the public encoding. -/
structure Accounted (P : Permutation) (mem : Heap) (o : SpendOpened d (scope P mem))
    (leg : PanZk.Pool.MultiAssetPoolConservation.MaspLeg d (scope P mem)) : Prop where
  opened : o.Of (spendStmt mem) (amount mem)
  paid : (mem 7#64).1 ≠ 0#64 → o.txAsset = noteAsset (asset P mem)
  ins : leg.act.ins = [o.in₀, o.in₁]
  outs : leg.act.outs = [o.out₀, o.out₁, o.out₂]
  rest : leg.act.rest = fun _ => 0
  moved : ∀ a, leg.act.moved a = changeOf P mem a
  even : leg.act.Even
  hashed : ∀ q, o.Hashed q → leg.act.Hashed q

theorem EntryValid.accounted (v : EntryValid H Q P C mem args pre)
    (hd : 2 * d < 64) (sat : (pool5SpendCircuit d).Sat (publicWords mem) w) :
    ∃ o leg, Accounted (d := d) P mem o leg := by
  rw [v.statement.1] at sat
  by_cases rn : (mem 7#64).1 = 0#64
  · have z : amount mem = 0#64 := by simp [amount, rn]
    have a : asset P mem = 0#64 := by simp [asset, rn]
    rw [z, a] at sat
    obtain ⟨o, act, op, i, j, m, rest, even, hashed⟩ :=
      transfer_is_masp_act (scope := scope P mem) (binding := binding P mem) hd
        (spendStmt_shaped (mem := mem)) rfl rfl (w := w) sat
    refine ⟨o, ⟨act, [], m⟩, by rwa [z], fun h => absurd rn h, i, j, rest, ?_, even, hashed⟩
    intro x
    change act.moved x = _
    simp [m, changeOf, z]
  · obtain ⟨pos, lt⟩ := v.outflow rn
    obtain ⟨o, act, op, assetEq, i, j, m, rest, even, _, hashed⟩ :=
      pay_is_masp_act (scope := scope P mem) (binding := binding P mem) hd
        (spendStmt_shaped (mem := mem)) rfl rfl pos lt sat
    refine ⟨o, ⟨act, _, m⟩, op, fun _ => assetEq, i, j, rest, ?_, even, hashed⟩
    intro x
    change act.moved x = _
    rw [m]
    exact lift_pay _ lt x

variable {o : SpendOpened d (scope P mem)}
  {leg : PanZk.Pool.MultiAssetPoolConservation.MaspLeg d (scope P mem)}

theorem Accounted.balance (h : Accounted P mem o leg) (a : List Word) :
    (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] = changeOf P mem a := by
  have e := h.even a
  rw [h.ins, h.outs, h.rest, h.moved] at e
  dsimp only at e
  omega

/-- Apply conservation to the very act recovered from the public statement.
The old note history and successful replay of the act are explicit here. -/
theorem Accounted.live (h : Accounted P mem o leg) {q : PanZk.Pool.NoteLedger.Asked}
    {L L' : Notes} {port port' : FullPort} (good : Good q d (scope P mem) L)
    (asked : o.Hashed q) (replay : runMasp L port [leg] = some (L', port')) :
    (Good q d (scope P mem) L' ∧ ∀ a, port' a - L'.live a = port a - L.live a) ∨
      ∃ x ∈ leg.act.ins, ∃ made, Break q d made x := by
  rcases masp_multi_asset_port_conservation [leg] good
      (fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact ⟨h.hashed q asked, h.even⟩)
      replay with ⟨g, eq⟩ | ⟨l, hl, b⟩
  · exact .inl ⟨g, fun a => by simpa [maspRestsW, h.rest] using eq a⟩
  · obtain rfl := List.mem_singleton.mp hl
    exact .inr b

theorem book_conserves_every_asset (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (tbl : Pool5Leg.EmptyTableValid P) (run : BookSem book mem sponge r)
    (id : r.region = 9#64) (ok : r.status = 0#64)
    (hd : 2 * d < 64) (sat : (pool5SpendCircuit d).Sat (publicWords mem) w) :
    Published mem 0 0 [] r.ret ∧
    ∃ o leg, Accounted (d := d) P mem o leg ∧
      (∀ a, (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] = changeOf P mem a) ∧
      ((mem 7#64).1 = 1#64 ∨ (mem 7#64).1 = 2#64 →
        changeOf P mem (noteAsset 0#64) = (nativeDelta mem).toInt) ∧
      ((mem 7#64).1 = 3#64 → RightPayment H Q mem) := by
  obtain ⟨pub, v⟩ := book_entry_sound hs hp tbl run id ok
  obtain ⟨o, leg, h⟩ := v.accounted hd sat
  exact ⟨pub, o, leg, h, h.balance, v.native, v.rights⟩

/-! ## Matching the separate signed-rights execution -/

/-- At an active owner index the two words of the record are that owner's
key and the digest of precisely its own changes, in row order. -/
private theorem pair_at {rs : List Row} {num : Word} :
    ∀ (n i j : Nat) (os : List RightOwner), j < n → i + j < num.toNat →
      pairsOf H rs (BitVec.ofNat 64 i) os = pairs mem num (List.range' i n) →
      ∃ o, os[j]? = some o ∧
        o.key = recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * (i + j))) ∧
        chain H (rightsOf (BitVec.ofNat 64 (i + j)) rs) =
          recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * (i + j) + 2))
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, j, os, hn, hj, eq => by
    have hi : BitVec.ofNat 64 i < num := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    rw [List.range'_succ, pairs, ite_eq_left hi] at eq
    cases os with
    | nil => cases eq
    | cons o os =>
      rw [pairsOf, List.cons.injEq, List.cons.injEq] at eq
      cases j with
      | zero => exact ⟨o, rfl, eq.1, eq.2.1⟩
      | succ j =>
        have tail := eq.2.2
        have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
        rw [inc] at tail
        obtain ⟨a, ha, hk, hd⟩ := pair_at n (i+1) j os (by omega) (by omega) tail
        rw [show i + (j+1) = i + 1 + j by omega]
        exact ⟨a, ha, hk, hd⟩

def ownerChange (i : Word) (h : Dg) (k : Word) (rs : List Row) : Int :=
  (rs.map fun r => if r.home = h ∧ r.kind = k ∧ r.who = i then r.after.toInt - r.before.toInt else 0).sum

private def recordedChange (h : Dg) (k : Word) : List Dg → Int
  | a :: b :: rest =>
    (if a = h ∧ b.a = k then b.b.toInt else 0) + recordedChange h k rest
  | _ => 0

private theorem recorded_owner {os : List RightOwner} {tx inst : Dg} {slot : Word} (i : Word) (h : Dg) (k : Word) :
    ∀ rs : List Row, (∀ r ∈ rs, r.Good H Q P tx inst slot (ownerOf os r.who)) →
      recordedChange h k (rightsOf i rs) = ownerChange i h k rs
  | [], _ => by simp [rightsOf, recordedChange, ownerChange]
  | a :: rs, good => by
    have g := good a List.mem_cons_self
    have diff : a.units.toInt = a.after.toInt - a.before.toInt := (toInt_change g.after g.before).2
    have ih := recorded_owner i h k rs (fun r hr => good r (List.mem_cons_of_mem _ hr))
    simp only [rightsOf, ownerChange, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases e : a.who = i
    · simp only [e, ite_true, List.cons_append, List.nil_append, recordedChange, diff, ih, and_true]
    · simp only [e, ite_false, List.nil_append, and_false, Int.zero_add, ih]

def txList (H : Comp) (mem : Heap) :=
  H (chain H (record mem)) Dg.zero ::
    namesAt mem (BitVec.ofNat 64 rightsNamesAt) (nameCount mem).toNat

def signedList (H : Comp) (P : Permutation) (os : List RightOwner) (rs : List Row) (num : Word) (up : Dg) :=
  H (chain H (saltBlocks H num os rs)) up ::
    (os.map RightOwner.key ++ rs.map (fun r => r.key H P (ownerOf os r.who)) ++ [rightsHome H])

/-- A failure of binding is located in these two openings of the transaction,
the record, or the MASP owner's debit. No global injectivity assumption. -/
def jointInputs (H : Comp) (P : Permutation) (mem : Heap) (os : List RightOwner)
    (rs : List Row) (num : Word) (up : Dg) : Queries :=
  chainInputs H Dg.zero (txList H mem) ++ chainInputs H Dg.zero (signedList H P os rs num up) ++
  chainInputs H Dg.zero (record mem) ++ chainInputs H Dg.zero (saltBlocks H num os rs) ++
  chainInputs H Dg.zero (debit mem) ++ chainInputs H Dg.zero (rightsOf (ownerIdx mem) rs) ++
  [(chain H (record mem), Dg.zero), (chain H (saltBlocks H num os rs), up)]

def JointCollision (H : Comp) (P : Permutation) (mem : Heap) (os : List RightOwner) (rs : List Row) : Prop :=
  ∃ num up, recAt mem 0#64 = chain H (signedList H P os rs num up) ∧
    Book.Broken H (fun a b => (a,b) ∈ jointInputs H P mem os rs num up)

/-- Compare two *given* transaction openings. Neither vector of changes
nor either half of the salt block is chosen by the collision alternative. -/
theorem RightPayment.match_record (pay : RightPayment H Q mem)
    {os : List RightOwner} {rs : List Row} {num : Word} {up : Dg}
    (tx : recAt mem 0#64 = chain H (signedList H P os rs num up)) :
    (ownerOf os (ownerIdx mem) = recAt mem 2#64 ∧ rightsOf (ownerIdx mem) rs = debit mem) ∨
      Book.Broken H (fun a b => (a,b) ∈ jointInputs H P mem os rs num up) := by
  let q : Asked := fun a b => (a,b) ∈ jointInputs H P mem os rs num up
  by_cases bad : Book.Broken H q
  · exact .inr bad
  have all : Covers q (jointInputs H P mem os rs num up) := fun _ _ e => e
  obtain ⟨rest, heads⟩ := all.split
  obtain ⟨rest, signedDebt⟩ := rest.split
  obtain ⟨rest, localDebt⟩ := rest.split
  obtain ⟨rest, signedSalt⟩ := rest.split
  obtain ⟨rest, localSalt⟩ := rest.split
  obtain ⟨localTx, signedTx⟩ := rest.split
  have txEq : chain H (txList H mem) = recAt mem 0#64 := pay.accounts.2.2.1
  have e := chain_eq bad localTx.chain signedTx.chain (txEq.trans tx)
  have he := (List.cons.inj e).1
  have same := (block_inj bad (heads _ _ List.mem_cons_self)
    (heads _ _ (List.mem_cons_of_mem _ List.mem_cons_self)) he).1
  have saltEq := chain_eq bad signedSalt.chain localSalt.chain same.symm
  have pe : pairsOf H rs 0#64 os = pairs mem (owners mem) (List.range maxRightsOwners) :=
    (List.cons.inj saltEq).2
  rw [List.range_eq_range'] at pe
  obtain ⟨o, atO, key, dig⟩ := pair_at (H := H) (rs := rs) (mem := mem) (num := owners mem)
    maxRightsOwners 0 (ownerIdx mem).toNat os (Nat.lt_of_lt_of_le pay.idx pay.few) (by simpa using pay.idx) pe
  simp only [Nat.zero_add, BitVec.ofNat_toNat] at key dig
  exact .inl ⟨by simp [ownerOf, atO, key, pay.mine.1],
    chain_eq bad signedDebt.chain localDebt.chain (dig.trans pay.mine.2)⟩

theorem RightPayment.match_or_collision (pay : RightPayment H Q mem)
    {os : List RightOwner} {rs : List Row} {inst : Dg} {slot : Word}
    (signed : Rights H Q P (recAt mem 0#64) inst slot os rs) :
    (ownerOf os (ownerIdx mem) = recAt mem 2#64 ∧ rightsOf (ownerIdx mem) rs = debit mem) ∨
      JointCollision H P mem os rs := by
  obtain ⟨num, up, tx, _, _, _⟩ := signed.opened
  exact (pay.match_record (P := P) (os := os) (rs := rs) (num := num) (up := up) tx).imp_right
    fun bad => ⟨num, up, tx, bad⟩

def signedOwners (mem : Heap) : List RightOwner := ownsAt mem (rOwnersAt mem).1 (rOwnersAt mem).2.toNat

/-- Keep the witnesses from the rights entry contract before they are
hidden behind RightsSaid. All fields below are reads of this receipt. -/
theorem rights_at_heap (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (sem : BookSem rightsBook mem sponge r) (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Rights H Q P (rTxAt mem) (dgAt r.carry 4) (rSlotAt mem) (signedOwners mem) (allRows mem) ∧
    rTxAt mem = chain H (signedList H P (signedOwners mem) (allRows mem) (rNumberAt mem) (rUpAt mem)) ∧
    (List.range 5).map (spineWord mem (mem r.ret).2) = 0#64 :: (rTxAt mem).words := by
  obtain ⟨some_, _, headed, salted, started, own⟩ :=
    (prove_sembook_sound rightsBook 0 rightsBook_anchors_ok sponge (rightsContracts H Q P) (rightsBook_regions hs hp) mem r sem entry ok).2
  generalize eo : ownsAt mem (rOwnersAt mem).1 (rOwnersAt mem).2.toNat = os at own
  have len : os.length = (rOwnersAt mem).2.toNat := by rw [← eo, ownsAt_length]
  have keys : ∀ r ∈ allRows mem, ownerKey mem r.who = ownerOf os r.who := by
    intro r hr
    rw [ownerOf, ← eo, ownsAt_get mem _ _ _ (own.cells.owned r hr)]
    show recAt mem _ = recAt mem _
    rw [shl_four]
  have same : cellNames H P mem (allRows mem) = (allRows mem).map fun r => r.key H P (ownerOf os r.who) :=
    List.map_congr_left fun r hr => by rw [keys r hr]
  have ends := own.cells.ends
  have cn := own.cells.named
  have named := own.named
  rw [same] at ends cn
  have salt_ : rSaltAt mem = chain H (saltBlocks H (rNumberAt mem) os (allRows mem)) := own.salted.symm
  rw [salt_] at salted started named cn ends
  have tx : rTxAt mem = chain H (signedList H P os (allRows mem) (rNumberAt mem) (rUpAt mem)) := by
    show _ = chainFrom H (txStart H (chain H (saltBlocks H (rNumberAt mem) os (allRows mem))) (rUpAt mem))
      (os.map RightOwner.key ++ (allRows mem).map (fun a => a.key H P (ownerOf os a.who)) ++ [rightsHome H])
    rw [← ends.tx, chainFrom_append, chainFrom_append]; rfl
  unfold signedOwners
  rw [eo]
  refine ⟨⟨⟨rNumberAt mem, rUpAt mem, tx, salted, ⟨headed, own.record⟩, ⟨started, ?_⟩⟩, own.good,
    by rw [len]; exact (rOwnersAt mem).2.isLt, own.rising,
    fun a ha => ⟨by rw [len]; exact own.cells.owned a ha, by rw [← keys a ha]; exact own.cells.good a ha⟩,
    own.cells.sums, ?_⟩, tx, ends.outs⟩
  · exact ChainIn.append.2 ⟨ChainIn.append.2 ⟨named, cn⟩, by rw [chainFrom_append]; exact ⟨ends.named, trivial⟩⟩
  · intro e
    have : (allRows mem).length = (rRowsAt mem).2.toNat := rowsAt_length mem _ _
    rw [e] at this
    exact some_ (BitVec.eq_of_toNat_eq this.symm)

/-- Only the two heaps determine the inputs in the failure branch. -/
def receiptInputs (H : Comp) (P : Permutation) (mem rm : Heap) :=
  jointInputs H P mem (signedOwners rm) (allRows rm) (rNumberAt rm) (rUpAt rm)

/-- Agreement with the separately accepted rights book is conditional only on
matching the public transaction and the explicit collision alternative. -/
theorem book_right_pay (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (tbl : Pool5Leg.EmptyTableValid P) (run : BookSem book mem sponge r)
    (id : r.region = 9#64) (ok : r.status = 0#64) (op : (mem 7#64).1 = 3#64)
    (hd : 2 * d < 64) (sat : (pool5SpendCircuit d).Sat (publicWords mem) w)
    {rm : Heap} {rr : SRec} (rights : BookSem rightsBook rm sponge rr)
    (rid : rr.region = 0#64) (rok : rr.status = 0#64)
    (same : (List.range 5).map (spineWord rm (rm rr.ret).2) = 0#64 :: (recAt mem 0#64).words) :
    Published mem 0 0 [] r.ret ∧
    let os := signedOwners rm
    let rs := allRows rm
    ∃ o leg, Accounted (d := d) P mem o leg ∧
      Rights H Q P (recAt mem 0#64) (dgAt rr.carry 4) (rSlotAt rm) os rs ∧
      ((ownerOf os (ownerIdx mem) = recAt mem 2#64 ∧
        rightsOf (ownerIdx mem) rs = debit mem ∧
        (∀ h k, ownerChange (ownerIdx mem) h k rs =
          if home mem = h ∧ kind mem = k then -((mem 8#64).1.toNat : Int) else 0) ∧
        (rs.map fun t => if t.home = home mem ∧ t.kind = kind mem ∧ t.who ≠ ownerIdx mem
          then t.after.toInt - t.before.toInt else 0).sum = ((mem 8#64).1.toNat : Int) ∧
        (∀ a, (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] =
          if a = noteAsset (rightVk P (home mem) (kind mem)).a then ownerChange (ownerIdx mem) (home mem) (kind mem) rs else 0)) ∨
       Book.Broken H (fun a b => (a,b) ∈ receiptInputs H P mem rm)) := by
  obtain ⟨pub, v⟩ := book_entry_sound hs hp tbl run id ok
  obtain ⟨o, leg, h⟩ := v.accounted hd sat
  obtain ⟨hr, tx, outs⟩ := rights_at_heap hs hp rights rid rok
  have et : rTxAt rm = recAt mem 0#64 := dg_of_words (List.cons.inj (outs.symm.trans same)).2
  rw [et] at hr tx
  refine ⟨pub, ?_⟩
  intro os rs
  refine ⟨o, leg, h, hr, ?_⟩
  rcases (v.rights op).match_record (P := P) (os := os) (rs := rs) (num := rNumberAt rm)
    (up := rUpAt rm) tx with ⟨own, eq⟩ | bad
  · have lt := (v.payGuards (.inr op)).2.1
    unfold amountLimit at lt
    have neg := negative_word (u := (mem 8#64).1) (by omega)
    have changes : ∀ h k, ownerChange (ownerIdx mem) h k rs =
        if home mem = h ∧ kind mem = k then -((mem 8#64).1.toNat : Int) else 0 := by
      intro a b
      rw [← recorded_owner (ownerIdx mem) a b rs (fun t ht => (hr.cells t ht).2), eq]
      simp only [debit, recordedChange, neg, Int.add_zero]
    have paid : ownerChange (ownerIdx mem) (home mem) (kind mem) rs = -((mem 8#64).1.toNat : Int) := by
      simp [changes]
    refine .inl ⟨own, eq, changes, masp_rightPay_conserves_across_rights_tx hr.sums paid, fun a => ?_⟩
    rw [h.balance, paid]
    simp [changeOf, asset, amount, op]
  · exact .inr bad

#assert_std_axioms RightPayment.match_record RightPayment.match_or_collision rights_at_heap book_right_pay
#assert_std_axioms EntryValid.public_layout EntryValid.statement EntryValid.accounted Accounted.balance Accounted.live book_conserves_every_asset

/-! ## The depth-12 bank and the machine's actual compression -/

open PanZk.Pool.PoolBanked (pool5SpendBanked pool5SpendBanked_sat)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified hiding_isProof_verified)
open Dsig.Spine (BinPcsShape)

def compression (a b : Dg) : Dg :=
  dgAt (SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words)) 0

def requests (sp : SpongeRel) : Asked :=
  fun a b => ∃ r : Dg, sp (a.words ++ b.words ++ r.words)

theorem machine_compression : IsComp compression (requests (realSponge 12 0x1f)) (realSponge 12 0x1f) := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length hr (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩

/-- The D12 spend the ledger can replay. In particular, every asset is unchanged
on Renew. No choice of a flat witness or an empty-root table is required. -/
theorem banked_entry (run : BookSem book mem (realSponge 12 0x1f) r)
    (id : r.region = 9#64) (ok : r.status = 0#64)
    (sat : (pool5SpendBanked 12).Sat (publicWords mem) w) :
    Published mem 0 0 [] r.ret ∧
    ∃ o leg, Accounted (d := 12) (keccakPerm 12) mem o leg ∧
      ((mem 7#64).1 = 0#64 → ∀ a, total a [o.out₀, o.out₁, o.out₂] = PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁]) ∧
      ((mem 7#64).1 = 1#64 ∨ (mem 7#64).1 = 2#64 →
        changeOf (keccakPerm 12) mem (noteAsset 0#64) = (nativeDelta mem).toInt) := by
  obtain ⟨pub, o, leg, h, balance, native, _⟩ :=
    book_conserves_every_asset machine_compression (isPerm_real 12 0x1f) Pool5Leg.emptyTable_valid
      run id ok (d := 12) (by decide) (pool5SpendBanked_sat 12 _ w sat)
  refine ⟨pub, o, leg, h, fun rn a => ?_, native⟩
  have e := balance a
  simp [changeOf, amount, rn] at e
  omega

/-- The child call returns 37 public words followed by four more words of
binding. Below the wide threshold its descriptor must be the small one.
Descriptor identity and circuit well-formedness belong to the registration.
`HidingVerified` by itself supplies no satisfying slab trace. -/
theorem small_child (run : BookSem book mem (realSponge 12 0x1f) r)
    (id : r.region = 9#64) (ok : r.status = 0#64)
    (small : (mem 16#64).1.toNat < 4 ^ initialDepth)
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (pin : recAt mem 14#64 = dgAt (nameOf 12 D) 0)
    (desc : describes D child = true) (pub : c.publicWords = 37) (ctx : c.contextBytes = 32)
    (hc : HidingChildOf c child) (wf : CircuitWf c) (sh : OpeningShapeOk c.sh p) :
    (readBy mem (mem 9#64).1.toNat ≠ D ∧ nameOf 12 (readBy mem (mem 9#64).1.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((publicWords mem ++ binding (keccakPerm 12) mem).map BitVec.toNat) S := by
  obtain ⟨_, v⟩ := machine_entry_sound machine_compression run id ok
  have name : dgS (childStream mem) 0 = dgAt (nameOf 12 D) 0 :=
    (v.childDescOk.resolve_right (fun h => Nat.not_le.mpr small h.2)).trans pin
  rcases called_proof installed v.childEven v.childLow v.childCall (D := D) name child desc with
    bad | ⟨S, proof, read⟩
  · exact .inl bad
  have e : ((List.range child.stated.length).map fun j => (childStream mem (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold childStream TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, read i _ (List.getElem?_eq_getElem hi')]
  refine .inr ⟨S, proof, ?_⟩
  have len : child.stated.length = 41 := by
    rw [hc.stated]
    simp [TransparentHiding.Circuit.stated, TransparentHiding.Circuit.contextWords, pub, ctx]
  have stated : (publicWords mem ++ binding (keccakPerm 12) mem).map BitVec.toNat =
      TransparentMachine.statedWords child S := by
    rw [← e, len, ← v.statement.2]
    rfl
  rw [stated]
  exact hiding_isProof_verified c p child hc wf sh S proof

#assert_std_axioms machine_compression banked_entry small_child

theorem right_asset_high (op : (mem 7#64).1 = 3#64) :
    (asset P mem).getLsbD 63 = true := by
  simp only [asset, op, ite_true, rightVk, BitVec.getLsbD_or]
  rw [show (0x8000000000000000#64).getLsbD 63 = true by decide, Bool.or_true]

/-- Even a nonzero right payment cannot debit native notes. -/
#tooth tooth_right_pay_native_unchanged :
    ∀ {d : Nat} {mem : Heap} {P : Permutation} {o : SpendOpened d (scope P mem)}
      {leg : PanZk.Pool.MultiAssetPoolConservation.MaspLeg d (scope P mem)},
      Accounted P mem o leg → (mem 7#64).1 = 3#64 →
      total (noteAsset 0#64) [o.out₀, o.out₁, o.out₂] = PanZk.Pool.NoteLedger.taken (noteAsset 0#64) [o.in₀, o.in₁] := by
  intro _ m p o leg h op
  have ne : noteAsset 0#64 ≠ noteAsset (asset p m) := by
    intro e
    have high := right_asset_high (P := p) op
    rw [← noteAsset_injective e] at high
    contradiction
  have bal := h.balance (noteAsset 0#64)
  rw [changeOf, ite_eq_right ne] at bal
  omega

#assert_std_axioms right_asset_high tooth_right_pay_native_unchanged

end PanZk.Zkvm.SolanaSquared.MaspLeg
