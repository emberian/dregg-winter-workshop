-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Preimage

/-!
# E2 / E3 / E4 / F1 / F3 / F6 Tree, Queue, Receipt, Record, Lease, Statement, and Edit-Fact Verifier

Verifies the complete constant-shape state transition of a directory edit directly against
the roots extracted from both 397-byte `DRGDIR/STATE/v3` preimages (`sf0` -> `sf1`) and both
opened `DirectoryMeta` commitments (`m0` -> `m1`):
- E3 single representation: `sf0.{gapRoot, recRoot, nfRoot} = m0.{gapRoot, recRoot, nfRoot}`
  and `sf1.{gapRoot, recRoot, nfRoot} = m1.{gapRoot, recRoot, nfRoot}`, `nextFree = liveCount + 1`,
  depth-32 `SortedGapTree`, depth-32 `SparseTree400` record tree (`"DRGDIR/REC/v3"`),
  depth-32 `SparseTree400` forced-registration queue tree (`"DRGDIR/FORCE/v3"` + `"DRGDIR/QUEUE/v3"`),
  256-level `TurboShake12` fee-nullifier tree (`SPENT_LEAF = ⟨1, 0, 0, 0⟩`), and O(1)
  oldest-first `"DRGDIR/RECEIPT/v3"` rolling chain.
- E2 / F1 full edit/statement binding: every action field (`nameKey`, `mode`, `ownerPin`, `ctDig`,
  `blobDig`, `leaseExp`, `feeNf`, `payDig`, `enqSlot`, and on `Update` / replacement / refusal
  the opened `oldRecLeaf` fields) is hashed into the exact `DRGDIR/{REGISTER,UPDATE,CLOCK}`
  statement and `DRGDIR/EDIT/v1` digest `w[16..20]`; `EnqueueForced` shares registration checks
  (`mode < 3` in the installed book, `mode < 4` in the web variant,
  canonical open-domain key, `w[3]=1, w[4]=1`, lease term & payment when `mode = 2`).
- F3 / F6 global-handle leases, paid renewal with grace, post-grace replacement, and disjoint
  refusals: `dirAuthority` pins `(treasury, leasePrice, maxTerm, graceSlots)`; paid mode-2
  actions bind `tx` (from `boundRoot`) to an atomic 2-leg `[payerKey, dirKey]` + 1-exit
  `Crossing::value(treasury, leasePrice)` transaction; `Update` of mode 2 allows unpaid active
  updates with unchanged `leaseExp` or paid renewals through `satAdd64 oldLeaseExp graceSlots`;
  after grace (`satAdd64 oldLeaseExp graceSlots < clock`), paid mode-2 `Register`/`DrainForced`
  replaces the lapsed record in place (`gapRoot` & `liveCount` unchanged, `seq = oldSeq + 1`);
  refusals `3..5` (`KeyTaken`, `FeeSpent`, `LeaseOver`) open `oldRec` and partition time cleanly.
- E4 read-time expiry: `AdvanceClock` keeps `gapRoot`, `recRoot`, `nfRoot`, `queueHead`,
  `receiptsRoot`, and `liveCount` unchanged while enforcing `w[1] ≤ w[2] ≤ w[13]` against the
  authenticated queue deadline.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire limbM limbM_bwp siblings)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
  (Canonical Node d50ToNat d50Zero d50Max400 d50Zero_canonical d50Max400_canonical
   d50Zero_toNat d50Max400_toNat pair path checkCanonicalM checkCanonicalM_bwp
   zeroNodeM zeroNodeM_bwp max400NodeM max400NodeM_bwp pairM pairM_bwp gapM gapM_bwp
   pathM pathM_bwp selectM selectM_bwp ltLimbsFoldM ltLimbsFoldM_bwp)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- Compact directory index tree depth (`SortedGapTree::new(32)` / `SparseTree400::new(32)`). -/
def dirDepth : Nat := 32

/-- Spent leaf in the 256-level `NullifierTree256` (`SPENT_LEAF = [1, 0, 0, 0]`). -/
def spentNfLeaf : Dg := ⟨1#64, 0#64, 0#64, 0#64⟩

/-- Pure specification of an empty depth-`d` `SparseTree400` root over `P` (`DOMAIN_NODE = 27`). -/
def emptyTree (P : Permutation) : Nat → D50 → D50
  | 0, leaf => leaf
  | d + 1, leaf =>
    let sub := emptyTree P d leaf
    pair P 27 sub sub

/-- Compute the empty depth-`d` `SparseTree400` root in `SemM`. -/
def emptyTreeM : Nat → Node → SemM Node
  | 0, leaf => pure leaf
  | d + 1, leaf => do
    let sub ← emptyTreeM d leaf
    pairM 27 sub sub

theorem emptyTreeM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (d : Nat) {leaf : Node} (hl : leaf.Lt n) :
    SemBWP mem sponge C V g true n es (emptyTreeM d leaf) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.val V = emptyTree P d (leaf.val V)) := by
  induction d generalizing n es with
  | zero =>
    unfold emptyTreeM emptyTree
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, hl, rfl⟩
  | succ d ih =>
    unfold emptyTreeM emptyTree
    refine (ih hl).step ?_
    intro sub _ _ _ ⟨_, bsub, esub⟩
    refine (pairM_bwp hp 27 bsub bsub).weaken ?_
    intro out _ _ _ ⟨_, bout, eout, _⟩
    exact ⟨by omega, bout, by rw [eout, esub]⟩

/-- Unsigned 64-bit saturating addition (matches `u64::saturating_add`). -/
def satAdd64 (a b : Word) : Word :=
  if a.toNat + b.toNat < 2 ^ 64 then a + b else 0xffffffffffffffff#64

def satAddM (a b : Wire) : SemM Wire := do
  let s ← addW a b
  let ov ← ltW s a
  muxW ov (← constW 0xffffffffffffffff#64) s

theorem satAddM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {a b : Wire} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge C V g true n es (satAddM a b) (fun out m _ =>
      n ≤ m ∧ out.id < m ∧ V out.id = satAdd64 (V a.id) (V b.id)) := by
  unfold satAddM satAdd64
  bstep s hs
  bstep ov hov
  bstep mx hmx
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro r _ _ _ ⟨_, br, _, hr⟩
  refine ⟨by omega, br, ?_⟩
  rw [hr, hov, hmx, maskOf_getLsbD_zero, hs]
  have haLt := (V a.id).isLt; have hbLt := (V b.id).isLt
  by_cases hsum : (V a.id).toNat + (V b.id).toNat < 2 ^ 64
  · have hno : ¬ ((V a.id + V b.id).toNat < (V a.id).toNat) := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum]; omega
    rw [decide_eq_false hno]; simp only [hsum, ↓reduceIte, Bool.false_eq_true]
  · have hyes : (V a.id + V b.id).toNat < (V a.id).toNat := by
      rw [BitVec.toNat_add]
      have : ((V a.id).toNat + (V b.id).toNat) % 2 ^ 64 = (V a.id).toNat + (V b.id).toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [decide_eq_true hyes]; simp only [hsum, ↓reduceIte]

/-! ## Pure Specifications & `_bwp` Lemmas for the 10 Fixed-Size Directory Hashes -/

def hashSpubKey (P : Permutation) (ownerPin : Dg) (path : D50) : D50 :=
  clampOpenDomain (ts12Perm50 P 0x1F (strBytes "DRGNAME/SPUB/KEY/v3" ++ dgBytes ownerPin ++ d50Bytes path))

def hashPrincipalOuter (P : Permutation) (inner : D50) : Dg :=
  ts12Perm32 P 0x1F (framedBytes (strBytes "bushel.id.principal.v1") [d50Bytes inner])

def hashQueueHead (P : Permutation) (treeRoot : D50) (head tail oldestSlot : Word) : D50 :=
  ts12Perm50 P 0x1F (strBytes "DRGDIR/QUEUE/v3" ++ d50Bytes treeRoot ++
    leBytesN 8 head ++ leBytesN 8 tail ++ leBytesN 8 oldestSlot)

def hashClock (P : Permutation) (slot : Word) : D50 :=
  ts12Perm50 P 0x1F (framedBytes (strBytes "DRGDIR/CLOCK/v1") [leBytesN 8 slot])

def hashRecLeaf (P : Permutation) (nameKey : D50) (mode seq : Word)
    (ownerPin ctDig blobDig : Dg) (leaseExp : Word) : D50 :=
  ts12Perm50 P 0x1F (strBytes "DRGDIR/REC/v3" ++ d50Bytes nameKey ++ leBytesN 1 mode ++
    leBytesN 8 seq ++ dgBytes ownerPin ++ dgBytes ctDig ++ dgBytes blobDig ++ leBytesN 8 leaseExp)

def hashForceLeaf (P : Permutation) (enqSlot : Word) (nameKey : D50) (mode : Word)
    (feeNf ownerPin ctDig blobDig : Dg) (leaseExp : Word) (payDig : Dg) : D50 :=
  ts12Perm50 P 0x1F (strBytes "DRGDIR/FORCE/v3" ++ leBytesN 8 enqSlot ++ d50Bytes nameKey ++
    leBytesN 1 mode ++ dgBytes feeNf ++ dgBytes ownerPin ++ dgBytes ctDig ++ dgBytes blobDig ++
    leBytesN 8 leaseExp ++ dgBytes payDig)

def hashReceipt (P : Permutation) (prev : D50) (enqSlot setSlot : Word)
    (nameKey : D50) (feeNf : Dg) (reason : Word) : D50 :=
  ts12Perm50 P 0x1F (strBytes "DRGDIR/RECEIPT/v3" ++ d50Bytes prev ++ leBytesN 8 enqSlot ++
    leBytesN 8 setSlot ++ d50Bytes nameKey ++ dgBytes feeNf ++ leBytesN 1 reason)

def hashUpdate (P : Permutation) (home nameKey : D50) (seq : Word)
    (ownerPin ctDig blobDig : Dg) (leaseExp : Word) : D50 :=
  ts12Perm50 P 0x1F (strBytes "DRGDIR/UPDATE/v3" ++ d50Bytes home ++ d50Bytes nameKey ++
    leBytesN 8 seq ++ dgBytes ownerPin ++ dgBytes ctDig ++ dgBytes blobDig ++ leBytesN 8 leaseExp)

def hashEdit (P : Permutation) (home : D50) (op : Word) (stmt : D50) (evCommit : Dg) : Dg :=
  ts12Perm32 P 0x1F (framedBytes (strBytes "DRGDIR/EDIT/v1")
    [d50Bytes home, leBytesN 1 op, d50Bytes stmt, dgBytes evCommit])

def hashRegister (P : Permutation) (home toprf nameKey : D50) (mode : Word)
    (ownerPin ctDig blobDig : Dg) (leaseExp : Word) (feeNf : Dg) : D50 :=
  ts12Perm50 P 0x1F (strBytes "DRGDIR/REGISTER/v3" ++ d50Bytes home ++ d50Bytes toprf ++
    d50Bytes nameKey ++ leBytesN 1 mode ++ dgBytes ownerPin ++ dgBytes ctDig ++ dgBytes blobDig ++
    leBytesN 8 leaseExp ++ dgBytes feeNf)

theorem commitD50M_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) {x : Node} {zero : Wire}
    (hx : x.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (commitD50M x zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.v V = commitD50 H (x.val V) ∧
      Q (x.lo.v V) ⟨V x.e.id, V x.f.id, V x.g.id, 0#64⟩) := by
  unfold commitD50M
  refine (hashD_bwp hs hx.lo ⟨hx.e, hx.f, hx.g, hz⟩).weaken ?_
  intro out _ _ _ ⟨_, bout, hout⟩
  have h1 := hout rfl
  refine ⟨by omega, bout, ?_, ?_⟩
  · simpa [commitD50, Node.val, DW.v, e0] using h1.1
  · simpa [DW.v, e0] using h1.2

section HashWrappers
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}

theorem hashSpubKeyM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {ownerPin : DW} {path : Node} {zero : Wire}
    (ho : ownerPin.Lt n) (hpth : path.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashSpubKeyM ownerPin path zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.val V = hashSpubKey P (ownerPin.v V) (path.val V) ∧ Canonical (out.val V)) := by
  unfold hashSpubKeyM hashSpubKey
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact ho
    · exact hpth) hz e0 (by simp [SegW.bytesOf, strBytes, dgBytes_length, d50Bytes_length]; decide)).step ?_
  intro raw _ _ _ ⟨_, braw, eraw, craw⟩
  refine (clampOpenDomainM_bwp braw craw).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simp only [eout, eraw, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem hashPrincipalOuterM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {inner : Node} {zero : Wire}
    (hi : inner.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashPrincipalOuterM inner zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.v V = hashPrincipalOuter P (inner.val V)) := by
  unfold hashPrincipalOuterM hashPrincipalOuter
  refine (ts12Hash32M_bwp hp hPlen _ (fun s hs => by
    simp only [framedSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · trivial
    · exact hi) hz e0 (by simp [framedSegs, SegW.bytesOf, strBytes, leBytesN_length, d50Bytes_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout⟩
  refine ⟨by omega, bout, ?_⟩
  simpa [framedSegs, framedBytes, SegW.bytesOf, strBytes, d50Bytes_length, List.append_assoc] using eout

theorem hashQueueHeadM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {treeRoot : Node} {head tail oldestSlot zero : Wire}
    (hr : treeRoot.Lt n) (hh : head.id < n) (ht : tail.id < n) (ho : oldestSlot.id < n)
    (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashQueueHeadM treeRoot head tail oldestSlot zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.val V = hashQueueHead P (treeRoot.val V) (V head.id) (V tail.id) (V oldestSlot.id) ∧
      Canonical (out.val V)) := by
  unfold hashQueueHeadM hashQueueHead
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hr
    · exact hh
    · exact ht
    · exact ho) hz e0 (by simp [SegW.bytesOf, strBytes, d50Bytes_length, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa [SegW.bytesOf, List.append_assoc] using eout

theorem hashClockM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {slot zero : Wire} (hsl : slot.id < n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashClockM slot zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.val V = hashClock P (V slot.id) ∧ Canonical (out.val V)) := by
  unfold hashClockM hashClock
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [framedSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · trivial
    · exact hsl) hz e0 (by simp [framedSegs, SegW.bytesOf, strBytes, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa [framedSegs, framedBytes, SegW.bytesOf, strBytes, leBytesN_length, List.append_assoc] using eout

theorem hashRecLeafM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {nameKey : Node} {mode seq : Wire} {ownerPin ctDig blobDig : DW} {leaseExp zero : Wire}
    (hk : nameKey.Lt n) (hm : mode.id < n) (hsq : seq.id < n)
    (ho : ownerPin.Lt n) (hc : ctDig.Lt n) (hb : blobDig.Lt n) (hl : leaseExp.id < n)
    (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashRecLeafM nameKey mode seq ownerPin ctDig blobDig leaseExp zero)
      (fun out m _ =>
        n ≤ m ∧ out.Lt m ∧
        out.val V = hashRecLeaf P (nameKey.val V) (V mode.id) (V seq.id)
          (ownerPin.v V) (ctDig.v V) (blobDig.v V) (V leaseExp.id) ∧
        Canonical (out.val V)) := by
  unfold hashRecLeafM hashRecLeaf
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hk
    · exact hm
    · exact hsq
    · exact ho
    · exact hc
    · exact hb
    · exact hl) hz e0 (by simp [SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa [SegW.bytesOf, List.append_assoc] using eout

theorem hashForceLeafM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {enqSlot : Wire} {nameKey : Node} {mode : Wire} {feeNf ownerPin ctDig blobDig : DW}
    {leaseExp : Wire} {payDig : DW} {zero : Wire}
    (he : enqSlot.id < n) (hk : nameKey.Lt n) (hm : mode.id < n)
    (hf : feeNf.Lt n) (ho : ownerPin.Lt n) (hc : ctDig.Lt n) (hb : blobDig.Lt n)
    (hl : leaseExp.id < n) (hp' : payDig.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es
      (hashForceLeafM enqSlot nameKey mode feeNf ownerPin ctDig blobDig leaseExp payDig zero)
      (fun out m _ =>
        n ≤ m ∧ out.Lt m ∧
        out.val V = hashForceLeaf P (V enqSlot.id) (nameKey.val V) (V mode.id)
          (feeNf.v V) (ownerPin.v V) (ctDig.v V) (blobDig.v V) (V leaseExp.id) (payDig.v V) ∧
        Canonical (out.val V)) := by
  unfold hashForceLeafM hashForceLeaf
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact he
    · exact hk
    · exact hm
    · exact hf
    · exact ho
    · exact hc
    · exact hb
    · exact hl
    · exact hp') hz e0 (by simp [SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa [SegW.bytesOf, List.append_assoc] using eout

theorem hashReceiptM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {prev : Node} {enqSlot setSlot : Wire} {nameKey : Node} {feeNf : DW} {reason zero : Wire}
    (hpr : prev.Lt n) (he : enqSlot.id < n) (hs : setSlot.id < n)
    (hk : nameKey.Lt n) (hf : feeNf.Lt n) (hr : reason.id < n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashReceiptM prev enqSlot setSlot nameKey feeNf reason zero)
      (fun out m _ =>
        n ≤ m ∧ out.Lt m ∧
        out.val V = hashReceipt P (prev.val V) (V enqSlot.id) (V setSlot.id)
          (nameKey.val V) (feeNf.v V) (V reason.id) ∧
        Canonical (out.val V)) := by
  unfold hashReceiptM hashReceipt
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hpr
    · exact he
    · exact hs
    · exact hk
    · exact hf
    · exact hr) hz e0 (by simp [SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa [SegW.bytesOf, List.append_assoc] using eout

theorem hashUpdateM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {home nameKey : Node} {seq : Wire} {ownerPin ctDig blobDig : DW} {leaseExp zero : Wire}
    (hh : home.Lt n) (hk : nameKey.Lt n) (hsq : seq.id < n)
    (ho : ownerPin.Lt n) (hc : ctDig.Lt n) (hb : blobDig.Lt n) (hl : leaseExp.id < n)
    (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashUpdateM home nameKey seq ownerPin ctDig blobDig leaseExp zero)
      (fun out m _ =>
        n ≤ m ∧ out.Lt m ∧
        out.val V = hashUpdate P (home.val V) (nameKey.val V) (V seq.id)
          (ownerPin.v V) (ctDig.v V) (blobDig.v V) (V leaseExp.id) ∧
        Canonical (out.val V)) := by
  unfold hashUpdateM hashUpdate
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hh
    · exact hk
    · exact hsq
    · exact ho
    · exact hc
    · exact hb
    · exact hl) hz e0 (by simp [SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa [SegW.bytesOf, List.append_assoc] using eout

theorem hashEditM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {home : Node} {op : Wire} {stmt : Node} {evCommit : DW} {zero : Wire}
    (hh : home.Lt n) (hop : op.id < n) (hst : stmt.Lt n) (hev : evCommit.Lt n)
    (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hashEditM home op stmt evCommit zero)
      (fun out m _ =>
        n ≤ m ∧ out.Lt m ∧
        out.v V = hashEdit P (home.val V) (V op.id) (stmt.val V) (evCommit.v V)) := by
  unfold hashEditM hashEdit
  refine (ts12Hash32M_bwp hp hPlen _ (fun s hs => by
    simp only [framedSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact hh
    · trivial
    · exact hop
    · trivial
    · exact hst
    · trivial
    · exact hev) hz e0 (by simp [framedSegs, SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length, leBytesN_length]; decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout⟩
  refine ⟨by omega, bout, ?_⟩
  simpa [framedSegs, framedBytes, SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length,
    leBytesN_length, List.append_assoc] using eout

theorem hashRegisterM_bwp (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {home toprf nameKey : Node} {mode : Wire} {ownerPin ctDig blobDig : DW}
    {leaseExp : Wire} {feeNf : DW} {zero : Wire}
    (hh : home.Lt n) (ht : toprf.Lt n) (hk : nameKey.Lt n) (hm : mode.id < n)
    (ho : ownerPin.Lt n) (hc : ctDig.Lt n) (hb : blobDig.Lt n)
    (hl : leaseExp.id < n) (hf : feeNf.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es
      (hashRegisterM home toprf nameKey mode ownerPin ctDig blobDig leaseExp feeNf zero)
      (fun out m _ =>
        n ≤ m ∧ out.Lt m ∧
        out.val V = hashRegister P (home.val V) (toprf.val V) (nameKey.val V) (V mode.id)
          (ownerPin.v V) (ctDig.v V) (blobDig.v V) (V leaseExp.id) (feeNf.v V) ∧
        Canonical (out.val V)) := by
  unfold hashRegisterM hashRegister
  refine (ts12Hash50M_bwp hp hPlen _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hh
    · exact ht
    · exact hk
    · exact hm
    · exact ho
    · exact hc
    · exact hb
    · exact hl
    · exact hf) hz e0 (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        SegW.bytesOf, strBytes, d50Bytes_length, dgBytes_length, leBytesN_length]
      decide)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout, cout⟩
  refine ⟨by omega, bout, ?_, cout⟩
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SegW.bytesOf, List.append_assoc] using eout

end HashWrappers

/-! ## Branchless Masked Constraints & `DirectoryMeta` -/

def requireWhenM (cond ok : W .mask) : SemM Unit := do
  requireW (← orW (← ~w cond) ok)

def requireEqWhenM (cond : W .mask) (a b : Wire) : SemM Unit := do
  requireWhenM cond (← eqW a b)

def requireLtWhenM (cond : W .mask) (a b : Wire) : SemM Unit := do
  requireWhenM cond (← ltW a b)

def requireLeWhenM (cond : W .mask) (a b : Wire) : SemM Unit := do
  requireWhenM cond (← leW a b)

def sameDWhenM (cond : W .mask) (a b : DW) : SemM Unit := do
  requireWhenM cond (← eqD a b)

def eqNodeMaskM (a b : Node) : SemM (W .mask) := do
  let m0 ← eqD a.lo b.lo
  let me ← eqW a.e b.e
  let mf ← eqW a.f b.f
  let mg ← eqW a.g b.g
  andW (← andW m0 me) (← andW mf mg)

def sameNodeWhenM (cond : W .mask) (a b : Node) : SemM Unit := do
  requireWhenM cond (← eqNodeMaskM a b)

def lt50MaskM (a b : Node) : SemM (W .mask) := do
  let init ← falseW
  ltLimbsFoldM init a.wires b.wires

section MaskedBwp
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt}

theorem requireWhenM_bwp {cond ok : W .mask} (hc : cond.id < n) (ho : ok.id < n) :
    SemBWP mem sponge C V g true n es (requireWhenM cond ok) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true → (V ok.id).getLsbD 0 = true)) := by
  unfold requireWhenM
  bstep nc hnc
  bstep dis hdis
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreq⟩
  refine ⟨by omega, fun ht => ?_⟩
  have hr := hreq rfl
  rw [hdis, BitVec.getLsbD_or, hnc, BitVec.getLsbD_not, ht] at hr
  simpa using hr

theorem requireEqWhenM_bwp {cond : W .mask} {a b : Wire} (hc : cond.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge C V g true n es (requireEqWhenM cond a b) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true → V a.id = V b.id)) := by
  unfold requireEqWhenM
  bstep eq_ heq_
  refine (requireWhenM_bwp (by omega) (by omega)).weaken ?_
  intro _ _ _ _ ⟨_, h⟩
  refine ⟨by omega, fun ht => ?_⟩
  have h1 := h ht
  rw [heq_, maskOf_getLsbD_zero] at h1
  exact of_decide_eq_true h1

theorem requireLtWhenM_bwp {cond : W .mask} {a b : Wire} (hc : cond.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge C V g true n es (requireLtWhenM cond a b) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true → (V a.id).toNat < (V b.id).toNat)) := by
  unfold requireLtWhenM
  bstep lt_ hlt_
  refine (requireWhenM_bwp (by omega) (by omega)).weaken ?_
  intro _ _ _ _ ⟨_, h⟩
  refine ⟨by omega, fun ht => ?_⟩
  have h1 := h ht
  rw [hlt_, maskOf_getLsbD_zero] at h1
  exact of_decide_eq_true h1

theorem requireLeWhenM_bwp {cond : W .mask} {a b : Wire} (hc : cond.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge C V g true n es (requireLeWhenM cond a b) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true → (V a.id).toNat ≤ (V b.id).toNat)) := by
  unfold requireLeWhenM
  refine (SemBWP.of_semWP (wp_leW ha hb)).step ?_
  intro le_ _ _ _ ⟨_, _, _, hle_⟩
  refine (requireWhenM_bwp (by omega) (by omega)).weaken ?_
  intro _ _ _ _ ⟨_, h⟩
  refine ⟨by omega, fun ht => ?_⟩
  have h1 := h ht
  rw [hle_, maskOf_getLsbD_zero] at h1
  exact of_decide_eq_true h1

theorem sameDWhenM_bwp {cond : W .mask} {a b : DW} (hc : cond.id < n) (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (sameDWhenM cond a b) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true → a.v V = b.v V)) := by
  unfold sameDWhenM
  refine (eqD_bwp ha hb).step ?_
  intro eq_ _ _ _ ⟨_, beq, heq⟩
  refine (requireWhenM_bwp (by omega) beq).weaken ?_
  intro _ _ _ _ ⟨_, h⟩
  refine ⟨by omega, fun ht => ?_⟩
  have h1 := h ht
  rw [heq] at h1
  exact of_decide_eq_true h1

theorem eqNodeMaskM_bwp {a b : Node} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (eqNodeMaskM a b) (fun m' m _ =>
      n ≤ m ∧ m'.id < m ∧ ((V m'.id).getLsbD 0 = true ↔ a.val V = b.val V)) := by
  obtain ⟨alo, ae, af, ag⟩ := ha; obtain ⟨blo, be, bf, bg⟩ := hb
  unfold eqNodeMaskM
  refine (eqD_bwp alo blo).step ?_
  intro m0 _ _ _ ⟨_, bm0, hm0⟩
  bstep me hme; bstep mf hmf; bstep mg hmg; bstep a1 ha1; bstep a2 ha2
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).weaken ?_
  intro a3 _ _ _ ⟨_, ba3, _, ha3⟩
  refine ⟨by omega, ba3, ?_⟩
  rw [ha3, BitVec.getLsbD_and, ha1, BitVec.getLsbD_and, ha2, BitVec.getLsbD_and,
    hm0, hme, hmf, hmg, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
  simp only [Bool.and_eq_true, decide_eq_true_eq, DW.v, Node.val, Dg.mk.injEq, D50.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6, h7⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6, h7⟩

theorem sameNodeWhenM_bwp {cond : W .mask} {a b : Node} (hc : cond.id < n) (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (sameNodeWhenM cond a b) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true → a.val V = b.val V)) := by
  unfold sameNodeWhenM
  refine (eqNodeMaskM_bwp ha hb).step ?_
  intro m' _ _ _ ⟨_, bm', hm'⟩
  refine (requireWhenM_bwp (by omega) bm').weaken ?_
  intro _ _ _ _ ⟨_, h⟩
  exact ⟨by omega, fun ht => hm'.mp (h ht)⟩

theorem lt50MaskM_bwp {a b : Node} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (lt50MaskM a b) (fun m' m _ =>
      n ≤ m ∧ m'.id < m ∧ ((V m'.id).getLsbD 0 = decide (d50ToNat (a.val V) < d50ToNat (b.val V)))) := by
  unfold lt50MaskM
  refine (SemBWP.of_semWP wp_falseW).step ?_
  intro init _ _ _ ⟨hle0, binit, _, hinit⟩
  refine (ltLimbsFoldM_bwp a.wires b.wires (by simp [Node.wires]) binit (p := false) hinit
    (fun w hw => Nat.lt_of_lt_of_le (ha.wires w hw) (by omega))
    (fun w hw => Nat.lt_of_lt_of_le (hb.wires w hw) (by omega))).weaken ?_
  intro m' _ _ _ ⟨_, bm', hm'⟩
  refine ⟨by omega, bm', ?_⟩
  rw [hm', maskOf_getLsbD_zero]
  have haW : a.wires.map (fun w => V w.id) = DirectoryIndex.d50Limbs (a.val V) := rfl
  have hbW : b.wires.map (fun w => V w.id) = DirectoryIndex.d50Limbs (b.val V) := rfl
  rw [haW, hbW]
  simp only [d50ToNat, Bool.false_eq_true, and_false, or_false]
  exact decide_eq_decide.mpr Iff.rfl

end MaskedBwp

/-- Opened directory metadata backing `Frame::directory_leaf(dir, meta)`. -/
structure DirectoryMeta where
  gapRoot : D50
  nextFree : Word
  recRoot : D50
  liveCount : Word
  nfRoot : Dg
  metaSlot : Word
  mailCount : Word
  mailRoot : Dg
  v2Chain : Dg

def DirectoryMeta.blocks (m : DirectoryMeta) : List Dg :=
  [ ⟨m.gapRoot.a, m.gapRoot.b, m.gapRoot.c, m.gapRoot.d⟩,
    ⟨m.gapRoot.e, m.gapRoot.f, m.gapRoot.g, m.nextFree⟩,
    ⟨m.recRoot.a, m.recRoot.b, m.recRoot.c, m.recRoot.d⟩,
    ⟨m.recRoot.e, m.recRoot.f, m.recRoot.g, m.liveCount⟩,
    m.nfRoot,
    ⟨m.metaSlot, m.mailCount, 0#64, 0#64⟩,
    m.mailRoot,
    m.v2Chain ]

def DirectoryMeta.commit (H : Comp) (m : DirectoryMeta) : Dg := chain H m.blocks

structure MetaW where
  gapRoot : Node
  nextFree : Wire
  recRoot : Node
  liveCount : Wire
  nfRoot : DW
  metaSlot : Wire
  mailCount : Wire
  mailRoot : DW
  v2Chain : DW

def MetaW.Lt (m : MetaW) (n : Nat) : Prop :=
  m.gapRoot.Lt n ∧ m.nextFree.id < n ∧ m.recRoot.Lt n ∧ m.liveCount.id < n ∧
  m.nfRoot.Lt n ∧ m.metaSlot.id < n ∧ m.mailCount.id < n ∧ m.mailRoot.Lt n ∧ m.v2Chain.Lt n

theorem MetaW.Lt.mono {m : MetaW} {a b : Nat} (h : m.Lt a) (hle : a ≤ b) : m.Lt b :=
  ⟨h.1.mono hle, Nat.lt_of_lt_of_le h.2.1 hle, h.2.2.1.mono hle, Nat.lt_of_lt_of_le h.2.2.2.1 hle,
   h.2.2.2.2.1.mono hle, Nat.lt_of_lt_of_le h.2.2.2.2.2.1 hle, Nat.lt_of_lt_of_le h.2.2.2.2.2.2.1 hle,
   h.2.2.2.2.2.2.2.1.mono hle, h.2.2.2.2.2.2.2.2.mono hle⟩

def MetaW.val (V : Nat → Word) (m : MetaW) : DirectoryMeta :=
  ⟨m.gapRoot.val V, V m.nextFree.id, m.recRoot.val V, V m.liveCount.id,
   m.nfRoot.v V, V m.metaSlot.id, V m.mailCount.id, m.mailRoot.v V, m.v2Chain.v V⟩

def openMetaM (metaDg : DW) (m : MetaW) (zero : Wire) : SemM Unit := do
  checkCanonicalM m.gapRoot
  checkCanonicalM m.recRoot
  let z : DW := ⟨zero, zero, zero, zero⟩
  let c ← chainM z [
    m.gapRoot.lo, ⟨m.gapRoot.e, m.gapRoot.f, m.gapRoot.g, m.nextFree⟩,
    m.recRoot.lo, ⟨m.recRoot.e, m.recRoot.f, m.recRoot.g, m.liveCount⟩,
    m.nfRoot, ⟨m.metaSlot, m.mailCount, zero, zero⟩, m.mailRoot, m.v2Chain]
  sameD metaDg c

theorem openMetaM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) {metaDg : DW} {m : MetaW} {zero : Wire}
    (hmd : metaDg.Lt n) (hm : m.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (openMetaM metaDg m zero) (fun _ k _ =>
      n ≤ k ∧ Canonical (m.val V).gapRoot ∧ Canonical (m.val V).recRoot ∧
      metaDg.v V = (m.val V).commit H) := by
  obtain ⟨hg, hnf, hr, hlc, hnfr, hms, hmc, hmr, hv2⟩ := hm
  unfold openMetaM
  refine (checkCanonicalM_bwp hg).step ?_
  intro _ _ _ _ ⟨_, hcg⟩
  refine (checkCanonicalM_bwp (hr.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hcr⟩
  refine (chainM_bwp hs _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg.lo.mono (by omega)
    · exact ⟨by dsimp; exact Nat.lt_of_lt_of_le hg.e (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hg.f (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hg.g (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hnf (by omega)⟩
    · exact hr.lo.mono (by omega)
    · exact ⟨by dsimp; exact Nat.lt_of_lt_of_le hr.e (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hr.f (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hr.g (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hlc (by omega)⟩
    · exact hnfr.mono (by omega)
    · exact ⟨by dsimp; exact Nat.lt_of_lt_of_le hms (by omega),
             by dsimp; exact Nat.lt_of_lt_of_le hmc (by omega),
             by dsimp; omega, by dsimp; omega⟩
    · exact hmr.mono (by omega)
    · exact hv2.mono (by omega))).step ?_
  intro c _ _ _ ⟨_, bc, hc⟩
  refine (sameD_bwp (hmd.mono (by omega)) bc).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine ⟨by omega, hcg, hcr, ?_⟩
  have h1 := (hc rfl).1
  have hzV : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext e0 e0 e0 e0
  rw [hzV] at h1
  simpa [DirectoryMeta.commit, DirectoryMeta.blocks, MetaW.val, Node.val, DW.v, e0, chain] using
    (hsame rfl).trans h1

/-- Walk a 256-bit dual sparse Merkle path at `index` from `(v0, v1)`. -/
def dualPath256M (index v0 v1 : DW) (sib : Nat → DW) : SemM (DW × DW) := do
  let a ← limbM v0 v1 index.a (siblings sib 0)
  let b ← limbM a.1 a.2 index.b (siblings sib 64)
  let c ← limbM b.1 b.2 index.c (siblings sib 128)
  limbM c.1 c.2 index.d (siblings sib 192)

theorem dualPath256M_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) {index v0 v1 : DW} {sib : Nat → DW}
    (hi : index.Lt n) (h0 : v0.Lt n) (h1 : v1.Lt n) (hsib : ∀ i, i < 256 → (sib i).Lt n) :
    SemBWP mem sponge C V g true n es (dualPath256M index v0 v1 sib) (fun out m _ =>
      n ≤ m ∧ out.1.Lt m ∧ out.2.Lt m ∧
      ∃ l : List Dg, l.length = 256 ∧
        Path H Q l (index.v V).nat (v0.v V) (out.1.v V) ∧
        Path H Q l (index.v V).nat (v1.v V) (out.2.v V)) := by
  unfold dualPath256M
  have hs64 : ∀ off m', n ≤ m' → off + 64 ≤ 256 → ∀ u ∈ siblings sib off, u.Lt m' := by
    intro off m' hm' hbound u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
    exact (hsib (off + k) (by simp at hk; omega)).mono hm'
  refine (DirectoryFrame.limbM_bwp hs (siblings sib 0) h0 h1 hi.a (hs64 0 n (Nat.le_refl n) (by decide))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro a _ _ _ ⟨_, ba1, ba2, ha0, ha1⟩
  refine (DirectoryFrame.limbM_bwp hs (siblings sib 64) ba1 ba2 (Nat.lt_of_lt_of_le hi.b (by omega))
    (hs64 64 _ (by omega) (by decide))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro b _ _ _ ⟨_, bb1, bb2, hb0, hb1⟩
  refine (DirectoryFrame.limbM_bwp hs (siblings sib 128) bb1 bb2 (Nat.lt_of_lt_of_le hi.c (by omega))
    (hs64 128 _ (by omega) (by decide))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro c _ _ _ ⟨_, bc1, bc2, hc0, hc1⟩
  refine (DirectoryFrame.limbM_bwp hs (siblings sib 192) bc1 bc2 (Nat.lt_of_lt_of_le hi.d (by omega))
    (hs64 192 _ (by omega) (by decide))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).weaken ?_
  intro d _ _ _ ⟨_, bd1, bd2, hd0, hd1⟩
  have hlen64 : ∀ off, ((siblings sib off).map (DW.v V)).length = 64 := fun _ => by simp [siblings]
  refine ⟨by omega, bd1, bd2,
    ((siblings sib 0).map (DW.v V)) ++ (((siblings sib 64).map (DW.v V)) ++
      (((siblings sib 128).map (DW.v V)) ++ ((siblings sib 192).map (DW.v V)))),
    by simp [siblings], ?_, ?_⟩
  · have p := ha0 _ _ _ (hb0 _ _ _ (hc0 _ _ _ (hd0 [] 0 (d.1.v V) ⟨rfl, rfl⟩)))
    simp only [hlen64, List.append_nil, Nat.mul_zero, Nat.add_zero] at p
    exact p
  · have p := ha1 _ _ _ (hb1 _ _ _ (hc1 _ _ _ (hd1 [] 0 (d.2.v V) ⟨rfl, rfl⟩)))
    simp only [hlen64, List.append_nil, Nat.mul_zero, Nat.add_zero] at p
    exact p

/-- Read a 400-bit `Node` from `7` consecutive wires starting at `off`. -/
def nodeAt (f : Nat → Wire) (off : Nat) : Node :=
  ⟨⟨f off, f (off + 1), f (off + 2), f (off + 3)⟩, f (off + 4), f (off + 5), f (off + 6)⟩

/-- Read a `DW` from `4` consecutive wires starting at `off`. -/
def dwFrom (f : Nat → Wire) (off : Nat) : DW :=
  ⟨f off, f (off + 1), f (off + 2), f (off + 3)⟩

/-- Read `count` consecutive 400-bit `Node`s (7 words each) starting at `off`. -/
def nodesAt (f : Nat → Wire) (off count : Nat) : List Node :=
  (List.range count).map (fun i => nodeAt f (off + 7 * i))

/-- Read a `MetaW` from `32` consecutive wires starting at `off`. -/
def metaAt (m : Nat → Wire) (off : Nat) : MetaW :=
  { gapRoot := nodeAt m off
    nextFree := m (off + 7)
    recRoot := nodeAt m (off + 8)
    liveCount := m (off + 15)
    nfRoot := dwFrom m (off + 16)
    metaSlot := m (off + 20)
    mailCount := m (off + 21)
    mailRoot := dwFrom m (off + 24)
    v2Chain := dwFrom m (off + 28) }

/-! ## Structured Action & Queue Witness Bundles (`60` + `40` words) -/

/-- All fields of one directory action (bound to `stmt`, `recLeaf`, `forceLeaf`, and `w[0..20]`). -/
structure ActionVal where
  nameKey : D50
  mode : Word
  ownerPin : Dg
  ctDig : Dg
  blobDig : Dg
  leaseExp : Word
  feeNf : Dg
  payDig : Dg
  enqSlot : Word
  lo : D50
  hi : D50
  gapIdx : Word
  oldMode : Word
  oldSeq : Word
  oldOwnerPin : Dg
  oldCtDig : Dg
  oldBlobDig : Dg
  oldLeaseExp : Word

structure ActionW where
  nameKey : Node
  mode : Wire
  ownerPin : DW
  ctDig : DW
  blobDig : DW
  leaseExp : Wire
  feeNf : DW
  payDig : DW
  enqSlot : Wire
  lo : Node
  hi : Node
  gapIdx : Wire
  oldMode : Wire
  oldSeq : Wire
  oldOwnerPin : DW
  oldCtDig : DW
  oldBlobDig : DW
  oldLeaseExp : Wire

def ActionW.Lt (a : ActionW) (n : Nat) : Prop :=
  a.nameKey.Lt n ∧ a.mode.id < n ∧ a.ownerPin.Lt n ∧ a.ctDig.Lt n ∧ a.blobDig.Lt n ∧
  a.leaseExp.id < n ∧ a.feeNf.Lt n ∧ a.payDig.Lt n ∧ a.enqSlot.id < n ∧
  a.lo.Lt n ∧ a.hi.Lt n ∧ a.gapIdx.id < n ∧ a.oldMode.id < n ∧ a.oldSeq.id < n ∧
  a.oldOwnerPin.Lt n ∧ a.oldCtDig.Lt n ∧ a.oldBlobDig.Lt n ∧ a.oldLeaseExp.id < n

theorem ActionW.Lt.mono {a : ActionW} {x y : Nat} (h : a.Lt x) (hle : x ≤ y) : a.Lt y :=
  ⟨h.1.mono hle, Nat.lt_of_lt_of_le h.2.1 hle, h.2.2.1.mono hle, h.2.2.2.1.mono hle,
   h.2.2.2.2.1.mono hle, Nat.lt_of_lt_of_le h.2.2.2.2.2.1 hle, h.2.2.2.2.2.2.1.mono hle,
   h.2.2.2.2.2.2.2.1.mono hle, Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2.1 hle,
   h.2.2.2.2.2.2.2.2.2.1.mono hle, h.2.2.2.2.2.2.2.2.2.2.1.mono hle,
   Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2.2.2.2.1 hle,
   Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2.2.2.2.2.1 hle,
   Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hle,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hle, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hle,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hle,
   Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hle⟩

def ActionW.val (V : Nat → Word) (a : ActionW) : ActionVal where
  nameKey := a.nameKey.val V
  mode := V a.mode.id
  ownerPin := a.ownerPin.v V
  ctDig := a.ctDig.v V
  blobDig := a.blobDig.v V
  leaseExp := V a.leaseExp.id
  feeNf := a.feeNf.v V
  payDig := a.payDig.v V
  enqSlot := V a.enqSlot.id
  lo := a.lo.val V
  hi := a.hi.val V
  gapIdx := V a.gapIdx.id
  oldMode := V a.oldMode.id
  oldSeq := V a.oldSeq.id
  oldOwnerPin := a.oldOwnerPin.v V
  oldCtDig := a.oldCtDig.v V
  oldBlobDig := a.oldBlobDig.v V
  oldLeaseExp := V a.oldLeaseExp.id

/-- Read `ActionW` from `60` consecutive wires starting at `off`. -/
def actionAt (f : Nat → Wire) (off : Nat) : ActionW where
  nameKey := nodeAt f off
  mode := f (off + 7)
  ownerPin := dwFrom f (off + 8)
  ctDig := dwFrom f (off + 12)
  blobDig := dwFrom f (off + 16)
  leaseExp := f (off + 20)
  feeNf := dwFrom f (off + 21)
  payDig := dwFrom f (off + 25)
  enqSlot := f (off + 29)
  lo := nodeAt f (off + 30)
  hi := nodeAt f (off + 37)
  gapIdx := f (off + 44)
  oldMode := f (off + 45)
  oldSeq := f (off + 46)
  oldOwnerPin := dwFrom f (off + 47)
  oldCtDig := dwFrom f (off + 51)
  oldBlobDig := dwFrom f (off + 55)
  oldLeaseExp := f (off + 59)

/-- Queue opening & next-front witness (`40` words). -/
structure QueueVal where
  qRoot0 : D50
  qHead : Word
  qTail : Word
  qOldest : Word
  nextEnqSlot : Word
  nextNameKey : D50
  nextMode : Word
  nextFeeNf : Dg
  nextOwnerPin : Dg
  nextCtDig : Dg
  nextBlobDig : Dg
  nextLeaseExp : Word
  nextPayDig : Dg

structure QueueW where
  qRoot0 : Node
  qHead : Wire
  qTail : Wire
  qOldest : Wire
  nextEnqSlot : Wire
  nextNameKey : Node
  nextMode : Wire
  nextFeeNf : DW
  nextOwnerPin : DW
  nextCtDig : DW
  nextBlobDig : DW
  nextLeaseExp : Wire
  nextPayDig : DW

def QueueW.Lt (q : QueueW) (n : Nat) : Prop :=
  q.qRoot0.Lt n ∧ q.qHead.id < n ∧ q.qTail.id < n ∧ q.qOldest.id < n ∧
  q.nextEnqSlot.id < n ∧ q.nextNameKey.Lt n ∧ q.nextMode.id < n ∧ q.nextFeeNf.Lt n ∧
  q.nextOwnerPin.Lt n ∧ q.nextCtDig.Lt n ∧ q.nextBlobDig.Lt n ∧
  q.nextLeaseExp.id < n ∧ q.nextPayDig.Lt n

theorem QueueW.Lt.mono {q : QueueW} {x y : Nat} (h : q.Lt x) (hle : x ≤ y) : q.Lt y :=
  ⟨h.1.mono hle, Nat.lt_of_lt_of_le h.2.1 hle, Nat.lt_of_lt_of_le h.2.2.1 hle,
   Nat.lt_of_lt_of_le h.2.2.2.1 hle, Nat.lt_of_lt_of_le h.2.2.2.2.1 hle,
   h.2.2.2.2.2.1.mono hle, Nat.lt_of_lt_of_le h.2.2.2.2.2.2.1 hle,
   h.2.2.2.2.2.2.2.1.mono hle, h.2.2.2.2.2.2.2.2.1.mono hle,
   h.2.2.2.2.2.2.2.2.2.1.mono hle, h.2.2.2.2.2.2.2.2.2.2.1.mono hle,
   Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2.2.2.2.1 hle,
   h.2.2.2.2.2.2.2.2.2.2.2.2.mono hle⟩

def QueueW.val (V : Nat → Word) (q : QueueW) : QueueVal where
  qRoot0 := q.qRoot0.val V
  qHead := V q.qHead.id
  qTail := V q.qTail.id
  qOldest := V q.qOldest.id
  nextEnqSlot := V q.nextEnqSlot.id
  nextNameKey := q.nextNameKey.val V
  nextMode := V q.nextMode.id
  nextFeeNf := q.nextFeeNf.v V
  nextOwnerPin := q.nextOwnerPin.v V
  nextCtDig := q.nextCtDig.v V
  nextBlobDig := q.nextBlobDig.v V
  nextLeaseExp := V q.nextLeaseExp.id
  nextPayDig := q.nextPayDig.v V

/-- Read `QueueW` from `40` consecutive wires starting at `off`. -/
def queueAt (f : Nat → Wire) (off : Nat) : QueueW where
  qRoot0 := nodeAt f off
  qHead := f (off + 7)
  qTail := f (off + 8)
  qOldest := f (off + 9)
  nextEnqSlot := f (off + 10)
  nextNameKey := nodeAt f (off + 11)
  nextMode := f (off + 18)
  nextFeeNf := dwFrom f (off + 19)
  nextOwnerPin := dwFrom f (off + 23)
  nextCtDig := dwFrom f (off + 27)
  nextBlobDig := dwFrom f (off + 31)
  nextLeaseExp := f (off + 35)
  nextPayDig := dwFrom f (off + 36)

/-! ## Queue & Receipts Transition Verifier (E2 / E3 / E4) -/

/-- Pure predicate proved by `checkQueueAndReceiptsM`. -/
structure QueueReceiptsOk (P : Permutation) (w : Nat → Word)
    (sf0 sf1 : StateFields) (a : ActionVal) (q : QueueVal)
    (qPath qNextPath : List D50) : Prop where
  qPathLen : qPath.length = dirDepth
  qNextPathLen : qNextPath.length = dirDepth
  canQPath : ∀ s ∈ qPath, Canonical s
  canQNextPath : ∀ s ∈ qNextPath, Canonical s
  onEnqueue : w 0 = 1#64 →
    let forceLeaf := hashForceLeaf P (w 1) a.nameKey a.mode a.feeNf a.ownerPin a.ctDig a.blobDig a.leaseExp a.payDig
    (sf0.queueHead = d50Zero →
      q.qHead = 0#64 ∧ q.qTail = 0#64 ∧ q.qRoot0 = emptyTree P dirDepth d50Zero ∧
      sf1.queueHead = hashQueueHead P (path P qPath q.qTail forceLeaf) q.qHead (q.qTail + 1#64) (w 1)) ∧
    (sf0.queueHead ≠ d50Zero →
      sf0.queueHead = hashQueueHead P q.qRoot0 q.qHead q.qTail q.qOldest ∧
      q.qHead.toNat < q.qTail.toNat ∧
      sf1.queueHead = hashQueueHead P (path P qPath q.qTail forceLeaf) q.qHead (q.qTail + 1#64) q.qOldest) ∧
    q.qTail.toNat < 2 ^ dirDepth ∧
    path P qPath q.qTail d50Zero = q.qRoot0 ∧
    sf1.receiptsRoot = sf0.receiptsRoot
  onDrain : w 0 = 2#64 →
    let forceLeaf := hashForceLeaf P a.enqSlot a.nameKey a.mode a.feeNf a.ownerPin a.ctDig a.blobDig a.leaseExp a.payDig
    let qRoot1 := path P qPath q.qHead d50Zero
    let nextLeaf := hashForceLeaf P q.nextEnqSlot q.nextNameKey q.nextMode q.nextFeeNf
      q.nextOwnerPin q.nextCtDig q.nextBlobDig q.nextLeaseExp q.nextPayDig
    sf0.queueHead ≠ d50Zero ∧
    sf0.queueHead = hashQueueHead P q.qRoot0 q.qHead q.qTail q.qOldest ∧
    q.qHead.toNat < q.qTail.toNat ∧
    a.enqSlot = q.qOldest ∧ w 13 = a.enqSlot ∧
    q.qHead.toNat < 2 ^ dirDepth ∧
    path P qPath q.qHead forceLeaf = q.qRoot0 ∧
    (q.qHead + 1#64 = q.qTail → qRoot1 = emptyTree P dirDepth d50Zero ∧ sf1.queueHead = d50Zero) ∧
    (q.qHead + 1#64 ≠ q.qTail →
      (q.qHead + 1#64).toNat < 2 ^ dirDepth ∧
      path P qNextPath (q.qHead + 1#64) nextLeaf = qRoot1 ∧
      sf1.queueHead = hashQueueHead P qRoot1 (q.qHead + 1#64) q.qTail q.nextEnqSlot) ∧
    (w 12 = 0#64 → sf1.receiptsRoot = sf0.receiptsRoot) ∧
    (w 12 ≠ 0#64 → sf1.receiptsRoot = hashReceipt P sf0.receiptsRoot a.enqSlot (w 1) a.nameKey a.feeNf (w 12 - 1#64))
  onTick : w 0 = 4#64 →
    sf1.queueHead = sf0.queueHead ∧
    sf1.receiptsRoot = sf0.receiptsRoot ∧
    (sf0.queueHead = d50Zero → w 13 = 0xffffffffffffffff#64) ∧
    (sf0.queueHead ≠ d50Zero →
      sf0.queueHead = hashQueueHead P q.qRoot0 q.qHead q.qTail q.qOldest ∧
      q.qHead.toNat < q.qTail.toNat ∧
      w 13 = satAdd64 q.qOldest (sf0.window - 1#64))
  onRegOrUpd : (w 0 = 0#64 ∨ w 0 = 3#64) →
    sf1.queueHead = sf0.queueHead ∧ sf1.receiptsRoot = sf0.receiptsRoot

/-- Constant-shape verifier for `queueHead`, `queue_tree`, `AdvanceClock` deadline `w[13]`,
and `receiptsRoot` across all 5 opcodes. -/
def checkQueueAndReceiptsM (isReg isEnq isDrain isUpd isTick isRefuse : W .mask)
    (e : Nat → Wire) (sf0 sf1 : StateFieldsW) (a : ActionW) (q : QueueW)
    (qPath qNextPath : List Node) (zero one : Wire) : SemM Unit := do
  let zNode ← zeroNodeM
  let empty32 ← emptyTreeM dirDepth zNode
  let q0Empty ← eqNodeMaskM sf0.queueHead zNode
  let q0NonEmpty ← ~w q0Empty
  let qHeadHash0 ← hashQueueHeadM q.qRoot0 q.qHead q.qTail q.qOldest zero
  let forceSlot ← muxW isEnq (e 1) a.enqSlot
  let forceLeaf ← hashForceLeafM forceSlot a.nameKey a.mode a.feeNf a.ownerPin a.ctDig a.blobDig a.leaseExp a.payDig zero
  let nextLeaf ← hashForceLeafM q.nextEnqSlot q.nextNameKey q.nextMode q.nextFeeNf
    q.nextOwnerPin q.nextCtDig q.nextBlobDig q.nextLeaseExp q.nextPayDig zero
  let qIdx ← muxW isEnq q.qTail q.qHead
  let qOldLeaf ← selectM isEnq zNode forceLeaf
  let qNewLeaf ← selectM isEnq forceLeaf zNode
  let qOldRoot ← pathM qPath qIdx qOldLeaf
  let qNewRoot ← pathM qPath qIdx qNewLeaf
  let qHead1 ← addW q.qHead one
  let qTail1 ← addW q.qTail one
  let qNextRoot ← pathM qNextPath qHead1 nextLeaf
  -- `EnqueueForced`:
  let enqWasEmpty ← andW isEnq q0Empty
  let enqWasNonEmpty ← andW isEnq q0NonEmpty
  requireEqWhenM enqWasEmpty q.qHead zero
  requireEqWhenM enqWasEmpty q.qTail zero
  sameNodeWhenM enqWasEmpty q.qRoot0 empty32
  sameNodeWhenM enqWasNonEmpty sf0.queueHead qHeadHash0
  requireLtWhenM enqWasNonEmpty q.qHead q.qTail
  sameNodeWhenM isEnq qOldRoot q.qRoot0
  let enqOldest' ← muxW q0Empty (e 1) q.qOldest
  let enqHead1 ← hashQueueHeadM qNewRoot q.qHead qTail1 enqOldest' zero
  sameNodeWhenM isEnq sf1.queueHead enqHead1
  -- `DrainForced`:
  requireWhenM isDrain q0NonEmpty
  sameNodeWhenM isDrain sf0.queueHead qHeadHash0
  requireLtWhenM isDrain q.qHead q.qTail
  requireEqWhenM isDrain a.enqSlot q.qOldest
  requireEqWhenM isDrain (e 13) a.enqSlot
  sameNodeWhenM isDrain qOldRoot q.qRoot0
  let drainBecomesEmpty ← eqW qHead1 q.qTail
  let drainEmpty ← andW isDrain drainBecomesEmpty
  let drainMore ← andW isDrain (← ~w drainBecomesEmpty)
  sameNodeWhenM drainEmpty qNewRoot empty32
  sameNodeWhenM drainEmpty sf1.queueHead zNode
  sameNodeWhenM drainMore qNextRoot qNewRoot
  let drainHead1 ← hashQueueHeadM qNewRoot qHead1 q.qTail q.nextEnqSlot zero
  sameNodeWhenM drainMore sf1.queueHead drainHead1
  -- `AdvanceClock`:
  sameNodeWhenM isTick sf1.queueHead sf0.queueHead
  let tickEmpty ← andW isTick q0Empty
  let tickNonEmpty ← andW isTick q0NonEmpty
  requireEqWhenM tickEmpty (e 13) (← constW 0xffffffffffffffff#64)
  sameNodeWhenM tickNonEmpty sf0.queueHead qHeadHash0
  requireLtWhenM tickNonEmpty q.qHead q.qTail
  let deadline ← satAddM q.qOldest (← subW sf0.window one)
  requireEqWhenM tickNonEmpty (e 13) deadline
  -- `Register` / `Update`:
  let isRegOrUpd ← orW isReg isUpd
  sameNodeWhenM isRegOrUpd sf1.queueHead sf0.queueHead
  -- `receiptsRoot`:
  let reasonByte ← subW (e 12) one
  let refReason ← muxW isRefuse reasonByte zero
  let nextReceipt ← hashReceiptM sf0.receiptsRoot a.enqSlot (e 1) a.nameKey a.feeNf refReason zero
  sameNodeWhenM isRefuse sf1.receiptsRoot nextReceipt
  sameNodeWhenM (← ~w isRefuse) sf1.receiptsRoot sf0.receiptsRoot

set_option maxHeartbeats 1600000 in
theorem checkQueueAndReceiptsM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {isReg isEnq isDrain isUpd isTick isRefuse : W .mask}
    (hisR : isReg.id < n) (hisE : isEnq.id < n) (hisD : isDrain.id < n)
    (hisU : isUpd.id < n) (hisT : isTick.id < n) (hisRef : isRefuse.id < n)
    {e : Nat → Wire} (he : ∀ i, (e i).id < n)
    (hRegB : (V isReg.id).getLsbD 0 = decide (V (e 0).id = 0#64))
    (hEnqB : (V isEnq.id).getLsbD 0 = decide (V (e 0).id = 1#64))
    (hDrainB : (V isDrain.id).getLsbD 0 = decide (V (e 0).id = 2#64))
    (hUpdB : (V isUpd.id).getLsbD 0 = decide (V (e 0).id = 3#64))
    (hTickB : (V isTick.id).getLsbD 0 = decide (V (e 0).id = 4#64))
    (hRefB : (V isRefuse.id).getLsbD 0 = true ↔ V (e 0).id = 2#64 ∧ V (e 12).id ≠ 0#64)
    {sf0 sf1 : StateFieldsW} (hsf0 : sf0.Lt n) (hsf1 : sf1.Lt n)
    {a : ActionW} (ha : a.Lt n) {q : QueueW} (hq : q.Lt n)
    {qPath qNextPath : List Node}
    (hqLen : qPath.length = dirDepth) (hqnLen : qNextPath.length = dirDepth)
    (hqP : ∀ u ∈ qPath, u.Lt n) (hqnP : ∀ u ∈ qNextPath, u.Lt n)
    {zero one : Wire} (hz : zero.id < n) (ho : one.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64)
    {f0 f1 : StateFields}
    (hf0q : sf0.queueHead.val V = f0.queueHead) (hf0r : sf0.receiptsRoot.val V = f0.receiptsRoot)
    (hf0w : V sf0.window.id = f0.window)
    (hf1q : sf1.queueHead.val V = f1.queueHead) (hf1r : sf1.receiptsRoot.val V = f1.receiptsRoot) :
    SemBWP mem sponge C V g true n es
      (checkQueueAndReceiptsM isReg isEnq isDrain isUpd isTick isRefuse e sf0 sf1 a q qPath qNextPath zero one)
      (fun _ m _ => n ≤ m ∧
        QueueReceiptsOk P (fun i => V (e i).id) f0 f1 (a.val V) (q.val V)
          (qPath.map (Node.val V)) (qNextPath.map (Node.val V))) := by
  have he1 := he 1; have he12 := he 12; have he13 := he 13
  have hwin0 := hsf0.2.2.2.2.2.2
  have hqHd := hq.2.1; have hqTl := hq.2.2.1; have hqOld := hq.2.2.2.1
  have hqNEnq := hq.2.2.2.2.1; have hqNMod := hq.2.2.2.2.2.2.1; have hqNLse := hq.2.2.2.2.2.2.2.2.2.2.2.1
  have haMod := ha.2.1; have haLse := ha.2.2.2.2.2.1; have haEnq := ha.2.2.2.2.2.2.2.2.1
  unfold checkQueueAndReceiptsM
  refine zeroNodeM_bwp.step ?_; intro zNode _ _ _ ⟨_, bzN, ezN⟩
  refine (emptyTreeM_bwp hp dirDepth bzN).step ?_; intro empty32 _ _ _ ⟨_, bemp, eemp⟩
  refine (eqNodeMaskM_bwp (hsf0.2.2.1.mono (by omega)) (bzN.mono (by omega))).step ?_
  intro q0Empty _ _ _ ⟨_, bq0E, eq0E⟩
  bstep q0NonEmpty hq0NE
  refine (hashQueueHeadM_bwp hp hPlen (hq.1.mono (by omega)) (by omega) (by omega) (by omega) (by omega) e0).step ?_
  intro qHeadHash0 _ _ _ ⟨_, bqHH0, eqHH0, _⟩
  bstep forceSlot hfs
  refine (hashForceLeafM_bwp hp hPlen (by omega) (ha.1.mono (by omega)) (by omega)
    (ha.2.2.2.2.2.2.1.mono (by omega)) (ha.2.2.1.mono (by omega)) (ha.2.2.2.1.mono (by omega))
    (ha.2.2.2.2.1.mono (by omega)) (by omega) (ha.2.2.2.2.2.2.2.1.mono (by omega)) (by omega) e0).step ?_
  intro forceLeaf _ _ _ ⟨_, bfl, efl, _⟩
  refine (hashForceLeafM_bwp hp hPlen (by omega) (hq.2.2.2.2.2.1.mono (by omega)) (by omega)
    (hq.2.2.2.2.2.2.2.1.mono (by omega)) (hq.2.2.2.2.2.2.2.2.1.mono (by omega))
    (hq.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (hq.2.2.2.2.2.2.2.2.2.2.1.mono (by omega))
    (by omega) (hq.2.2.2.2.2.2.2.2.2.2.2.2.mono (by omega)) (by omega) e0).step ?_
  intro nextLeaf _ _ _ ⟨_, bnl, enl, _⟩
  bstep qIdx hqIdx
  refine (selectM_bwp (by omega) (bzN.mono (by omega)) (bfl.mono (by omega))).step ?_
  intro qOldLeaf _ _ _ ⟨_, bqOL, eqOL⟩
  refine (selectM_bwp (by omega) (bfl.mono (by omega)) (bzN.mono (by omega))).step ?_
  intro qNewLeaf _ _ _ ⟨_, bqNL, eqNL⟩
  refine (pathM_bwp hp qPath (by omega) (bqOL.mono (by omega)) (fun u hu => (hqP u hu).mono (by omega))).step ?_
  intro qOldRoot _ _ _ ⟨_, bqOR, hqIdxLt, hcanQP, eqOR⟩
  refine (pathM_bwp hp qPath (by omega) (bqNL.mono (by omega)) (fun u hu => (hqP u hu).mono (by omega))).step ?_
  intro qNewRoot _ _ _ ⟨_, bqNR, _, _, eqNR⟩
  bstep qHead1 hqH1
  bstep qTail1 hqT1
  refine (pathM_bwp hp qNextPath (by omega) (bnl.mono (by omega)) (fun u hu => (hqnP u hu).mono (by omega))).step ?_
  intro qNextRoot _ _ _ ⟨_, bqNxR, hqH1Lt, hcanQNP, eqNxR⟩
  -- `EnqueueForced`
  bstep enqWasEmpty heWE; bstep enqWasNonEmpty heWNE
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hE1⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hE2⟩
  refine (sameNodeWhenM_bwp (by omega) (hq.1.mono (by omega)) (bemp.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hE3⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf0.2.2.1.mono (by omega)) (bqHH0.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hE4⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hE5⟩
  refine (sameNodeWhenM_bwp (by omega) (bqOR.mono (by omega)) (hq.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hE6⟩
  bstep enqOldest' heO'
  refine (hashQueueHeadM_bwp hp hPlen (bqNR.mono (by omega)) (by omega) (by omega) (by omega) (by omega) e0).step ?_
  intro enqHead1 _ _ _ ⟨_, beH1, eeH1, _⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.1.mono (by omega)) beH1).step ?_; intro _ _ _ _ ⟨_, hE7⟩
  -- `DrainForced`
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hD1⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf0.2.2.1.mono (by omega)) (bqHH0.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hD2⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hD3⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hD4⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hD5⟩
  refine (sameNodeWhenM_bwp (by omega) (bqOR.mono (by omega)) (hq.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hD6⟩
  bstep drainBecomesEmpty hdBE; bstep drainEmpty hdE; bstep notDBE hndBE; bstep drainMore hdM
  refine (sameNodeWhenM_bwp (by omega) (bqNR.mono (by omega)) (bemp.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hD7⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.1.mono (by omega)) (bzN.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hD8⟩
  refine (sameNodeWhenM_bwp (by omega) (bqNxR.mono (by omega)) (bqNR.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hD9⟩
  refine (hashQueueHeadM_bwp hp hPlen (bqNR.mono (by omega)) (by omega) (by omega) (by omega) (by omega) e0).step ?_
  intro drainHead1 _ _ _ ⟨_, bdH1, edH1, _⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.1.mono (by omega)) bdH1).step ?_; intro _ _ _ _ ⟨_, hD10⟩
  -- `AdvanceClock`
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.1.mono (by omega)) (hsf0.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hT1⟩
  bstep tickEmpty htE; bstep tickNonEmpty htNE; bstep maxW hmaxW
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hT2⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf0.2.2.1.mono (by omega)) (bqHH0.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hT3⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hT4⟩
  bstep winM1 hwinM1
  refine (satAddM_bwp (by omega) (by omega)).step ?_; intro deadline _ _ _ ⟨_, bdl, hdl⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) bdl).step ?_; intro _ _ _ _ ⟨_, hT5⟩
  -- `Register` / `Update`
  bstep isRegOrUpd hRU
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.1.mono (by omega)) (hsf0.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hRU1⟩
  -- `receiptsRoot`
  bstep reasonByte hrb; bstep refReason hrr
  refine (hashReceiptM_bwp hp hPlen (hsf0.2.2.2.2.2.1.mono (by omega)) (by omega) (by omega)
    (ha.1.mono (by omega)) (ha.2.2.2.2.2.2.1.mono (by omega)) (by omega) (by omega) e0).step ?_
  intro nextReceipt _ _ _ ⟨_, bnr, enr, _⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.2.2.2.1.mono (by omega)) bnr).step ?_; intro _ _ _ _ ⟨_, hRc1⟩
  bstep notRef hnRef
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.2.2.2.2.1.mono (by omega)) (hsf0.2.2.2.2.2.1.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, hRc2⟩
  refine ⟨by omega, {
    qPathLen := by simp [hqLen]
    qNextPathLen := by simp [hqnLen]
    canQPath := fun s hs => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs; exact hcanQP u hu
    canQNextPath := fun s hs => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs; exact hcanQNP u hu
    onEnqueue := fun hop => by
      have hE : (V isEnq.id).getLsbD 0 = true := by rw [hEnqB]; exact decide_eq_true hop
      have hRefF : (V isRefuse.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
        have := (hRefB.mp h).1; rw [hop] at this; cases this
      have hnRefT : (V notRef.id).getLsbD 0 = true := by rw [hnRef, BitVec.getLsbD_not, hRefF]; rfl
      have hfsE : V forceSlot.id = V (e 1).id := by rw [hfs, hE]; rfl
      have hidxE : V qIdx.id = V q.qTail.id := by rw [hqIdx, hE]; rfl
      have holE : qOldLeaf.val V = d50Zero := by rw [eqOL, hE, ezN]; rfl
      have hnlE : qNewLeaf.val V = forceLeaf.val V := by rw [eqNL, hE]; rfl
      have hEmptyIff : (V q0Empty.id).getLsbD 0 = true ↔ f0.queueHead = d50Zero := by
        rw [eq0E, hf0q, ezN]
      refine ⟨fun h0 => ?_, fun hne => ?_, ?_, ?_, ?_⟩
      · have hq0T : (V q0Empty.id).getLsbD 0 = true := hEmptyIff.mpr h0
        have heWET : (V enqWasEmpty.id).getLsbD 0 = true := by rw [heWE, BitVec.getLsbD_and, hE, hq0T]; rfl
        have hO' : V enqOldest'.id = V (e 1).id := by rw [heO', hq0T]; rfl
        exact ⟨(hE1 heWET).trans e0, (hE2 heWET).trans e0, (hE3 heWET).trans (by rw [eemp, ezN]),
          by simpa [hf1q, eeH1, eqNR, hidxE, hnlE, efl, hfsE, hqT1, e1, hO', QueueW.val, ActionW.val] using hE7 hE⟩
      · have hq0F : (V q0Empty.id).getLsbD 0 = false := Bool.eq_false_iff.mpr (fun h => hne (hEmptyIff.mp h))
        have hq0NT : (V q0NonEmpty.id).getLsbD 0 = true := by rw [hq0NE, BitVec.getLsbD_not, hq0F]; rfl
        have heWNET : (V enqWasNonEmpty.id).getLsbD 0 = true := by rw [heWNE, BitVec.getLsbD_and, hE, hq0NT]; rfl
        have hO' : V enqOldest'.id = V q.qOldest.id := by rw [heO', hq0F]; rfl
        exact ⟨by simpa [hf0q, eqHH0, QueueW.val] using hE4 heWNET, hE5 heWNET,
          by simpa [hf1q, eeH1, eqNR, hidxE, hnlE, efl, hfsE, hqT1, e1, hO', QueueW.val, ActionW.val] using hE7 hE⟩
      · simpa [hqLen, hidxE, QueueW.val] using hqIdxLt
      · simpa [eqOR, hidxE, holE, QueueW.val] using hE6 hE
      · simpa [hf1r, hf0r] using hRc2 hnRefT
    onDrain := fun hop => by
      have hD : (V isDrain.id).getLsbD 0 = true := by rw [hDrainB]; exact decide_eq_true hop
      have hEF : (V isEnq.id).getLsbD 0 = false := by rw [hEnqB, hop]; decide
      have hfsD : V forceSlot.id = V a.enqSlot.id := by rw [hfs, hEF]; rfl
      have hidxD : V qIdx.id = V q.qHead.id := by rw [hqIdx, hEF]; rfl
      have holD : qOldLeaf.val V = forceLeaf.val V := by rw [eqOL, hEF]; rfl
      have hnlD : qNewLeaf.val V = d50Zero := by rw [eqNL, hEF, ezN]; rfl
      have hq0NT := hD1 hD
      have hq0NE : f0.queueHead ≠ d50Zero := by
        intro h0
        have ht : (V q0Empty.id).getLsbD 0 = true := by rw [eq0E, hf0q, ezN]; exact h0
        rw [hq0NE, BitVec.getLsbD_not, ht] at hq0NT; cases hq0NT
      have hBEIff : (V drainBecomesEmpty.id).getLsbD 0 = true ↔ V q.qHead.id + 1#64 = V q.qTail.id := by
        rw [hdBE, maskOf_getLsbD_zero, hqH1, e1, decide_eq_true_iff]
      refine ⟨hq0NE, by simpa [hf0q, eqHH0, QueueW.val] using hD2 hD, hD3 hD, hD4 hD, hD5 hD,
        by simpa [hqLen, hidxD, QueueW.val] using hqIdxLt,
        by simpa [eqOR, hidxD, holD, efl, hfsD, QueueW.val, ActionW.val] using hD6 hD,
        fun hempty => ?_, fun hmore => ?_, fun hr0 => ?_, fun hrnz => ?_⟩
      · have hET : (V drainEmpty.id).getLsbD 0 = true := by rw [hdE, BitVec.getLsbD_and, hD, hBEIff.mpr hempty]; rfl
        exact ⟨by simpa [eqNR, hidxD, hnlD, eemp, ezN, QueueW.val] using hD7 hET, by simpa [hf1q, ezN] using hD8 hET⟩
      · have hBF : (V drainBecomesEmpty.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hmore (hBEIff.mp h)
        have hMT : (V drainMore.id).getLsbD 0 = true := by rw [hdM, BitVec.getLsbD_and, hD, hndBE, BitVec.getLsbD_not, hBF]; rfl
        exact ⟨by simpa [hqnLen, hqH1, e1, QueueW.val] using hqH1Lt,
          by simpa [eqNxR, eqNR, hidxD, hnlD, hqH1, e1, enl, QueueW.val] using hD9 hMT,
          by simpa [hf1q, edH1, eqNR, hidxD, hnlD, hqH1, e1, QueueW.val] using hD10 hMT⟩
      · have hRefF : (V isRefuse.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => (hRefB.mp h).2 hr0
        have hnRefT : (V notRef.id).getLsbD 0 = true := by rw [hnRef, BitVec.getLsbD_not, hRefF]; rfl
        simpa [hf1r, hf0r] using hRc2 hnRefT
      · have hRefT : (V isRefuse.id).getLsbD 0 = true := hRefB.mpr ⟨hop, hrnz⟩
        have hrrV : V refReason.id = V (e 12).id - 1#64 := by rw [hrr, hRefT, hrb, e1]; rfl
        simpa [hf1r, enr, hf0r, hrrV, ActionW.val] using hRc1 hRefT
    onTick := fun hop => by
      have hT : (V isTick.id).getLsbD 0 = true := by rw [hTickB]; exact decide_eq_true hop
      have hRefF : (V isRefuse.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
        have := (hRefB.mp h).1; rw [hop] at this; cases this
      have hnRefT : (V notRef.id).getLsbD 0 = true := by rw [hnRef, BitVec.getLsbD_not, hRefF]; rfl
      have hEmptyIff : (V q0Empty.id).getLsbD 0 = true ↔ f0.queueHead = d50Zero := by
        rw [eq0E, hf0q, ezN]
      refine ⟨by simpa [hf1q, hf0q] using hT1 hT, by simpa [hf1r, hf0r] using hRc2 hnRefT, fun h0 => ?_, fun hne => ?_⟩
      · have htET : (V tickEmpty.id).getLsbD 0 = true := by rw [htE, BitVec.getLsbD_and, hT, hEmptyIff.mpr h0]; rfl
        exact (hT2 htET).trans hmaxW
      · have hq0F : (V q0Empty.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hne (hEmptyIff.mp h)
        have htNET : (V tickNonEmpty.id).getLsbD 0 = true := by
          rw [htNE, BitVec.getLsbD_and, hT, hq0NE, BitVec.getLsbD_not, hq0F]; rfl
        exact ⟨by simpa [hf0q, eqHH0, QueueW.val] using hT3 htNET, hT4 htNET,
          by simpa [hdl, hwinM1, hf0w, e1, QueueW.val] using hT5 htNET⟩
    onRegOrUpd := fun hru => by
      have hRUT : (V isRegOrUpd.id).getLsbD 0 = true := by
        rw [hRU, BitVec.getLsbD_or, hRegB, hUpdB]
        rcases hru with h0 | h3
        · simp [h0]
        · simp [h3]
      have hRefF : (V isRefuse.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
        have h2 := (hRefB.mp h).1
        rcases hru with h0 | h3
        · rw [h2] at h0; cases h0
        · rw [h2] at h3; cases h3
      have hnRefT : (V notRef.id).getLsbD 0 = true := by rw [hnRef, BitVec.getLsbD_not, hRefF]; rfl
      exact ⟨by simpa [hf1q, hf0q] using hRU1 hRUT, by simpa [hf1r, hf0r] using hRc2 hnRefT⟩ }⟩

/-! ## Pinned Lease Policy & Atomic StepBook Payment Coupling (F3 / F6) -/

/-- Pinned global-handle lease policy committed inside `dirAuthority`. -/
structure LeaseCfgVal where
  treasury : Dg
  leasePrice : Word
  maxTerm : Word
  graceSlots : Word

structure LeaseCfgW where
  treasury : DW
  leasePrice : Wire
  maxTerm : Wire
  graceSlots : Wire

def LeaseCfgW.Lt (c : LeaseCfgW) (n : Nat) : Prop :=
  c.treasury.Lt n ∧ c.leasePrice.id < n ∧ c.maxTerm.id < n ∧ c.graceSlots.id < n

theorem LeaseCfgW.Lt.mono {c : LeaseCfgW} {x y : Nat} (h : c.Lt x) (hle : x ≤ y) : c.Lt y :=
  ⟨h.1.mono hle, Nat.lt_of_lt_of_le h.2.1 hle, Nat.lt_of_lt_of_le h.2.2.1 hle, Nat.lt_of_lt_of_le h.2.2.2 hle⟩

def LeaseCfgW.val (V : Nat → Word) (c : LeaseCfgW) : LeaseCfgVal :=
  ⟨c.treasury.v V, V c.leasePrice.id, V c.maxTerm.id, V c.graceSlots.id⟩

/-- Atomic 2-leg + 1-exit StepBook lease payment binding (`tx` and `dirKey` come from `boundRoot`). -/
structure PayVal where
  tx : Dg
  dirKey : Dg
  payerKey : Dg
  paySaltSeed : Dg

structure PayW where
  tx : DW
  dirKey : DW
  payerKey : DW
  paySaltSeed : DW

def PayW.Lt (p : PayW) (n : Nat) : Prop :=
  p.tx.Lt n ∧ p.dirKey.Lt n ∧ p.payerKey.Lt n ∧ p.paySaltSeed.Lt n

theorem PayW.Lt.mono {p : PayW} {x y : Nat} (h : p.Lt x) (hle : x ≤ y) : p.Lt y :=
  ⟨h.1.mono hle, h.2.1.mono hle, h.2.2.1.mono hle, h.2.2.2.mono hle⟩

def PayW.val (V : Nat → Word) (p : PayW) : PayVal :=
  ⟨p.tx.v V, p.dirKey.v V, p.payerKey.v V, p.paySaltSeed.v V⟩

/-- Single L1 lamport exit obligation `owed(&[Crossing::value(treasury, leasePrice)])`. -/
def leaseExitOwed (H : Comp) (treasury : Dg) (leasePrice : Word) : Dg :=
  H treasury (H Dg.zero (H ⟨8#64, leasePrice, 0#64, 0#64⟩ Dg.zero))

/-- Exact `StepBook` transaction digest for 2 legs `[payerKey, dirKey]` and 1 L1 exit
`Crossing::value(treasury, leasePrice)` with salt `H (commitD50 H stmt) paySaltSeed`. -/
def leasePaidTx (H : Comp) (stmt : D50) (cfg : LeaseCfgVal) (pay : PayVal) : Dg :=
  let exitOwed := leaseExitOwed H cfg.treasury cfg.leasePrice
  let paySalt := H (commitD50 H stmt) pay.paySaltSeed
  H (H (H Dg.zero (H paySalt exitOwed)) pay.payerKey) pay.dirKey

/-- Predicate proved when a mode-2 action requires a pinned L1 lease payment. -/
def LeasePaymentOk (H : Comp) (stmt : D50) (cfg : LeaseCfgVal) (pay : PayVal) : Prop :=
  0 < cfg.leasePrice.toNat ∧
  cfg.leasePrice.toNat < (0x4000000000000000#64 : Word).toNat ∧
  0 < cfg.maxTerm.toNat ∧
  cfg.treasury ≠ Dg.zero ∧
  pay.payerKey ≠ pay.dirKey ∧
  pay.tx = leasePaidTx H stmt cfg pay

/-- True when the existing record at `nameKey` is a global handle strictly past its
post-expiry grace window (`satAdd64 oldLeaseExp graceSlots < clock`) and the incoming
action is also `GlobalHandle` (`mode = 2`). -/
def LapsedGlobalPair (graceSlots clock : Word) (a : ActionVal) : Prop :=
  a.oldMode = 2#64 ∧ a.mode = 2#64 ∧ (satAdd64 a.oldLeaseExp graceSlots).toNat < clock.toNat

/-- Verify `LeasePaymentOk` under `needsPay` (pure sponge no-op when `needsPay = false`). -/
def checkLeasePayM (needsPay : W .mask) (stmt : Node) (cfg : LeaseCfgW) (pay : PayW)
    (zero : Wire) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let c8 ← constW 8#64
  let limit ← constW 0x4000000000000000#64
  requireLtWhenM needsPay zero cfg.leasePrice
  requireLtWhenM needsPay cfg.leasePrice limit
  requireLtWhenM needsPay zero cfg.maxTerm
  requireWhenM needsPay (← ~w (← eqD cfg.treasury z))
  requireWhenM needsPay (← ~w (← eqD pay.payerKey pay.dirKey))
  let exit0 ← hashD ⟨c8, cfg.leasePrice, zero, zero⟩ z
  let exit1 ← hashD z exit0
  let exitOwed ← hashD cfg.treasury exit1
  let stmtC ← commitD50M stmt zero
  let paySalt ← hashD stmtC pay.paySaltSeed
  let nm0 ← hashD z (← hashD paySalt exitOwed)
  let nm1 ← hashD nm0 pay.payerKey
  let paidTx ← hashD nm1 pay.dirKey
  sameDWhenM needsPay pay.tx paidTx

theorem checkLeasePayM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge)
    {needsPay : W .mask} (hnp : needsPay.id < n)
    {stmt : Node} (hst : stmt.Lt n) {cfg : LeaseCfgW} (hcfg : cfg.Lt n)
    {pay : PayW} (hpay : pay.Lt n) {zero : Wire} (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (checkLeasePayM needsPay stmt cfg pay zero) (fun _ m _ =>
      n ≤ m ∧ ((V needsPay.id).getLsbD 0 = true →
        LeasePaymentOk H (stmt.val V) (cfg.val V) (pay.val V))) := by
  have hcfgPr := hcfg.2.1; have hcfgMt := hcfg.2.2.1
  unfold checkLeasePayM
  dsimp only
  bstep c8 hc8; bstep limit hlim
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hpPos⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hpLim⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, htPos⟩
  refine (eqD_bwp (hcfg.1.mono (by omega)) ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro eqTr _ _ _ ⟨_, beqTr, heqTr⟩
  bstep neTr hneTr
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTrNz⟩
  refine (eqD_bwp (hpay.2.2.1.mono (by omega)) (hpay.2.1.mono (by omega))).step ?_
  intro eqPk _ _ _ ⟨_, beqPk, heqPk⟩
  bstep nePk hnePk
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hPkNe⟩
  refine (hashD_bwp hs ⟨by dsimp; omega, by dsimp; exact Nat.lt_of_lt_of_le hcfg.2.1 (by omega),
    by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro exit0 _ _ _ ⟨_, bex0, hex0⟩
  refine (hashD_bwp hs ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ bex0).step ?_
  intro exit1 _ _ _ ⟨_, bex1, hex1⟩
  refine (hashD_bwp hs (hcfg.1.mono (by omega)) bex1).step ?_
  intro exitOwed _ _ _ ⟨_, bexO, hexO⟩
  refine (commitD50M_bwp hs (hst.mono (by omega)) (by omega) e0).step ?_
  intro stmtC _ _ _ ⟨_, bstC, estC, _⟩
  refine (hashD_bwp hs bstC (hpay.2.2.2.mono (by omega))).step ?_
  intro paySalt _ _ _ ⟨_, bpS, hpS⟩
  refine (hashD_bwp hs bpS (bexO.mono (by omega))).step ?_
  intro psO _ _ _ ⟨_, bpsO, hpsO⟩
  refine (hashD_bwp hs ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ bpsO).step ?_
  intro nm0 _ _ _ ⟨_, bnm0, hnm0⟩
  refine (hashD_bwp hs bnm0 (hpay.2.2.1.mono (by omega))).step ?_
  intro nm1 _ _ _ ⟨_, bnm1, hnm1⟩
  refine (hashD_bwp hs bnm1 (hpay.2.1.mono (by omega))).step ?_
  intro paidTx _ _ _ ⟨_, bptx, hptx⟩
  refine (sameDWhenM_bwp (by omega) (hpay.1.mono (by omega)) bptx).weaken ?_
  intro _ _ _ _ ⟨_, hTxEq⟩
  refine ⟨by omega, fun hnpT => ?_⟩
  have hzDg : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext e0 e0 e0 e0
  have hTr : cfg.treasury.v V ≠ Dg.zero := by
    intro h0
    have h1 := hTrNz hnpT
    rw [hneTr, BitVec.getLsbD_not, heqTr, hzDg, h0] at h1; simp at h1
  have hPk : pay.payerKey.v V ≠ pay.dirKey.v V := by
    intro h0
    have h1 := hPkNe hnpT
    rw [hnePk, BitVec.getLsbD_not, heqPk, h0] at h1; simp at h1
  have hPaidEq : paidTx.v V = leasePaidTx H (stmt.val V) (cfg.val V) (pay.val V) := by
    unfold leasePaidTx leaseExitOwed
    rw [(hptx rfl).1, (hnm1 rfl).1, (hnm0 rfl).1, (hpsO rfl).1, (hpS rfl).1, estC,
      (hexO rfl).1, (hex1 rfl).1, (hex0 rfl).1, hzDg]
    simp [LeaseCfgW.val, PayW.val, DW.v, hc8, e0]
  exact ⟨by simpa [e0, LeaseCfgW.val] using hpPos hnpT,
    by simpa [hlim, LeaseCfgW.val] using hpLim hnpT,
    by simpa [e0, LeaseCfgW.val] using htPos hnpT,
    hTr, hPk, (hTxEq hnpT).trans hPaidEq⟩

/-! ## Complete Action, Tree, Record, Lease, Statement, and `DRGDIR/EDIT/v1` Verifier -/

/-- A build-time choice. No heap or carry word selects the mode limit. -/
def modeLimit (web : Bool) : Word := if web then 4#64 else 3#64

/-- The tree checks alone do not authorize a registration. The edit receiver must
also check its authorization and, for a web registration, bind the web claim. -/
structure ActionTreesFor (web : Bool) (H : Comp) (Q : Asked) (P : Permutation)
    (home : D50) (cfg : LeaseCfgVal) (pay : PayVal) (w : Nat → Word)
    (sf0 sf1 : StateFields) (m0 m1 : DirectoryMeta)
    (a : ActionVal) (q : QueueVal) (stmt : D50)
    (gapPath freePath recPath qPath qNextPath : List D50) (nfPath : List Dg) : Prop where
  metaMatchesSf0 : m0.gapRoot = sf0.gapRoot ∧ m0.recRoot = sf0.recRoot ∧ m0.nfRoot = sf0.nfRoot ∧
    m0.nextFree = m0.liveCount + 1#64
  metaMatchesSf1 : m1.gapRoot = sf1.gapRoot ∧ m1.recRoot = sf1.recRoot ∧ m1.nfRoot = sf1.nfRoot ∧
    m1.nextFree = m1.liveCount + 1#64
  gapLen : gapPath.length = dirDepth
  freeLen : freePath.length = dirDepth
  recLen : recPath.length = dirDepth
  nfLen : nfPath.length = 256
  canLo : Canonical a.lo
  canHi : Canonical a.hi
  canName : Canonical a.nameKey
  canStmt : Canonical stmt
  canGapPath : ∀ s ∈ gapPath, Canonical s
  canFreePath : ∀ s ∈ freePath, Canonical s
  canRecPath : ∀ s ∈ recPath, Canonical s
  gapIdxBound : a.gapIdx.toNat < 2 ^ dirDepth
  nextFree0Bound : m0.nextFree.toNat < 2 ^ dirDepth
  nextFree1Bound : m1.nextFree.toNat < 2 ^ dirDepth
  validBranch :
    let isAdd := w 0 = 0#64 ∨ (w 0 = 2#64 ∧ w 12 = 0#64)
    let isRefuse := w 0 = 2#64 ∧ w 12 ≠ 0#64
    isAdd ∨ w 0 = 1#64 ∨ isRefuse ∨ w 0 = 3#64 ∨ w 0 = 4#64
  refusalZeroUnlessRefused : ¬ (w 0 = 2#64 ∧ w 12 ≠ 0#64) → w 12 = 0#64
  w11One : w 11 = 1#64
  stmtAndEdit :
    let evCommit : Dg :=
      if w 0 = 3#64 then a.oldOwnerPin
      else if w 0 = 1#64 ∨ w 0 = 2#64 then a.payDig
      else Dg.zero
    (w 0 = 3#64 → stmt = hashUpdate P home a.nameKey (w 10) a.ownerPin a.ctDig a.blobDig a.leaseExp) ∧
    (w 0 = 4#64 → stmt = hashClock P (w 2)) ∧
    ((w 0 = 0#64 ∨ w 0 = 1#64 ∨ w 0 = 2#64) →
      stmt = hashRegister P home sf0.toprfKey a.nameKey a.mode a.ownerPin a.ctDig a.blobDig a.leaseExp a.feeNf) ∧
    (⟨w 16, w 17, w 18, w 19⟩ : Dg) = hashEdit P home (w 0) stmt evCommit
  queueReceipts : QueueReceiptsOk P w sf0 sf1 a q qPath qNextPath
  onRegEnqDrain : (w 0 = 0#64 ∨ w 0 = 1#64 ∨ w 0 = 2#64) →
    w 3 = 1#64 ∧ w 4 = 1#64 ∧ a.mode.toNat < (modeLimit web).toNat ∧
    w 7 = (if a.mode = 2#64 then 1#64 else 0#64) ∧ w 8 = a.leaseExp ∧
    0 < d50ToNat a.nameKey ∧ d50ToNat a.nameKey < d50ToNat d50Max400 ∧
    ((w 0 = 0#64 ∨ w 0 = 1#64) → a.mode = 2#64 →
      (w 1).toNat < a.leaseExp.toNat ∧
      a.leaseExp.toNat ≤ (satAdd64 (w 1) cfg.maxTerm).toNat ∧
      LeasePaymentOk H stmt cfg pay) ∧
    (w 0 = 2#64 → a.mode = 2#64 →
      a.leaseExp.toNat ≤ (satAdd64 a.enqSlot cfg.maxTerm).toNat)
  onFreshAdd : ((w 0 = 0#64 ∨ (w 0 = 2#64 ∧ w 12 = 0#64)) ∧ w 9 = 0#64) →
    let newRec := hashRecLeaf P a.nameKey a.mode 1#64 a.ownerPin a.ctDig a.blobDig a.leaseExp
    d50ToNat a.lo < d50ToNat a.nameKey ∧ d50ToNat a.nameKey < d50ToNat a.hi ∧
    a.gapIdx.toNat < m0.nextFree.toNat ∧
    path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot ∧
    path P freePath m0.nextFree (pair P 26 d50Zero d50Zero) = path P gapPath a.gapIdx (pair P 26 a.lo a.nameKey) ∧
    path P freePath m0.nextFree (pair P 26 a.nameKey a.hi) = sf1.gapRoot ∧
    m1.nextFree = m0.nextFree + 1#64 ∧
    path P recPath m0.nextFree d50Zero = sf0.recRoot ∧
    path P recPath m0.nextFree newRec = sf1.recRoot ∧
    Path H Q nfPath a.feeNf.nat Dg.zero sf0.nfRoot ∧
    Path H Q nfPath a.feeNf.nat spentNfLeaf sf1.nfRoot ∧
    (a.mode = 2#64 → (w 1).toNat < a.leaseExp.toNat) ∧
    w 1 = w 2 ∧ w 5 = 0#64 ∧ w 6 = 0#64 ∧ w 10 = 1#64 ∧ w 15 = w 14 + 1#64
  onReplaceAdd : ((w 0 = 0#64 ∨ (w 0 = 2#64 ∧ w 12 = 0#64)) ∧ w 9 ≠ 0#64) →
    let oldRec := hashRecLeaf P a.nameKey a.oldMode a.oldSeq a.oldOwnerPin a.oldCtDig a.oldBlobDig a.oldLeaseExp
    let newRec := hashRecLeaf P a.nameKey a.mode (w 10) a.ownerPin a.ctDig a.blobDig a.leaseExp
    sf1.gapRoot = sf0.gapRoot ∧ m1.nextFree = m0.nextFree ∧
    0 < a.gapIdx.toNat ∧ a.gapIdx.toNat < m0.nextFree.toNat ∧
    a.lo = a.nameKey ∧ d50ToNat a.lo < d50ToNat a.hi ∧
    path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot ∧
    path P recPath a.gapIdx oldRec = sf0.recRoot ∧
    path P recPath a.gapIdx newRec = sf1.recRoot ∧
    LapsedGlobalPair cfg.graceSlots (w 1) a ∧
    0 < a.oldSeq.toNat ∧ a.oldSeq.toNat < (0xffffffffffffffff#64 : Word).toNat ∧
    Path H Q nfPath a.feeNf.nat Dg.zero sf0.nfRoot ∧
    Path H Q nfPath a.feeNf.nat spentNfLeaf sf1.nfRoot ∧
    (w 1).toNat < a.leaseExp.toNat ∧
    w 1 = w 2 ∧ w 5 = 0#64 ∧ w 6 = 0#64 ∧ w 7 = 1#64 ∧
    w 9 = a.oldSeq ∧ w 10 = a.oldSeq + 1#64 ∧ w 15 = w 14
  onUpdate : w 0 = 3#64 →
    let oldRec := hashRecLeaf P a.nameKey a.oldMode a.oldSeq a.oldOwnerPin a.oldCtDig a.oldBlobDig a.oldLeaseExp
    let newRec := hashRecLeaf P a.nameKey a.oldMode (w 10) a.ownerPin a.ctDig a.blobDig a.leaseExp
    sf1.gapRoot = sf0.gapRoot ∧ m1.nextFree = m0.nextFree ∧ sf1.nfRoot = sf0.nfRoot ∧
    0 < a.gapIdx.toNat ∧ a.gapIdx.toNat < m0.nextFree.toNat ∧
    a.lo = a.nameKey ∧ d50ToNat a.lo < d50ToNat a.hi ∧
    path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot ∧
    path P recPath a.gapIdx oldRec = sf0.recRoot ∧
    path P recPath a.gapIdx newRec = sf1.recRoot ∧
    a.oldMode.toNat < (modeLimit web).toNat ∧ a.oldSeq.toNat < (0xffffffffffffffff#64 : Word).toNat ∧
    (a.oldMode = 2#64 →
      (((w 1).toNat < a.oldLeaseExp.toNat ∧ a.leaseExp = a.oldLeaseExp) ∨
       ((w 1).toNat ≤ (satAdd64 a.oldLeaseExp cfg.graceSlots).toNat ∧
        (w 1).toNat < a.leaseExp.toNat ∧
        a.leaseExp.toNat ≤ (satAdd64 (w 1) cfg.maxTerm).toNat ∧
        LeasePaymentOk H stmt cfg pay))) ∧
    w 1 = w 2 ∧ w 3 = 1#64 ∧ w 5 = 1#64 ∧
    w 7 = (if a.oldMode = 2#64 then 1#64 else 0#64) ∧ w 8 = a.leaseExp ∧
    w 9 = a.oldSeq ∧ w 10 = a.oldSeq + 1#64 ∧ w 15 = w 14
  onEnqueue : w 0 = 1#64 →
    sf1.gapRoot = sf0.gapRoot ∧ sf1.recRoot = sf0.recRoot ∧ sf1.nfRoot = sf0.nfRoot ∧
    m1.nextFree = m0.nextFree ∧ w 1 = w 2 ∧ w 13 = w 1 ∧ w 15 = w 14
  onTick : w 0 = 4#64 →
    sf1.gapRoot = sf0.gapRoot ∧ sf1.recRoot = sf0.recRoot ∧ sf1.nfRoot = sf0.nfRoot ∧
    m1.nextFree = m0.nextFree ∧ m1.liveCount = m0.liveCount ∧
    (w 1).toNat ≤ (w 2).toNat ∧ (w 2).toNat ≤ (w 13).toNat ∧ w 15 = w 14
  onRefuse : (w 0 = 2#64 ∧ w 12 ≠ 0#64) →
    let oldRec := hashRecLeaf P a.nameKey a.oldMode a.oldSeq a.oldOwnerPin a.oldCtDig a.oldBlobDig a.oldLeaseExp
    sf1.gapRoot = sf0.gapRoot ∧ sf1.recRoot = sf0.recRoot ∧ sf1.nfRoot = sf0.nfRoot ∧
    m1.nextFree = m0.nextFree ∧ w 1 = w 2 ∧ w 10 = 0#64 ∧ w 15 = w 14 ∧
    3 ≤ (w 12).toNat ∧ (w 12).toNat ≤ 5 ∧
    (w 12 = 3#64 → w 5 = 1#64 ∧ 0 < a.gapIdx.toNat ∧ a.gapIdx.toNat < m0.nextFree.toNat ∧
      a.lo = a.nameKey ∧ d50ToNat a.lo < d50ToNat a.hi ∧
      path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot ∧
      path P recPath a.gapIdx oldRec = sf0.recRoot ∧
      ¬ LapsedGlobalPair cfg.graceSlots (w 1) a) ∧
    (w 12 = 4#64 → w 5 = 0#64 ∧ w 6 = 1#64 ∧
      Path H Q nfPath a.feeNf.nat spentNfLeaf sf0.nfRoot ∧
      (w 9 = 0#64 → a.gapIdx.toNat < m0.nextFree.toNat ∧
        d50ToNat a.lo < d50ToNat a.nameKey ∧ d50ToNat a.nameKey < d50ToNat a.hi ∧
        path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot) ∧
      (w 9 ≠ 0#64 → 0 < a.gapIdx.toNat ∧ a.gapIdx.toNat < m0.nextFree.toNat ∧
        a.lo = a.nameKey ∧ d50ToNat a.lo < d50ToNat a.hi ∧
        path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot ∧
        path P recPath a.gapIdx oldRec = sf0.recRoot ∧
        LapsedGlobalPair cfg.graceSlots (w 1) a ∧ w 9 = a.oldSeq)) ∧
    (w 12 = 5#64 → w 5 = 0#64 ∧ w 6 = 0#64 ∧ a.mode = 2#64 ∧ a.leaseExp.toNat ≤ (w 1).toNat ∧
      Path H Q nfPath a.feeNf.nat Dg.zero sf0.nfRoot ∧
      (w 9 = 0#64 → a.gapIdx.toNat < m0.nextFree.toNat ∧
        d50ToNat a.lo < d50ToNat a.nameKey ∧ d50ToNat a.nameKey < d50ToNat a.hi ∧
        path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot) ∧
      (w 9 ≠ 0#64 → 0 < a.gapIdx.toNat ∧ a.gapIdx.toNat < m0.nextFree.toNat ∧
        a.lo = a.nameKey ∧ d50ToNat a.lo < d50ToNat a.hi ∧
        path P gapPath a.gapIdx (pair P 26 a.lo a.hi) = sf0.gapRoot ∧
        path P recPath a.gapIdx oldRec = sf0.recRoot ∧
        LapsedGlobalPair cfg.graceSlots (w 1) a ∧ w 9 = a.oldSeq))

/-- Current directory policy, including its strict refusal of mode 3. -/
abbrev ActionTreesOk := ActionTreesFor false

/-! ### Modular Branch Constraint Helpers for `checkActionTreesM` -/

private def checkFreshAddM (isFreshAdd modeEq2 loLtKey keyLtHi : W .mask)
    (e : Nat → Wire) (sf0 sf1 : StateFieldsW) (m0 m1 : MetaW) (a : ActionW)
    (oldGapRoot midGapRoot emptyGapRoot newGapRoot oldRecRoot newRecRoot : Node)
    (nfOldRoot nfNewRoot : DW) (zero one : Wire) : SemM Unit := do
  let oldClock := e 1
  let newClock := e 2
  -- `isFreshAdd` (`Register` or accepted `DrainForced` inserting a new key, `w[9] = 0`):
  requireWhenM isFreshAdd loLtKey
  requireWhenM isFreshAdd keyLtHi
  requireLtWhenM isFreshAdd a.gapIdx m0.nextFree
  sameNodeWhenM isFreshAdd oldGapRoot sf0.gapRoot
  sameNodeWhenM isFreshAdd emptyGapRoot midGapRoot
  sameNodeWhenM isFreshAdd newGapRoot sf1.gapRoot
  requireEqWhenM isFreshAdd m1.nextFree (← addW m0.nextFree one)
  sameNodeWhenM isFreshAdd oldRecRoot sf0.recRoot
  sameNodeWhenM isFreshAdd newRecRoot sf1.recRoot
  sameDWhenM isFreshAdd nfOldRoot sf0.nfRoot
  sameDWhenM isFreshAdd nfNewRoot sf1.nfRoot
  let isFreshGlobal ← andW isFreshAdd modeEq2
  requireLtWhenM isFreshGlobal oldClock a.leaseExp
  requireEqWhenM isFreshAdd oldClock newClock
  requireEqWhenM isFreshAdd (e 5) zero
  requireEqWhenM isFreshAdd (e 6) zero
  requireEqWhenM isFreshAdd (e 10) one
  requireEqWhenM isFreshAdd (e 15) (← addW (e 14) one)

private def checkReplaceUpdM
    (isReplaceAdd isUpd isPaidRenewal loEqKey loLtHi isLapsedPair oldModeEq2 : W .mask)
    (e : Nat → Wire) (sf0 sf1 : StateFieldsW) (m0 m1 : MetaW) (a : ActionW)
    (oldGapRoot oldRecRoot newRecRoot : Node) (nfOldRoot nfNewRoot : DW)
    (graceEnd maxExp zero one limit : Wire) : SemM Unit := do
  let oldClock := e 1
  let newClock := e 2
  -- `isReplaceAdd` (post-grace in-place replacement of a lapsed global handle, `w[9] ≠ 0`):
  sameNodeWhenM isReplaceAdd sf1.gapRoot sf0.gapRoot
  requireEqWhenM isReplaceAdd m1.nextFree m0.nextFree
  requireLtWhenM isReplaceAdd zero a.gapIdx
  requireLtWhenM isReplaceAdd a.gapIdx m0.nextFree
  requireWhenM isReplaceAdd loEqKey
  requireWhenM isReplaceAdd loLtHi
  sameNodeWhenM isReplaceAdd oldGapRoot sf0.gapRoot
  sameNodeWhenM isReplaceAdd oldRecRoot sf0.recRoot
  sameNodeWhenM isReplaceAdd newRecRoot sf1.recRoot
  requireWhenM isReplaceAdd isLapsedPair
  requireLtWhenM isReplaceAdd zero a.oldSeq
  let maxU ← constW 0xffffffffffffffff#64
  requireLtWhenM isReplaceAdd a.oldSeq maxU
  sameDWhenM isReplaceAdd nfOldRoot sf0.nfRoot
  sameDWhenM isReplaceAdd nfNewRoot sf1.nfRoot
  requireLtWhenM isReplaceAdd oldClock a.leaseExp
  requireEqWhenM isReplaceAdd oldClock newClock
  requireEqWhenM isReplaceAdd (e 5) zero
  requireEqWhenM isReplaceAdd (e 6) zero
  requireEqWhenM isReplaceAdd (e 7) one
  requireEqWhenM isReplaceAdd (e 9) a.oldSeq
  let oldSeqP1 ← addW a.oldSeq one
  requireEqWhenM isReplaceAdd (e 10) oldSeqP1
  requireEqWhenM isReplaceAdd (e 15) (e 14)
  -- `isUpd` (`Update` / paid renewal with grace):
  sameNodeWhenM isUpd sf1.gapRoot sf0.gapRoot
  requireEqWhenM isUpd m1.nextFree m0.nextFree
  sameDWhenM isUpd sf1.nfRoot sf0.nfRoot
  requireLtWhenM isUpd zero a.gapIdx
  requireLtWhenM isUpd a.gapIdx m0.nextFree
  requireWhenM isUpd loEqKey
  requireWhenM isUpd loLtHi
  sameNodeWhenM isUpd oldGapRoot sf0.gapRoot
  sameNodeWhenM isUpd oldRecRoot sf0.recRoot
  sameNodeWhenM isUpd newRecRoot sf1.recRoot
  requireLtWhenM isUpd a.oldMode limit
  requireLtWhenM isUpd a.oldSeq maxU
  requireLeWhenM isPaidRenewal oldClock graceEnd
  requireLtWhenM isPaidRenewal oldClock a.leaseExp
  requireLeWhenM isPaidRenewal a.leaseExp maxExp
  requireEqWhenM isUpd oldClock newClock
  requireEqWhenM isUpd (e 3) one
  requireEqWhenM isUpd (e 5) one
  let expW7Upd ← muxW oldModeEq2 one zero
  requireEqWhenM isUpd (e 7) expW7Upd
  requireEqWhenM isUpd (e 8) a.leaseExp
  requireEqWhenM isUpd (e 9) a.oldSeq
  requireEqWhenM isUpd (e 10) oldSeqP1
  requireEqWhenM isUpd (e 15) (e 14)

private def checkIdleRefuseM
    (isEnq isTick isRefuse w9Zero w9NonZero loLtKey keyLtHi loEqKey loLtHi isLapsedPair : W .mask)
    (e : Nat → Wire) (sf0 sf1 : StateFieldsW) (m0 m1 : MetaW) (a : ActionW)
    (oldGapRoot oldRecRoot : Node) (nfOldRoot nfNewRoot : DW)
    (zero one two three four five : Wire) : SemM Unit := do
  -- `EnqueueForced` / `AdvanceClock`:
  let isIdle ← orW isEnq isTick
  sameNodeWhenM isIdle sf1.gapRoot sf0.gapRoot
  sameNodeWhenM isIdle sf1.recRoot sf0.recRoot
  sameDWhenM isIdle sf1.nfRoot sf0.nfRoot
  requireEqWhenM isIdle m1.nextFree m0.nextFree
  requireEqWhenM isIdle (e 15) (e 14)
  requireEqWhenM isEnq (e 1) (e 2)
  requireEqWhenM isEnq (e 13) (e 1)
  requireEqWhenM isTick m1.liveCount m0.liveCount
  requireLeWhenM isTick (e 1) (e 2)
  requireLeWhenM isTick (e 2) (e 13)
  -- `isRefuse` (`DrainForced` refusal `3..5`, disjoint):
  sameNodeWhenM isRefuse sf1.gapRoot sf0.gapRoot
  sameNodeWhenM isRefuse sf1.recRoot sf0.recRoot
  sameDWhenM isRefuse sf1.nfRoot sf0.nfRoot
  requireEqWhenM isRefuse m1.nextFree m0.nextFree
  requireEqWhenM isRefuse (e 1) (e 2)
  requireEqWhenM isRefuse (e 10) zero
  requireEqWhenM isRefuse (e 15) (e 14)
  requireLeWhenM isRefuse three (e 12)
  requireLeWhenM isRefuse (e 12) five
  let isRef3 ← andW isRefuse (← eqW (e 12) three)
  let isRef4 ← andW isRefuse (← eqW (e 12) four)
  let isRef5 ← andW isRefuse (← eqW (e 12) five)
  let isRef45 ← orW isRef4 isRef5
  let isRef45Fresh ← andW isRef45 w9Zero
  let isRef45Lapsed ← andW isRef45 w9NonZero
  -- Refusal 3 (`KeyTaken`, excludes lapsed global handle pairs):
  requireEqWhenM isRef3 (e 5) one
  requireLtWhenM isRef3 zero a.gapIdx
  requireLtWhenM isRef3 a.gapIdx m0.nextFree
  requireWhenM isRef3 loEqKey
  requireWhenM isRef3 loLtHi
  sameNodeWhenM isRef3 oldGapRoot sf0.gapRoot
  sameNodeWhenM isRef3 oldRecRoot sf0.recRoot
  requireWhenM isRef3 (← ~w isLapsedPair)
  -- Refusal 4 (`FeeSpent`):
  requireEqWhenM isRef4 (e 5) zero
  requireEqWhenM isRef4 (e 6) one
  sameDWhenM isRef4 nfNewRoot sf0.nfRoot
  -- Refusal 5 (`LeaseOver`):
  requireEqWhenM isRef5 (e 5) zero
  requireEqWhenM isRef5 (e 6) zero
  requireEqWhenM isRef5 a.mode two
  requireLeWhenM isRef5 a.leaseExp (e 1)
  sameDWhenM isRef5 nfOldRoot sf0.nfRoot
  -- Shared "not taken" proof for Refusal 4 & 5 (`w[9] = 0` absent vs `w[9] ≠ 0` lapsed):
  requireLtWhenM isRef45Fresh a.gapIdx m0.nextFree
  requireWhenM isRef45Fresh loLtKey
  requireWhenM isRef45Fresh keyLtHi
  sameNodeWhenM isRef45Fresh oldGapRoot sf0.gapRoot
  requireLtWhenM isRef45Lapsed zero a.gapIdx
  requireLtWhenM isRef45Lapsed a.gapIdx m0.nextFree
  requireWhenM isRef45Lapsed loEqKey
  requireWhenM isRef45Lapsed loLtHi
  sameNodeWhenM isRef45Lapsed oldGapRoot sf0.gapRoot
  sameNodeWhenM isRef45Lapsed oldRecRoot sf0.recRoot
  requireWhenM isRef45Lapsed isLapsedPair
  requireEqWhenM isRef45Lapsed (e 9) a.oldSeq

private theorem checkFreshAddM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {isFreshAdd modeEq2 loLtKey keyLtHi : W .mask}
    (hFA : isFreshAdd.id < n) (hM2 : modeEq2.id < n) (hLK : loLtKey.id < n) (hKH : keyLtHi.id < n)
    {e : Nat → Wire} (he : ∀ i, (e i).id < n)
    {sf0 sf1 : StateFieldsW} (hsf0 : sf0.Lt n) (hsf1 : sf1.Lt n)
    {m0 m1 : MetaW} (hm0 : m0.Lt n) (hm1 : m1.Lt n) {a : ActionW} (ha : a.Lt n)
    {oldGapRoot midGapRoot emptyGapRoot newGapRoot oldRecRoot newRecRoot : Node}
    (bogR : oldGapRoot.Lt n) (bmgR : midGapRoot.Lt n) (begR : emptyGapRoot.Lt n)
    (bngR : newGapRoot.Lt n) (borR : oldRecRoot.Lt n) (bnrR : newRecRoot.Lt n)
    {nfOldRoot nfNewRoot : DW} (bnf0 : nfOldRoot.Lt n) (bnf1 : nfNewRoot.Lt n)
    {zero one : Wire} (hz : zero.id < n) (ho : one.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) :
    SemBWP mem sponge C V g true n es
      (checkFreshAddM isFreshAdd modeEq2 loLtKey keyLtHi e sf0 sf1 m0 m1 a
        oldGapRoot midGapRoot emptyGapRoot newGapRoot oldRecRoot newRecRoot nfOldRoot nfNewRoot zero one)
      (fun _ m _ => n ≤ m ∧
        ((V isFreshAdd.id).getLsbD 0 = true →
          (V loLtKey.id).getLsbD 0 = true ∧
          (V keyLtHi.id).getLsbD 0 = true ∧
          (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
          oldGapRoot.val V = sf0.gapRoot.val V ∧
          emptyGapRoot.val V = midGapRoot.val V ∧
          newGapRoot.val V = sf1.gapRoot.val V ∧
          V m1.nextFree.id = V m0.nextFree.id + 1#64 ∧
          oldRecRoot.val V = sf0.recRoot.val V ∧
          newRecRoot.val V = sf1.recRoot.val V ∧
          nfOldRoot.v V = sf0.nfRoot.v V ∧
          nfNewRoot.v V = sf1.nfRoot.v V ∧
          ((V modeEq2.id).getLsbD 0 = true → (V (e 1).id).toNat < (V a.leaseExp.id).toNat) ∧
          V (e 1).id = V (e 2).id ∧
          V (e 5).id = 0#64 ∧ V (e 6).id = 0#64 ∧ V (e 10).id = 1#64 ∧
          V (e 15).id = V (e 14).id + 1#64)) := by
  have he1 := he 1; have he2 := he 2; have he5 := he 5; have he6 := he 6
  have he10 := he 10; have he14 := he 14; have he15 := he 15
  have hm0nf := hm0.2.1; have hm1nf := hm1.2.1
  have haLse := ha.2.2.2.2.2.1; have haGap := ha.2.2.2.2.2.2.2.2.2.2.2.1
  unfold checkFreshAddM
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA1⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA2⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA3⟩
  refine (sameNodeWhenM_bwp (by omega) (bogR.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA4⟩
  refine (sameNodeWhenM_bwp (by omega) (begR.mono (by omega)) (bmgR.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA5⟩
  refine (sameNodeWhenM_bwp (by omega) (bngR.mono (by omega)) (hsf1.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA6⟩
  bstep nf0p1 hnf0p1
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA7⟩
  refine (sameNodeWhenM_bwp (by omega) (borR.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA8⟩
  refine (sameNodeWhenM_bwp (by omega) (bnrR.mono (by omega)) (hsf1.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA9⟩
  refine (sameDWhenM_bwp (by omega) (bnf0.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA10⟩
  refine (sameDWhenM_bwp (by omega) (bnf1.mono (by omega)) (hsf1.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hA11⟩
  bstep isFreshGlobal hisFG
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA12⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA13⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA14⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA15⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hA16⟩
  bstep e14p1 he14p1
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).weaken ?_; intro _ _ _ _ ⟨_, hA17⟩
  refine ⟨by omega, fun ht => ⟨hA1 ht, hA2 ht, hA3 ht, hA4 ht, hA5 ht, hA6 ht,
    by simpa [hnf0p1, e1] using hA7 ht, hA8 ht, hA9 ht, hA10 ht, hA11 ht,
    fun hm2 => hA12 (by rw [hisFG, BitVec.getLsbD_and, ht, hm2]; rfl),
    hA13 ht, (hA14 ht).trans e0, (hA15 ht).trans e0, (hA16 ht).trans e1,
    by simpa [he14p1, e1] using hA17 ht⟩⟩

set_option maxHeartbeats 1200000 in
private theorem checkReplaceUpdM_bwp {web : Bool} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {isReplaceAdd isUpd isPaidRenewal loEqKey loLtHi isLapsedPair oldModeEq2 : W .mask}
    (hRA : isReplaceAdd.id < n) (hUpd : isUpd.id < n) (hPR : isPaidRenewal.id < n)
    (hLEQ : loEqKey.id < n) (hLH : loLtHi.id < n) (hLap : isLapsedPair.id < n) (hOM2 : oldModeEq2.id < n)
    {e : Nat → Wire} (he : ∀ i, (e i).id < n)
    {sf0 sf1 : StateFieldsW} (hsf0 : sf0.Lt n) (hsf1 : sf1.Lt n)
    {m0 m1 : MetaW} (hm0 : m0.Lt n) (hm1 : m1.Lt n) {a : ActionW} (ha : a.Lt n)
    {oldGapRoot oldRecRoot newRecRoot : Node}
    (bogR : oldGapRoot.Lt n) (borR : oldRecRoot.Lt n) (bnrR : newRecRoot.Lt n)
    {nfOldRoot nfNewRoot : DW} (bnf0 : nfOldRoot.Lt n) (bnf1 : nfNewRoot.Lt n)
    {graceEnd maxExp zero one limit : Wire}
    (hge : graceEnd.id < n) (hme : maxExp.id < n) (hz : zero.id < n) (ho : one.id < n) (h3 : limit.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) (e3 : V limit.id = modeLimit web) :
    SemBWP mem sponge C V g true n es
      (checkReplaceUpdM isReplaceAdd isUpd isPaidRenewal loEqKey loLtHi isLapsedPair oldModeEq2
        e sf0 sf1 m0 m1 a oldGapRoot oldRecRoot newRecRoot nfOldRoot nfNewRoot graceEnd maxExp zero one limit)
      (fun _ m _ => n ≤ m ∧
        ((V isReplaceAdd.id).getLsbD 0 = true →
          sf1.gapRoot.val V = sf0.gapRoot.val V ∧
          V m1.nextFree.id = V m0.nextFree.id ∧
          0 < (V a.gapIdx.id).toNat ∧
          (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
          (V loEqKey.id).getLsbD 0 = true ∧
          (V loLtHi.id).getLsbD 0 = true ∧
          oldGapRoot.val V = sf0.gapRoot.val V ∧
          oldRecRoot.val V = sf0.recRoot.val V ∧
          newRecRoot.val V = sf1.recRoot.val V ∧
          (V isLapsedPair.id).getLsbD 0 = true ∧
          0 < (V a.oldSeq.id).toNat ∧
          (V a.oldSeq.id).toNat < (0xffffffffffffffff#64 : Word).toNat ∧
          nfOldRoot.v V = sf0.nfRoot.v V ∧
          nfNewRoot.v V = sf1.nfRoot.v V ∧
          (V (e 1).id).toNat < (V a.leaseExp.id).toNat ∧
          V (e 1).id = V (e 2).id ∧
          V (e 5).id = 0#64 ∧ V (e 6).id = 0#64 ∧ V (e 7).id = 1#64 ∧
          V (e 9).id = V a.oldSeq.id ∧ V (e 10).id = V a.oldSeq.id + 1#64 ∧
          V (e 15).id = V (e 14).id) ∧
        ((V isUpd.id).getLsbD 0 = true →
          sf1.gapRoot.val V = sf0.gapRoot.val V ∧
          V m1.nextFree.id = V m0.nextFree.id ∧
          sf1.nfRoot.v V = sf0.nfRoot.v V ∧
          0 < (V a.gapIdx.id).toNat ∧
          (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
          (V loEqKey.id).getLsbD 0 = true ∧
          (V loLtHi.id).getLsbD 0 = true ∧
          oldGapRoot.val V = sf0.gapRoot.val V ∧
          oldRecRoot.val V = sf0.recRoot.val V ∧
          newRecRoot.val V = sf1.recRoot.val V ∧
          (V a.oldMode.id).toNat < (modeLimit web).toNat ∧
          (V a.oldSeq.id).toNat < (0xffffffffffffffff#64 : Word).toNat ∧
          V (e 1).id = V (e 2).id ∧ V (e 3).id = 1#64 ∧ V (e 5).id = 1#64 ∧
          V (e 7).id = (if (V oldModeEq2.id).getLsbD 0 = true then 1#64 else 0#64) ∧
          V (e 8).id = V a.leaseExp.id ∧ V (e 9).id = V a.oldSeq.id ∧
          V (e 10).id = V a.oldSeq.id + 1#64 ∧ V (e 15).id = V (e 14).id) ∧
        ((V isPaidRenewal.id).getLsbD 0 = true →
          (V (e 1).id).toNat ≤ (V graceEnd.id).toNat ∧
          (V (e 1).id).toNat < (V a.leaseExp.id).toNat ∧
          (V a.leaseExp.id).toNat ≤ (V maxExp.id).toNat)) := by
  have he1 := he 1; have he2 := he 2; have he3 := he 3; have he5 := he 5; have he6 := he 6
  have he7 := he 7; have he8 := he 8; have he9 := he 9; have he10 := he 10
  have he14 := he 14; have he15 := he 15
  have hm0nf := hm0.2.1; have hm1nf := hm1.2.1
  have haLse := ha.2.2.2.2.2.1; have haGap := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have haOM := ha.2.2.2.2.2.2.2.2.2.2.2.2.1; have haOS := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold checkReplaceUpdM
  -- `isReplaceAdd`
  refine (sameNodeWhenM_bwp (by omega) (hsf1.1.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hP1⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP2⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP3⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP4⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP5⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP6⟩
  refine (sameNodeWhenM_bwp (by omega) (bogR.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hP7⟩
  refine (sameNodeWhenM_bwp (by omega) (borR.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hP8⟩
  refine (sameNodeWhenM_bwp (by omega) (bnrR.mono (by omega)) (hsf1.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hP9⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP10⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP11⟩
  bstep maxU hmaxU
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP12⟩
  refine (sameDWhenM_bwp (by omega) (bnf0.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hP13⟩
  refine (sameDWhenM_bwp (by omega) (bnf1.mono (by omega)) (hsf1.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hP14⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP15⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP16⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP17⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP18⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP19⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP20⟩
  bstep oldSeqP1 hosq1
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP21⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hP22⟩
  -- `isUpd`
  refine (sameNodeWhenM_bwp (by omega) (hsf1.1.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hU1⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU2⟩
  refine (sameDWhenM_bwp (by omega) (hsf1.2.2.2.2.1.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hU3⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU4⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU5⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU6⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU7⟩
  refine (sameNodeWhenM_bwp (by omega) (bogR.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hU8⟩
  refine (sameNodeWhenM_bwp (by omega) (borR.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hU9⟩
  refine (sameNodeWhenM_bwp (by omega) (bnrR.mono (by omega)) (hsf1.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hU10⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU11⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU12⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hURen1⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hURen2⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hURen3⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU13⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU14⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU15⟩
  bstep expW7Upd heW7U
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU16⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU17⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU18⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hU19⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).weaken ?_; intro _ _ _ _ ⟨_, hU20⟩
  refine ⟨by omega,
    fun ht => ⟨hP1 ht, hP2 ht, by simpa [e0] using hP3 ht, hP4 ht, hP5 ht, hP6 ht, hP7 ht, hP8 ht, hP9 ht,
      hP10 ht, by simpa [e0] using hP11 ht, by simpa [hmaxU] using hP12 ht, hP13 ht, hP14 ht, hP15 ht,
      hP16 ht, (hP17 ht).trans e0, (hP18 ht).trans e0, (hP19 ht).trans e1, hP20 ht,
      by simpa [hosq1, e1] using hP21 ht, hP22 ht⟩,
    fun ht => ⟨hU1 ht, hU2 ht, hU3 ht, by simpa [e0] using hU4 ht, hU5 ht, hU6 ht, hU7 ht, hU8 ht, hU9 ht,
      hU10 ht, by simpa [e3] using hU11 ht, by simpa [hmaxU] using hU12 ht, hU13 ht, (hU14 ht).trans e1,
      (hU15 ht).trans e1, by simpa [heW7U, e1, e0] using hU16 ht, hU17 ht, hU18 ht,
      by simpa [hosq1, e1] using hU19 ht, hU20 ht⟩,
    fun ht => ⟨hURen1 ht, hURen2 ht, hURen3 ht⟩⟩

set_option maxHeartbeats 1200000 in
private theorem checkIdleRefuseM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {isEnq isTick isRefuse w9Zero w9NonZero loLtKey keyLtHi loEqKey loLtHi isLapsedPair : W .mask}
    (hE : isEnq.id < n) (hT : isTick.id < n) (hRef : isRefuse.id < n)
    (hW9Z : w9Zero.id < n) (hW9NZ : w9NonZero.id < n)
    (hLK : loLtKey.id < n) (hKH : keyLtHi.id < n) (hLEQ : loEqKey.id < n) (hLH : loLtHi.id < n)
    (hLap : isLapsedPair.id < n)
    {e : Nat → Wire} (he : ∀ i, (e i).id < n)
    {sf0 sf1 : StateFieldsW} (hsf0 : sf0.Lt n) (hsf1 : sf1.Lt n)
    {m0 m1 : MetaW} (hm0 : m0.Lt n) (hm1 : m1.Lt n) {a : ActionW} (ha : a.Lt n)
    {oldGapRoot oldRecRoot : Node} (bogR : oldGapRoot.Lt n) (borR : oldRecRoot.Lt n)
    {nfOldRoot nfNewRoot : DW} (bnf0 : nfOldRoot.Lt n) (bnf1 : nfNewRoot.Lt n)
    {zero one two three four five : Wire}
    (hz : zero.id < n) (ho : one.id < n) (h2 : two.id < n) (h3 : three.id < n) (h4 : four.id < n) (h5 : five.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) (e2 : V two.id = 2#64)
    (e3 : V three.id = 3#64) (e4 : V four.id = 4#64) (e5 : V five.id = 5#64)
    (hW9ZB : (V w9Zero.id).getLsbD 0 = decide (V (e 9).id = 0#64))
    (hW9NZB : (V w9NonZero.id).getLsbD 0 = true ↔ V (e 9).id ≠ 0#64) :
    SemBWP mem sponge C V g true n es
      (checkIdleRefuseM isEnq isTick isRefuse w9Zero w9NonZero loLtKey keyLtHi loEqKey loLtHi isLapsedPair
        e sf0 sf1 m0 m1 a oldGapRoot oldRecRoot nfOldRoot nfNewRoot zero one two three four five)
      (fun _ m _ => n ≤ m ∧
        (((V isEnq.id).getLsbD 0 = true ∨ (V isTick.id).getLsbD 0 = true) →
          sf1.gapRoot.val V = sf0.gapRoot.val V ∧ sf1.recRoot.val V = sf0.recRoot.val V ∧
          sf1.nfRoot.v V = sf0.nfRoot.v V ∧ V m1.nextFree.id = V m0.nextFree.id ∧
          V (e 15).id = V (e 14).id) ∧
        ((V isEnq.id).getLsbD 0 = true → V (e 1).id = V (e 2).id ∧ V (e 13).id = V (e 1).id) ∧
        ((V isTick.id).getLsbD 0 = true →
          V m1.liveCount.id = V m0.liveCount.id ∧
          (V (e 1).id).toNat ≤ (V (e 2).id).toNat ∧ (V (e 2).id).toNat ≤ (V (e 13).id).toNat) ∧
        ((V isRefuse.id).getLsbD 0 = true →
          sf1.gapRoot.val V = sf0.gapRoot.val V ∧ sf1.recRoot.val V = sf0.recRoot.val V ∧
          sf1.nfRoot.v V = sf0.nfRoot.v V ∧ V m1.nextFree.id = V m0.nextFree.id ∧
          V (e 1).id = V (e 2).id ∧ V (e 10).id = 0#64 ∧ V (e 15).id = V (e 14).id ∧
          3 ≤ (V (e 12).id).toNat ∧ (V (e 12).id).toNat ≤ 5 ∧
          (V (e 12).id = 3#64 →
            V (e 5).id = 1#64 ∧ 0 < (V a.gapIdx.id).toNat ∧ (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
            (V loEqKey.id).getLsbD 0 = true ∧ (V loLtHi.id).getLsbD 0 = true ∧
            oldGapRoot.val V = sf0.gapRoot.val V ∧ oldRecRoot.val V = sf0.recRoot.val V ∧
            (V isLapsedPair.id).getLsbD 0 ≠ true) ∧
          (V (e 12).id = 4#64 → V (e 5).id = 0#64 ∧ V (e 6).id = 1#64 ∧ nfNewRoot.v V = sf0.nfRoot.v V) ∧
          (V (e 12).id = 5#64 → V (e 5).id = 0#64 ∧ V (e 6).id = 0#64 ∧ V a.mode.id = 2#64 ∧
            (V a.leaseExp.id).toNat ≤ (V (e 1).id).toNat ∧ nfOldRoot.v V = sf0.nfRoot.v V) ∧
          ((V (e 12).id = 4#64 ∨ V (e 12).id = 5#64) →
            (V (e 9).id = 0#64 →
              (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
              (V loLtKey.id).getLsbD 0 = true ∧ (V keyLtHi.id).getLsbD 0 = true ∧
              oldGapRoot.val V = sf0.gapRoot.val V) ∧
            (V (e 9).id ≠ 0#64 →
              0 < (V a.gapIdx.id).toNat ∧ (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
              (V loEqKey.id).getLsbD 0 = true ∧ (V loLtHi.id).getLsbD 0 = true ∧
              oldGapRoot.val V = sf0.gapRoot.val V ∧ oldRecRoot.val V = sf0.recRoot.val V ∧
              (V isLapsedPair.id).getLsbD 0 = true ∧ V (e 9).id = V a.oldSeq.id)))) := by
  have he1 := he 1; have he2 := he 2; have he5 := he 5; have he6 := he 6; have he9 := he 9
  have he10 := he 10; have he12 := he 12; have he13 := he 13; have he14 := he 14; have he15 := he 15
  have hm0nf := hm0.2.1; have hm0lc := hm0.2.2.2.1
  have hm1nf := hm1.2.1; have hm1lc := hm1.2.2.2.1
  have haMod := ha.2.1; have haLse := ha.2.2.2.2.2.1; have haGap := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have haOS := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold checkIdleRefuseM
  bstep isIdle hIdle
  refine (sameNodeWhenM_bwp (by omega) (hsf1.1.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hI1⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.1.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hI2⟩
  refine (sameDWhenM_bwp (by omega) (hsf1.2.2.2.2.1.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hI3⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hI4⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hI5⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hEnqC⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hEnq13⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTickLC⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTick12⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTick213⟩
  -- `isRefuse`
  refine (sameNodeWhenM_bwp (by omega) (hsf1.1.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR1⟩
  refine (sameNodeWhenM_bwp (by omega) (hsf1.2.1.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR2⟩
  refine (sameDWhenM_bwp (by omega) (hsf1.2.2.2.2.1.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR3⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR4⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR5⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR6⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR7⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR8⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR9⟩
  bstep eqR3 heqR3; bstep isRef3 hisR3
  bstep eqR4 heqR4; bstep isRef4 hisR4
  bstep eqR5 heqR5; bstep isRef5 hisR5
  bstep isRef45 hisR45; bstep isRef45Fresh hisR45F; bstep isRef45Lapsed hisR45L
  -- Ref 3
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR3_1⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR3_2⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR3_3⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR3_4⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR3_5⟩
  refine (sameNodeWhenM_bwp (by omega) (bogR.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR3_6⟩
  refine (sameNodeWhenM_bwp (by omega) (borR.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR3_7⟩
  bstep notLapsed hnotLap
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR3_8⟩
  -- Ref 4
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR4_1⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR4_2⟩
  refine (sameDWhenM_bwp (by omega) (bnf1.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR4_3⟩
  -- Ref 5
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR5_1⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR5_2⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR5_3⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR5_4⟩
  refine (sameDWhenM_bwp (by omega) (bnf0.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR5_5⟩
  -- Shared Ref 4 / 5
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45F_1⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45F_2⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45F_3⟩
  refine (sameNodeWhenM_bwp (by omega) (bogR.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR45F_4⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45L_1⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45L_2⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45L_3⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45L_4⟩
  refine (sameNodeWhenM_bwp (by omega) (bogR.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR45L_5⟩
  refine (sameNodeWhenM_bwp (by omega) (borR.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hR45L_6⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hR45L_7⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).weaken ?_; intro _ _ _ _ ⟨_, hR45L_8⟩
  refine ⟨by omega, fun hid => ?_, fun heT => ⟨hEnqC heT, hEnq13 heT⟩,
    fun htT => ⟨hTickLC htT, hTick12 htT, hTick213 htT⟩, fun hrT => ?_⟩
  · have hiT : (V isIdle.id).getLsbD 0 = true := by
      rw [hIdle, BitVec.getLsbD_or]; rcases hid with h | h <;> simp [h]
    exact ⟨hI1 hiT, hI2 hiT, hI3 hiT, hI4 hiT, hI5 hiT⟩
  · refine ⟨hR1 hrT, hR2 hrT, hR3 hrT, hR4 hrT, hR5 hrT, (hR6 hrT).trans e0, hR7 hrT,
      by simpa [e3] using hR8 hrT, by simpa [e5] using hR9 hrT, fun h3eq => ?_, fun h4eq => ?_, fun h5eq => ?_, fun h45 => ?_⟩
    · have hr3T : (V isRef3.id).getLsbD 0 = true := by
        rw [hisR3, BitVec.getLsbD_and, hrT, heqR3, e3, maskOf_getLsbD_zero, h3eq]; rfl
      refine ⟨(hR3_1 hr3T).trans e1, by simpa [e0] using hR3_2 hr3T, hR3_3 hr3T,
        hR3_4 hr3T, hR3_5 hr3T, hR3_6 hr3T, hR3_7 hr3T, fun hL => ?_⟩
      have h1 := hR3_8 hr3T; rw [hnotLap, BitVec.getLsbD_not, hL] at h1; cases h1
    · have hr4T : (V isRef4.id).getLsbD 0 = true := by
        rw [hisR4, BitVec.getLsbD_and, hrT, heqR4, e4, maskOf_getLsbD_zero, h4eq]; rfl
      exact ⟨(hR4_1 hr4T).trans e0, (hR4_2 hr4T).trans e1, hR4_3 hr4T⟩
    · have hr5T : (V isRef5.id).getLsbD 0 = true := by
        rw [hisR5, BitVec.getLsbD_and, hrT, heqR5, e5, maskOf_getLsbD_zero, h5eq]; rfl
      exact ⟨(hR5_1 hr5T).trans e0, (hR5_2 hr5T).trans e0, (hR5_3 hr5T).trans e2, hR5_4 hr5T, hR5_5 hr5T⟩
    · have h45T : (V isRef45.id).getLsbD 0 = true := by
        rw [hisR45, BitVec.getLsbD_or]
        rcases h45 with h4eq | h5eq
        · have hr4T : (V isRef4.id).getLsbD 0 = true := by
            rw [hisR4, BitVec.getLsbD_and, hrT, heqR4, e4, maskOf_getLsbD_zero, h4eq]; rfl
          simp [hr4T]
        · have hr5T : (V isRef5.id).getLsbD 0 = true := by
            rw [hisR5, BitVec.getLsbD_and, hrT, heqR5, e5, maskOf_getLsbD_zero, h5eq]; rfl
          simp [hr5T]
      refine ⟨fun hw9 => ?_, fun hw9 => ?_⟩
      · have ht : (V isRef45Fresh.id).getLsbD 0 = true := by
          rw [hisR45F, BitVec.getLsbD_and, h45T, hW9ZB, hw9]; rfl
        exact ⟨hR45F_1 ht, hR45F_2 ht, hR45F_3 ht, hR45F_4 ht⟩
      · have ht : (V isRef45Lapsed.id).getLsbD 0 = true := by
          rw [hisR45L, BitVec.getLsbD_and, h45T, hW9NZB.mpr hw9]; rfl
        exact ⟨by simpa [e0] using hR45L_1 ht, hR45L_2 ht, hR45L_3 ht, hR45L_4 ht,
          hR45L_5 ht, hR45L_6 ht, hR45L_7 ht, hR45L_8 ht⟩

private def checkMetaAndBoundsM (sf0 sf1 : StateFieldsW) (m0 m1 : MetaW) (one : Wire) : SemM Unit := do
  -- E3: `DirectoryMeta` roots MUST match the exact `DRGDIR/STATE/v3` preimage roots.
  sameNodeWhenM (← trueW) m0.gapRoot sf0.gapRoot
  sameNodeWhenM (← trueW) m0.recRoot sf0.recRoot
  sameD m0.nfRoot sf0.nfRoot
  requireEqW m0.nextFree (← addW m0.liveCount one)
  sameNodeWhenM (← trueW) m1.gapRoot sf1.gapRoot
  sameNodeWhenM (← trueW) m1.recRoot sf1.recRoot
  sameD m1.nfRoot sf1.nfRoot
  requireEqW m1.nextFree (← addW m1.liveCount one)
  let maxSlots ← constW 0x100000000#64
  requireLtW m0.nextFree maxSlots
  requireLtW m1.nextFree maxSlots

private theorem checkMetaAndBoundsM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {sf0 sf1 : StateFieldsW} (hsf0 : sf0.Lt n) (hsf1 : sf1.Lt n)
    {m0 m1 : MetaW} (hm0 : m0.Lt n) (hm1 : m1.Lt n)
    {one : Wire} (ho : one.id < n) (e1 : V one.id = 1#64)
    {f0 f1 : StateFields}
    (hf0g : sf0.gapRoot.val V = f0.gapRoot) (hf0r : sf0.recRoot.val V = f0.recRoot)
    (hf0nf : sf0.nfRoot.v V = f0.nfRoot)
    (hf1g : sf1.gapRoot.val V = f1.gapRoot) (hf1r : sf1.recRoot.val V = f1.recRoot)
    (hf1nf : sf1.nfRoot.v V = f1.nfRoot) :
    SemBWP mem sponge C V g true n es (checkMetaAndBoundsM sf0 sf1 m0 m1 one)
      (fun _ m _ => n ≤ m ∧
        ((m0.val V).gapRoot = f0.gapRoot ∧ (m0.val V).recRoot = f0.recRoot ∧
          (m0.val V).nfRoot = f0.nfRoot ∧ (m0.val V).nextFree = (m0.val V).liveCount + 1#64) ∧
        ((m1.val V).gapRoot = f1.gapRoot ∧ (m1.val V).recRoot = f1.recRoot ∧
          (m1.val V).nfRoot = f1.nfRoot ∧ (m1.val V).nextFree = (m1.val V).liveCount + 1#64) ∧
        (m0.val V).nextFree.toNat < 2 ^ dirDepth ∧
        (m1.val V).nextFree.toNat < 2 ^ dirDepth) := by
  have hm0nf := hm0.2.1; have hm0lc := hm0.2.2.2.1
  have hm1nf := hm1.2.1; have hm1lc := hm1.2.2.2.1
  unfold checkMetaAndBoundsM
  refine (SemBWP.of_semWP wp_trueW).step ?_; intro t1 _ _ _ ⟨_, _, _, ht1⟩
  refine (sameNodeWhenM_bwp (by omega) (hm0.1.mono (by omega)) (hsf0.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hM0g⟩
  refine (SemBWP.of_semWP wp_trueW).step ?_; intro t2 _ _ _ ⟨_, _, _, ht2⟩
  refine (sameNodeWhenM_bwp (by omega) (hm0.2.2.1.mono (by omega)) (hsf0.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hM0r⟩
  refine (sameD_bwp (hm0.2.2.2.2.1.mono (by omega)) (hsf0.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hM0nf⟩
  bstep lc0p1 hlc0p1
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hM0nfeq⟩
  refine (SemBWP.of_semWP wp_trueW).step ?_; intro t3 _ _ _ ⟨_, _, _, ht3⟩
  refine (sameNodeWhenM_bwp (by omega) (hm1.1.mono (by omega)) (hsf1.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hM1g⟩
  refine (SemBWP.of_semWP wp_trueW).step ?_; intro t4 _ _ _ ⟨_, _, _, ht4⟩
  refine (sameNodeWhenM_bwp (by omega) (hm1.2.2.1.mono (by omega)) (hsf1.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hM1r⟩
  refine (sameD_bwp (hm1.2.2.2.2.1.mono (by omega)) (hsf1.2.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hM1nf⟩
  bstep lc1p1 hlc1p1
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hM1nfeq⟩
  bstep maxSlots hmaxSlots
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hnf0Lt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).weaken ?_; intro _ _ _ _ ⟨_, _, hnf1Lt⟩
  have hT1 : (V t1.id).getLsbD 0 = true := by rw [ht1]; decide
  have hT2 : (V t2.id).getLsbD 0 = true := by rw [ht2]; decide
  have hT3 : (V t3.id).getLsbD 0 = true := by rw [ht3]; decide
  have hT4 : (V t4.id).getLsbD 0 = true := by rw [ht4]; decide
  refine ⟨by omega,
    ⟨(hM0g hT1).trans hf0g, (hM0r hT2).trans hf0r, (hM0nf rfl).trans hf0nf,
      by simpa [MetaW.val, hlc0p1, e1] using hM0nfeq rfl⟩,
    ⟨(hM1g hT3).trans hf1g, (hM1r hT4).trans hf1r, (hM1nf rfl).trans hf1nf,
      by simpa [MetaW.val, hlc1p1, e1] using hM1nfeq rfl⟩,
    ?_, ?_⟩
  · have h := hnf0Lt rfl; rw [hmaxSlots] at h; simpa [MetaW.val, dirDepth] using h
  · have h := hnf1Lt rfl; rw [hmaxSlots] at h; simpa [MetaW.val, dirDepth] using h

private def computeStmtAndEditM (home : Node) (e : Nat → Wire) (sf0 : StateFieldsW) (a : ActionW)
    (isEnq isDrain isUpd isTick : W .mask) (zero : Wire) : SemM Node := do
  -- Statement & `DRGDIR/EDIT/v1` binding (`w[16..20]`).
  let z : DW := ⟨zero, zero, zero, zero⟩
  let regStmt ← hashRegisterM home sf0.toprfKey a.nameKey a.mode a.ownerPin a.ctDig a.blobDig a.leaseExp a.feeNf zero
  let updStmt ← hashUpdateM home a.nameKey (e 10) a.ownerPin a.ctDig a.blobDig a.leaseExp zero
  let clkStmt ← hashClockM (e 2) zero
  let stmt0 ← selectM isUpd updStmt regStmt
  let stmt ← selectM isTick clkStmt stmt0
  let isEnqOrDrain ← orW isEnq isDrain
  let ev0 ← muxD isEnqOrDrain a.payDig z
  let evCommit ← muxD isUpd a.oldOwnerPin ev0
  let editFact ← hashEditM home (e 0) stmt evCommit zero
  sameD editFact ⟨e 16, e 17, e 18, e 19⟩
  return stmt

private theorem computeStmtAndEditM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {home : Node} (hhome : home.Lt n) {e : Nat → Wire} (he : ∀ i, (e i).id < n)
    {sf0 : StateFieldsW} (hsf0 : sf0.Lt n) {a : ActionW} (ha : a.Lt n)
    {isEnq isDrain isUpd isTick : W .mask}
    (hE : isEnq.id < n) (hD : isDrain.id < n) (hU : isUpd.id < n) (hT : isTick.id < n)
    (hEnqB : (V isEnq.id).getLsbD 0 = decide (V (e 0).id = 1#64))
    (hDrainB : (V isDrain.id).getLsbD 0 = decide (V (e 0).id = 2#64))
    (hUpdB : (V isUpd.id).getLsbD 0 = decide (V (e 0).id = 3#64))
    (hTickB : (V isTick.id).getLsbD 0 = decide (V (e 0).id = 4#64))
    {zero : Wire} (hz : zero.id < n) (e0 : V zero.id = 0#64)
    {toprfKey : D50} (hf0t : sf0.toprfKey.val V = toprfKey) :
    SemBWP mem sponge C V g true n es (computeStmtAndEditM home e sf0 a isEnq isDrain isUpd isTick zero)
      (fun stmt m _ => n ≤ m ∧ stmt.Lt m ∧ Canonical (stmt.val V) ∧
        (let evCommit : Dg :=
          if V (e 0).id = 3#64 then (a.val V).oldOwnerPin
          else if V (e 0).id = 1#64 ∨ V (e 0).id = 2#64 then (a.val V).payDig
          else Dg.zero
        (V (e 0).id = 3#64 → stmt.val V = hashUpdate P (home.val V) (a.val V).nameKey (V (e 10).id)
          (a.val V).ownerPin (a.val V).ctDig (a.val V).blobDig (a.val V).leaseExp) ∧
        (V (e 0).id = 4#64 → stmt.val V = hashClock P (V (e 2).id)) ∧
        ((V (e 0).id = 0#64 ∨ V (e 0).id = 1#64 ∨ V (e 0).id = 2#64) →
          stmt.val V = hashRegister P (home.val V) toprfKey (a.val V).nameKey (a.val V).mode
            (a.val V).ownerPin (a.val V).ctDig (a.val V).blobDig (a.val V).leaseExp (a.val V).feeNf) ∧
        (⟨V (e 16).id, V (e 17).id, V (e 18).id, V (e 19).id⟩ : Dg) =
          hashEdit P (home.val V) (V (e 0).id) (stmt.val V) evCommit)) := by
  have he0 := he 0; have he2 := he 2; have he10 := he 10
  have haMod := ha.2.1; have haLse := ha.2.2.2.2.2.1
  unfold computeStmtAndEditM
  refine (hashRegisterM_bwp hp hPlen (hhome.mono (by omega)) (hsf0.2.2.2.1.mono (by omega))
    (ha.1.mono (by omega)) (by omega) (ha.2.2.1.mono (by omega)) (ha.2.2.2.1.mono (by omega))
    (ha.2.2.2.2.1.mono (by omega)) (by omega) (ha.2.2.2.2.2.2.1.mono (by omega)) (by omega) e0).step ?_
  intro regStmt _ _ _ ⟨_, bregS, eregS, cregS⟩
  refine (hashUpdateM_bwp hp hPlen (hhome.mono (by omega)) (ha.1.mono (by omega)) (by omega)
    (ha.2.2.1.mono (by omega)) (ha.2.2.2.1.mono (by omega)) (ha.2.2.2.2.1.mono (by omega))
    (by omega) (by omega) e0).step ?_
  intro updStmt _ _ _ ⟨_, bupdS, eupdS, cupdS⟩
  refine (hashClockM_bwp hp hPlen (by omega) (by omega) e0).step ?_
  intro clkStmt _ _ _ ⟨_, bclkS, eclkS, cclkS⟩
  refine (selectM_bwp (by omega) (bupdS.mono (by omega)) (bregS.mono (by omega))).step ?_
  intro stmt0 _ _ _ ⟨_, bstmt0, estmt0⟩
  refine (selectM_bwp (by omega) (bclkS.mono (by omega)) bstmt0).step ?_
  intro stmt _ _ _ ⟨_, bstmt, estmt⟩
  bstep isEnqOrDrain hisED
  refine (muxD_bwp (by omega) (ha.2.2.2.2.2.2.2.1.mono (by omega))
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro ev0 _ _ _ ⟨_, bev0, hev0⟩
  refine (muxD_bwp (by omega) (ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (by omega)) bev0).step ?_
  intro evCommit _ _ _ ⟨_, bevC, hevC⟩
  refine (hashEditM_bwp hp hPlen (hhome.mono (by omega)) (by omega) (bstmt.mono (by omega)) bevC (by omega) e0).step ?_
  intro editFact _ _ _ ⟨_, bedF, hedF⟩
  refine (sameD_bwp bedF ⟨by dsimp; exact Nat.lt_of_lt_of_le (he 16) (by omega),
    by dsimp; exact Nat.lt_of_lt_of_le (he 17) (by omega),
    by dsimp; exact Nat.lt_of_lt_of_le (he 18) (by omega),
    by dsimp; exact Nat.lt_of_lt_of_le (he 19) (by omega)⟩).step ?_
  intro _ _ _ _ ⟨_, hEditSame⟩
  refine .pure fun _ _ _ => ⟨by omega, bstmt.mono (by omega), ?_, ?_⟩
  · rw [estmt]; cases (V isTick.id).getLsbD 0
    · rw [estmt0]; cases (V isUpd.id).getLsbD 0; exact cregS; exact cupdS
    · exact cclkS
  · have hzDg : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext e0 e0 e0 e0
    have hEvEq : evCommit.v V =
        (if V (e 0).id = 3#64 then (a.val V).oldOwnerPin
         else if V (e 0).id = 1#64 ∨ V (e 0).id = 2#64 then (a.val V).payDig
         else Dg.zero) := by
      rw [hevC, hUpdB]
      by_cases h3 : V (e 0).id = 3#64
      · simp only [h3, decide_true, ↓reduceIte, ActionW.val]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, hev0, hisED, BitVec.getLsbD_or,
          hEnqB, hDrainB, hzDg, ActionW.val]
        by_cases h12 : V (e 0).id = 1#64 ∨ V (e 0).id = 2#64
        · rcases h12 with h1 | h2
          · simp [h1]
          · simp [h2]
        · have h1 : V (e 0).id ≠ 1#64 := fun h => h12 (.inl h)
          have h2 : V (e 0).id ≠ 2#64 := fun h => h12 (.inr h)
          simp [h1, h2]
    refine ⟨fun h3 => ?_, fun h4 => ?_, fun h012 => ?_, ?_⟩
    · have hTF : (V isTick.id).getLsbD 0 = false := by rw [hTickB, h3]; decide
      have hUT : (V isUpd.id).getLsbD 0 = true := by rw [hUpdB, h3]; decide
      simp only [estmt, hTF, Bool.false_eq_true, ↓reduceIte, estmt0, hUT, eupdS, ActionW.val]
    · have hTT : (V isTick.id).getLsbD 0 = true := by rw [hTickB, h4]; decide
      simp only [estmt, hTT, ↓reduceIte, eclkS]
    · have hTF : (V isTick.id).getLsbD 0 = false := by
        rw [hTickB]; rcases h012 with h | h | h <;> rw [h] <;> decide
      have hUF : (V isUpd.id).getLsbD 0 = false := by
        rw [hUpdB]; rcases h012 with h | h | h <;> rw [h] <;> decide
      simp only [estmt, hTF, Bool.false_eq_true, ↓reduceIte, estmt0, hUF, eregS, hf0t, ActionW.val]
    · rw [← hEvEq]; exact (hEditSame rfl).symm.trans hedF

private def checkRegEnqDrainM (isRegEnqDrain isRegOrEnqGlobal isDrainGlobal modeEq2 keyGt0 keyLtMax : W .mask)
    (e : Nat → Wire) (a : ActionW) (maxExp enqMaxExp zero one limit : Wire) : SemM Unit := do
  requireEqWhenM isRegEnqDrain (e 3) one
  requireEqWhenM isRegEnqDrain (e 4) one
  requireLtWhenM isRegEnqDrain a.mode limit
  let expW7Reg ← muxW modeEq2 one zero
  requireEqWhenM isRegEnqDrain (e 7) expW7Reg
  requireEqWhenM isRegEnqDrain (e 8) a.leaseExp
  requireWhenM isRegEnqDrain keyGt0
  requireWhenM isRegEnqDrain keyLtMax
  requireLtWhenM isRegOrEnqGlobal (e 1) a.leaseExp
  requireLeWhenM isRegOrEnqGlobal a.leaseExp maxExp
  requireLeWhenM isDrainGlobal a.leaseExp enqMaxExp

private theorem checkRegEnqDrainM_bwp {web : Bool} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {isRegEnqDrain isRegOrEnqGlobal isDrainGlobal modeEq2 keyGt0 keyLtMax : W .mask}
    (hRED : isRegEnqDrain.id < n) (hRoEG : isRegOrEnqGlobal.id < n) (hDG : isDrainGlobal.id < n)
    (hM2 : modeEq2.id < n) (hK0 : keyGt0.id < n) (hKM : keyLtMax.id < n)
    {e : Nat → Wire} (he : ∀ i, (e i).id < n) {a : ActionW} (ha : a.Lt n)
    {maxExp enqMaxExp zero one limit : Wire}
    (hME : maxExp.id < n) (hEME : enqMaxExp.id < n) (hz : zero.id < n) (ho : one.id < n) (h3 : limit.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64) (hlimit : V limit.id = modeLimit web) :
    SemBWP mem sponge C V g true n es
      (checkRegEnqDrainM isRegEnqDrain isRegOrEnqGlobal isDrainGlobal modeEq2 keyGt0 keyLtMax
        e a maxExp enqMaxExp zero one limit)
      (fun _ m _ => n ≤ m ∧
        ((V isRegEnqDrain.id).getLsbD 0 = true →
          V (e 3).id = 1#64 ∧ V (e 4).id = 1#64 ∧ (V a.mode.id).toNat < (modeLimit web).toNat ∧
          V (e 7).id = (if (V modeEq2.id).getLsbD 0 then 1#64 else 0#64) ∧
          V (e 8).id = V a.leaseExp.id ∧
          (V keyGt0.id).getLsbD 0 = true ∧ (V keyLtMax.id).getLsbD 0 = true) ∧
        ((V isRegOrEnqGlobal.id).getLsbD 0 = true →
          (V (e 1).id).toNat < (V a.leaseExp.id).toNat ∧
          (V a.leaseExp.id).toNat ≤ (V maxExp.id).toNat) ∧
        ((V isDrainGlobal.id).getLsbD 0 = true →
          (V a.leaseExp.id).toNat ≤ (V enqMaxExp.id).toNat)) := by
  have he1 := he 1; have he3 := he 3; have he4 := he 4; have he7 := he 7; have he8 := he 8
  have haMod := ha.2.1; have haLse := ha.2.2.2.2.2.1
  unfold checkRegEnqDrainM
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD1⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD2⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD3⟩
  bstep expW7Reg heW7R
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD4⟩
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD5⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD6⟩
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD7⟩
  refine (requireLtWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD8⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hRD9⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).weaken ?_; intro _ _ _ _ ⟨_, hRD10⟩
  refine ⟨by omega, fun ht => ⟨(hRD1 ht).trans e1, (hRD2 ht).trans e1,
      by simpa [hlimit] using hRD3 ht, by rw [hRD4 ht, heW7R, e1, e0], hRD5 ht, hRD6 ht, hRD7 ht⟩,
    fun ht => ⟨hRD8 ht, hRD9 ht⟩, hRD10⟩

/-- Constant-shape verifier for all trees, queue, receipts, record leaves, lease policy &
payment coupling, statements, and `DRGDIR/EDIT/v1` digest `w[16..20]`. Returns `stmt`. -/
def checkActionTreesForM (web : Bool) (home : Node) (cfg : LeaseCfgW) (pay : PayW)
    (e : Nat → Wire) (sf0 sf1 : StateFieldsW) (m0 m1 : MetaW)
    (a : ActionW) (q : QueueW)
    (gapPath freePath recPath qPath qNextPath : List Node) (nfSib : Nat → DW)
    (zero one : Wire) : SemM Node := do
  checkMetaAndBoundsM sf0 sf1 m0 m1 one
  -- Branch classification.
  let two ← constW 2#64
  let three ← constW 3#64
  let four ← constW 4#64
  let five ← constW 5#64
  let isReg ← eqW (e 0) zero
  let isEnq ← eqW (e 0) one
  let isDrain ← eqW (e 0) two
  let isUpd ← eqW (e 0) three
  let isTick ← eqW (e 0) four
  let refZero ← eqW (e 12) zero
  let isAdd ← orW isReg (← andW isDrain refZero)
  let isRefuse ← andW isDrain (← ~w refZero)
  let isRegEnqDrain ← orW (← orW isReg isEnq) isDrain
  let w9Zero ← eqW (e 9) zero
  let w9NonZero ← ~w w9Zero
  let isFreshAdd ← andW isAdd w9Zero
  let isReplaceAdd ← andW isAdd w9NonZero
  requireW (← orW (← orW isAdd isEnq) (← orW isRefuse (← orW isUpd isTick)))
  requireWhenM (← ~w isRefuse) refZero
  requireEqW (e 11) one
  -- Queue & receipts checks.
  checkQueueAndReceiptsM isReg isEnq isDrain isUpd isTick isRefuse e sf0 sf1 a q qPath qNextPath zero one
  -- Statement & `DRGDIR/EDIT/v1` binding (`w[16..20]`).
  let stmt ← computeStmtAndEditM home e sf0 a isEnq isDrain isUpd isTick zero
  -- Canonical record, gap, and nullifier openings.
  let z : DW := ⟨zero, zero, zero, zero⟩
  checkCanonicalM a.nameKey
  let zNode ← zeroNodeM
  let mNode ← max400NodeM
  let oldGapLeaf ← gapM a.lo a.hi
  let leftGapLeaf ← gapM a.lo a.nameKey
  let emptyGapLeaf ← gapM zNode zNode
  let rightGapLeaf ← gapM a.nameKey a.hi
  let oldGapRoot ← pathM gapPath a.gapIdx oldGapLeaf
  let midGapRoot ← pathM gapPath a.gapIdx leftGapLeaf
  let emptyGapRoot ← pathM freePath m0.nextFree emptyGapLeaf
  let newGapRoot ← pathM freePath m0.nextFree rightGapLeaf
  let recMode ← muxW isUpd a.oldMode a.mode
  let oldRecComputed ← hashRecLeafM a.nameKey a.oldMode a.oldSeq a.oldOwnerPin a.oldCtDig a.oldBlobDig a.oldLeaseExp zero
  let newRecComputed ← hashRecLeafM a.nameKey recMode (e 10) a.ownerPin a.ctDig a.blobDig a.leaseExp zero
  let recIdx ← muxW isFreshAdd m0.nextFree a.gapIdx
  let oldRecLeaf ← selectM isFreshAdd zNode oldRecComputed
  let oldRecRoot ← pathM recPath recIdx oldRecLeaf
  let newRecRoot ← pathM recPath recIdx newRecComputed
  let spentLeaf : DW := ⟨one, zero, zero, zero⟩
  let (nfOldRoot, nfNewRoot) ← dualPath256M a.feeNf z spentLeaf nfSib
  let keyGt0 ← lt50MaskM zNode a.nameKey
  let keyLtMax ← lt50MaskM a.nameKey mNode
  let loLtKey ← lt50MaskM a.lo a.nameKey
  let keyLtHi ← lt50MaskM a.nameKey a.hi
  let loLtHi ← lt50MaskM a.lo a.hi
  let loEqKey ← eqNodeMaskM a.lo a.nameKey
  -- F3 / F6 lease bounds, grace window, and atomic payment coupling.
  let maxExp ← satAddM (e 1) cfg.maxTerm
  let enqMaxExp ← satAddM a.enqSlot cfg.maxTerm
  let graceEnd ← satAddM a.oldLeaseExp cfg.graceSlots
  let modeEq2 ← eqW a.mode two
  let oldModeEq2 ← eqW a.oldMode two
  let isLapsedPair ← andW (← andW oldModeEq2 modeEq2) (← ltW graceEnd (e 1))
  let isRegOrEnqGlobal ← andW (← orW isReg isEnq) modeEq2
  let isDrainGlobal ← andW isDrain modeEq2
  let isUpdGlobal ← andW isUpd oldModeEq2
  let isUnpaidActive ← andW (← ltW (e 1) a.oldLeaseExp) (← eqW a.leaseExp a.oldLeaseExp)
  let isPaidRenewal ← andW isUpdGlobal (← ~w isUnpaidActive)
  let needsPay ← orW isRegOrEnqGlobal isPaidRenewal
  checkLeasePayM needsPay stmt cfg pay zero
  checkRegEnqDrainM isRegEnqDrain isRegOrEnqGlobal isDrainGlobal modeEq2 keyGt0 keyLtMax
    e a maxExp enqMaxExp zero one (if web then four else three)
  checkFreshAddM isFreshAdd modeEq2 loLtKey keyLtHi e sf0 sf1 m0 m1 a
    oldGapRoot midGapRoot emptyGapRoot newGapRoot oldRecRoot newRecRoot nfOldRoot nfNewRoot zero one
  checkReplaceUpdM isReplaceAdd isUpd isPaidRenewal loEqKey loLtHi isLapsedPair oldModeEq2
    e sf0 sf1 m0 m1 a oldGapRoot oldRecRoot newRecRoot nfOldRoot nfNewRoot graceEnd maxExp zero one (if web then four else three)
  checkIdleRefuseM isEnq isTick isRefuse w9Zero w9NonZero loLtKey keyLtHi loEqKey loLtHi isLapsedPair
    e sf0 sf1 m0 m1 a oldGapRoot oldRecRoot nfOldRoot nfNewRoot zero one two three four five
  return stmt

abbrev checkActionTreesM := checkActionTreesForM false

set_option maxHeartbeats 4000000 in
theorem checkActionTreesM_bwp {web : Bool} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked} {P : Permutation}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge)
    (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {home : Node} (hhome : home.Lt n)
    {cfg : LeaseCfgW} (hcfg : cfg.Lt n) {pay : PayW} (hpay : pay.Lt n)
    {e : Nat → Wire} (he : ∀ i, (e i).id < n)
    {sf0 sf1 : StateFieldsW} (hsf0 : sf0.Lt n) (hsf1 : sf1.Lt n)
    {m0 m1 : MetaW} (hm0 : m0.Lt n) (hm1 : m1.Lt n)
    {a : ActionW} (ha : a.Lt n) {q : QueueW} (hq : q.Lt n)
    {gapPath freePath recPath qPath qNextPath : List Node}
    (hgLen : gapPath.length = dirDepth) (hfLen : freePath.length = dirDepth)
    (hrLen : recPath.length = dirDepth) (hqLen : qPath.length = dirDepth)
    (hqnLen : qNextPath.length = dirDepth)
    (hgP : ∀ u ∈ gapPath, u.Lt n) (hfP : ∀ u ∈ freePath, u.Lt n)
    (hrP : ∀ u ∈ recPath, u.Lt n) (hqP : ∀ u ∈ qPath, u.Lt n) (hqnP : ∀ u ∈ qNextPath, u.Lt n)
    {nfSib : Nat → DW} (hnfS : ∀ i, i < 256 → (nfSib i).Lt n)
    {zero one : Wire} (hz : zero.id < n) (ho : one.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64)
    {f0 f1 : StateFields}
    (hf0g : sf0.gapRoot.val V = f0.gapRoot) (hf0r : sf0.recRoot.val V = f0.recRoot)
    (hf0q : sf0.queueHead.val V = f0.queueHead) (hf0t : sf0.toprfKey.val V = f0.toprfKey)
    (hf0nf : sf0.nfRoot.v V = f0.nfRoot) (hf0rc : sf0.receiptsRoot.val V = f0.receiptsRoot)
    (hf0w : V sf0.window.id = f0.window)
    (hf1g : sf1.gapRoot.val V = f1.gapRoot) (hf1r : sf1.recRoot.val V = f1.recRoot)
    (hf1q : sf1.queueHead.val V = f1.queueHead) (hf1nf : sf1.nfRoot.v V = f1.nfRoot)
    (hf1rc : sf1.receiptsRoot.val V = f1.receiptsRoot) :
    SemBWP mem sponge C V g true n es
      (checkActionTreesForM web home cfg pay e sf0 sf1 m0 m1 a q gapPath freePath recPath qPath qNextPath nfSib zero one)
      (fun stmt m _ => n ≤ m ∧ stmt.Lt m ∧
        ∃ nfPath : List Dg,
          ActionTreesFor web H Q P (home.val V) (cfg.val V) (pay.val V) (fun i => V (e i).id) f0 f1
            (m0.val V) (m1.val V) (a.val V) (q.val V) (stmt.val V)
            (gapPath.map (Node.val V)) (freePath.map (Node.val V)) (recPath.map (Node.val V))
            (qPath.map (Node.val V)) (qNextPath.map (Node.val V)) nfPath) := by
  have he0 := he 0; have he1 := he 1; have he2 := he 2; have he3 := he 3
  have he4 := he 4; have he5 := he 5; have he6 := he 6; have he7 := he 7
  have he8 := he 8; have he9 := he 9; have he10 := he 10; have he11 := he 11
  have he12 := he 12; have he13 := he 13; have he14 := he 14; have he15 := he 15
  have hm0nf := hm0.2.1; have hm0lc := hm0.2.2.2.1
  have hm1nf := hm1.2.1; have hm1lc := hm1.2.2.2.1
  have haMod := ha.2.1; have haLse := ha.2.2.2.2.2.1; have haEnq := ha.2.2.2.2.2.2.2.2.1
  have haGap := ha.2.2.2.2.2.2.2.2.2.2.2.1; have haOM := ha.2.2.2.2.2.2.2.2.2.2.2.2.1
  have haOS := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have haOLse := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcLP := hcfg.2.1; have hcMT := hcfg.2.2.1; have hcGr := hcfg.2.2.2
  unfold checkActionTreesForM
  refine (checkMetaAndBoundsM_bwp hsf0 hsf1 hm0 hm1 ho e1 hf0g hf0r hf0nf hf1g hf1r hf1nf).step ?_
  intro _ _ _ _ ⟨_, hMeta0, hMeta1, hnf0Bnd, hnf1Bnd⟩
  bstep two htwo; bstep three hthree; bstep four hfour; bstep five hfive
  bstep isReg hisReg; bstep isEnq hisEnq; bstep isDrain hisDrain; bstep isUpd hisUpd; bstep isTick hisTick
  bstep refZero hrefZero; bstep drainAcc hdrainAcc; bstep isAdd hisAdd
  bstep refNz hrefNz; bstep isRefuse hisRefuse; bstep isRegEnq hisRE; bstep isRegEnqDrain hisRED
  bstep w9Zero hw9Z; bstep w9NonZero hw9NZ; bstep isFreshAdd hisFresh; bstep isReplaceAdd hisRepl
  bstep o1 ho1; bstep o2 ho2; bstep o3 ho3; bstep oAll hoAll
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hBranch⟩
  bstep notRef hnotRef
  refine (requireWhenM_bwp (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hNotRefZ⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hw11⟩
  have hRegB : (V isReg.id).getLsbD 0 = decide (V (e 0).id = 0#64) := by rw [hisReg, e0, maskOf_getLsbD_zero]
  have hEnqB : (V isEnq.id).getLsbD 0 = decide (V (e 0).id = 1#64) := by rw [hisEnq, e1, maskOf_getLsbD_zero]
  have hDrainB : (V isDrain.id).getLsbD 0 = decide (V (e 0).id = 2#64) := by rw [hisDrain, htwo, maskOf_getLsbD_zero]
  have hUpdB : (V isUpd.id).getLsbD 0 = decide (V (e 0).id = 3#64) := by rw [hisUpd, hthree, maskOf_getLsbD_zero]
  have hTickB : (V isTick.id).getLsbD 0 = decide (V (e 0).id = 4#64) := by rw [hisTick, hfour, maskOf_getLsbD_zero]
  have hRefZB : (V refZero.id).getLsbD 0 = decide (V (e 12).id = 0#64) := by rw [hrefZero, e0, maskOf_getLsbD_zero]
  have hW9ZB : (V w9Zero.id).getLsbD 0 = decide (V (e 9).id = 0#64) := by rw [hw9Z, e0, maskOf_getLsbD_zero]
  have hW9NZB : (V w9NonZero.id).getLsbD 0 = true ↔ V (e 9).id ≠ 0#64 := by
    rw [hw9NZ, BitVec.getLsbD_not, hW9ZB]; simp
  have hAddB : (V isAdd.id).getLsbD 0 = true ↔ V (e 0).id = 0#64 ∨ (V (e 0).id = 2#64 ∧ V (e 12).id = 0#64) := by
    rw [hisAdd, BitVec.getLsbD_or, hdrainAcc, BitVec.getLsbD_and, hRegB, hDrainB, hRefZB]
    simp [Bool.or_eq_true, Bool.and_eq_true]
  have hFreshB : (V isFreshAdd.id).getLsbD 0 = true ↔ (V (e 0).id = 0#64 ∨ (V (e 0).id = 2#64 ∧ V (e 12).id = 0#64)) ∧ V (e 9).id = 0#64 := by
    rw [hisFresh, BitVec.getLsbD_and, Bool.and_eq_true, hAddB, hW9ZB, decide_eq_true_eq]
  have hReplB : (V isReplaceAdd.id).getLsbD 0 = true ↔ (V (e 0).id = 0#64 ∨ (V (e 0).id = 2#64 ∧ V (e 12).id = 0#64)) ∧ V (e 9).id ≠ 0#64 := by
    rw [hisRepl, BitVec.getLsbD_and, Bool.and_eq_true, hAddB, hW9NZB]
  have hRefB : (V isRefuse.id).getLsbD 0 = true ↔ V (e 0).id = 2#64 ∧ V (e 12).id ≠ 0#64 := by
    rw [hisRefuse, BitVec.getLsbD_and, hrefNz, BitVec.getLsbD_not, hDrainB, hRefZB]
    simp [Bool.and_eq_true]
  have hREDB : (V isRegEnqDrain.id).getLsbD 0 = true ↔ V (e 0).id = 0#64 ∨ V (e 0).id = 1#64 ∨ V (e 0).id = 2#64 := by
    rw [hisRED, BitVec.getLsbD_or, hisRE, BitVec.getLsbD_or, hRegB, hEnqB, hDrainB]; simp [Bool.or_eq_true, or_assoc]
  -- Queue & receipts
  refine (checkQueueAndReceiptsM_bwp hp hPlen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i => Nat.lt_of_lt_of_le (he i) (by omega)) hRegB hEnqB hDrainB hUpdB hTickB hRefB
    (hsf0.mono (by omega)) (hsf1.mono (by omega)) (ha.mono (by omega)) (hq.mono (by omega))
    hqLen hqnLen (fun u hu => (hqP u hu).mono (by omega)) (fun u hu => (hqnP u hu).mono (by omega))
    (by omega) (by omega) e0 e1 hf0q hf0rc hf0w hf1q hf1rc).step ?_
  intro _ _ _ _ ⟨_, hQR⟩
  -- Statement & `DRGDIR/EDIT/v1`
  refine (computeStmtAndEditM_bwp hp hPlen (hhome.mono (by omega))
    (fun i => Nat.lt_of_lt_of_le (he i) (by omega)) (hsf0.mono (by omega)) (ha.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) hEnqB hDrainB hUpdB hTickB
    (by omega) e0 hf0t).step ?_
  intro stmt _ _ _ ⟨_, bstmt, hCanStmt, hStmtEdit⟩
  -- Canonical record, gap, and nullifier openings
  refine (checkCanonicalM_bwp (ha.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hCanName⟩
  refine zeroNodeM_bwp.step ?_; intro zNode _ _ _ ⟨_, bzN, ezN⟩
  refine max400NodeM_bwp.step ?_; intro mNode _ _ _ ⟨_, bmN, emN⟩
  refine (gapM_bwp hp (ha.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (ha.2.2.2.2.2.2.2.2.2.2.1.mono (by omega))).step ?_
  intro oldGapLeaf _ _ _ ⟨_, bogL, hCanLo, hCanHi, eogL, _⟩
  refine (gapM_bwp hp (ha.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (ha.1.mono (by omega))).step ?_
  intro leftGapLeaf _ _ _ ⟨_, blgL, _, _, elgL, _⟩
  refine (gapM_bwp hp (bzN.mono (by omega)) (bzN.mono (by omega))).step ?_
  intro emptyGapLeaf _ _ _ ⟨_, begL, _, _, eegL, _⟩
  refine (gapM_bwp hp (ha.1.mono (by omega)) (ha.2.2.2.2.2.2.2.2.2.2.1.mono (by omega))).step ?_
  intro rightGapLeaf _ _ _ ⟨_, brgL, _, _, ergL, _⟩
  refine (pathM_bwp hp gapPath (by omega) (bogL.mono (by omega)) (fun u hu => (hgP u hu).mono (by omega))).step ?_
  intro oldGapRoot _ _ _ ⟨_, bogR, hgapIdxLt, hCanGP, eogR⟩
  refine (pathM_bwp hp gapPath (by omega) (blgL.mono (by omega)) (fun u hu => (hgP u hu).mono (by omega))).step ?_
  intro midGapRoot _ _ _ ⟨_, bmgR, _, _, emgR⟩
  refine (pathM_bwp hp freePath (by omega) (begL.mono (by omega)) (fun u hu => (hfP u hu).mono (by omega))).step ?_
  intro emptyGapRoot _ _ _ ⟨_, begR, _, hCanFP, eegR⟩
  refine (pathM_bwp hp freePath (by omega) (brgL.mono (by omega)) (fun u hu => (hfP u hu).mono (by omega))).step ?_
  intro newGapRoot _ _ _ ⟨_, bngR, _, _, engR⟩
  bstep recMode hrecMode
  refine (hashRecLeafM_bwp hp hPlen (ha.1.mono (by omega)) (by omega) (by omega)
    (ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (by omega))
    (ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (by omega) (by omega) e0).step ?_
  intro oldRecC _ _ _ ⟨_, borC, eorC, _⟩
  refine (hashRecLeafM_bwp hp hPlen (ha.1.mono (by omega)) (by omega) (by omega)
    (ha.2.2.1.mono (by omega)) (ha.2.2.2.1.mono (by omega)) (ha.2.2.2.2.1.mono (by omega))
    (by omega) (by omega) e0).step ?_
  intro newRecC _ _ _ ⟨_, bnrC, enrC, _⟩
  bstep recIdx hrecIdx
  refine (selectM_bwp (by omega) (bzN.mono (by omega)) (borC.mono (by omega))).step ?_
  intro oldRecLeaf _ _ _ ⟨_, borL, eorL⟩
  refine (pathM_bwp hp recPath (by omega) borL (fun u hu => (hrP u hu).mono (by omega))).step ?_
  intro oldRecRoot _ _ _ ⟨_, borR, _, hCanRP, eorR⟩
  refine (pathM_bwp hp recPath (by omega) (bnrC.mono (by omega)) (fun u hu => (hrP u hu).mono (by omega))).step ?_
  intro newRecRoot _ _ _ ⟨_, bnrR, _, _, enrR⟩
  refine (dualPath256M_bwp hs (ha.2.2.2.2.2.2.1.mono (by omega))
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    (fun i hi => (hnfS i hi).mono (by omega))).step ?_
  intro nfRoots _ _ _ ⟨_, bnf0, bnf1, nfPath, hnfLen, hnfPath0, hnfPath1⟩
  refine (lt50MaskM_bwp (bzN.mono (by omega)) (ha.1.mono (by omega))).step ?_; intro keyGt0 _ _ _ ⟨_, _, hkGt0⟩
  refine (lt50MaskM_bwp (ha.1.mono (by omega)) (bmN.mono (by omega))).step ?_; intro keyLtMax _ _ _ ⟨_, _, hkLtM⟩
  refine (lt50MaskM_bwp (ha.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (ha.1.mono (by omega))).step ?_; intro loLtKey _ _ _ ⟨_, _, hloLtK⟩
  refine (lt50MaskM_bwp (ha.1.mono (by omega)) (ha.2.2.2.2.2.2.2.2.2.2.1.mono (by omega))).step ?_; intro keyLtHi _ _ _ ⟨_, _, hkLtHi⟩
  refine (lt50MaskM_bwp (ha.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (ha.2.2.2.2.2.2.2.2.2.2.1.mono (by omega))).step ?_; intro loLtHi _ _ _ ⟨_, _, hloLtHi⟩
  refine (eqNodeMaskM_bwp (ha.2.2.2.2.2.2.2.2.2.1.mono (by omega)) (ha.1.mono (by omega))).step ?_; intro loEqKey _ _ _ ⟨_, _, hloEqK⟩
  -- F3 / F6 lease bounds, grace window, and atomic payment coupling
  refine (satAddM_bwp (by omega) (by omega)).step ?_; intro maxExp _ _ _ ⟨_, bmaxE, hmaxE⟩
  refine (satAddM_bwp (by omega) (by omega)).step ?_; intro enqMaxExp _ _ _ ⟨_, benqMaxE, henqMaxE⟩
  refine (satAddM_bwp (by omega) (by omega)).step ?_; intro graceEnd _ _ _ ⟨_, bgraceE, hgraceE⟩
  bstep modeEq2 hm2; bstep oldModeEq2 hom2
  bstep bothMode2 hbm2; bstep pastGrace hpg; bstep isLapsedPair hisLapsed
  bstep isRegOrEnq hisRoE; bstep isRegOrEnqGlobal hisRoEG
  bstep isDrainGlobal hisDG
  bstep isUpdGlobal hisUG
  bstep clkLtOld hclo; bstep expEqOld heo; bstep isUnpaidActive hisUnp
  bstep notUnpaid hnUnp; bstep isPaidRenewal hisPR; bstep needsPay hneedsP
  refine (checkLeasePayM_bwp hs (by omega) (bstmt.mono (by omega)) (hcfg.mono (by omega))
    (hpay.mono (by omega)) (by omega) e0).step ?_; intro _ _ _ _ ⟨_, hLeasePay⟩
  -- Both registration and update use the same static policy.
  have hlimit : V (if web then four else three).id = modeLimit web := by
    cases web
    · exact hthree
    · exact hfour
  refine (checkRegEnqDrainM_bwp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i => Nat.lt_of_lt_of_le (he i) (by omega)) (ha.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) (by split <;> omega) e0 e1 hlimit).step ?_
  intro _ _ _ _ ⟨_, hRDF, hRoEGF, hDGF⟩
  -- Delegate the 3 modular constraint blocks
  refine (checkFreshAddM_bwp (by omega) (by omega) (by omega) (by omega)
    (fun i => Nat.lt_of_lt_of_le (he i) (by omega))
    (hsf0.mono (by omega)) (hsf1.mono (by omega)) (hm0.mono (by omega)) (hm1.mono (by omega))
    (ha.mono (by omega)) (bogR.mono (by omega)) (bmgR.mono (by omega)) (begR.mono (by omega))
    (bngR.mono (by omega)) (borR.mono (by omega)) (bnrR.mono (by omega))
    (bnf0.mono (by omega)) (bnf1.mono (by omega)) (by omega) (by omega) e0 e1).step ?_
  intro _ _ _ _ ⟨_, hFreshF⟩
  refine (checkReplaceUpdM_bwp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i => Nat.lt_of_lt_of_le (he i) (by omega))
    (hsf0.mono (by omega)) (hsf1.mono (by omega)) (hm0.mono (by omega)) (hm1.mono (by omega))
    (ha.mono (by omega)) (bogR.mono (by omega)) (borR.mono (by omega)) (bnrR.mono (by omega))
    (bnf0.mono (by omega)) (bnf1.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) (by split <;> omega) e0 e1 hlimit).step ?_
  intro _ _ _ _ ⟨_, hReplF, hUpdF, hRenF⟩
  refine (checkIdleRefuseM_bwp (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i => Nat.lt_of_lt_of_le (he i) (by omega))
    (hsf0.mono (by omega)) (hsf1.mono (by omega)) (hm0.mono (by omega)) (hm1.mono (by omega))
    (ha.mono (by omega)) (bogR.mono (by omega)) (borR.mono (by omega))
    (bnf0.mono (by omega)) (bnf1.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    e0 e1 htwo hthree hfour hfive hW9ZB hW9NZB).step ?_
  intro _ _ _ _ ⟨_, hIdleF, hEnqF, hTickF, hRefF⟩
  refine .pure fun _ _ _ => ⟨by omega, bstmt.mono (by omega), nfPath, ?_⟩
  have hzDg : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext e0 e0 e0 e0
  have hSpentDg : (⟨one, zero, zero, zero⟩ : DW).v V = spentNfLeaf := Dg.ext e1 e0 e0 e0
  rw [hzDg] at hnfPath0; rw [hSpentDg] at hnfPath1
  have hM2B : (V modeEq2.id).getLsbD 0 = decide (V a.mode.id = 2#64) := by rw [hm2, htwo, maskOf_getLsbD_zero]
  have hOM2B : (V oldModeEq2.id).getLsbD 0 = decide (V a.oldMode.id = 2#64) := by rw [hom2, htwo, maskOf_getLsbD_zero]
  have hLapB : (V isLapsedPair.id).getLsbD 0 = true ↔ LapsedGlobalPair (V cfg.graceSlots.id) (V (e 1).id) (a.val V) := by
    rw [hisLapsed, BitVec.getLsbD_and, hbm2, BitVec.getLsbD_and, hOM2B, hM2B, hpg, hgraceE, maskOf_getLsbD_zero]
    simp [Bool.and_eq_true, LapsedGlobalPair, ActionW.val, and_assoc]
  exact {
    metaMatchesSf0 := hMeta0
    metaMatchesSf1 := hMeta1
    gapLen := by simp [hgLen]
    freeLen := by simp [hfLen]
    recLen := by simp [hrLen]
    nfLen := hnfLen
    canLo := hCanLo
    canHi := hCanHi
    canName := hCanName
    canStmt := hCanStmt
    canGapPath := fun s hs => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs; exact hCanGP u hu
    canFreePath := fun s hs => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs; exact hCanFP u hu
    canRecPath := fun s hs => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs; exact hCanRP u hu
    gapIdxBound := by simpa [hgLen, ActionW.val] using hgapIdxLt
    nextFree0Bound := hnf0Bnd
    nextFree1Bound := hnf1Bnd
    validBranch := by
      have hr := hBranch rfl
      rw [hoAll, BitVec.getLsbD_or, ho1, BitVec.getLsbD_or, ho3, BitVec.getLsbD_or, ho2, BitVec.getLsbD_or] at hr
      simp only [Bool.or_eq_true, hAddB, hRefB, hEnqB, hUpdB, hTickB, decide_eq_true_iff] at hr
      rcases hr with (h1 | h2) | (h3 | h4 | h5)
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl h3))
      · exact .inr (.inr (.inr (.inl h4)))
      · exact .inr (.inr (.inr (.inr h5)))
    refusalZeroUnlessRefused := fun hnr => by
      have hf : (V isRefuse.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hnr (hRefB.mp h)
      have ht : (V notRef.id).getLsbD 0 = true := by rw [hnotRef, BitVec.getLsbD_not, hf]; rfl
      have h := hNotRefZ ht; rw [hRefZB] at h; exact of_decide_eq_true h
    w11One := (hw11 rfl).trans e1
    stmtAndEdit := hStmtEdit
    queueReceipts := hQR
    onRegEnqDrain := fun hred => by
      have ht := hREDB.mpr hred
      obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩ := hRDF ht
      rw [hkGt0, ezN, d50Zero_toNat] at hR6
      rw [hkLtM, emN] at hR7
      have hw7 : V (e 7).id = if V a.mode.id = 2#64 then 1#64 else 0#64 := by
        rw [hR4, hM2B]; by_cases hm : V a.mode.id = 2#64 <;> simp [hm]
      refine ⟨hR1, hR2, hR3, hw7, hR5, of_decide_eq_true hR6, of_decide_eq_true hR7, fun hre hm2 => ?_, fun hd hm2 => ?_⟩
      · dsimp only [ActionW.val] at hm2
        have hroeg : (V isRegOrEnqGlobal.id).getLsbD 0 = true := by
          rw [hisRoEG, BitVec.getLsbD_and, hisRoE, BitVec.getLsbD_or, hRegB, hEnqB, hM2B, hm2]
          rcases hre with h0 | h1
          · simp [h0]
          · simp [h1]
        have hnpT : (V needsPay.id).getLsbD 0 = true := by rw [hneedsP, BitVec.getLsbD_or, hroeg]; rfl
        obtain ⟨h8, h9⟩ := hRoEGF hroeg
        exact ⟨h8, by simpa [hmaxE, LeaseCfgW.val, ActionW.val] using h9, hLeasePay hnpT⟩
      · dsimp only [ActionW.val] at hm2
        have hdg : (V isDrainGlobal.id).getLsbD 0 = true := by
          rw [hisDG, BitVec.getLsbD_and, hDrainB, hd, hM2B, hm2]; rfl
        simpa [henqMaxE, LeaseCfgW.val, ActionW.val] using hDGF hdg
    onFreshAdd := fun hfa => by
      have haT := hFreshB.mpr hfa
      have hUF : (V isUpd.id).getLsbD 0 = false := by
        rw [hUpdB]
        rcases hfa.1 with h0 | ⟨h2, _⟩
        · rw [h0]; decide
        · rw [h2]; decide
      have hRM : V recMode.id = V a.mode.id := by rw [hrecMode, hUF]; rfl
      have hRI : V recIdx.id = V m0.nextFree.id := by rw [hrecIdx, haT]; rfl
      have hORL : oldRecLeaf.val V = d50Zero := by rw [eorL, haT, ezN]; rfl
      obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, hA13, hA14, hA15, hA16, hA17⟩ := hFreshF haT
      refine ⟨of_decide_eq_true (hloLtK.symm.trans hA1),
        of_decide_eq_true (hkLtHi.symm.trans hA2), hA3,
        by simpa [eogR, eogL, hf0g, ActionW.val] using hA4,
        by simpa [eegR, eegL, ezN, emgR, elgL, ActionW.val, MetaW.val] using hA5,
        by simpa [engR, ergL, hf1g, ActionW.val, MetaW.val] using hA6,
        hA7,
        by simpa [eorR, hRI, hORL, hf0r, MetaW.val] using hA8,
        by simpa [enrR, hRI, enrC, hRM, hA16, hf1r, ActionW.val, MetaW.val] using hA9,
        by simpa [hf0nf, hA10, ActionW.val] using hnfPath0,
        by simpa [hf1nf, hA11, ActionW.val] using hnfPath1,
        fun hm2 => hA12 (by dsimp only [ActionW.val] at hm2; rw [hM2B, hm2]; rfl),
        hA13, hA14, hA15, hA16, hA17⟩
    onReplaceAdd := fun hra => by
      have hrT := hReplB.mpr hra
      have hFrF : (V isFreshAdd.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hra.2 (hFreshB.mp h).2
      have hUF : (V isUpd.id).getLsbD 0 = false := by
        rw [hUpdB]
        rcases hra.1 with h0 | ⟨h2, _⟩
        · rw [h0]; decide
        · rw [h2]; decide
      have hRM : V recMode.id = V a.mode.id := by rw [hrecMode, hUF]; rfl
      have hRI : V recIdx.id = V a.gapIdx.id := by rw [hrecIdx, hFrF]; rfl
      have hORL : oldRecLeaf.val V = oldRecC.val V := by rw [eorL, hFrF]; rfl
      obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11, hP12, hP13, hP14, hP15, hP16, hP17, hP18, hP19, hP20, hP21, hP22⟩ := hReplF hrT
      refine ⟨by simpa [hf1g, hf0g] using hP1, hP2, hP3, hP4,
        hloEqK.mp hP5, of_decide_eq_true (hloLtHi.symm.trans hP6),
        by simpa [eogR, eogL, hf0g, ActionW.val] using hP7,
        by simpa [eorR, hRI, hORL, eorC, hf0r, ActionW.val] using hP8,
        by simpa [enrR, hRI, enrC, hRM, hf1r, ActionW.val] using hP9,
        hLapB.mp hP10, hP11, hP12,
        by simpa [hf0nf, hP13, ActionW.val] using hnfPath0,
        by simpa [hf1nf, hP14, ActionW.val] using hnfPath1,
        hP15, hP16, hP17, hP18, hP19, hP20, hP21, hP22⟩
    onUpdate := fun hupd => by
      have huT : (V isUpd.id).getLsbD 0 = true := by rw [hUpdB, hupd]; decide
      have hFrF : (V isFreshAdd.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
        rcases (hFreshB.mp h).1 with h0 | ⟨h2, _⟩
        · rw [hupd] at h0; cases h0
        · rw [hupd] at h2; cases h2
      have hRM : V recMode.id = V a.oldMode.id := by rw [hrecMode, huT]; rfl
      have hRI : V recIdx.id = V a.gapIdx.id := by rw [hrecIdx, hFrF]; rfl
      have hORL : oldRecLeaf.val V = oldRecC.val V := by rw [eorL, hFrF]; rfl
      obtain ⟨hU1, hU2, hU3, hU4, hU5, hU6, hU7, hU8, hU9, hU10, hU11, hU12, hU13, hU14, hU15, hU16, hU17, hU18, hU19, hU20⟩ := hUpdF huT
      have hw7 : V (e 7).id = if V a.oldMode.id = 2#64 then 1#64 else 0#64 := by
        rw [hU16, hOM2B]; by_cases hm : V a.oldMode.id = 2#64 <;> simp [hm]
      refine ⟨by simpa [hf1g, hf0g] using hU1, hU2, by simpa [hf1nf, hf0nf] using hU3,
        hU4, hU5, hloEqK.mp hU6, of_decide_eq_true (hloLtHi.symm.trans hU7),
        by simpa [eogR, eogL, hf0g, ActionW.val] using hU8,
        by simpa [eorR, hRI, hORL, eorC, hf0r, ActionW.val] using hU9,
        by simpa [enrR, hRI, enrC, hRM, hf1r, ActionW.val] using hU10,
        hU11, hU12, fun hom2eq => ?_, hU13, hU14, hU15, hw7, hU17, hU18, hU19, hU20⟩
      dsimp only [ActionW.val] at hom2eq
      by_cases hunp : (V isUnpaidActive.id).getLsbD 0 = true
      · rw [hisUnp, BitVec.getLsbD_and, hclo, heo, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at hunp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hunp
        exact .inl hunp
      · have hF : (V isUnpaidActive.id).getLsbD 0 = false := Bool.eq_false_iff.mpr hunp
        have hprT : (V isPaidRenewal.id).getLsbD 0 = true := by
          rw [hisPR, BitVec.getLsbD_and, hisUG, BitVec.getLsbD_and, huT, hOM2B, hom2eq, hnUnp, BitVec.getLsbD_not, hF]; rfl
        have hnpT : (V needsPay.id).getLsbD 0 = true := by rw [hneedsP, BitVec.getLsbD_or, hprT]; simp
        obtain ⟨hURen1, hURen2, hURen3⟩ := hRenF hprT
        exact .inr ⟨by simpa [hgraceE, LeaseCfgW.val, ActionW.val] using hURen1,
          hURen2, by simpa [hmaxE, LeaseCfgW.val, ActionW.val] using hURen3, hLeasePay hnpT⟩
    onEnqueue := fun henq => by
      have heT : (V isEnq.id).getLsbD 0 = true := by rw [hEnqB, henq]; decide
      obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := hIdleF (.inl heT)
      obtain ⟨hEnqC, hEnq13⟩ := hEnqF heT
      exact ⟨by simpa [hf1g, hf0g] using hI1, by simpa [hf1r, hf0r] using hI2,
        by simpa [hf1nf, hf0nf] using hI3, hI4, hEnqC, hEnq13, hI5⟩
    onTick := fun htick => by
      have htT : (V isTick.id).getLsbD 0 = true := by rw [hTickB, htick]; decide
      obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := hIdleF (.inr htT)
      obtain ⟨hTickLC, hTick12, hTick213⟩ := hTickF htT
      exact ⟨by simpa [hf1g, hf0g] using hI1, by simpa [hf1r, hf0r] using hI2,
        by simpa [hf1nf, hf0nf] using hI3, hI4, hTickLC, hTick12, hTick213, hI5⟩
    onRefuse := fun href => by
      have hrT := hRefB.mpr href
      have hFrF : (V isFreshAdd.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
        rcases (hFreshB.mp h).1 with h0 | ⟨_, h12⟩
        · rw [href.1] at h0; cases h0
        · exact href.2 h12
      have hRI : V recIdx.id = V a.gapIdx.id := by rw [hrecIdx, hFrF]; rfl
      have hORL : oldRecLeaf.val V = oldRecC.val V := by rw [eorL, hFrF]; rfl
      obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hR3F, hR4F, hR5F, hR45F⟩ := hRefF hrT
      have hShared : (V (e 12).id = 4#64 ∨ V (e 12).id = 5#64) →
          (V (e 9).id = 0#64 → (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
            d50ToNat (a.lo.val V) < d50ToNat (a.nameKey.val V) ∧ d50ToNat (a.nameKey.val V) < d50ToNat (a.hi.val V) ∧
            path P (gapPath.map (Node.val V)) (V a.gapIdx.id) (pair P 26 (a.lo.val V) (a.hi.val V)) = f0.gapRoot) ∧
          (V (e 9).id ≠ 0#64 → 0 < (V a.gapIdx.id).toNat ∧ (V a.gapIdx.id).toNat < (V m0.nextFree.id).toNat ∧
            a.lo.val V = a.nameKey.val V ∧ d50ToNat (a.lo.val V) < d50ToNat (a.hi.val V) ∧
            path P (gapPath.map (Node.val V)) (V a.gapIdx.id) (pair P 26 (a.lo.val V) (a.hi.val V)) = f0.gapRoot ∧
            path P (recPath.map (Node.val V)) (V a.gapIdx.id)
              (hashRecLeaf P (a.nameKey.val V) (V a.oldMode.id) (V a.oldSeq.id)
                (a.oldOwnerPin.v V) (a.oldCtDig.v V) (a.oldBlobDig.v V) (V a.oldLeaseExp.id)) = f0.recRoot ∧
            LapsedGlobalPair (V cfg.graceSlots.id) (V (e 1).id) (a.val V) ∧ V (e 9).id = V a.oldSeq.id) := by
        intro h45
        obtain ⟨hF, hL⟩ := hR45F h45
        refine ⟨fun hw9 => ?_, fun hw9 => ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hF hw9
          exact ⟨h1, of_decide_eq_true (hloLtK.symm.trans h2),
            of_decide_eq_true (hkLtHi.symm.trans h3), by simpa [eogR, eogL, hf0g] using h4⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL hw9
          exact ⟨h1, h2, hloEqK.mp h3, of_decide_eq_true (hloLtHi.symm.trans h4),
            by simpa [eogR, eogL, hf0g] using h5, by simpa [eorR, hRI, hORL, eorC, hf0r] using h6,
            hLapB.mp h7, h8⟩
      refine ⟨by simpa [hf1g, hf0g] using hR1, by simpa [hf1r, hf0r] using hR2,
        by simpa [hf1nf, hf0nf] using hR3, hR4, hR5, hR6, hR7, hR8, hR9,
        fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
      · obtain ⟨h1, h2, h3', h4, h5, h6, h7, h8⟩ := hR3F h3
        exact ⟨h1, h2, h3', hloEqK.mp h4, of_decide_eq_true (hloLtHi.symm.trans h5),
          by simpa [eogR, eogL, hf0g, ActionW.val] using h6,
          by simpa [eorR, hRI, hORL, eorC, hf0r, ActionW.val] using h7,
          fun hL => h8 (hLapB.mpr hL)⟩
      · obtain ⟨h1, h2, h3'⟩ := hR4F h4
        exact ⟨h1, h2, by simpa [hf0nf, h3', ActionW.val] using hnfPath1,
          (hShared (.inl h4)).1, (hShared (.inl h4)).2⟩
      · obtain ⟨h1, h2, h3', h4', h5'⟩ := hR5F h5
        exact ⟨h1, h2, h3', h4', by simpa [hf0nf, h5', ActionW.val] using hnfPath0,
          (hShared (.inr h5)).1, (hShared (.inr h5)).2⟩ }

#assert_std_axioms emptyTreeM_bwp satAddM_bwp commitD50M_bwp
  hashSpubKeyM_bwp hashPrincipalOuterM_bwp hashQueueHeadM_bwp hashClockM_bwp
  hashRecLeafM_bwp hashForceLeafM_bwp hashReceiptM_bwp hashUpdateM_bwp
  hashEditM_bwp hashRegisterM_bwp
  openMetaM_bwp dualPath256M_bwp checkQueueAndReceiptsM_bwp checkLeasePayM_bwp checkActionTreesM_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryEditChild
