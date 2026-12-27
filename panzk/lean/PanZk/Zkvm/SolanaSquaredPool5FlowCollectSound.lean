-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowCollectRegions

/-!
# What an accepted run of `Pool5FlowCollect` says

* `book_entry_sound`: from an accepted record of the entry, `CollectValid`: the terms and the state before are the ones of the statement, a proof under the account's descriptor
  was checked by the verifier's program and says the settlement of one escrow at one clearing for this account, that entry was taken out of the waiting ones (`Taken`), and the state after
  is the one published with the two notes added. And the seventeen words that the closing book reads (`Published`).
* `collect_takes_the_entry`: for a table of waiting orders whose root the state before has, the entry was in it and the root after is of the table without it. Or two pairs of
  digests, one hashed for that table and one in the run, clash.
* `collect_child_verified`: the proof is one that the hiding verifier accepts.

What stays outside: that the verifier's acceptance means a witness of `FlowSelfSettle.selfWordKey` (the soundness of the proof system, `TransparentHidingSound`), and that the entry's clearing
is one its batch made. The second is the clearing's to establish (`ShieldedFlowDeferred.clear_balance`).
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified)
open Dsig.Spine (BinPcsShape)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg hiding entryId entryProg book abi emit frontAt postAt anchorsAt proofAt transitionM book_ids installed checks
  expected Published expected_length EntryValid transitionM_bwp entry_bwp book_entry_sound book_publishes
open PanZk.Pool

set_option autoImplicit false

theorem book_ids : book.srcs.map (·.regionId) = List.range 13 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e9, _, _, _⟩ := semRegionC_no_slots entryId "flow_collect_entry" 1 8 entryProg
  obtain ⟨e10, _, _, _⟩ := semRegionC_no_slots pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg
  obtain ⟨e11, _, _, _⟩ := semRegionC_no_slots pendingPushId "flow_collect_push" 1 10 pendingPushProg
  obtain ⟨e12, _, _, _⟩ := semRegionC_no_slots pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg
  simp only [List.map_cons, List.map_nil, e9, e10, e11, e12]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 13 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- The regions over the waiting orders do what their contracts say, in every accepted run of the book. -/
theorem book_regions {mem : Heap} {sponge : SpongeRel} {P : Permutation} (hp : IsPerm P sponge) : Regions P mem (BookSem book mem sponge) := by
  have bounded : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := by
    intro src h
    have i := List.mem_map_of_mem (f := fun x : SemSrc => x.regionId) h
    rw [book_ids, List.mem_range] at i
    omega
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge (checks P) src := by
    intro src h
    by_cases e1 : src.regionId = pendingPushId
    · rw [(has_of book 13 (by decide) book_ids pendingPushId (SemM.regionC pendingPushId "flow_collect_push" 1 10 pendingPushProg) rfl).3 src h (by rw [e1])]
      exact push_region hp
    by_cases e2 : src.regionId = pendingFinalizeId
    · rw [(has_of book 13 (by decide) book_ids pendingFinalizeId (SemM.regionC pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg) rfl).3 src h (by rw [e2])]
      exact finalize_region hp
    by_cases e3 : src.regionId = pendingSuffixId
    · rw [(has_of book 13 (by decide) book_ids pendingSuffixId (SemM.regionC pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg) rfl).3 src h (by rw [e3])]
      exact suffix_region
    intro _ _ _ _ _ _ _ _ _
    rw [checks, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
    trivial
  have run := fun r (h : BookSem book mem sponge r) ok => prove_sembook_all_records book bounded sponge (checks P) all mem r h ok
  exact ⟨fun r h id ok => by have x := run r h ok; rw [id] at x; exact x, fun r h id ok => by have x := run r h ok; rw [id] at x; exact x,
    fun r h id ok => by have x := run r h ok; rw [id] at x; exact x⟩

/-! ## The statement -/

/-- Where the checked proof's statement is, and its words. -/
def outAt (mem : Heap) : Word := (mem 7#64).1 + (mem ((mem 7#64).1 + 4#64)).2
def said (mem : Heap) (i : Nat) : Word := heapStream mem (outAt mem) (nameWords + i)
def saidD (mem : Heap) (i : Nat) : Dg := dgS (heapStream mem (outAt mem)) (nameWords + i)

/-- The 33 bytes of a clearing. -/
def clearWords (tick price size kBuy kSell : Word) : List Word :=
  [tick ||| price <<< (8 : UInt8).toNat, price >>> (56 : UInt8).toNat ||| size <<< (8 : UInt8).toNat, size >>> (56 : UInt8).toNat ||| kBuy <<< (8 : UInt8).toNat,
    kBuy >>> (56 : UInt8).toNat ||| kSell <<< (8 : UInt8).toNat, kSell >>> (56 : UInt8).toNat]

/-- The leaf of a waiting order (`shielded_note::pending_leaf`). -/
def leafSpec (P : Permutation) (escrow : Dg) (clear : List Word) : D50 :=
  rawSpec P (framedSpec "solana-squared.flow-waiting/v1" [(32, escrow.words), (33, clear)])

/-- The leaf that the proof is of. -/
def taken (P : Permutation) (mem : Heap) : D50 := leafSpec P (saidD mem 17) (clearWords (said mem 12) (said mem 13) (said mem 14) (said mem 15) (said mem 16))

def contextSpec (P : Permutation) (inst account : Dg) : Dg := hash32FramedSpec P "solana-squared.flow-self-settle/v1" [(32, (scopeSpec P inst account).words)]

/-- The words that the closing book reads. -/
def expected (mem : Heap) : List Word :=
  [BitVec.ofNat 64 opKindFlowSelfSettle, 0#64, 0#64] ++ (recAt mem 0#64).words ++ [(mem 6#64).1, (mem 6#64).2] ++ (recAt mem 2#64).words ++ (recAt mem 4#64).words

def Published (mem : Heap) (ret : Word) : Prop := recAt mem (mem ret).1 = recAt mem 28#64 ∧ outputs mem (mem ret).2 17 = expected mem

/-- The two notes added to the frontier of the state before. -/
def notesAfter (P : Permutation) (mem : Heap) : Word × Array (Array Dg) :=
  let one := frontierPushSpec P (mem 16#64).1 (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).1 (saidD mem 21)
  frontierPushSpec P one.1 one.2 (saidD mem 25)

/-- What an accepted entry establishes. `args` are the account's terms and `pre` the state before; the state after is at cell 28. -/
structure CollectValid (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop) (mem : Heap) (args pre : Dg) : Prop where
  assetPos : 0 < (mem 7#64).2.toNat
  termsCommit : PoolTerms.commit H ⟨(mem 7#64).2, recAt mem 10#64, recAt mem 32#64, recAt mem 34#64, recAt mem 12#64, recAt mem 14#64⟩ = args
  termsChain : ChainIn H Q Dg.zero [⟨tagPool5Leg, (mem 7#64).2, 16, 40⟩, recAt mem 10#64, recAt mem 32#64, recAt mem 34#64, recAt mem 12#64, recAt mem 14#64]
  /-- The transaction touches this account alone and nothing leaves. -/
  alone : chain H [H (recAt mem 8#64) Dg.zero, recAt mem 2#64] = recAt mem 0#64
  anchorsBound : (mem 16#64).2.toNat ≤ 256
  notesRoom : (mem 16#64).1.toNat ≤ pool5Cap - 2
  narrowRoom : recAt mem 34#64 = Dg.zero → (mem 16#64).1.toNat ≤ 4 ^ initialDepth - 3
  /-- Some orders wait in the state before (the word 1), under the root at cell 24. -/
  before : viewSpec P mem (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).2 (mem 17#64).1 (readD50 mem 20#64) (mem 17#64).2
    (BitVec.ofNat 64 anchorsAt) (mem 16#64).2 (mem 19#64).1 (mem 19#64).2 1#64 (readD50 mem 24#64) = pre
  childEven : (mem 7#64).1.getLsbD 0 = false
  childLow : (mem 7#64).1.toNat < 2 ^ 32
  childCall : ∃ f f', C ⟨0#64, 0#64, (mem 7#64).1, f, (mem ((mem 7#64).1 + 4#64)).2, f', 0#64, []⟩
  childDesc : dgS (heapStream mem (outAt mem)) 0 = recAt mem 14#64 ∧ recAt mem 14#64 ≠ Dg.zero
  /-- The proof is of this venue and of the account's two assets, for this ledger and account. -/
  market : saidD mem 0 = recAt mem 12#64 ∧ saidD mem 4 = Dg.zero ∧ saidD mem 8 = ⟨(mem 7#64).2, 0#64, 0#64, 0#64⟩
  context : saidD mem 29 = contextSpec P (recAt mem 4#64) (recAt mem 2#64)
  notes : saidD mem 21 ≠ Dg.zero ∧ saidD mem 25 ≠ Dg.zero ∧
    (∀ p ∈ (notesAfter P mem).2.toList.zip (frontierSpec P mem (BitVec.ofNat 64 postAt) (notesAfter P mem).1).1.toList, ∀ q ∈ p.1.toList.zip p.2.toList, q.1 = q.2) ∧
    frontierRootSpec P (notesAfter P mem).1 (notesAfter P mem).2 = recAt mem (BitVec.ofNat 64 anchorsAt + (mem 16#64).2 <<< (1 : UInt8).toNat)
  /-- The entry is taken, and the state after has the others, the notes, the new root in its window, and the nullifiers and the reserve as they were. -/
  after : ∃ (rest : D50) (some_ : Word), Taken P (mem 18#64).1 (mem 18#64).2 (taken P mem) (readD50 mem 24#64) rest some_ ∧
    viewSpec P mem (frontierSpec P mem (BitVec.ofNat 64 postAt) (notesAfter P mem).1).2 (mem 17#64).1 (readD50 mem 20#64) (mem 17#64).2
      (if (mem 16#64).2 = 256#64 then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt)
      (if (mem 16#64).2 = 256#64 then (mem 16#64).2 else (mem 16#64).2 + 1#64) (mem 19#64).1 (mem 19#64).2 some_ rest = recAt mem 28#64

/-! ## The entry -/

section Entry
variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem pendingLeafM_bwp (hp : IsPerm P sponge) {e : DW} {a b c d f : Wire} (he : e.Lt n) (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) (hf : f.id < n) :
    SemBWP mem sponge C V g true n es (pendingLeafM e a b c d f) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.val V = leafSpec P (e.v V) (clearWords (V a.id) (V b.id) (V c.id) (V d.id) (V f.id))) := by
  obtain ⟨_, _, _, _⟩ := id he
  unfold pendingLeafM
  bstep b8 h1
  bstep w0 h2
  bstep b56 h3
  bstep c8 h4
  bstep w1 h5
  bstep c56 h6
  bstep d8 h7
  bstep w2 h8
  bstep d56 h9
  bstep f8 h10
  bstep w3 h11
  bstep w4 h12
  refine (framed_bwp "solana-squared.flow-waiting/v1" (parts := [(32, e.wires), (33, [w0, w1, w2, w3, w4])]) ?_).step ?_
  · intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
  intro fs _ _ _ ⟨_, hfs, hfm⟩
  refine (rawM_bwp hp hfs).weaken ?_
  intro o m _ _ ⟨_, ho, hov⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hov, hfm, leafSpec, clearWords]
  simp only [List.map_cons, List.map_nil, DW.wires, DW.v, Dg.words, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

set_option maxHeartbeats 12000000 in
theorem transitionM_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (rs : Regions P mem C) {tx account inst post : DW} (h10 : 10 ≤ n)
    (htx : tx.Lt n) (hacc : account.Lt n) (hinst : inst.Lt n) (hpost : post.Lt n)
    (etx : tx.v V = recAt mem 0#64) (eacc : account.v V = recAt mem 2#64) (einst : inst.v V = recAt mem 4#64) (epost : post.v V = recAt mem 28#64) :
    SemBWP mem sponge C V g true n es (transitionM tx account inst post) (fun _ m _ => n ≤ m ∧ CollectValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold transitionM k
  bstep zero hzero
  bstep one hone
  let z : DW := ⟨zero, zero, zero, zero⟩
  have hzz : z.v V = Dg.zero := by simp [z, DW.v, hzero, Dg.zero]
  have hzlt : z.Lt _ := ⟨by omega, by omega, by omega, by omega⟩
  bstep k7 hk7; bstep ca hca
  bstep k8 hk8; bfrag readD_bwp (by omega) with salt hsalt
  bstep k10 hk10; bfrag readD_bwp (by omega) with vk hvk
  bstep k12 hk12; bfrag readD_bwp (by omega) with venue hvenue
  bstep k14 hk14; bfrag readD_bwp (by omega) with selfDesc hself
  bstep k32 hk32; bfrag readD_bwp (by omega) with small hsmall
  bstep k34 hk34; bfrag readD_bwp (by omega) with wide hwide
  bstep k16 hk16; bstep nn hnn
  bstep k17 hk17; bstep dn hdn
  bstep k18 hk18; bstep pl hpl
  bstep k19 hk19; bstep res hres
  bstep k20 hk20
  refine (readNode_bwp (by omega)).step ?_
  intro root _ _ _ ⟨_, hroot, _, hrootVal⟩
  bstep k24 hk24
  refine (readNode_bwp (by omega)).step ?_
  intro whole _ _ _ ⟨_, hwhole, _, hwholeVal⟩
  bstep k30 hk30; bstep fp hfp
  bstep k31 hk31; bstep wk hwk
  bstep uAsset hassetPos
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hselfNz⟩
  bstep ktag hktag; bstep ksd hksd; bstep kmd hkmd
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with terms hterms
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsEq⟩
  bfrag hashD_bwp hs (by dlt) (hzlt.mono (by omega)) with salted hsalted
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with expTx hexpTx
  refine (sameD_bwp (by dlt) (htx.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, htxEq⟩
  bstep k256 hk256
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hnBd⟩
  bstep kcap hkcap
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hnextBd⟩
  bfrag eqDM'_bwp (by dlt) (hzlt.mono (by omega)) with noWide hnoWide
  bstep knarrow hknarrow
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hnarrow⟩
  bstep kfront hkfront
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro fr0 _ _ _ ⟨_, hleft0, hpreTree, hfr0v⟩
  rcases fr0 with ⟨left0, preTree⟩
  dsimp only at hleft0 hpreTree hfr0v ⊢
  bstep kanc hkanc
  refine (viewM_bwp hp (hpreTree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩) (base := kanc) (nW := nn.2) (reserve0 := res.1) (reserve1 := res.2) (present := one)
    ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (hwhole.mono (by omega))).step ?_
  intro preV _ _ _ ⟨_, hpreV, hpreVv⟩
  refine (sameD_bwp hpreV (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreEq⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-scope/v1" (parts := [(32, inst.wires), (32, account.wires)]) ?_).step ?_
  · obtain ⟨_, _, _, _⟩ := hinst
    obtain ⟨_, _, _, _⟩ := hacc
    intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;>
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
  intro sc _ _ _ ⟨_, hsc, hvsc⟩
  refine (hash32FramedM_bwp hp "solana-squared.flow-self-settle/v1" (parts := [(32, sc.wires)]) ?_).step ?_
  · obtain ⟨_, _, _, _⟩ := id hsc
    intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  intro bnd _ _ _ ⟨_, hbnd, hvbnd⟩
  bstep uChild hchildPos
  refine (childM_bwp (by omega)).step ?_
  intro out _ _ _ ⟨_, houtId, hchEven, hchLow, hchCall, houtVal⟩
  bfrag fourM_bwp (by omega) 0 0 with desc hdesc
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hdescSame⟩
  bfrag fourM_bwp (by omega) nameWords 0 with v0 hv0
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hv0Same⟩
  bfrag fourM_bwp (by omega) nameWords 4 with v4 hv4
  refine (sameD_bwp (hzlt.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hv4Same⟩
  bfrag fourM_bwp (by omega) nameWords 8 with v8 hv8
  refine (sameD_bwp ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hv8Same⟩
  bfrag wordM_bwp (by omega) (nameWords + 12) with tick htick
  bfrag wordM_bwp (by omega) (nameWords + 13) with price hprice
  bfrag wordM_bwp (by omega) (nameWords + 14) with size hsize
  bfrag wordM_bwp (by omega) (nameWords + 15) with kBuy hkBuy
  bfrag wordM_bwp (by omega) (nameWords + 16) with kSell hkSell
  bstep k128 hk128
  bstep u1 ht1
  bstep u2 ht2
  bstep u3 ht3
  bstep k256a hk256a
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bstep k256c hk256c
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bfrag fourM_bwp (by omega) nameWords 17 with escrow hescrow
  bfrag fourM_bwp (by omega) nameWords 21 with money hmoney
  bfrag fourM_bwp (by omega) nameWords 25 with goods hgoods
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, _⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hmoneyNz⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hgoodsNz⟩
  bfrag fourM_bwp (by omega) nameWords 29 with ctx hctx
  refine (sameD_bwp (hbnd.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hctxSame⟩
  refine (pendingLeafM_bwp hp (by dlt) (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro leaf _ _ _ ⟨_, hleaf, hleafv⟩
  refine (takeM_bwp rs (by omega) (by omega) (by omega) (by omega) (by omega) hleaf (hwhole.mono (by omega))).step ?_
  intro tk _ _ _ ⟨_, hrest, hsome, htaken⟩
  rcases tk with ⟨rest, some_⟩
  dsimp only at hrest hsome htaken ⊢
  refine (frontierPushM_bwp hp (by omega) (hleft0.mono (by omega)) (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp1 _ _ _ ⟨_, hn1, hl1, _, hfp1v⟩
  rcases fp1 with ⟨n1, left1⟩
  dsimp only at hn1 hl1 hfp1v ⊢
  refine (frontierPushM_bwp hp hn1 hl1 (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp2 _ _ _ ⟨_, hn2, hl2, _, hfp2v⟩
  rcases fp2 with ⟨n2, left2⟩
  dsimp only at hn2 hl2 hfp2v ⊢
  bstep kpost hkpost
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro frPost _ _ _ ⟨_, hclaimed, hpostTree, hfrPostv⟩
  rcases frPost with ⟨claimed, postTree⟩
  dsimp only at hclaimed hpostTree hfrPostv ⊢
  refine (sameGridM_bwp (left2.toList.zip claimed.toList) ?_).step ?_
  · intro p hp'
    have ⟨h1, h2⟩ := List.of_mem_zip hp'
    obtain ⟨i, hi, e1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1)
    obtain ⟨j, hj, e2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h2)
    exact ⟨fun k hk => (hl2 i hi k (by simpa [e1] using hk)).mono (by omega), fun k hk => (hclaimed j hj k (by simpa [e2] using hk)).mono (by omega)⟩
  intro _ _ _ _ ⟨_, hgridEq⟩
  refine (frontierRootM_bwp hp (by omega) (hl2.mono (by omega)) (hzlt.mono (by omega)) hzz).step ?_
  intro newRoot _ _ _ ⟨_, hnewRoot, hnewRootv⟩
  bstep shN hshN
  bstep ancPtr hancPtr
  bfrag readD_bwp (by omega) with ancCell hancCell
  refine (sameD_bwp (hnewRoot.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hancSame⟩
  bstep k256b hk256b
  bstep full hfull
  bstep base2 hbase2
  bstep newBase hnewBase
  bstep nplus hnplus
  bstep count hcount
  refine (viewM_bwp hp (hpostTree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩) ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (hrest.mono (by omega))).step ?_
  intro postState _ _ _ ⟨_, hpostState, hpostStatev⟩
  refine (sameD_bwp hpostState (hpost.mono (by omega))).weaken ?_
  intro _ m _ _ ⟨_, hpostEq⟩
  have c71 : V ca.1.id = (mem 7#64).1 := by rw [hca.1, hk7]
  have c72 : V ca.2.id = (mem 7#64).2 := by rw [hca.2, hk7]
  have e8 : salt.v V = recAt mem 8#64 := by rw [hsalt, hk8]
  have e10 : vk.v V = recAt mem 10#64 := by rw [hvk, hk10]
  have e12 : venue.v V = recAt mem 12#64 := by rw [hvenue, hk12]
  have e14 : selfDesc.v V = recAt mem 14#64 := by rw [hself, hk14]
  have e32 : small.v V = recAt mem 32#64 := by rw [hsmall, hk32]
  have e34 : wide.v V = recAt mem 34#64 := by rw [hwide, hk34]
  have n1e : V nn.1.id = (mem 16#64).1 := by rw [hnn.1, hk16]
  have n2e : V nn.2.id = (mem 16#64).2 := by rw [hnn.2, hk16]
  have d1e : V dn.1.id = (mem 17#64).1 := by rw [hdn.1, hk17]
  have d2e : V dn.2.id = (mem 17#64).2 := by rw [hdn.2, hk17]
  have p1e : V pl.1.id = (mem 18#64).1 := by rw [hpl.1, hk18]
  have p2e : V pl.2.id = (mem 18#64).2 := by rw [hpl.2, hk18]
  have r1e : V res.1.id = (mem 19#64).1 := by rw [hres.1, hk19]
  have r2e : V res.2.id = (mem 19#64).2 := by rw [hres.2, hk19]
  have e20 : root.val V = readD50 mem 20#64 := by rw [hrootVal, hk20]
  have e24 : whole.val V = readD50 mem 24#64 := by rw [hwholeVal, hk24]
  have oute : V out.id = outAt mem := by rw [houtVal, c71]; rfl
  have sD : ∀ {x : DW} {i : Nat}, x.v V = dgS (heapStream mem (V out.id)) (nameWords + i) → x.v V = saidD mem i := fun h => by rw [h, oute]; rfl
  have sW : ∀ {x : Wire} {i : Nat}, V x.id = heapStream mem (V out.id) (nameWords + i) → V x.id = said mem i := fun h => by rw [h, oute]; rfl
  have notes : (V n2.id, Grid.val V left2) = notesAfter P mem := by
    have a : (V n1.id, Grid.val V left1) = _ := hfp1v
    rw [sD hmoney, n1e, show Grid.val V left0 = (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).1 by
      have := congrArg Prod.fst hfr0v; simpa [hkfront, n1e] using this] at a
    have b : (V n2.id, Grid.val V left2) = _ := hfp2v
    rw [sD hgoods, congrArg Prod.fst a, congrArg Prod.snd a] at b
    exact b
  have post_ : (Grid.val V claimed, postTree.val V) = frontierSpec P mem (BitVec.ofNat 64 postAt) (notesAfter P mem).1 := by
    rw [← congrArg Prod.fst notes, ← hkpost]; exact hfrPostv
  refine ⟨by omega, ?_⟩
  exact {
    assetPos := by simpa [hzero, c72] using hassetPos
    termsCommit := by
      have h := hterms.1.symm.trans (htermsEq rfl)
      simpa [PoolTerms.commit, chain, hzz, hktag, hksd, hkmd, c72, e10, e32, e34, e12, e14] using h
    termsChain := by simpa [hzz, hktag, hksd, hkmd, c72, e10, e32, e34, e12, e14] using hterms.2
    alone := by
      have h := hexpTx.1.symm.trans (htxEq rfl)
      simpa [chain, hzz, hsalted.1, e8, eacc, etx] using h
    anchorsBound := by simpa [hk256, n2e] using hnBd rfl
    notesRoom := by
      have h := hnextBd rfl
      have c : (BitVec.ofNat 64 (pool5Cap - 2)).toNat = pool5Cap - 2 := by unfold pool5Cap pool5Depth; decide
      simpa [hkcap, n1e, c] using h
    narrowRoom := fun h0 => by
      have on : (V noWide.id).getLsbD 0 = true := by
        rw [hnoWide, maskOf_getLsbD_zero]; exact decide_eq_true (e34.trans (h0.trans hzz.symm))
      have h := hnarrow (by simp [on])
      have c : (BitVec.ofNat 64 (4 ^ initialDepth - 3)).toNat = 4 ^ initialDepth - 3 := by unfold initialDepth; decide
      simpa [hknarrow, n1e, c] using h
    before := by
      have h := hpreVv.symm.trans (hpreEq rfl)
      have f : preTree.val V = (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).2 := by
        have := congrArg Prod.snd hfr0v; simpa [hkfront, n1e] using this
      simpa [f, d1e, d2e, e20, hkanc, n2e, r1e, r2e, hone, e24] using h
    childEven := by simpa [c71] using hchEven
    childLow := by simpa [c71] using hchLow
    childCall := by simpa [c71] using hchCall
    childDesc := by
      refine ⟨?_, by rwa [← e14]⟩
      have h := (hdescSame rfl).symm
      rw [hdesc, oute, e14] at h
      exact h
    market := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← sD hv0, ← hv0Same rfl, e12]
      · rw [← sD hv4, ← hv4Same rfl, hzz]
      · rw [← sD hv8, ← hv8Same rfl]; simp [DW.v, c72, hzero]
    context := by
      rw [← sD hctx, ← hctxSame rfl, hvbnd]
      have h : sc.v V = scopeSpec P (recAt mem 4#64) (recAt mem 2#64) := by
        simpa [scopeSpec, einst, eacc, DW.wires, DW.v, Dg.words] using hvsc
      rw [contextSpec, ← h]
      simp [DW.wires, DW.v, Dg.words]
    notes := by
      refine ⟨by rwa [← sD hmoney], by rwa [← sD hgoods], ?_, ?_⟩
      · intro p hp' q hq'
        rw [← congrArg Prod.snd notes, ← congrArg Prod.fst post_] at hp'
        have hzip : (Grid.val V left2).toList.zip (Grid.val V claimed).toList =
            (left2.toList.zip claimed.toList).map (fun r => (r.1.map (DW.v V), r.2.map (DW.v V))) := by
          simp only [Grid.val, Array.toList_map, List.zip_map]
        dsimp only at hp'
        rw [hzip, List.mem_map] at hp'
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp'
        have hqzip : (a.map (DW.v V)).toList.zip (b.map (DW.v V)).toList = (a.toList.zip b.toList).map (fun x => (x.1.v V, x.2.v V)) := by
          simp only [Array.toList_map, List.zip_map]
        rw [hqzip, List.mem_map] at hq'
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hq'
        exact hgridEq (a, b) hab (x, y) hxy
      · rw [← notes]
        have h := hnewRootv.symm.trans (hancSame rfl)
        rw [hancCell, hancPtr, hshN, hkanc, n2e] at h
        exact h
    after := by
      refine ⟨rest.val V, V some_.id, ?_, ?_⟩
      · rw [hleafv, sD hescrow, sW htick, sW hprice, sW hsize, sW hkBuy, sW hkSell, p1e, p2e, e24] at htaken
        exact htaken
      · have h := hpostStatev.symm.trans ((hpostEq rfl).trans epost)
        have fu : (V full.id).getLsbD 0 = decide ((mem 16#64).2 = 256#64) := by rw [hfull, maskOf_getLsbD_zero, n2e, hk256b]
        have t : postTree.val V = _ := congrArg Prod.snd post_
        dsimp only at h
        rw [t, d1e, e20, d2e, hnewBase, hcount, fu, hbase2, hkanc, hnplus, n2e, r1e, r2e] at h
        simpa only [decide_eq_true_eq] using h }

set_option maxHeartbeats 6000000 in
theorem entry_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (rs : Regions P mem C) (h10 : 10 ≤ n) :
    SemBWP mem sponge C V g true n es entryProg (fun r _ _ => Published mem (V r.id) ∧ CollectValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold entryProg k
  bstep z hz
  bstep a0 h0; bfrag readD_bwp (by omega) with tx etx
  bstep a2 h2; bfrag readD_bwp (by omega) with account eacc
  bstep a4 h4; bfrag readD_bwp (by omega) with inst einst
  bstep a6 h6; bstep pos hpos
  bstep a28 h28; bfrag readD_bwp (by omega) with post epost
  have txl : tx.Lt _ := by dlt
  have acl : account.Lt _ := by dlt
  have inl_ : inst.Lt _ := by dlt
  have pol : post.Lt _ := by dlt
  have te : tx.v V = recAt mem 0#64 := by rw [etx, h0]
  have ae : account.v V = recAt mem 2#64 := by rw [eacc, h2]
  have ie : inst.v V = recAt mem 4#64 := by rw [einst, h4]
  have pe : post.v V = recAt mem 28#64 := by rw [epost, h28]
  refine (transitionM_bwp hs hp rs (by omega) txl acl inl_ pol te ae ie pe).step ?_
  intro _ _ _ _ ⟨_, valid⟩
  refine (allocD_bwp (pol.mono (by omega))).step ?_
  intro ptr _ _ _ ⟨_, _, hptr⟩
  bstep kind hkind
  refine (publish_bwp _ (by omega) ?_).step ?_
  · obtain ⟨_, _, _, _⟩ := txl
    obtain ⟨_, _, _, _⟩ := acl
    obtain ⟨_, _, _, _⟩ := inl_
    intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro tail _ _ _ ⟨_, _, hpub⟩
  bstep ret hret
  refine .pure fun _ _ _ => ⟨?_, valid⟩
  have p1 : V pos.1.id = (mem 6#64).1 := by rw [hpos.1, h6]
  have p2 : V pos.2.id = (mem 6#64).2 := by rw [hpos.2, h6]
  unfold Published
  simp only [W.fromConsPtr, hret, W.fromHashPtr, hptr rfl, pe]
  refine ⟨trivial, hpub.trans ?_⟩
  unfold expected
  rw [← te, ← ae, ← ie]
  simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hkind, hz, p1, p2]
  rfl

set_option maxRecDepth 8192 in
/-- **Every accepted record of the entry.** -/
theorem book_entry_sound {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId)
    (ok : r.status = 0#64) : Published mem r.ret ∧ CollectValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0) := by
  have rs : Regions P mem (BookSem book mem sponge) := book_regions hp
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hreg, hclen, rs', hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hinst := has_of book 13 (by decide) book_ids entryId (SemM.regionC entryId "flow_collect_entry" 1 8 entryProg) rfl
    have heq : src = SemM.regionC entryId "flow_collect_entry" 1 8 entryProg := hinst.unique src hsrc (hreg.trans id)
    rw [heq] at hclen hret hst hfilt hlogOk
    obtain ⟨hsrc0, _, _, _⟩ := semRegionC_no_slots entryId "flow_collect_entry" 1 8 entryProg
    have hnc : (SemM.regionC entryId "flow_collect_entry" 1 8 entryProg).ncarry = 8 := by rw [hsrc0]
    rw [hnc] at hclen
    have hlogB : ∀ qr ∈ (evalSrc (SemM.regionC entryId "flow_collect_entry" 1 8 entryProg) r.arg0 r.arg1 r.fuelIn r.carry rs').log,
        EnvLogOk mem sponge (BookSem book mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c hc => hcalls c ?_⟩
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩
    have hwp := (SemM.evalSrcC_wp entryId "flow_collect_entry" 1 8 entryProg r.arg0 r.arg1 r.fuelIn r.carry hclen rs'
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem book mem sponge) qr) →
        Published mem ret ∧ CollectValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0))
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hres := (entry_bwp (H := H) (Q := Q) (P := P) (n := 3 + 8) hs hp rs (by decide) (V := V) (g := ⟨2 + 8⟩) (es := es₁)).hold hlen₁ hgLt hgBit hAgF hStF hLogF
        have hargs : (dwAt 6).v V = dgAt r.carry 4 := by
          simp only [dwAt, DW.v, dgAt]
          simp only [hvc 4 (by decide), hvc 5 (by decide), hvc 6 (by decide), hvc 7 (by decide)]; rfl
        have hpre : (dwAt 2).v V = dgAt r.carry 0 := by
          simp only [dwAt, DW.v, dgAt]
          simp only [hvc 0 (by decide), hvc 1 (by decide), hvc 2 (by decide), hvc 3 (by decide)]; rfl
        rw [hargs, hpre] at hres
        exact hres⟩)
      (hst.trans ok)).2 hlogB
    rw [hret] at hwp
    exact hwp

end Entry

/-- **The entry that the proof is of was waiting, and the state after has the others and it no more.** `t` is any table of entries, none zero, whose root the state before
has. Its count of what is left is told truly: the word is 0 exactly when nothing is. Else a pair hashed for `t` and one hashed in the run differ and have the same digest. -/
theorem collect_takes_the_entry {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg} (v : CollectValid H Q P C mem args pre)
    {t : List D50} (short : t.length < 2 ^ pendingDepth) (whole : ∀ y ∈ t, y ≠ zeroD50) (root : PackedTable.commit (join P) zeroD50 pendingDepth t = readD50 mem 24#64) :
    (∃ early later, t = early ++ taken P mem :: later ∧
      viewSpec P mem (frontierSpec P mem (BitVec.ofNat 64 postAt) (notesAfter P mem).1).2 (mem 17#64).1 (readD50 mem 20#64) (mem 17#64).2
        (if (mem 16#64).2 = 256#64 then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt)
        (if (mem 16#64).2 = 256#64 then (mem 16#64).2 else (mem 16#64).2 + 1#64) (mem 19#64).1 (mem 19#64).2
        (if early ++ later = [] then 0#64 else 1#64) (PackedTable.commit (join P) zeroD50 pendingDepth (early ++ later)) = recAt mem 28#64) ∨
      ∃ slots later, PackedTable.Clash (join P) (PackedTable.asks (join P) pendingDepth (PackedTable.leaves zeroD50 t))
        (PackedTable.spineAsks (join P) zeroD50 pendingDepth slots (mem 18#64).1.toNat (PackedTable.from_ zeroD50 (mem 18#64).1.toNat (taken P mem :: later))) := by
  obtain ⟨rest, some_, ⟨slots, l, len, _, there, real, lt, was, is_, flag⟩, post⟩ := v.after
  rcases PackedTable.take_sound len lt short whole real there (was.trans root.symm) with ⟨early, el, e, r⟩ | c
  · refine .inl ⟨early, l, e, ?_⟩
    rw [is_, r, flag, ← el] at post
    have same : (early.length + l.length = 0) ↔ early ++ l = [] := by
      rw [← List.length_append]; exact List.length_eq_zero_iff
    simp only [same] at post
    exact post
  · exact .inr ⟨slots, l, c⟩

/-- **The proof is one that the hiding verifier accepts**, of the statement that `CollectValid` reads. -/
theorem collect_child_verified {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {dom : UInt8} {args pre : Dg} {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape}
    {child : Child} (v : CollectValid H Q P (BookSem book mem (realSponge 12 dom)) mem args pre) (hname : recAt mem 14#64 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem (mem 7#64).1.toNat ≠ D ∧ nameOf 12 (readBy mem (mem 7#64).1.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p ((List.range child.stated.length).map fun j => (said mem j).toNat) S := by
  rcases called_proof installed v.childEven v.childLow v.childCall (v.childDesc.1.trans hname) child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (said mem j).toNat) = TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map]
    exact hout i _ (List.getElem?_eq_getElem hi')
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

#assert_std_axioms book_regions transitionM_bwp entry_bwp book_entry_sound collect_takes_the_entry collect_child_verified

end PanZk.Zkvm.SolanaSquared.Pool5FlowCollect
