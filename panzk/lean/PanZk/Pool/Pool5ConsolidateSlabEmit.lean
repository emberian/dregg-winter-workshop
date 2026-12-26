import Dsig.Compiler.SlabDsl
import Dsig.Tooth
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Pool.CoReceiptFillSlabEmit

/-!
# `2/4/8-to-1` `DRGPOOL5` Dust Consolidation Circuit in Zero-Offset `SlabDsl` (`SlabM`)

The specification, the `SlabM` circuit, its `WPRG` v1 emitter, its soundness proof and teeth for
consolidating up to `8` active `135 B` `DRGPOOL5` notes sharing
`(sk_spend, asset_id)` across arbitrary diversified guardian roots into **1 consolidated `135 B`
standard output note** owned by the same `sk_spend` under a fresh `out_guard_root`:

1. **Shared Spend Key (`pkPrf5`) with Diversified Per-Slot & Output Guardian Roots (`ownerRoot5`):**
   Computes `pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]` once and derives each
   slot's `owner_root_i = TurboSHAKE256("DRGOWN/v1" || pk_prf || guard_root_i)[0..32]` and the
   consolidated output's `out_owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || out_guard_root)[0..32]`,
   enabling diversified ML-KEM wallets to consolidate up to `8` notes received at distinct addresses
   into a fresh unlinkable address while proving every input and the output share `sk_spend`
   (`14,857` total words at `d = 2`, fitting inside `word_vars = 14`).
2. **Specialized widths:** The statement always carries eight nullifiers. A width of two or four
   forces every remaining slot to have a zero opening and zero nullifier without allocating its
   hashes. The eight-slot key and the depth-two WPRG keep their original layout.
3. **Masked Active Input Slots (`en_0 .. en_7`):**
   * Each slot `i ∈ {0..7}` carries a certified boolean mask `en_i ∈ {0, allOnes}`.
   * When active (`en_i = allOnes`): enforces `asset_i = txAsset`, authenticates the `135 B` note
     `cmIn_i = note5Commit(asset_i, amt_i, owner_root_i, appTag_i, salt_i)` at exact leaf index
     `leafIdx_i < 4 ^ d` under `poolRoot`, binds deployment-scoped `111 B` nullifier
     `nf_i = note5Nullifier(skSpend, cmIn_i, leafIdx_i, poolScope)`, and contributes `eff_i = amt_i`.
   * When inactive (`en_i = 0`, dummy padding slot): contributes `eff_i = 0` and forces
     `nf_i = [0, 0, 0, 0]`, cleanly authenticating unused slots without burning any real nullifier.
4. **Overflow-Free `8`-Way Natural-Number Sum & Single Consolidated `135 B` Output Note:**
   Balanced tree of `7` `assertAddNoOverflowW` (`addNoOverflowW`) constraints enforces
   `totalAmt.toNat = ∑_{i=0}^7 eff_i.toNat < 2 ^ 64` (zero 64-bit wraparound) and binds
   `cmOut = note5Commit(txAsset, totalAmt, out_owner_root, [0, 0, 0, 0], outSalt)`.
-/

namespace PanZk.Pool.Pool5Consolidate

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend
  (poolDomain Pool poolLeaf poolLeaf_length treeNode treeNode_length pathRoot
   TraceCollision paths_collide_of_ne emptyLeaf encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Pool.Pool5Spend
  (pk5Tag own5Tag note5Tag nf5Tag pool5Depth pkPrf5 ownerRoot5 note5Words note5Commit note5Nullifier
   QuadMemberAt pool5Root PathsCollide SlotResolved slotResolved_of_member four_pow_eq_two_pow
   pool5_distinct_note_openings_collision zero_mask_of_carry_eq)
open PanZk.Pool.CoReceiptFill
  (turboShake1Block32_eq_hash32Lo quadMerkleStepW quadMerkleStepW_pubIoRev quadMerkleStepW_adv
   quadMerkleClimbW_sound)
open PanZk.Pool.Pool5Spend.SlabAt

set_option autoImplicit false

/-! ## 1. Public Statement (`48` Words) & Decoded Validity Structures -/

/-- Public statement handles of `pool5ConsolidateCircuit` (`48` `u64` words):
`poolRoot(4) || poolScope(4) || nf0..nf7(32) || cmOut(4) || binding(4)`. -/
structure Pool5ConsolidatePubWires where
  poolRoot  : WVec 4
  poolScope : WVec 4
  nf0       : WVec 4
  nf1       : WVec 4
  nf2       : WVec 4
  nf3       : WVec 4
  nf4       : WVec 4
  nf5       : WVec 4
  nf6       : WVec 4
  nf7       : WVec 4
  cmOut     : WVec 4
  binding   : WVec 4

/-- Evaluate all `48` public statement words in wire order. -/
def Pool5ConsolidatePubWires.toPubIo (p : Pool5ConsolidatePubWires) (w : Nat → BitVec 64) :
    List (BitVec 64) :=
  p.poolRoot.vals w ++ p.poolScope.vals w ++
    p.nf0.vals w ++ p.nf1.vals w ++ p.nf2.vals w ++ p.nf3.vals w ++
    p.nf4.vals w ++ p.nf5.vals w ++ p.nf6.vals w ++ p.nf7.vals w ++
    p.cmOut.vals w ++ p.binding.vals w

/-- Decoded validity witness of one of the `8` input slots of `pool5ConsolidateCircuit`. -/
structure ValidConsolidateInput (d : Nat)
    (poolRoot poolScope skSpend txAsset nf : List (BitVec 64))
    (effAmt : BitVec 64) : Type where
  active    : Bool
  guardRoot : List (BitVec 64)
  asset     : List (BitVec 64)
  amt       : BitVec 64
  appTag    : List (BitVec 64)
  salt      : List (BitVec 64)
  leafIdx   : BitVec 64
  hguard    : guardRoot.length = 4
  hasset    : asset.length = 4
  happ      : appTag.length = 4
  hsalt     : salt.length = 3
  hleafBnd  : leafIdx.toNat < 4 ^ d
  heff      : effAmt = if active then amt else 0#64
  hactiveAsset : active = true → asset = txAsset
  hactiveStandard : active = true → appTag = List.replicate 4 0#64
  hactiveNf : active = true →
    nf = note5Nullifier skSpend
      (note5Commit asset amt (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt) leafIdx poolScope
  hinactiveNf : active = false → nf = List.replicate 4 0#64
  hactiveMember : active = true →
    QuadMemberAt d poolRoot
      (note5Commit asset amt (ownerRoot5 (pkPrf5 skSpend) guardRoot) appTag salt) leafIdx.toNat

/-- Pairwise distinctness among all active `(active, nf)` slots. -/
def PairwiseActiveNeq : List (Bool × List (BitVec 64)) → Prop
  | [] => True
  | (a, nf) :: rest =>
      (∀ p ∈ rest, a = true → p.1 = true → nf ≠ p.2) ∧ PairwiseActiveNeq rest

/-- Complete decoded validity witness of an `8-to-1` `DRGPOOL5` dust consolidation. -/
structure ValidPool5Consolidate (d : Nat)
    (poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)) : Type where
  skSpend      : List (BitVec 64)
  txAsset      : List (BitVec 64)
  eff0         : BitVec 64
  eff1         : BitVec 64
  eff2         : BitVec 64
  eff3         : BitVec 64
  eff4         : BitVec 64
  eff5         : BitVec 64
  eff6         : BitVec 64
  eff7         : BitVec 64
  totalAmt     : BitVec 64
  outGuardRoot : List (BitVec 64)
  outSalt      : List (BitVec 64)
  hsk          : skSpend.length = 4
  htxAsset     : txAsset.length = 4
  houtGuard    : outGuardRoot.length = 4
  houtSalt     : outSalt.length = 3
  in0          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf0 eff0
  in1          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf1 eff1
  in2          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf2 eff2
  in3          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf3 eff3
  in4          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf4 eff4
  in5          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf5 eff5
  in6          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf6 eff6
  in7          : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf7 eff7
  hsum         : totalAmt.toNat =
    eff0.toNat + eff1.toNat + eff2.toNat + eff3.toNat +
    eff4.toNat + eff5.toNat + eff6.toNat + eff7.toNat
  hcmOut       : cmOut = note5Commit txAsset totalAmt
                   (ownerRoot5 (pkPrf5 skSpend) outGuardRoot) (List.replicate 4 0#64) outSalt
  hdistinct    : PairwiseActiveNeq
                   [(in0.active, nf0), (in1.active, nf1), (in2.active, nf2), (in3.active, nf3),
                    (in4.active, nf4), (in5.active, nf5), (in6.active, nf6), (in7.active, nf7)]

/-! ## 2. The `SlabM` circuit -/

/-- Allocate the `48`-word public statement of `pool5ConsolidateCircuit`. -/
def allocPool5ConsolidatePub : SlabM Pool5ConsolidatePubWires := do
  let poolRoot  ← allocPubVec 4
  let poolScope ← allocPubVec 4
  let nf0       ← allocPubVec 4
  let nf1       ← allocPubVec 4
  let nf2       ← allocPubVec 4
  let nf3       ← allocPubVec 4
  let nf4       ← allocPubVec 4
  let nf5       ← allocPubVec 4
  let nf6       ← allocPubVec 4
  let nf7       ← allocPubVec 4
  let cmOut     ← allocPubVec 4
  let binding   ← allocPubVec 4
  return { poolRoot, poolScope, nf0, nf1, nf2, nf3, nf4, nf5, nf6, nf7, cmOut, binding }

/-- Gated zero vector: when `mask.val w = BitVec.allOnes 64`, forces `a.vals w = List.replicate n 0#64`. -/
def assertZeroWhenMaskAllOnesVec {n : Nat} (mask : WWord) (a : WVec n) : SlabM Unit :=
  emitRows (a.words.map fun x => ⟨mask.lin, x.lin, SlabLin.zero⟩)

@[simp] theorem assertZeroWhenMaskAllOnesVec_pubIoRev {n : Nat} (mask : WWord) (a : WVec n)
    (s : SlabSt) :
    ((assertZeroWhenMaskAllOnesVec mask a).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem list_zero_when_mask_ones (w : Nat → BitVec 64) (mask : WWord)
    (hmask : mask.val w = BitVec.allOnes 64) :
    ∀ (xs : List WWord),
      (∀ r ∈ xs.map (fun x => (⟨mask.lin, x.lin, SlabLin.zero⟩ : SlabAndRow)), r.Sat w) →
      xs.map (fun x => x.val w) = List.replicate xs.length 0#64
  | [], _ => rfl
  | x :: xs, hsat => by
    simp only [List.map_cons, List.forall_mem_cons] at hsat
    have h0 := hsat.1
    rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_lin, hmask, BitVec.allOnes_and] at h0
    simp [h0, List.replicate_succ, list_zero_when_mask_ones w mask hmask xs hsat.2]

theorem assertZeroWhenMaskAllOnesVec_sound (w : Nat → BitVec 64) {n : Nat} (mask : WWord) (a : WVec n) :
    SlabSound w (assertZeroWhenMaskAllOnesVec mask a)
      (fun _ => mask.val w = BitVec.allOnes 64 → a.vals w = List.replicate n 0#64) := by
  refine (emitRows_sound w _).weaken fun _ h hmask => ?_
  have hz := list_zero_when_mask_ones w mask hmask a.words h
  simpa [WVec.vals, a.len_eq] using hz

/-- Active-gated 4-word inequality (`enI = allOnes ∧ enJ = allOnes → a ≠ b`): 12 words, 13 rows. -/
def assertGatedNeqVec4 (enI enJ : WWord) (a b : WVec 4) : SlabM Unit := do
  let both ← allocPrivWord
  emitRow ⟨enI.lin, enJ.lin, both.lin⟩
  let c0 ← allocPrivWord; let m0 ← allocPrivWord
  let c1 ← allocPrivWord; let m1 ← allocPrivWord
  let c2 ← allocPrivWord; let m2 ← allocPrivWord
  let c3 ← allocPrivWord; let m3 ← allocPrivWord
  let a0 := a.words[0]'(by rw [a.len_eq]; decide); let b0 := b.words[0]'(by rw [b.len_eq]; decide)
  let a1 := a.words[1]'(by rw [a.len_eq]; decide); let b1 := b.words[1]'(by rw [b.len_eq]; decide)
  let a2 := a.words[2]'(by rw [a.len_eq]; decide); let b2 := b.words[2]'(by rw [b.len_eq]; decide)
  let a3 := a.words[3]'(by rw [a.len_eq]; decide); let b3 := b.words[3]'(by rw [b.len_eq]; decide)
  let z01 ← allocPrivWord; let z23 ← allocPrivWord; let zAll ← allocPrivWord
  emitRows
    [ carryRow (a0.lin.xor b0.lin) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c0.idx
    , SlabAndRow.eqLin m0.lin (SlabLin.shift c0.idx (.sar 63))
    , carryRow (a1.lin.xor b1.lin) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c1.idx
    , SlabAndRow.eqLin m1.lin (SlabLin.shift c1.idx (.sar 63))
    , carryRow (a2.lin.xor b2.lin) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c2.idx
    , SlabAndRow.eqLin m2.lin (SlabLin.shift c2.idx (.sar 63))
    , carryRow (a3.lin.xor b3.lin) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c3.idx
    , SlabAndRow.eqLin m3.lin (SlabLin.shift c3.idx (.sar 63))
    , ⟨m0.lin.not, m1.lin.not, z01.lin⟩
    , ⟨m2.lin.not, m3.lin.not, z23.lin⟩
    , ⟨z01.lin, z23.lin, zAll.lin⟩
    , ⟨both.lin, zAll.lin, SlabLin.zero⟩ ]

@[simp] theorem assertGatedNeqVec4_pubIoRev (enI enJ : WWord) (a b : WVec 4) (s : SlabSt) :
    ((assertGatedNeqVec4 enI enJ a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertGatedNeqVec4_sound (w : Nat → BitVec 64) (enI enJ : WWord) (a b : WVec 4) :
    SlabSound w (assertGatedNeqVec4 enI enJ a b)
      (fun _ => enI.val w = BitVec.allOnes 64 → enJ.val w = BitVec.allOnes 64 → a.vals w ≠ b.vals w) := by
  rcases a with ⟨aws, ha⟩; rcases b with ⟨bws, hb⟩
  rcases aws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try cases ha
  rcases bws with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try cases hb
  unfold assertGatedNeqVec4; dsimp only
  apply (allocPrivWord_sound w).step; intro both _
  apply (emitRow_sound w _).step; intro _ hBoth
  apply (allocPrivWord_sound w).step; intro c0 _; apply (allocPrivWord_sound w).step; intro m0 _
  apply (allocPrivWord_sound w).step; intro c1 _; apply (allocPrivWord_sound w).step; intro m1 _
  apply (allocPrivWord_sound w).step; intro c2 _; apply (allocPrivWord_sound w).step; intro m2 _
  apply (allocPrivWord_sound w).step; intro c3 _; apply (allocPrivWord_sound w).step; intro m3 _
  apply (allocPrivWord_sound w).step; intro z01 _
  apply (allocPrivWord_sound w).step; intro z23 _
  apply (allocPrivWord_sound w).step; intro zAll _
  refine (emitRows_sound w _).weaken fun _ h hI hJ heq => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨hc0, hm0, hc1, hm1, hc2, hm2, hc3, hm3, hz01, hz23, hzAll, hfin⟩ := h
  simp only [WVec.vals, List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  obtain ⟨e0, e1, e2, e3⟩ := heq
  have z0 := zero_mask_of_carry_eq hc0 hm0 e0
  have z1 := zero_mask_of_carry_eq hc1 hm1 e1
  have z2 := zero_mask_of_carry_eq hc2 hm2 e2
  have z3 := zero_mask_of_carry_eq hc3 hm3 e3
  unfold SlabAndRow.Sat at hBoth hz01 hz23 hzAll
  simp only [WWord.val] at hI hJ
  simp only [eval_not, WWord.eval_lin, WWord.val, hI, hJ, z0, z1, z2, z3, BitVec.not_zero,
    BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hBoth hz01 hz23 hzAll
  rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_lin, WWord.val, WWord.val,
    ← hBoth, ← hzAll, ← hz01, ← hz23, BitVec.allOnes_and, BitVec.allOnes_and] at hfin
  exact absurd hfin (by decide)

def assertGatedNeqWith (enI : WWord) (nfI : WVec 4) : List (WWord × WVec 4) → SlabM Unit
  | [] => pure ()
  | (enJ, nfJ) :: rest => do
      assertGatedNeqVec4 enI enJ nfI nfJ
      assertGatedNeqWith enI nfI rest

@[simp] theorem assertGatedNeqWith_pubIoRev (enI : WWord) (nfI : WVec 4)
    (xs : List (WWord × WVec 4)) (s : SlabSt) :
    ((assertGatedNeqWith enI nfI xs).run s).2.pubIoRev = s.pubIoRev := by
  induction xs generalizing s with
  | nil => rfl
  | cons p rest ih => simp [assertGatedNeqWith, ih]

theorem assertGatedNeqWith_sound (w : Nat → BitVec 64) (enI : WWord) (nfI : WVec 4)
    (xs : List (WWord × WVec 4)) :
    SlabSound w (assertGatedNeqWith enI nfI xs)
      (fun _ => ∀ p ∈ xs, enI.val w = BitVec.allOnes 64 → p.1.val w = BitVec.allOnes 64 →
        nfI.vals w ≠ p.2.vals w) := by
  induction xs with
  | nil => apply SlabSound.pure; intro _ h; cases h
  | cons p rest ih =>
      unfold assertGatedNeqWith
      apply (assertGatedNeqVec4_sound w enI p.1 nfI p.2).step; intro _ hHead
      refine ih.weaken fun _ hRest q hq => ?_
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hHead
      · exact hRest q htl

/-- Enforce active pairwise distinctness across all ordered pairs `(i, j)` with `i < j`. -/
def assertPairwiseActiveNeq : List (WWord × WVec 4) → SlabM Unit
  | [] => pure ()
  | (enI, nfI) :: rest => do
      assertGatedNeqWith enI nfI rest
      assertPairwiseActiveNeq rest

@[simp] theorem assertPairwiseActiveNeq_pubIoRev (xs : List (WWord × WVec 4)) (s : SlabSt) :
    ((assertPairwiseActiveNeq xs).run s).2.pubIoRev = s.pubIoRev := by
  induction xs generalizing s with
  | nil => rfl
  | cons p rest ih => simp [assertPairwiseActiveNeq, ih]

theorem assertPairwiseActiveNeq_sound (w : Nat → BitVec 64) (xs : List (WWord × WVec 4)) :
    SlabSound w (assertPairwiseActiveNeq xs)
      (fun _ => PairwiseActiveNeq (xs.map fun p => (decide (p.1.val w = BitVec.allOnes 64), p.2.vals w))) := by
  induction xs with
  | nil => apply SlabSound.pure; trivial
  | cons p rest ih =>
      unfold assertPairwiseActiveNeq
      apply (assertGatedNeqWith_sound w p.1 p.2 rest).step; intro _ hHead
      refine ih.weaken fun _ hTail => ⟨?_, hTail⟩
      intro q hq ha hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact hHead r hr (of_decide_eq_true ha) (of_decide_eq_true hb)

/-- One masked `DRGPOOL5` consolidation input slot in `SlabM` (returns `(en, effAmt)`),
deriving its diversified `ownerRoot = ownerRoot5 pkPrf guardRoot` from its own `guardRoot`. -/
def consolidateInputW (d : Nat)
    (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4) : SlabM (WWord × WWord) := do
  let en        ← allocPrivWord
  let guardRoot ← allocPrivVec 4
  let asset     ← allocPrivVec 4
  let amt       ← allocPrivWord
  let appTag    ← allocPrivVec 4
  let salt      ← allocPrivVec 3
  let leafIdx   ← allocPrivWord
  let effAmt    ← allocPrivWord
  assertBoolW en
  emitRow ⟨en.lin, amt.lin, effAmt.lin⟩
  assertGatedEqVec en asset txAsset
  assertZeroWhenMaskAllOnesVec en appTag
  let ownerRoot ← turboShake1BlockW own5Tag (pkPrf ++w guardRoot) poolDomain
  let cmIn ← turboShake1BlockW note5Tag
    (asset ++w WVec.ofSingle amt ++w ownerRoot ++w appTag ++w salt) poolDomain
  let nfCalc ← turboShake1BlockW nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope) poolDomain
  assertGatedEqVec en pubNf nfCalc
  assertZeroWhenMaskZeroVec en pubNf
  assertShiftRightZeroW leafIdx (2 * d)
  let calcRoot ← foldRangeM d cmIn (fun t cur => quadMerkleStepW leafIdx t cur)
  assertGatedEqVec en calcRoot poolRoot
  return (en, effAmt)

@[simp] theorem consolidateInputW_pubIoRev (d : Nat)
    (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4) (s : SlabSt) :
    ((consolidateInputW d poolRoot poolScope skSpend pkPrf txAsset pubNf).run s).2.pubIoRev =
      s.pubIoRev := by
  simp [consolidateInputW, foldRangeM_pubIoRev]

/-- The three verifier keys share one public statement layout. -/
inductive ConsolidateWidth where
  | two | four | eight

def ConsolidateWidth.capacity : ConsolidateWidth → Nat
  | .two => 2
  | .four => 4
  | .eight => 8

/-- Slots beyond the chosen width keep a zero opening in the trace. Their enable and
effective amount are the same constrained zero word. No one-block calls are allocated. -/
def consolidateSlot (d : Nat) (width : ConsolidateWidth) (k : Nat)
    (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4) : SlabM (WWord × WWord) :=
  if k < width.capacity then
    consolidateInputW d poolRoot poolScope skSpend pkPrf txAsset pubNf
  else do
    let en ← allocPrivWord
    let rest ← allocPrivVec 17
    assertZeroVec (WVec.ofSingle en)
    assertZeroVec rest
    assertZeroVec pubNf
    return (en, en)

@[simp] theorem consolidateSlot_pubIoRev (d : Nat) (width : ConsolidateWidth) (k : Nat)
    (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4) (s : SlabSt) :
    ((consolidateSlot d width k poolRoot poolScope skSpend pkPrf txAsset pubNf).run s).2.pubIoRev =
      s.pubIoRev := by
  unfold consolidateSlot
  split <;> simp

/-- Private body of the `8-to-1` `DRGPOOL5` dust consolidation circuit at 4-ary tree depth `d`. -/
def pool5ConsolidateBody (d : Nat) (width : ConsolidateWidth) (pub : Pool5ConsolidatePubWires) :
    SlabM Pool5ConsolidatePubWires := do
  -- 1. Shared private spend key and single consolidation asset:
  let skSpend ← allocPrivVec 4
  let txAsset ← allocPrivVec 4
  let pkPrf   ← turboShake1BlockW pk5Tag skSpend poolDomain
  -- 2. Eight masked input slots sharing `(skSpend, txAsset)` with per-slot diversified `guardRoot`:
  let (en0, e0) ← consolidateSlot d width 0 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf0
  let (en1, e1) ← consolidateSlot d width 1 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf1
  let (en2, e2) ← consolidateSlot d width 2 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf2
  let (en3, e3) ← consolidateSlot d width 3 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf3
  let (en4, e4) ← consolidateSlot d width 4 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf4
  let (en5, e5) ← consolidateSlot d width 5 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf5
  let (en6, e6) ← consolidateSlot d width 6 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf6
  let (en7, e7) ← consolidateSlot d width 7 pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf7
  -- 3. Balanced overflow-free 8-way addition tree (`0` 64-bit wraparound):
  let s01      ← addNoOverflowW e0 e1
  let s23      ← addNoOverflowW e2 e3
  let s45      ← addNoOverflowW e4 e5
  let s67      ← addNoOverflowW e6 e7
  let s03      ← addNoOverflowW s01 s23
  let s47      ← addNoOverflowW s45 s67
  let totalAmt ← addNoOverflowW s03 s47
  -- 4. Single consolidated `135 B` standard output note under a fresh diversified `outGuardRoot`:
  let outGuardRoot ← allocPrivVec 4
  let outOwnerRoot ← turboShake1BlockW own5Tag (pkPrf ++w outGuardRoot) poolDomain
  let outAppTag    ← allocPrivVec 4
  assertZeroVec outAppTag
  let outSalt      ← allocPrivVec 3
  let cmOutCalc ← turboShake1BlockW note5Tag
    (txAsset ++w WVec.ofSingle totalAmt ++w outOwnerRoot ++w outAppTag ++w outSalt) poolDomain
  assertEqVec pub.cmOut cmOutCalc
  -- 5. Active pairwise distinctness across all 28 `(i, j)` pairs (`C2`):
  assertPairwiseActiveNeq
    [(en0, pub.nf0), (en1, pub.nf1), (en2, pub.nf2), (en3, pub.nf3),
     (en4, pub.nf4), (en5, pub.nf5), (en6, pub.nf6), (en7, pub.nf7)]
  return pub

theorem pool5ConsolidateBody_pubIoRev (d : Nat) (width : ConsolidateWidth) (pub : Pool5ConsolidatePubWires) (s : SlabSt) :
    ((pool5ConsolidateBody d width pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [pool5ConsolidateBody]

theorem pool5ConsolidateBody_fst (d : Nat) (width : ConsolidateWidth) (pub : Pool5ConsolidatePubWires) (s : SlabSt) :
    ((pool5ConsolidateBody d width pub).run s).1 = pub := by
  simp [pool5ConsolidateBody]

/-- Complete `SlabM` program for `8-to-1` `DRGPOOL5` dust consolidation. -/
def pool5ConsolidateM (d : Nat) (width : ConsolidateWidth) : SlabM Pool5ConsolidatePubWires := do
  let pub ← allocPool5ConsolidatePub
  pool5ConsolidateBody d width pub

/-- Compiled `SlabCircuit` for `8-to-1` `DRGPOOL5` dust consolidation at 4-ary tree depth `d`. -/
def pool5ConsolidateCircuit (d : Nat) (width : ConsolidateWidth := .eight) : SlabCircuit :=
  SlabM.build (pool5ConsolidateM d width)

/-! ## 3. Compositional `SlabM` Soundness Proof (Zero Hardcoded Word Indices) -/

theorem allocPool5ConsolidatePub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocPool5ConsolidatePub
      (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocPool5ConsolidatePub, allocPubVec, Pool5ConsolidatePubWires.toPubIo,
      List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- Input slot opening `v` is the trace's own words from the slot gadget's first word `c`, in the
order `consolidateInputW` allocates them: the enable mask is word `c` (all-ones exactly when the
slot is active), `guardRoot` words `c + 1 ..< c + 5`, `asset` words `c + 5 ..< c + 9`, the amount
word `c + 9`, `appTag` words `c + 10 ..< c + 14`, `salt` words `c + 14 ..< c + 17` and `leafIdx`
word `c + 17`. -/
def ConsInputAt (w : Nat → BitVec 64) (c : Nat) {d : Nat}
    {poolRoot poolScope skSpend txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (v : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf effAmt) : Prop :=
  (v.active = false → w c = 0#64) ∧ (v.active = true → w c = BitVec.allOnes 64) ∧
  v.guardRoot = wordsAt w (c + 1) 4 ∧ v.asset = wordsAt w (c + 5) 4 ∧ v.amt = w (c + 9) ∧
  v.appTag = wordsAt w (c + 10) 4 ∧ v.salt = wordsAt w (c + 14) 3 ∧ v.leafIdx = w (c + 17)

/-- One input slot allocates its `19` opening and effective-amount words, the owner-root,
commitment and nullifier hashes (`325` words each) and `d` Merkle steps (`345` words each). -/
theorem consolidateInputW_adv (d : Nat) (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4) :
    Adv (consolidateInputW d poolRoot poolScope skSpend pkPrf txAsset pubNf) (994 + 345 * d) := by
  intro s
  unfold consolidateInputW
  refine Adv.run_bind allocPrivWord_adv fun en s1 h1 => ?_
  refine Adv.run_bind (allocPrivVec_adv 4) fun guardRoot s2 h2 => ?_
  refine Adv.run_bind (allocPrivVec_adv 4) fun asset s3 h3 => ?_
  refine Adv.run_bind allocPrivWord_adv fun amt s4 h4 => ?_
  refine Adv.run_bind (allocPrivVec_adv 4) fun appTag s5 h5 => ?_
  refine Adv.run_bind (allocPrivVec_adv 3) fun salt s6 h6 => ?_
  refine Adv.run_bind allocPrivWord_adv fun leafIdx s7 h7 => ?_
  refine Adv.run_bind allocPrivWord_adv fun effAmt s8 h8 => ?_
  refine Adv.run_bind (emitRow_adv _) fun _ s9 h9 => ?_
  refine Adv.run_bind (emitRow_adv _) fun _ s10 h10 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s11 h11 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s12 h12 => ?_
  refine Adv.run_bind (turboShake1BlockW_adv _ _ _) fun ownerRoot s13 h13 => ?_
  refine Adv.run_bind (turboShake1BlockW_adv _ _ _) fun cmIn s14 h14 => ?_
  refine Adv.run_bind (turboShake1BlockW_adv _ _ _) fun _ s15 h15 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s16 h16 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s17 h17 => ?_
  refine Adv.run_bind (emitRow_adv _) fun _ s18 h18 => ?_
  refine Adv.run_bind (foldRangeM_adv d cmIn _ fun t cur => quadMerkleStepW_adv leafIdx t cur)
    fun calcRoot s19 h19 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s20 h20 => ?_
  show s20.nextWord = _
  omega

/-- Soundness of one masked consolidation input slot from its entry state `s`: the slot decodes
to a valid input whose opening is the trace's own words from `s.nextWord` (`ConsInputAt`). -/
theorem consolidateInputW_soundAt (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4)
    (hPk : pkPrf.vals w = pkPrf5 (skSpend.vals w)) (s : SlabSt) :
    SlabSoundAt w s (consolidateInputW d poolRoot poolScope skSpend pkPrf txAsset pubNf)
      (fun res => ∃ v : ValidConsolidateInput d
        (poolRoot.vals w) (poolScope.vals w) (skSpend.vals w)
        (txAsset.vals w) (pubNf.vals w) (res.2.val w),
        decide (res.1.val w = BitVec.allOnes 64) = v.active ∧ ConsInputAt w s.nextWord v) := by
  unfold consolidateInputW
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun en s1 e1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s1) fun guardRoot s2 e2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s2) fun asset s3 e3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s3) fun amt s4 e4 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s4) fun appTag s5 e5 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s5) fun salt s6 e6 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s6) fun leafIdx s7 e7 _ => ?_
  obtain ⟨pEn, m1⟩ := allocPrivWord_run e1
  obtain ⟨pGuard, m2⟩ := allocPrivVec_run w e2
  obtain ⟨pAsset, m3⟩ := allocPrivVec_run w e3
  obtain ⟨pAmt, m4⟩ := allocPrivWord_run e4
  obtain ⟨pApp, m5⟩ := allocPrivVec_run w e5
  obtain ⟨pSalt, m6⟩ := allocPrivVec_run w e6
  obtain ⟨pLeaf, -⟩ := allocPrivWord_run e7
  have qEn : en.val w = w s.nextWord := by rw [pEn]; rfl
  have qGuard : guardRoot.vals w = wordsAt w (s.nextWord + 1) 4 := by rw [pGuard, m1]
  have qAsset : asset.vals w = wordsAt w (s.nextWord + 5) 4 := by
    rw [pAsset, show s2.nextWord = s.nextWord + 5 by omega]
  have qAmt : amt.val w = w (s.nextWord + 9) := by
    rw [pAmt, show s3.nextWord = s.nextWord + 9 by omega]; rfl
  have qApp : appTag.vals w = wordsAt w (s.nextWord + 10) 4 := by
    rw [pApp, show s4.nextWord = s.nextWord + 10 by omega]
  have qSalt : salt.vals w = wordsAt w (s.nextWord + 14) 3 := by
    rw [pSalt, show s5.nextWord = s.nextWord + 14 by omega]
  have qLeaf : leafIdx.val w = w (s.nextWord + 17) := by
    rw [pLeaf, show s6.nextWord = s.nextWord + 17 by omega]; rfl
  apply SlabSound.at
  apply (allocPrivWord_sound w).step; intro effAmt _
  apply (assertBoolW_sound w en).step; intro _ hBool
  apply (emitRow_sound w _).step; intro _ hEffRow
  apply (assertGatedEqVec_sound w en asset txAsset).step; intro _ hAssetEq
  apply (assertZeroWhenMaskAllOnesVec_sound w en appTag).step; intro _ hAppZero
  apply (turboShake1BlockW_sound w own5Tag (pkPrf ++w guardRoot) poolDomain).step
  intro ownerRoot hOwn
  apply (turboShake1BlockW_sound w note5Tag
    (asset ++w WVec.ofSingle amt ++w ownerRoot ++w appTag ++w salt) poolDomain).step
  intro cmIn hCmIn
  apply (turboShake1BlockW_sound w nf5Tag
    (skSpend ++w cmIn ++w WVec.ofSingle leafIdx ++w poolScope) poolDomain).step
  intro nfCalc hNfCalc
  apply (assertGatedEqVec_sound w en pubNf nfCalc).step; intro _ hNfOn
  apply (assertZeroWhenMaskZeroVec_sound w en pubNf).step; intro _ hNfOff
  apply (assertShiftRightZeroW_sound w leafIdx (2 * d) hd).step; intro _ hLeafLt2d
  apply (quadMerkleClimbW_sound w d hd leafIdx cmIn).step
  intro calcRoot ⟨ps, hplen, hpwf, hpcur, hpmod⟩
  apply (assertGatedEqVec_sound w en calcRoot poolRoot).step; intro _ hRootEq
  apply SlabSound.pure
  have hOwnEq : ownerRoot.vals w = ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hPk] using hOwn
  have hCmInEq : cmIn.vals w = note5Commit (asset.vals w) (amt.val w)
      (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hOwnEq, List.append_assoc] using hCmIn
  have hNfCalcEq : nfCalc.vals w = note5Nullifier (skSpend.vals w)
      (note5Commit (asset.vals w) (amt.val w)
        (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
      (leafIdx.val w) (poolScope.vals w) := by
    rw [hNfCalc, turboShake1Block32_eq_hash32Lo]
    simp [note5Nullifier, hCmInEq, List.append_assoc]
  have hLeafLt4d : (leafIdx.val w).toNat < 4 ^ d := by
    rw [four_pow_eq_two_pow]; exact hLeafLt2d
  have hEffEq : (en.val w &&& amt.val w) = effAmt.val w := by
    simp only [SlabAndRow.Sat, WWord.eval_lin, BitVec.xor_eq_zero_iff] at hEffRow
    exact hEffRow
  rcases hBool with hOff | hOn
  · have hEff0 : effAmt.val w = 0#64 := by
      rw [← hEffEq, hOff, BitVec.zero_and]
    exact ⟨⟨false, guardRoot.vals w, asset.vals w, amt.val w, appTag.vals w, salt.vals w,
      leafIdx.val w, guardRoot.vals_length w, asset.vals_length w, appTag.vals_length w,
      salt.vals_length w, hLeafLt4d, by simp [hEff0], (fun h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h), (fun _ => hNfOff hOff), (fun h => nomatch h)⟩, by simp [hOff],
      fun _ => qEn.symm.trans hOff, fun h => Bool.noConfusion h, qGuard, qAsset, qAmt, qApp, qSalt,
      qLeaf⟩
  · have hEffA : effAmt.val w = amt.val w := by
      rw [← hEffEq, hOn, BitVec.allOnes_and]
    have hMem : QuadMemberAt d (poolRoot.vals w)
        (note5Commit (asset.vals w) (amt.val w)
          (ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w)) (appTag.vals w) (salt.vals w))
        (leafIdx.val w).toNat := by
      refine ⟨ps, hplen, hpwf, ?_, ?_⟩
      · rw [← hCmInEq, ← hpcur, hRootEq hOn]
      · rw [← hpmod, Nat.mod_eq_of_lt hLeafLt2d]
    exact ⟨⟨true, guardRoot.vals w, asset.vals w, amt.val w, appTag.vals w, salt.vals w,
      leafIdx.val w, guardRoot.vals_length w, asset.vals_length w, appTag.vals_length w,
      salt.vals_length w, hLeafLt4d, by simp [hEffA], (fun _ => hAssetEq hOn), (fun _ => hAppZero hOn),
      (fun _ => (hNfOn hOn).trans hNfCalcEq),
      (fun h => nomatch h), (fun _ => hMem)⟩, by simp [hOn],
      fun h => Bool.noConfusion h, fun _ => qEn.symm.trans hOn, qGuard, qAsset, qAmt, qApp, qSalt,
      qLeaf⟩

/-- Trace size for an enabled-capable slot or a forced-zero opening. -/
def slotWords (d : Nat) (width : ConsolidateWidth) (k : Nat) : Nat :=
  if k < width.capacity then 994 + 345 * d else 18

theorem consolidateSlot_adv (d : Nat) (width : ConsolidateWidth) (k : Nat)
    (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4) :
    Adv (consolidateSlot d width k poolRoot poolScope skSpend pkPrf txAsset pubNf)
      (slotWords d width k) := by
  unfold consolidateSlot slotWords
  split
  · exact consolidateInputW_adv _ _ _ _ _ _ _
  · intro s; rfl

/-- The selected circuit has the original input semantics, and no slot beyond its width
can contribute an amount or nullifier. Even a padded opening is read from the trace. -/
theorem consolidateSlot_soundAt (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (width : ConsolidateWidth) (k : Nat) (poolRoot poolScope skSpend pkPrf txAsset pubNf : WVec 4)
    (hPk : pkPrf.vals w = pkPrf5 (skSpend.vals w)) (s : SlabSt) :
    SlabSoundAt w s (consolidateSlot d width k poolRoot poolScope skSpend pkPrf txAsset pubNf)
      (fun res => ∃ v : ValidConsolidateInput d
        (poolRoot.vals w) (poolScope.vals w) (skSpend.vals w)
        (txAsset.vals w) (pubNf.vals w) (res.2.val w),
        decide (res.1.val w = BitVec.allOnes 64) = v.active ∧ ConsInputAt w s.nextWord v ∧
        (width.capacity ≤ k → v.active = false)) := by
  unfold consolidateSlot
  split
  · rename_i hk
    intro h
    obtain ⟨v, ha, hp⟩ := consolidateInputW_soundAt w d hd _ _ _ _ _ _ hPk s h
    exact ⟨v, ha, hp, fun hn => False.elim (Nat.not_le_of_gt hk hn)⟩
  · refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun en s1 e1 _ => ?_
    refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 17) s1) fun rest s2 e2 _ => ?_
    apply SlabSound.at
    apply (assertZeroVec_sound w (WVec.ofSingle en)).step; intro _ he
    apply (assertZeroVec_sound w rest).step; intro _ hr
    apply (assertZeroVec_sound w pubNf).step; intro _ hn
    apply SlabSound.pure
    have hen : en.val w = 0#64 := by simpa using he
    obtain ⟨pe, m1⟩ := allocPrivWord_run e1
    have he0 : w s.nextWord = 0#64 := by rw [pe] at hen; exact hen
    rw [(allocPrivVec_run w e2).1, m1] at hr
    have hleaf : w (s.nextWord + 17) = 0#64 :=
      Option.some.inj (congrArg (fun xs => xs[16]?) hr)
    have hlt : (w (s.nextWord + 17)).toNat < 4 ^ d := by
      rw [hleaf]; exact Nat.pow_pos (by decide)
    exact ⟨⟨false, wordsAt w (s.nextWord + 1) 4, wordsAt w (s.nextWord + 5) 4,
      w (s.nextWord + 9), wordsAt w (s.nextWord + 10) 4, wordsAt w (s.nextWord + 14) 3,
      w (s.nextWord + 17), by simp, by simp, by simp, by simp, hlt, hen,
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun _ => hn,
      fun h => nomatch h⟩, by simp [hen],
      ⟨fun _ => he0, fun h => Bool.noConfusion h, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩

/-- First word of slot k after the key, asset and public-key hash. -/
def consInBase (b d : Nat) (width : ConsolidateWidth) : Nat → Nat
  | 0 => b + 333
  | k + 1 => consInBase b d width k + slotWords d width k

/-- The consolidation's openings `V` are the trace's own words from the body's first word `b`:
`skSpend` words `b ..< b + 4`, `txAsset` `b + 4 ..< b + 8`, input slot `k`'s opening from
`consInBase b d width k` (`ConsInputAt`), `outGuardRoot` after the eight slots and seven sum words, and
`outSalt` after `outOwnerRoot` and `outAppTag`. -/
def ConsolidateOpeningAt (w : Nat → BitVec 64) (b : Nat) (width : ConsolidateWidth) {d : Nat}
    {poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (V : ValidPool5Consolidate d poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut) :
    Prop :=
  V.skSpend = wordsAt w b 4 ∧ V.txAsset = wordsAt w (b + 4) 4 ∧
  ConsInputAt w (consInBase b d width 0) V.in0 ∧ ConsInputAt w (consInBase b d width 1) V.in1 ∧
  ConsInputAt w (consInBase b d width 2) V.in2 ∧ ConsInputAt w (consInBase b d width 3) V.in3 ∧
  ConsInputAt w (consInBase b d width 4) V.in4 ∧ ConsInputAt w (consInBase b d width 5) V.in5 ∧
  ConsInputAt w (consInBase b d width 6) V.in6 ∧ ConsInputAt w (consInBase b d width 7) V.in7 ∧
  V.outGuardRoot = wordsAt w (consInBase b d width 8 + 7) 4 ∧
  V.outSalt = wordsAt w (consInBase b d width 8 + 340) 3 ∧
  (width.capacity ≤ 2 → V.in2.active = false) ∧ (width.capacity ≤ 3 → V.in3.active = false) ∧
  (width.capacity ≤ 4 → V.in4.active = false) ∧ (width.capacity ≤ 5 → V.in5.active = false) ∧
  (width.capacity ≤ 6 → V.in6.active = false) ∧ (width.capacity ≤ 7 → V.in7.active = false)

/-- Body soundness from the entry state `s`: a valid consolidation whose openings are the trace's
own words from `s.nextWord` (`ConsolidateOpeningAt`). -/
theorem pool5ConsolidateBody_soundAt (width : ConsolidateWidth) (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (pub : Pool5ConsolidatePubWires) (s : SlabSt) :
    SlabSoundAt w s (pool5ConsolidateBody d width pub)
      (fun out => out = pub ∧
        ∃ V : ValidPool5Consolidate d
          (pub.poolRoot.vals w) (pub.poolScope.vals w)
          (pub.nf0.vals w) (pub.nf1.vals w) (pub.nf2.vals w) (pub.nf3.vals w)
          (pub.nf4.vals w) (pub.nf5.vals w) (pub.nf6.vals w) (pub.nf7.vals w)
          (pub.cmOut.vals w),
          ConsolidateOpeningAt w s.nextWord width V) := by
  unfold pool5ConsolidateBody
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s) fun skSpend s1 E1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s1) fun txAsset s2 E2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (turboShake1BlockW_sound w pk5Tag skSpend poolDomain) s2)
    fun pkPrf s3 E3 hPk => ?_
  have hPkEq : pkPrf.vals w = pkPrf5 (skSpend.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hPk
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 0
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf0 hPkEq s3) fun r0 s4 E4 ⟨v0, ha0, hp0, _⟩ => ?_
  obtain ⟨en0, e0⟩ := r0
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 1
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf1 hPkEq s4) fun r1 s5 E5 ⟨v1, ha1, hp1, _⟩ => ?_
  obtain ⟨en1, e1⟩ := r1
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 2
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf2 hPkEq s5) fun r2 s6 E6 ⟨v2, ha2, hp2, hc2⟩ => ?_
  obtain ⟨en2, e2⟩ := r2
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 3
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf3 hPkEq s6) fun r3 s7 E7 ⟨v3, ha3, hp3, hc3⟩ => ?_
  obtain ⟨en3, e3⟩ := r3
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 4
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf4 hPkEq s7) fun r4 s8 E8 ⟨v4, ha4, hp4, hc4⟩ => ?_
  obtain ⟨en4, e4⟩ := r4
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 5
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf5 hPkEq s8) fun r5 s9 E9 ⟨v5, ha5, hp5, hc5⟩ => ?_
  obtain ⟨en5, e5⟩ := r5
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 6
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf6 hPkEq s9) fun r6 s10 E10 ⟨v6, ha6, hp6, hc6⟩ => ?_
  obtain ⟨en6, e6⟩ := r6
  refine SlabSoundAt.bind (consolidateSlot_soundAt w d hd width 7
    pub.poolRoot pub.poolScope skSpend pkPrf txAsset pub.nf7 hPkEq s10) fun r7 s11 E11 ⟨v7, ha7, hp7, hc7⟩ => ?_
  obtain ⟨en7, e7⟩ := r7
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w e0 e1) s11)
    fun s01 s12 E12 h01 => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w e2 e3) s12)
    fun s23 s13 E13 h23 => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w e4 e5) s13)
    fun s45 s14 E14 h45 => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w e6 e7) s14)
    fun s67 s15 E15 h67 => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w s01 s23) s15)
    fun s03 s16 E16 h03 => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w s45 s67) s16)
    fun s47 s17 E17 h47 => ?_
  refine SlabSoundAt.bind (SlabSound.at (addNoOverflowW_sound w s03 s47) s17)
    fun totalAmt s18 E18 hTot => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s18) fun outGuardRoot s19 E19 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (turboShake1BlockW_sound w own5Tag (pkPrf ++w outGuardRoot) poolDomain) s19)
    fun outOwnerRoot s20 E20 hOutOwn => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s20) fun outAppTag s21 E21 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertZeroVec_sound w outAppTag) s21)
    fun _ s22 E22 hAppZero => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s22) fun outSalt s23 E23 _ => ?_
  obtain ⟨pSk, m1⟩ := allocPrivVec_run w E1
  obtain ⟨pTx, m2⟩ := allocPrivVec_run w E2
  have n3 := (turboShake1BlockW_adv pk5Tag skSpend poolDomain).of_run E3
  have hIn := fun k => consolidateSlot_adv d width k pub.poolRoot pub.poolScope skSpend pkPrf txAsset
  have n4 := (hIn 0 pub.nf0).of_run E4
  have n5 := (hIn 1 pub.nf1).of_run E5
  have n6 := (hIn 2 pub.nf2).of_run E6
  have n7 := (hIn 3 pub.nf3).of_run E7
  have n8 := (hIn 4 pub.nf4).of_run E8
  have n9 := (hIn 5 pub.nf5).of_run E9
  have n10 := (hIn 6 pub.nf6).of_run E10
  have n11 := (hIn 7 pub.nf7).of_run E11
  have n12 : s12.nextWord = s11.nextWord + 1 := congrArg (fun p => p.2.nextWord) E12
  have n13 : s13.nextWord = s12.nextWord + 1 := congrArg (fun p => p.2.nextWord) E13
  have n14 : s14.nextWord = s13.nextWord + 1 := congrArg (fun p => p.2.nextWord) E14
  have n15 : s15.nextWord = s14.nextWord + 1 := congrArg (fun p => p.2.nextWord) E15
  have n16 : s16.nextWord = s15.nextWord + 1 := congrArg (fun p => p.2.nextWord) E16
  have n17 : s17.nextWord = s16.nextWord + 1 := congrArg (fun p => p.2.nextWord) E17
  have n18 : s18.nextWord = s17.nextWord + 1 := congrArg (fun p => p.2.nextWord) E18
  obtain ⟨pOutGuard, m19⟩ := allocPrivVec_run w E19
  have n20 := (turboShake1BlockW_adv own5Tag (pkPrf ++w outGuardRoot) poolDomain).of_run E20
  have m21 := (allocPrivVec_run w E21).2
  have n22 : s22.nextWord = s21.nextWord := congrArg (fun p => p.2.nextWord) E22
  obtain ⟨pOutSalt, -⟩ := allocPrivVec_run w E23
  have qSk : skSpend.vals w = wordsAt w s.nextWord 4 := pSk
  have qTx : txAsset.vals w = wordsAt w (s.nextWord + 4) 4 := by rw [pTx, m1]
  have b0 : s3.nextWord = consInBase s.nextWord d width 0 := by simp only [consInBase]; omega
  have b1 : s4.nextWord = consInBase s.nextWord d width 1 := by simp only [consInBase]; omega
  have b2 : s5.nextWord = consInBase s.nextWord d width 2 := by simp only [consInBase]; omega
  have b3 : s6.nextWord = consInBase s.nextWord d width 3 := by simp only [consInBase]; omega
  have b4 : s7.nextWord = consInBase s.nextWord d width 4 := by simp only [consInBase]; omega
  have b5 : s8.nextWord = consInBase s.nextWord d width 5 := by simp only [consInBase]; omega
  have b6 : s9.nextWord = consInBase s.nextWord d width 6 := by simp only [consInBase]; omega
  have b7 : s10.nextWord = consInBase s.nextWord d width 7 := by simp only [consInBase]; omega
  have qOutGuard : outGuardRoot.vals w = wordsAt w (consInBase s.nextWord d width 8 + 7) 4 := by
    rw [pOutGuard, show s18.nextWord = consInBase s.nextWord d width 8 + 7 by simp only [consInBase]; omega]
  have qOutSalt : outSalt.vals w = wordsAt w (consInBase s.nextWord d width 8 + 340) 3 := by
    rw [pOutSalt, show s22.nextWord = consInBase s.nextWord d width 8 + 340 by simp only [consInBase]; omega]
  rw [b0] at hp0
  rw [b1] at hp1
  rw [b2] at hp2
  rw [b3] at hp3
  rw [b4] at hp4
  rw [b5] at hp5
  rw [b6] at hp6
  rw [b7] at hp7
  apply SlabSound.at
  apply (turboShake1BlockW_sound w note5Tag
    (txAsset ++w WVec.ofSingle totalAmt ++w outOwnerRoot ++w outAppTag ++w outSalt) poolDomain).step
  intro cmOutCalc hCmOut
  apply (assertEqVec_sound w pub.cmOut cmOutCalc).step; intro _ hCmEq
  apply (assertPairwiseActiveNeq_sound w
    [(en0, pub.nf0), (en1, pub.nf1), (en2, pub.nf2), (en3, pub.nf3),
     (en4, pub.nf4), (en5, pub.nf5), (en6, pub.nf6), (en7, pub.nf7)]).step
  intro _ hPair
  apply SlabSound.pure
  have hOutOwnEq : outOwnerRoot.vals w = ownerRoot5 (pkPrf5 (skSpend.vals w)) (outGuardRoot.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hPkEq] using hOutOwn
  have hSum : (totalAmt.val w).toNat =
      (e0.val w).toNat + (e1.val w).toNat + (e2.val w).toNat + (e3.val w).toNat +
      (e4.val w).toNat + (e5.val w).toNat + (e6.val w).toNat + (e7.val w).toNat := by
    omega
  have hOutEq : pub.cmOut.vals w = note5Commit (txAsset.vals w) (totalAmt.val w)
      (ownerRoot5 (pkPrf5 (skSpend.vals w)) (outGuardRoot.vals w))
      (List.replicate 4 0#64) (outSalt.vals w) := by
    rw [hCmEq]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hOutOwnEq, hAppZero,
      List.append_assoc] using hCmOut
  simp only [List.map_cons, List.map_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at hPair
  exact ⟨rfl, ⟨skSpend.vals w, txAsset.vals w,
    e0.val w, e1.val w, e2.val w, e3.val w, e4.val w, e5.val w, e6.val w, e7.val w,
    totalAmt.val w, outGuardRoot.vals w, outSalt.vals w,
    skSpend.vals_length w, txAsset.vals_length w, outGuardRoot.vals_length w, outSalt.vals_length w,
    v0, v1, v2, v3, v4, v5, v6, v7, hSum, hOutEq, hPair⟩,
    qSk, qTx, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, qOutGuard, qOutSalt,
    hc2, hc3, hc4, hc5, hc6, hc7⟩

/-- The public handles of `pool5ConsolidateM` and the state its body starts from (after the `48`
public words). -/
def consPub : Pool5ConsolidatePubWires := (allocPool5ConsolidatePub.run SlabSt.empty).1

def consBodyEntry : SlabSt := (allocPool5ConsolidatePub.run SlabSt.empty).2

theorem consBodyEntry_nextWord : consBodyEntry.nextWord = 48 := rfl

/-- The program's public words are the statement: `SlabSoundPub` with no private claim. -/
theorem pool5ConsolidateM_pubSound (width : ConsolidateWidth) (w : Nat → BitVec 64) (d : Nat) :
    SlabSoundPub w (pool5ConsolidateM d width) (fun out => out.toPubIo w) (fun _ => True) := by
  unfold pool5ConsolidateM
  exact (allocPool5ConsolidatePub_pubSound w).then_priv
    (fun pub s => pool5ConsolidateBody_pubIoRev d width pub s)
    (fun pub s => by rw [pool5ConsolidateBody_fst])
    (fun _ _ => ⟨fun _ _ => trivial⟩)

/-- The whole program from the empty state: a valid consolidation whose openings are the trace's
words from `48` (`ConsolidateOpeningAt`). -/
theorem pool5ConsolidateM_soundAt (width : ConsolidateWidth) (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64) :
    SlabSoundAt w SlabSt.empty (pool5ConsolidateM d width)
      (fun out => ∃ V : ValidPool5Consolidate d
        (out.poolRoot.vals w) (out.poolScope.vals w)
        (out.nf0.vals w) (out.nf1.vals w) (out.nf2.vals w) (out.nf3.vals w)
        (out.nf4.vals w) (out.nf5.vals w) (out.nf6.vals w) (out.nf7.vals w)
        (out.cmOut.vals w),
        ConsolidateOpeningAt w 48 width V) := by
  unfold pool5ConsolidateM
  refine SlabSoundAt.bind (SlabSound.at (allocPool5ConsolidatePub_pubSound w).sound SlabSt.empty)
    fun pub s e _ => ?_
  have hpub : pub = consPub := congrArg Prod.fst e
  have hs : s = consBodyEntry := congrArg Prod.snd e
  subst hpub hs
  intro hrows
  obtain ⟨hout, V, hV⟩ := pool5ConsolidateBody_soundAt width w d hd consPub consBodyEntry hrows
  rw [hout]
  rw [consBodyEntry_nextWord] at hV
  exact ⟨V, hV⟩

/-- **Circuit Soundness (no hash assumption):**
Every satisfying trace of `pool5ConsolidateCircuit d width` (`2 * d < 64`) yields a
`ValidPool5Consolidate` over shared `(txAsset, skSpend)` with overflow-free 8-way sum, whose
openings are the trace's own words from word `48` (`ConsolidateOpeningAt`): the shared key and
asset at `48 ..< 56`, input slot `k` from `consInBase 48 d width k`, the output salt after the
slots. -/
theorem pool5ConsolidateCircuit_sat_implies_valid (width : ConsolidateWidth) (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hNf2 : nf2.length = 4) (hNf3 : nf3.length = 4)
    (hNf4 : nf4.length = 4) (hNf5 : nf5.length = 4) (hNf6 : nf6.length = 4) (hNf7 : nf7.length = 4)
    (hCmOut : cmOut.length = 4) (_hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5ConsolidateCircuit d width).Sat
      (poolRoot ++ poolScope ++ nf0 ++ nf1 ++ nf2 ++ nf3 ++ nf4 ++ nf5 ++ nf6 ++ nf7 ++
        cmOut ++ binding) w) :
    ∃ V : ValidPool5Consolidate d poolRoot poolScope
      nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut,
      ConsolidateOpeningAt w 48 width V := by
  obtain ⟨hio, -⟩ := SlabM.run_sound (pool5ConsolidateM_pubSound width w d) hsat
  have hValid := SlabM.run_soundAt (pool5ConsolidateM_soundAt width w d hd) hsat
  let out := ((pool5ConsolidateM d width).run SlabSt.empty).1
  change _ = out.toPubIo w at hio
  unfold Pool5ConsolidatePubWires.toPubIo at hio
  obtain ⟨h10, _⟩ := List.append_inj hio
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5, hNf6, hNf7, hCmOut])
  obtain ⟨h9, eCmOut⟩ := List.append_inj h10
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5, hNf6, hNf7])
  obtain ⟨h8, eNf7⟩ := List.append_inj h9
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5, hNf6])
  obtain ⟨h7, eNf6⟩ := List.append_inj h8
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4, hNf5])
  obtain ⟨h6, eNf5⟩ := List.append_inj h7
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3, hNf4])
  obtain ⟨h5, eNf4⟩ := List.append_inj h6
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2, hNf3])
  obtain ⟨h4, eNf3⟩ := List.append_inj h5
    (by simp [hRoot, hScope, hNf0, hNf1, hNf2])
  obtain ⟨h3, eNf2⟩ := List.append_inj h4
    (by simp [hRoot, hScope, hNf0, hNf1])
  obtain ⟨h2, eNf1⟩ := List.append_inj h3
    (by simp [hRoot, hScope, hNf0])
  obtain ⟨h1, eNf0⟩ := List.append_inj h2
    (by simp [hRoot, hScope])
  obtain ⟨eRoot, eScope⟩ := List.append_inj h1 (by simp [hRoot])
  rw [eRoot, eScope, eNf0, eNf1, eNf2, eNf3, eNf4, eNf5, eNf6, eNf7, eCmOut]
  exact hValid

/-- An active consolidation input occupies its claimed slot in `leaves`. See
`activeInPool_or_pathsCollide` for the resolution at a stored slot. -/
def ActiveInPool (leaves : Pool) (txAsset : List (BitVec 64))
    {d : Nat} {poolRoot poolScope skSpend nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf effAmt) : Prop :=
  vin.active = true →
    leaves vin.leafIdx.toNat =
      some (note5Commit txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt)

/-- An active consolidation input is `SlotResolved` at its claimed slot: the slot holds its
commitment, or the commitment is the empty leaf, or the input's own authentication path collides
with the tree. -/
def ActiveResolved (leaves : Pool) (txAsset : List (BitVec 64))
    {d : Nat} {poolRoot poolScope skSpend nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d poolRoot poolScope skSpend txAsset nf effAmt) : Prop :=
  vin.active = true →
    SlotResolved d leaves
      (note5Commit txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt)
      vin.leafIdx.toNat

/-- An active `ValidConsolidateInput` against `pool5Root d leaves` resolves its slot. -/
theorem validConsolidateInput_extract_slot (d : Nat) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    {poolScope skSpend txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d (pool5Root d leaves) poolScope skSpend txAsset nf effAmt) :
    ActiveResolved leaves txAsset vin := by
  intro hact
  have hm := vin.hactiveMember hact
  rw [vin.hactiveAsset hact] at hm
  exact slotResolved_of_member d leaves hleaves rfl hm

/-- A stored slot cannot take the vacant-slot branch. Even if the stored digest
is all zeros, compare the opening to the actual leaf. A mismatch gives the
two colliding calls on every authentication path, including the trace's. -/
theorem activeInPool_or_pathsCollide {d : Nat} {leaves : Pool}
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    {poolScope skSpend txAsset nf leaf : List (BitVec 64)} {effAmt : BitVec 64}
    (vin : ValidConsolidateInput d (pool5Root d leaves) poolScope skSpend txAsset nf effAmt)
    (stored : leaves vin.leafIdx.toNat = some leaf) :
    ActiveInPool leaves txAsset vin ∨
      PathsCollide d leaves
        (note5Commit txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt)
        vin.leafIdx.toNat := by
  by_cases act : vin.active = true
  · let cm := note5Commit txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt
    by_cases same : cm = poolLeaf leaves vin.leafIdx.toNat
    · simp only [poolLeaf, stored] at same
      exact .inl fun _ => stored.trans (congrArg some same.symm)
    · have hm := vin.hactiveMember act
      rw [vin.hactiveAsset act] at hm
      obtain ⟨ps, len, wf, root, pos⟩ := hm
      have all := paths_collide_of_ne (d := d) (poolLeaf leaves) (poolLeaf_length leaves hleaves) rfl same
      exact .inr ⟨vin.hleafBnd, ⟨ps, len, wf, root, pos, all ps len wf root pos⟩, all⟩
  · exact .inl fun a => False.elim (act a)

/-- **`pool5ConsolidateCircuit_sound` (`8-to-1` `DRGPOOL5` Pool Soundness):**
Against any pool `leaves` with root `pool5Root d leaves`, a satisfying trace of
`pool5ConsolidateCircuit d width` yields a `ValidPool5Consolidate` where every active input slot `0..7`
is `SlotResolved` at its own `leafIdx < 4 ^ d` sharing `(skSpend, txAsset)` under its own
diversified `guardRoot` (the slot holds the input's commitment, or that commitment is the empty
leaf, or a path from it reaches the root at its index and every such path, the trace's own
included, has two colliding node calls), dummy slots contribute `0` with zero nullifiers, and
`cmOut` commits to their exact overflow-free sum under `outGuardRoot`.
Every opening is the trace's own words (`ConsolidateOpeningAt w 48 width`), and the slots
from `width.capacity` through slot seven are all forced inactive. -/
theorem pool5ConsolidateCircuit_sound (width : ConsolidateWidth) (d : Nat) (hd : 2 * d < 64) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding : List (BitVec 64))
    (hScope : poolScope.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hNf2 : nf2.length = 4) (hNf3 : nf3.length = 4)
    (hNf4 : nf4.length = 4) (hNf5 : nf5.length = 4) (hNf6 : nf6.length = 4) (hNf7 : nf7.length = 4)
    (hCmOut : cmOut.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (pool5ConsolidateCircuit d width).Sat
      (pool5Root d leaves ++ poolScope ++ nf0 ++ nf1 ++ nf2 ++ nf3 ++ nf4 ++ nf5 ++ nf6 ++ nf7 ++
        cmOut ++ binding) w) :
    ∃ (v : ValidPool5Consolidate d (pool5Root d leaves) poolScope
        nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut),
      ConsolidateOpeningAt w 48 width v ∧
      ActiveResolved leaves v.txAsset v.in0 ∧
      ActiveResolved leaves v.txAsset v.in1 ∧
      ActiveResolved leaves v.txAsset v.in2 ∧
      ActiveResolved leaves v.txAsset v.in3 ∧
      ActiveResolved leaves v.txAsset v.in4 ∧
      ActiveResolved leaves v.txAsset v.in5 ∧
      ActiveResolved leaves v.txAsset v.in6 ∧
      ActiveResolved leaves v.txAsset v.in7 := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨v, hv⟩ := pool5ConsolidateCircuit_sat_implies_valid width d hd
    (pool5Root d leaves) poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding
    hRootLen hScope hNf0 hNf1 hNf2 hNf3 hNf4 hNf5 hNf6 hNf7 hCmOut hBind w hsat
  exact ⟨v, hv,
    validConsolidateInput_extract_slot d leaves hleaves v.in0,
    validConsolidateInput_extract_slot d leaves hleaves v.in1,
    validConsolidateInput_extract_slot d leaves hleaves v.in2,
    validConsolidateInput_extract_slot d leaves hleaves v.in3,
    validConsolidateInput_extract_slot d leaves hleaves v.in4,
    validConsolidateInput_extract_slot d leaves hleaves v.in5,
    validConsolidateInput_extract_slot d leaves hleaves v.in6,
    validConsolidateInput_extract_slot d leaves hleaves v.in7⟩

/-! ## 4. Teeth -/

/-- Mutating any padded public nullifier to a nonzero value rules out every satisfying
trace, including one with adversarial private enable masks. -/
#tooth tooth_consolidate_nonzero_padding_unsat : ∀ (width : ConsolidateWidth)
    (d : Nat) (hd : 2 * d < 64) (w : Nat → BitVec 64) (pubIo : List (BitVec 64))
    (hbad : ∃ nf ∈ [consPub.nf0, consPub.nf1, consPub.nf2, consPub.nf3,
      consPub.nf4, consPub.nf5, consPub.nf6, consPub.nf7].drop width.capacity,
      nf.vals w ≠ List.replicate 4 0#64),
    ¬ (pool5ConsolidateCircuit d width).Sat pubIo w := by
  intro width d hd w pubIo hbad hsat
  have h := SlabM.run_soundAt (pool5ConsolidateM_soundAt width w d hd) hsat
  unfold pool5ConsolidateM at h
  simp only [SlabM.run_bind, pool5ConsolidateBody_fst] at h
  obtain ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, c2, c3, c4, c5, c6, c7⟩ := h
  obtain ⟨nf, hnf, hne⟩ := hbad
  apply hne
  cases width <;> simp [ConsolidateWidth.capacity] at hnf
  · rcases hnf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact v.in2.hinactiveNf (c2 (by decide))
    · exact v.in3.hinactiveNf (c3 (by decide))
    · exact v.in4.hinactiveNf (c4 (by decide))
    · exact v.in5.hinactiveNf (c5 (by decide))
    · exact v.in6.hinactiveNf (c6 (by decide))
    · exact v.in7.hinactiveNf (c7 (by decide))
  · rcases hnf with rfl | rfl | rfl | rfl
    · exact v.in4.hinactiveNf (c4 (by decide))
    · exact v.in5.hinactiveNf (c5 (by decide))
    · exact v.in6.hinactiveNf (c6 (by decide))
    · exact v.in7.hinactiveNf (c7 (by decide))

/-- Setting any private enable word past the selected capacity to a nonzero value
cannot satisfy the circuit, even with a zero public nullifier at that slot. -/
#tooth tooth_consolidate_padding_mask_unsat : ∀ (width : ConsolidateWidth)
    (d k : Nat) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)),
    2 * d < 64 → width.capacity ≤ k → k < 8 →
    w (consInBase 48 d width k) ≠ 0#64 → ¬ (pool5ConsolidateCircuit d width).Sat pubIo w := by
  intro width d k w pubIo hd hw hk hbad hsat
  have hmin : 2 ≤ width.capacity := by cases width <;> decide
  have hslot : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  obtain ⟨v, _, _, _, _, p2, p3, p4, p5, p6, p7, _, _, c2, c3, c4, c5, c6, c7⟩ :=
    SlabM.run_soundAt (pool5ConsolidateM_soundAt width w d hd) hsat
  apply hbad
  rcases hslot with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2.1 (c2 hw)
  · exact p3.1 (c3 hw)
  · exact p4.1 (c4 hw)
  · exact p5.1 (c5 hw)
  · exact p6.1 (c6 hw)
  · exact p7.1 (c7 hw)

/-- **Negative Overflow Tooth (`tooth_consolidate_overflow_unsat`):**
No valid `8-to-1` consolidation can wrap 64-bit unsigned addition: the natural-number sum of all
`8` effective input amounts is strictly below `2 ^ 64`, so any witness claiming two active inputs
whose amounts sum to `≥ 2 ^ 64` (e.g., `2^64 - 1` and `1`) is provably impossible. -/
theorem tooth_consolidate_overflow_unsat {d : Nat}
    {poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (v : ValidPool5Consolidate d poolRoot poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut) :
    v.eff0.toNat + v.eff1.toNat + v.eff2.toNat + v.eff3.toNat +
      v.eff4.toNat + v.eff5.toNat + v.eff6.toNat + v.eff7.toNat < 2 ^ 64 ∧
    (v.in0.active = true → v.in1.active = true →
      ¬ (2 ^ 64 ≤ v.in0.amt.toNat + v.in1.amt.toNat)) := by
  have hlt := v.totalAmt.isLt
  have hsum := v.hsum
  refine ⟨by omega, ?_⟩
  intro ha0 ha1 hover
  have he0 : v.eff0 = v.in0.amt := by simpa [ha0] using v.in0.heff
  have he1 : v.eff1 = v.in1.amt := by simpa [ha1] using v.in1.heff
  rw [he0, he1] at hsum
  omega

/-- **Two assets in one consolidation (`tooth_consolidate_cross_asset_pool_collision`).** If `leaves`
holds notes of two assets `assetA ≠ assetB` at the slots of two active inputs, one input's
commitment call and the commitment call of the note stored at its slot are a one-block
`TurboSHAKE256` collision. -/
theorem tooth_consolidate_cross_asset_pool_collision {d : Nat} {leaves : Pool}
    {poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (v : ValidPool5Consolidate d (pool5Root d leaves) poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut)
    (hs0 : ActiveInPool leaves v.txAsset v.in0)
    (hs1 : ActiveInPool leaves v.txAsset v.in1)
    (ha0 : v.in0.active = true) (ha1 : v.in1.active = true)
    (assetA assetB ownA ownB tagA tagB saltA saltB : List (BitVec 64)) (amtA amtB : BitVec 64)
    (hAA : assetA.length = 4) (hOA : ownA.length = 4) (hTA : tagA.length = 4) (hSA : saltA.length = 3)
    (hAB : assetB.length = 4) (hOB : ownB.length = 4) (hTB : tagB.length = 4) (hSB : saltB.length = 3)
    (hLeaf0 : leaves v.in0.leafIdx.toNat = some (note5Commit assetA amtA ownA tagA saltA))
    (hLeaf1 : leaves v.in1.leafIdx.toNat = some (note5Commit assetB amtB ownB tagB saltB))
    (hDiffAsset : assetA ≠ assetB) :
    TraceCollision
        [(note5Tag, note5Words v.txAsset v.in0.amt
            (ownerRoot5 (pkPrf5 v.skSpend) v.in0.guardRoot) v.in0.appTag v.in0.salt),
         (note5Tag, note5Words assetA amtA ownA tagA saltA)] ∨
      TraceCollision
        [(note5Tag, note5Words v.txAsset v.in1.amt
            (ownerRoot5 (pkPrf5 v.skSpend) v.in1.guardRoot) v.in1.appTag v.in1.salt),
         (note5Tag, note5Words assetB amtB ownB tagB saltB)] := by
  have hcm0 : note5Commit v.txAsset v.in0.amt
      (ownerRoot5 (pkPrf5 v.skSpend) v.in0.guardRoot) v.in0.appTag v.in0.salt =
      note5Commit assetA amtA ownA tagA saltA :=
    Option.some.inj ((hs0 ha0).symm.trans hLeaf0)
  have hcm1 : note5Commit v.txAsset v.in1.amt
      (ownerRoot5 (pkPrf5 v.skSpend) v.in1.guardRoot) v.in1.appTag v.in1.salt =
      note5Commit assetB amtB ownB tagB saltB :=
    Option.some.inj ((hs1 ha1).symm.trans hLeaf1)
  by_cases hA : v.txAsset = assetA
  · have hNeB : v.txAsset ≠ assetB := by rw [hA]; exact hDiffAsset
    exact Or.inr <| pool5_distinct_note_openings_collision
      v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.in1.guardRoot) v.in1.appTag v.in1.salt
      assetB ownB tagB saltB v.in1.amt amtB
      v.htxAsset rfl v.in1.happ v.in1.hsalt hAB hOB hTB hSB hcm1
      (fun h => hNeB (by injection h))
  · exact Or.inl <| pool5_distinct_note_openings_collision
      v.txAsset (ownerRoot5 (pkPrf5 v.skSpend) v.in0.guardRoot) v.in0.appTag v.in0.salt
      assetA ownA tagA saltA v.in0.amt amtA
      v.htxAsset rfl v.in0.happ v.in0.hsalt hAA hOA hTA hSA hcm0
      (fun h => hA (by injection h))

/-- **Pool-Level Typed-Note Consolidation Rejection (`tooth_consolidate_typed_note_pool_collision`):**
If a `DRGPOOL5` leaf at `vin.leafIdx` commits to a typed note (`tag ≠ [0, 0, 0, 0]`), consolidating
it as an active slot of `pool5ConsolidateCircuit` is a one-block `TurboSHAKE256` collision
between the input's commitment call and the stored note's commitment call. -/
theorem tooth_consolidate_typed_note_pool_collision {d : Nat} {leaves : Pool}
    {poolScope skSpend txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (htx : txAsset.length = 4)
    (vin : ValidConsolidateInput d (pool5Root d leaves) poolScope skSpend txAsset nf effAmt)
    (hslot : ActiveInPool leaves txAsset vin)
    (hact : vin.active = true)
    (a own tag salt : List (BitVec 64)) (amt : BitVec 64)
    (ha : a.length = 4) (ho : own.length = 4) (ht : tag.length = 4) (hs : salt.length = 3)
    (hLeaf : leaves vin.leafIdx.toNat = some (note5Commit a amt own tag salt))
    (htyped : tag ≠ List.replicate 4 0#64) :
    TraceCollision
      [(note5Tag, note5Words txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt),
       (note5Tag, note5Words a amt own tag salt)] := by
  have hcm : note5Commit txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt =
      note5Commit a amt own tag salt :=
    Option.some.inj ((hslot hact).symm.trans hLeaf)
  have hzero : vin.appTag = List.replicate 4 0#64 := vin.hactiveStandard hact
  exact pool5_distinct_note_openings_collision
    txAsset (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt a own tag salt vin.amt amt
    htx rfl vin.happ vin.hsalt ha ho ht hs hcm
    (fun heq => htyped ((congrArg (fun x => x.2.2.2.1) heq).symm.trans hzero))

/-- From the stored notes alone, the collision is on an authentication path or between note commitments. -/
theorem tooth_consolidate_cross_asset_pool_collision_of_stored {d : Nat} {leaves : Pool}
    {poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut : List (BitVec 64)}
    (v : ValidPool5Consolidate d (pool5Root d leaves) poolScope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (ha0 : v.in0.active = true) (ha1 : v.in1.active = true)
    (assetA assetB ownA ownB tagA tagB saltA saltB : List (BitVec 64)) (amtA amtB : BitVec 64)
    (hAA : assetA.length = 4) (hOA : ownA.length = 4) (hTA : tagA.length = 4) (hSA : saltA.length = 3)
    (hAB : assetB.length = 4) (hOB : ownB.length = 4) (hTB : tagB.length = 4) (hSB : saltB.length = 3)
    (hLeaf0 : leaves v.in0.leafIdx.toNat = some (note5Commit assetA amtA ownA tagA saltA))
    (hLeaf1 : leaves v.in1.leafIdx.toNat = some (note5Commit assetB amtB ownB tagB saltB))
    (hDiffAsset : assetA ≠ assetB) :
    PathsCollide d leaves
      (note5Commit v.txAsset v.in0.amt (ownerRoot5 (pkPrf5 v.skSpend) v.in0.guardRoot) v.in0.appTag v.in0.salt)
      v.in0.leafIdx.toNat ∨
    PathsCollide d leaves
      (note5Commit v.txAsset v.in1.amt (ownerRoot5 (pkPrf5 v.skSpend) v.in1.guardRoot) v.in1.appTag v.in1.salt)
      v.in1.leafIdx.toNat ∨
    TraceCollision
        [(note5Tag, note5Words v.txAsset v.in0.amt
            (ownerRoot5 (pkPrf5 v.skSpend) v.in0.guardRoot) v.in0.appTag v.in0.salt),
         (note5Tag, note5Words assetA amtA ownA tagA saltA)] ∨
      TraceCollision
        [(note5Tag, note5Words v.txAsset v.in1.amt
            (ownerRoot5 (pkPrf5 v.skSpend) v.in1.guardRoot) v.in1.appTag v.in1.salt),
         (note5Tag, note5Words assetB amtB ownB tagB saltB)] := by
  rcases activeInPool_or_pathsCollide hleaves v.in0 hLeaf0 with hs0 | c
  · rcases activeInPool_or_pathsCollide hleaves v.in1 hLeaf1 with hs1 | c
    · exact .inr (.inr (tooth_consolidate_cross_asset_pool_collision v hs0 hs1 ha0 ha1
        assetA assetB ownA ownB tagA tagB saltA saltB amtA amtB hAA hOA hTA hSA hAB hOB hTB hSB hLeaf0 hLeaf1 hDiffAsset))
    · exact .inr (.inl c)
  · exact .inl c

/-- From the stored notes alone, the collision is on an authentication path or between note commitments. -/
theorem tooth_consolidate_typed_note_pool_collision_of_stored {d : Nat} {leaves : Pool}
    {poolScope skSpend txAsset nf : List (BitVec 64)} {effAmt : BitVec 64}
    (htx : txAsset.length = 4)
    (vin : ValidConsolidateInput d (pool5Root d leaves) poolScope skSpend txAsset nf effAmt)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (hact : vin.active = true)
    (a own tag salt : List (BitVec 64)) (amt : BitVec 64)
    (ha : a.length = 4) (ho : own.length = 4) (ht : tag.length = 4) (hs : salt.length = 3)
    (hLeaf : leaves vin.leafIdx.toNat = some (note5Commit a amt own tag salt))
    (htyped : tag ≠ List.replicate 4 0#64) :
    PathsCollide d leaves
      (note5Commit txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt)
      vin.leafIdx.toNat ∨
    TraceCollision
      [(note5Tag, note5Words txAsset vin.amt (ownerRoot5 (pkPrf5 skSpend) vin.guardRoot) vin.appTag vin.salt),
       (note5Tag, note5Words a amt own tag salt)] := by
  rcases activeInPool_or_pathsCollide hleaves vin hLeaf with hslot | c
  · exact .inr (tooth_consolidate_typed_note_pool_collision htx vin hslot hact a own tag salt amt ha ho ht hs hLeaf htyped)
  · exact .inl c

/-! ## 5. Fast-Test (`d = 2`) `WPRG` v1 Emission -/

private def encodeConsolidateWprg (c : SlabCircuit) : ByteArray :=
  encodeSlabCircuitWprg c 48 0 48

/-- Canonical `WPRG` v1 bytes of `pool5ConsolidateCircuit d` (`48` public words at offset `0`). -/
def pool5ConsolidateWprg (d : Nat) : ByteArray :=
  encodeConsolidateWprg (pool5ConsolidateCircuit d)

/-- Write the WPRG and return its flat circuit for the banked emitter. Check the depth bound of
`pool5ConsolidateCircuit_sound` before building the circuit or opening the file. -/
def emitConsolidateFlat (d : Nat) (outPath : String) : IO SlabCircuit := do
  unless 2 * d < 64 do
    throw (IO.userError s!"Pool5 depth {d} exceeds the supported maximum of 31")
  let c := pool5ConsolidateCircuit d
  let bytes := encodeConsolidateWprg c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"pool5-consolidate d={d} wprg: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"
  return c

/-- Emit `pool5ConsolidateWprg d` to `outPath`. -/
def emitPool5ConsolidateWprg (d : Nat) (outPath : String) : IO Unit :=
  discard (emitConsolidateFlat d outPath)

end PanZk.Pool.Pool5Consolidate

#assert_std_axioms
  PanZk.Pool.Pool5Consolidate.consolidateSlot_adv
  PanZk.Pool.Pool5Consolidate.consolidateSlot_soundAt
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_nonzero_padding_unsat
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_padding_mask_unsat
  PanZk.Pool.Pool5Consolidate.consolidateInputW_soundAt
  PanZk.Pool.Pool5Consolidate.pool5ConsolidateBody_soundAt
  PanZk.Pool.Pool5Consolidate.pool5ConsolidateM_soundAt
  PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit_sat_implies_valid
  PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit_sound
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_overflow_unsat
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_cross_asset_pool_collision
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_typed_note_pool_collision
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_cross_asset_pool_collision_of_stored
  PanZk.Pool.Pool5Consolidate.tooth_consolidate_typed_note_pool_collision_of_stored
  PanZk.Pool.Pool5Consolidate.activeInPool_or_pathsCollide
