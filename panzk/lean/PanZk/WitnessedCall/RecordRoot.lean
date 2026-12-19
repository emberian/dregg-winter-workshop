import PanZk.WitnessedCall.RecordPoly
import PanZk.Zkvm.SemBookFactsCache

/-! # `PanZk.WitnessedCall.RecordRoot` — `dir_root` satisfies its contract

`root_satisfies`: every status-0 run of the emitted `dir_root` region (`RecordBook.rootSrc`), given
that its calls to `kdf` and `rec_start` satisfied their contracts and its sponge replies are `H`'s,
establishes `rootC H`: the secret held in the advice's first four words is a 32-byte secret, it
opens the whole direction from the advice's record pointer (`DirTail`, closed for the response),
and the returned hash record holds `H (Keccak-256(prefix ‖ secret) ‖ dx)`.

The commitment is computed by one hosted `Keccak-f[1600]` (`kfBlock`) on lanes the region builds
from the secret's words; `keccak_root` shows those lanes are the padded one-block message
`prefix ‖ secret` (43 bytes) absorbed into the zero state, so the permutation's first four output
lanes are `keccak256Words` of it. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

/-! ## 1. The commitment block -/

section Lanes

open PanZk.Keccak.Keccak256Slab (keccak256Words k256Pad k256Last k256Blocks spongeState absorbLimbs absorbLinAt absorbLinAt_eval)
open Dsig.Compiler.SlabKeccak (keccakF keccakFRounds keccakFRounds_congr)
open Dsig.Compiler.SlabCircuit (SlabLin SlabShiftOp)
open PanZk.Zkvm.WordCompile (ShiftOp)

/-- The commitment prefix as `UInt8`s. -/
def pfxOf (dir : Bool) : List UInt8 := toU8 (ascii (if dir then "pqtlsn/cats" else "pqtlsn/sats"))

/-- `dir_root`'s first lane: the first eight prefix bytes. -/
def lane0 (dir : Bool) : BitVec 64 := if dir then 7147052575680131440#64 else 8299974080286978416#64

/-- The rate lanes of the padded one-block message `prefix ‖ secret` as linear forms over the
secret's four words (`absorbLinAt`'s form). -/
def rootLin (c0 : BitVec 64) : List SlabLin :=
  [⟨c0, []⟩, ⟨0x737461#64, [(0, .sll 24)]⟩, ⟨0#64, [(0, .srl 40), (1, .sll 24)]⟩,
    ⟨0#64, [(1, .srl 40), (2, .sll 24)]⟩, ⟨0#64, [(2, .srl 40), (3, .sll 24)]⟩,
    ⟨0x1000000#64, [(3, .srl 40)]⟩] ++ List.replicate 10 ⟨0#64, []⟩ ++ [⟨0x8000000000000000#64, []⟩]

theorem absorb_rootLin (dir : Bool) :
    (List.range 17).map (absorbLinAt (pfxOf dir) [0, 1, 2, 3] 0x01 135) = rootLin (lane0 dir) := by
  cases dir <;> decide +kernel

/-- The 25 lanes `dir_root` builds, in the form its operations compute them. -/
def rootLanes (c0 x0 x1 x2 x3 : BitVec 64) : List (BitVec 64) :=
  [c0, 7566433#64 ^^^ (ShiftOp.sll 24).eval x0, (ShiftOp.srl 40).eval x0 ^^^ (ShiftOp.sll 24).eval x1,
    (ShiftOp.srl 40).eval x1 ^^^ (ShiftOp.sll 24).eval x2, (ShiftOp.srl 40).eval x2 ^^^ (ShiftOp.sll 24).eval x3,
    (ShiftOp.srl 40).eval x3 ^^^ 16777216#64] ++ List.replicate 10 0#64 ++ [9223372036854775808#64] ++
    List.replicate 8 0#64

theorem u8_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat.inj
  simp

theorem toU8_wordBytes (x : BitVec 64) : toU8 (wordBytes x) = Dsig.Compiler.SlabKeccak.le8 x := by
  simp only [toU8, wordBytes, leBytes, Dsig.Compiler.SlabKeccak.le8, Dsig.Compiler.SlabKeccak.byteOf,
    List.map_cons, List.map_nil, Nat.div_div_eq_div_mul]
  simp [u8_mod]

theorem toU8_bytesOfWords (ws : List (BitVec 64)) :
    toU8 (bytesOfWords ws) = ws.flatMap Dsig.Compiler.SlabKeccak.le8 := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    simp only [bytesOfWords, List.flatMap_cons, toU8, List.map_append] at ih ⊢
    rw [← ih]
    exact congrArg (· ++ _) (toU8_wordBytes x)

/-- **The commitment block.** `Keccak-256(prefix ‖ secret)` of the 11-byte prefix and the
secret's four words is the first four lanes of `Keccak-f[1600]` of the lanes `dir_root` builds. -/
theorem keccak_root (dir : Bool) (x0 x1 x2 x3 : BitVec 64) :
    keccak256Words (toU8 (ascii (if dir then "pqtlsn/cats" else "pqtlsn/sats") ++ bytesOfWords [x0, x1, x2, x3])) =
      (List.range 4).map (keccakF fun j => (rootLanes (lane0 dir) x0 x1 x2 x3).getD j 0#64) := by
  let w : Nat → BitVec 64 := fun i => [x0, x1, x2, x3].getD i 0#64
  have hmsg : toU8 (ascii (if dir then "pqtlsn/cats" else "pqtlsn/sats") ++ bytesOfWords [x0, x1, x2, x3]) =
      pfxOf dir ++ ([0, 1, 2, 3].map w).flatMap Dsig.Compiler.SlabKeccak.le8 := by
    rw [toU8, List.map_append, ← toU8, ← toU8, toU8_bytesOfWords]
    rfl
  have hp : (pfxOf dir).length = 11 := by cases dir <;> decide +kernel
  have hlen : (pfxOf dir ++ ([0, 1, 2, 3].map w).flatMap Dsig.Compiler.SlabKeccak.le8).length = 43 := by
    rw [List.length_append, hp, Dsig.Compiler.SlabKeccak.flatMap_le8_length]; rfl
  rw [hmsg]
  unfold keccak256Words
  rw [hlen]
  have hb : k256Blocks 43 = 1 := rfl
  have hl : k256Last 43 = 135 := rfl
  simp only [hb, spongeState]
  unfold k256Pad
  rw [hlen, hl]
  have hst : ∀ j, j < 25 →
      absorbLimbs (fun _ => 0#64) (PanZk.Keccak.Keccak256Slab.padAt
        (pfxOf dir ++ ([0, 1, 2, 3].map w).flatMap Dsig.Compiler.SlabKeccak.le8) 0x01 135) 0 j =
      (rootLanes (lane0 dir) x0 x1 x2 x3).getD j 0#64 := by
    intro j hj
    by_cases h17 : j < 17
    · simp only [absorbLimbs, h17, ite_true, Nat.mul_zero, Nat.zero_add, BitVec.zero_xor]
      rw [← absorbLinAt_eval]
      have hl := congrArg (fun l => l.getD j ⟨0#64, []⟩) (absorb_rootLin dir)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h17, Option.map_some,
        Option.getD_some] at hl
      rw [hl]
      match j, h17 with
      | 0, _ => cases dir <;> rfl
      | 1, _ => simp [rootLin, rootLanes, SlabLin.eval, SlabShiftOp.eval, ShiftOp.eval, w]
      | 2, _ => simp [rootLin, rootLanes, SlabLin.eval, SlabShiftOp.eval, ShiftOp.eval, w]
      | 3, _ => simp [rootLin, rootLanes, SlabLin.eval, SlabShiftOp.eval, ShiftOp.eval, w]
      | 4, _ => simp [rootLin, rootLanes, SlabLin.eval, SlabShiftOp.eval, ShiftOp.eval, w]
      | 5, _ =>
        simp [rootLin, rootLanes, SlabLin.eval, SlabShiftOp.eval, ShiftOp.eval, w]
        exact BitVec.xor_comm _ _
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
      | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl | 16, _ => rfl
      | n + 17, h => exact absurd h (by omega)
    · simp only [absorbLimbs, h17, ite_false]
      match j, hj, h17 with
      | 17, _, _ => rfl | 18, _, _ => rfl | 19, _, _ => rfl | 20, _, _ => rfl
      | 21, _, _ => rfl | 22, _, _ => rfl | 23, _, _ => rfl | 24, _, _ => rfl
      | n + 25, hj, _ => exact absurd hj (by omega)
  have hk : ∀ i, i < 25 → keccakF (absorbLimbs (fun _ => 0#64) (PanZk.Keccak.Keccak256Slab.padAt
      (pfxOf dir ++ ([0, 1, 2, 3].map w).flatMap Dsig.Compiler.SlabKeccak.le8) 0x01 135) 0) i =
      keccakF (fun j => (rootLanes (lane0 dir) x0 x1 x2 x3).getD j 0#64) i :=
    fun i hi => keccakFRounds_congr hst 24 i hi
  conv => rhs; rw [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_nil]
  rw [← hk 0 (by decide), ← hk 1 (by decide), ← hk 2 (by decide), ← hk 3 (by decide)]

end Lanes

/-! ## 2. `dir_root` -/

theorem secret32_bytesOfWords (x0 x1 x2 x3 : BitVec 64) : Secret32 (bytesOfWords [x0, x1, x2, x3]) := by
  refine ⟨by simp [bytesOfWords, wordBytes], ?_⟩
  intro b hb
  simp only [bytesOfWords, List.mem_flatMap] at hb
  obtain ⟨w, _, hw⟩ := hb
  exact leBytes_byteRange _ _ b hw

theorem leWords_bytesOfWords (ws : List (BitVec 64)) : leWords ws.length (bytesOfWords ws) = ws := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    simp only [List.length_cons, leWords, bytesOfWords, List.flatMap_cons] at ih ⊢
    have hl : (wordBytes x).length = 8 := by simp [wordBytes]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      leNat_wordBytes, ih]
    simp

theorem adviceWord_zero (mem : Heap) (d : BitVec 64) : adviceWord mem d 0 = (mem d).1 := by
  simp [adviceWord]

theorem adviceWord_one (mem : Heap) (d : BitVec 64) : adviceWord mem d 1 = (mem d).2 := by
  simp [adviceWord]

/-- **`dir_root` satisfies `rootC`.** The calls it makes discharge the hypotheses: `kdf`'s contract
gives the key schedule of the secret (`KeyIn` for `rec_start`), `rec_start`'s contract gives the
direction's tail, the hosted permutation's soundness (`kfBlock_sound`) and `keccak_root` give the
commitment, and the sponge relation `spongeOf H` gives the hash record. -/
theorem root_satisfies (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) rootSrc := by
  apply regionSatisfiesContract_of_opsBWP0 recordBook (spongeOf H) (recordContracts H) _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show rootSrc.regionId = ridRoot by decide +kernel]
  change rootC H mem a0 a1 [] v100
  -- the key schedule `kdf` checked
  have hkdf := hcall55 rfl
  change kdfC mem v64 v64 _ v92 at hkdf
  simp only [kdfC, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at hkdf
  -- the records `rec_start` opened
  have hst := hcall58 rfl
  change startC H mem v31 v64 _ v95 at hst
  have hsec := secret32_bytesOfWords v3 v4 v7 v8
  have hdir := hst (bytesOfWords [v3, v4, v7, v8]) hsec (by
    show [v11, v12, v15, v16, v19, v20] ++ [v23, v24, v27, v28] = _
    exact hkdf)
  have hc : (~~~v45).getLsbD 0 = !a1.getLsbD 0 := by
    show (~~~PanZk.Zkvm.SemVmRefine.maskOf (a1.getLsbD 0)).getLsbD 0 = _
    cases a1.getLsbD 0 <;> rfl
  change DirTail H mem ((~~~v45).getLsbD 0) v31 _ _ _ _ _ _ _ at hdir
  rw [hc] at hdir
  -- the commitment: the hosted permutation's output on the lanes built
  have hlanes : ∀ j, j < 25 → w53 j = (rootLanes (lane0 (a1.getLsbD 0)) v3 v4 v7 v8).getD j 0#64 := by
    intro j hj
    rw [hin53 j hj]
    refine congrArg (fun l : List (BitVec 64) => l.getD j 0#64) ?_
    show v48 :: _ = lane0 (a1.getLsbD 0) :: _
    congr 1
    show muxVal64 (PanZk.Zkvm.SemVmRefine.maskOf (a1.getLsbD 0)) _ _ = _
    cases a1.getLsbD 0 <;> rfl
  have hout : ∀ i, i < 25 → w53 (600 + i) =
      Dsig.Compiler.SlabKeccak.keccakF (fun j => (rootLanes (lane0 (a1.getLsbD 0)) v3 v4 v7 v8).getD j 0#64) i :=
    fun i hi => (kfBlock_sound w53 hsat53 i hi).trans
      (Dsig.Compiler.SlabKeccak.keccakFRounds_congr hlanes 24 i hi)
  have hk := keccak_root (a1.getLsbD 0) v3 v4 v7 v8
  have hrep : [v96, v97, v98, v99] = H [v66, v67, v68, v69, v39, v40, v43, v44] := by
    simpa [spongeOf] using hhash59
  refine ⟨bytesOfWords [v3, v4, v7, v8], hsec, ?_, hdir, ?_⟩
  · rw [show leWords 4 (bytesOfWords [v3, v4, v7, v8]) = [v3, v4, v7, v8] from leWords_bytesOfWords [v3, v4, v7, v8]]
    show [adviceWord mem a0 0, adviceWord mem a0 1, adviceWord mem a0 2, adviceWord mem a0 3] = _
    rw [adviceWord_zero, adviceWord_one]
    rfl
  · have hin : PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix a1 ++ bytesOfWords [v3, v4, v7, v8])) ++
        (List.range 4).map (fun i => adviceWord mem a0 (18 + i)) = [v66, v67, v68, v69, v39, v40, v43, v44] := by
      rw [commitPrefix, hk]
      show [_, _, _, _, _, _, _, _] = [w53 (600 + 0), w53 (600 + 1), w53 (600 + 2), w53 (600 + 3), _, _, _, _]
      rw [hout 0 (by decide), hout 1 (by decide), hout 2 (by decide), hout 3 (by decide)]
      rfl
    simp only []
    rw [hin, ← hrep]
    exact halloc60

theorem forall_mem5 {α : Type} {P : α → Prop} {a b c d e : α} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (he : P e) : ∀ x ∈ [a, b, c, d, e], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem recordBook_srcs : recordBook.srcs = [rootSrc, kdfSrc, recStartSrc, chunkSrc, recEndSrc] := by
  unfold recordBook; rfl

-- The facts of `recordBook`'s regions, each checked by the kernel over its own region.
book_facts recordFacts := recordBook

/-- **The record book passes the anchor gate and makes one row-0 call a target**, decided over its
regions' facts (`SemBookFacts.anchors_of_facts`), which read the operations and compile nothing. -/
theorem recordBook_anchors : checkBookAnchors recordBook 0 = true ∧ row0Once recordBook 0 = true :=
  PanZk.Zkvm.SemBookFacts.anchors_of_facts _ _ (by rw [recordFacts_eq]; decide +kernel)

attribute [local irreducible] RegionSatisfiesContract in
/-- **The record book from its regions.** When every record region satisfies its contract, every
status-0 root record of `recordBook` satisfies `rootC`. `root_satisfies` supplies `dir_root`;
`RecordKdf.kdf_satisfies`, `start_satisfies`, `end_satisfies` (RecordChain.lean) and
`chunk_satisfies` (RecordChunk.lean) the other regions, and `recordBook_sound` (RecordChunk.lean)
applies them; the anchor gate is `recordBook_anchors`. -/
theorem recordBook_sound_of (H : Hash8)
    (hkdf : RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) kdfSrc)
    (hstart : RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) recStartSrc)
    (hchunk : RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) chunkSrc)
    (hend : RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) recEndSrc)
    (mem : Heap) (rec : PanZk.Zkvm.SemVmRefine.SRec)
    (hsem : PanZk.Zkvm.SemVmRefine.BookSem recordBook mem (spongeOf H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) :
    rootC H mem rec.arg0 rec.arg1 rec.carry rec.ret := by
  have hR : ∀ src ∈ recordBook.srcs, RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) src := by
    rw [recordBook_srcs]
    exact forall_mem5 (P := RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H))
      (root_satisfies H) hkdf hstart hchunk hend
  exact prove_sembook_sound recordBook 0 recordBook_anchors.1 (spongeOf H) (recordContracts H) hR mem rec hsem hentry hok

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms
  PanZk.WitnessedCall.RecordBook.keccak_root
  PanZk.WitnessedCall.RecordBook.root_satisfies
  PanZk.WitnessedCall.RecordBook.recordBook_anchors
  PanZk.WitnessedCall.RecordBook.recordBook_sound_of
