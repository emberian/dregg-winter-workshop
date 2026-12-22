import PanZk.ZkLean.ZkLeanRegionsExpr

/-!
# `PanZk.ZkLean.ZkLeanRegionsMerkle`: `R_1` (`merkle_climb`) and `R_2` (`merkle_open`)

The two sources are shared with `zkHolSemBook`, where `ZkHolRegionsCore` proves them against that
book's contract table. Here they are stated over any predicate `CallOk` on calls, one activation at a
time, and `climb_tail` closes the induction, so either book's table can use them.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The contract of `R_1`: the state at `st` is `(depth | idx << 16, path)`, and the hash at `cur`
climbs along some path of that depth to the returned hash, all pair blocks in `Q`. -/
def ClimbSpec (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (cur st ret : BitVec 64) : Prop :=
  let depth := ((mem st).1 &&& 0xFFFF#64).toNat
  let idx := ((mem st).1 >>> 16).toNat
  ∃ path : List Hash256, path.length = depth ∧ idx < 2 ^ depth ∧
    (∀ x ∈ merkleClimbBlocks H (readHash4 mem cur) idx path, Q x) ∧
    readHash4 mem ret = merkleClimb H (readHash4 mem cur) idx path

/-- One activation of `R_1`. -/
def ClimbStep (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (cur st ret : BitVec 64) : Prop :=
  let d := (mem st).1 &&& 0xFFFF#64
  let i := (mem st).1 >>> 16
  (d = 0#64 → i = 0#64 ∧ ret = cur) ∧
  (d ≠ 0#64 → ∃ (sib : Hash256) (cur' st' path' : BitVec 64),
    let l := if i.getLsbD 0 = true then sib else readHash4 mem cur
    let r := if i.getLsbD 0 = true then readHash4 mem cur else sib
    Q (hashPairBlock l r) ∧ readHash4 mem cur' = hashPair H l r ∧
    mem st' = ((d - 1#64) ||| ((i >>> 1) <<< 16), path') ∧ Called CallOk 1#64 cur' st' ret)

theorem zlMerkleClimbSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (cur st fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlMerkleClimbSrc cur st fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlMerkleClimbSrc cur st fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    ClimbStep H Q CallOk mem cur st (evalSrc zlMerkleClimbSrc cur st fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlMerkleClimbSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    cur st fuelIn rs (fun ret => ClimbStep H Q CallOk mem cur st ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  by_cases hd : (mem st).1 &&& 65535#64 = 0#64
  · refine ⟨fun _ => ?_, fun h => absurd hd h⟩
    zl_fire [hd] at *
    exact hn1
  · refine ⟨fun h => absurd h hd, fun _ => ?_⟩
    zl_fire [hd] at *
    have hp : let l := if ((mem st).1 >>> 16).getLsbD 0 = true then readHash4 mem (mem (mem st).2).1 else readHash4 mem cur
        let r := if ((mem st).1 >>> 16).getLsbD 0 = true then readHash4 mem cur else readHash4 mem (mem (mem st).2).1
        Q (hashPairBlock l r) ∧ (v34, v35, v36, v37) = hashPair H l r := by
      by_cases hb : ((mem st).1 >>> 16).getLsbD 0 = true
      · simp only [hb, ↓reduceIte] at he2 ⊢; exact pair_block he2
      · simp only [hb, ↓reduceIte] at he2 ⊢; exact pair_block he2
    exact ⟨_, v38, v44, _, hp.1, (readHash4_of_alloc he4.1 he4.2).trans hp.2, he6, ⟨_, _, he8⟩⟩

/-- **The climb contract is inductive along the tail call**, whose state holds one level less. -/
theorem climb_tail {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {cur st ret : BitVec 64}
    (hstep : ClimbStep H Q CallOk mem cur st ret) (hd : (mem st).1 &&& 0xFFFF#64 ≠ 0#64)
    (hcall : ∀ cur' st' ret', Called CallOk 1#64 cur' st' ret' →
      ((mem st').1 &&& 0xFFFF#64).toNat = ((mem st).1 &&& 0xFFFF#64).toNat - 1 → ClimbSpec H Q mem cur' st' ret') :
    ClimbSpec H Q mem cur st ret := by
  obtain ⟨_, h1⟩ := hstep
  obtain ⟨sib, cur', st', path', hq, hcur, hst, hc⟩ := h1 hd
  have hDPos : 0 < ((mem st).1 &&& 0xFFFF#64).toNat := by
    by_cases h0 : ((mem st).1 &&& 0xFFFF#64).toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq h0) hd
    · omega
  have hDLt : ((mem st).1 &&& 0xFFFF#64).toNat < 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have hDSub : (((mem st).1 &&& 0xFFFF#64) - 1#64).toNat = ((mem st).1 &&& 0xFFFF#64).toNat - 1 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + ((mem st).1 &&& 0xFFFF#64).toNat) % 2 ^ 64 = _
    omega
  have hILt : (((mem st).1 >>> 16) >>> 1).toNat < 2 ^ 48 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have := (mem st).1.isLt; omega
  obtain ⟨hUD, hUI⟩ := pack_depth_idx_16 (d := ((mem st).1 &&& 0xFFFF#64) - 1#64) (i := ((mem st).1 >>> 16) >>> 1)
    (by rw [hDSub]; omega) hILt
  have hIDiv : (((mem st).1 >>> 16) >>> 1).toNat = ((mem st).1 >>> 16).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  obtain ⟨path, hlen, hidx, hblk, hroot⟩ := hcall _ _ _ hc (by rw [hst]; dsimp only; rw [hUD, hDSub])
  rw [hst] at hlen hidx hblk hroot
  dsimp only at hlen hidx hblk hroot
  rw [hUD, hDSub] at hlen hidx
  rw [hUI, hIDiv] at hidx hblk hroot
  rw [hcur] at hblk hroot
  have parity : ((mem st).1 >>> 16).getLsbD 0 = true ↔ ¬ ((mem st).1 >>> 16).toNat % 2 = 0 :=
    bit0_iff_mod2_ne_zero _
  refine ⟨sib :: path, ?_, ?_, ?_, ?_⟩
  · rw [List.length_cons, hlen]; omega
  · have hp : 2 ^ ((mem st).1 &&& 0xFFFF#64).toNat = 2 * 2 ^ (((mem st).1 &&& 0xFFFF#64).toNat - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [hp]; omega
  · intro x hx
    unfold merkleClimbBlocks at hx
    by_cases he : ((mem st).1 >>> 16).toNat % 2 = 0
    · have hb : ¬ ((mem st).1 >>> 16).getLsbD 0 = true := fun h => parity.mp h he
      rw [ite_eq_right hb, ite_eq_right hb] at hq hblk
      simp only [he, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hq
      · exact hblk x hx
    · have hb : ((mem st).1 >>> 16).getLsbD 0 = true := parity.mpr he
      rw [ite_eq_left hb, ite_eq_left hb] at hq hblk
      simp only [he, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hq
      · exact hblk x hx
  · rw [hroot, merkleClimb]
    by_cases he : ((mem st).1 >>> 16).toNat % 2 = 0
    · have hb : ¬ ((mem st).1 >>> 16).getLsbD 0 = true := fun h => parity.mp h he
      rw [ite_eq_right hb, ite_eq_right hb]; simp only [he, ↓reduceIte]
    · have hb : ((mem st).1 >>> 16).getLsbD 0 = true := parity.mpr he
      rw [ite_eq_left hb, ite_eq_left hb]; simp only [he, ↓reduceIte]

/-- One activation of `R_2`: the climb it called for returned the hash the request names. -/
def OpenSpec (CallOk : SRec → Prop) (mem : Heap) (leaf req : BitVec 64) : Prop :=
  ∃ got, Called CallOk 1#64 leaf req got ∧ readHash4 mem got = readHash4 mem (mem (req ^^^ 1#64)).1

theorem zlMerkleOpenSrc_eval_sound (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (leaf req fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlMerkleOpenSrc leaf req fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlMerkleOpenSrc leaf req fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    OpenSpec CallOk mem leaf req := by
  apply evalSrc_of_opsBWP0 zlMerkleOpenSrc (by decide +kernel) mem sponge CallOk
    leaf req fuelIn rs (fun _ => OpenSpec CallOk mem leaf req) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  obtain ⟨e0, e1, e2, e3⟩ := ‹_ ∧ _ ∧ _ ∧ _›
  exact ⟨_, ⟨_, _, ‹CallOk _›⟩, hash256_of_words e0 e1 e2 e3⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlMerkleClimbSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.climb_tail
  PanZk.ZkLean.SemVmBookSound.zlMerkleOpenSrc_eval_sound
