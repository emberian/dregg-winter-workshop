import PanZk.ZkLean.ZkLeanRegionsLevel

/-!
# `PanZk.ZkLean.ZkLeanRegionsBus`: `R_3` (`bus_port_chain`)

A run over ports `i, .., n - 1` checks each port (its slot number, its witness against the goal hash
when it is an export, the last two words of its 48-byte commitment) and folds the commitments into
the accumulator. `busFold` is that fold as a function, and `busChain_tail` closes the induction
over the region's tail call: `BusChainSpec` is the contract of the whole chain.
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

/-- The six words of the running accumulator. -/
abbrev BusAcc := Hash256 × BitVec 64 × BitVec 64

/-- The accumulator held by the two records of a chain state. -/
def busAccAt (mem : Heap) (lo hi : BitVec 64) : BusAcc := (readHash4 mem lo, (mem hi).1, (mem hi).2)

/-- The first of the two blocks that bind direction, schema and the low commitment. -/
def busFirstBlock (acc : BusAcc) (dirSlot schema : BitVec 64) : Block64 :=
  (acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2, acc.2.1, acc.2.2, dirSlot, schema)

/-- Folds one port commitment into the accumulator. -/
def busNext (H : Sponge64) (acc : BusAcc) (dirSlot schema : BitVec 64) (c : Digest48) : BusAcc :=
  let f := H (acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2, acc.2.1, acc.2.2, dirSlot, schema)
  let n := H (f.1, f.2.1, f.2.2.1, f.2.2.2, c.lo.1, c.lo.2.1, c.lo.2.2.1, c.lo.2.2.2)
  let m := H (f.1 ^^^ (domDrgLinkA ^^^ 1#64), f.2.1, c.w4, c.w5, dirSlot, schema, c.lo.1, c.lo.2.2.1)
  (n, m.1, m.2.1)

/-- The last block hashed for the first four words of `busNext`. -/
def busNextBlock (H : Sponge64) (acc : BusAcc) (dirSlot schema : BitVec 64) (c : Digest48) : Block64 :=
  let f := H (acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2, acc.2.1, acc.2.2, dirSlot, schema)
  (f.1, f.2.1, f.2.2.1, f.2.2.2, c.lo.1, c.lo.2.1, c.lo.2.2.1, c.lo.2.2.2)

theorem busNext_lo (H : Sponge64) (acc : BusAcc) (dirSlot schema : BitVec 64) (c : Digest48) :
    (busNext H acc dirSlot schema c).1 = H (busNextBlock H acc dirSlot schema c) := rfl

/-- The port record of slot `i`: `(dirSlot, schema, c4, c5)`, the witness at `+ 2`, the salt at `+ 4`. -/
abbrev portPtr (mem : Heap) (arr i : BitVec 64) : BitVec 64 := (mem (arr + i)).2

/-- The commitment of the port at `p`. -/
def portCommit (H : Sponge64) (mem : Heap) (p : BitVec 64) : Digest48 :=
  drglinkBusCommit48 H (mem p).2 (readHash4 mem (p + 2#64)) (readHash4 mem (p + 4#64))

/-- What `R_3` checks of the port at `p` in slot `i`, `gh` being the goal hash. -/
def BusPortOk (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (i p : BitVec 64) (gh : Hash256) : Prop :=
  (mem p).1 >>> 1 = i ∧
  ((mem p).1 &&& 1#64 = 0#64 → readHash4 mem (p + 2#64) = gh) ∧
  (portCommit H mem p).w4 = (mem (p ^^^ 1#64)).1 ∧ (portCommit H mem p).w5 = (mem (p ^^^ 1#64)).2 ∧
  ∀ x ∈ drglinkBusCommit48Blocks H (mem p).2 (readHash4 mem (p + 2#64)) (readHash4 mem (p + 4#64)), Q x

/-- One activation of `R_3` on ports `lo32 a0 .. hi32 a0 - 1` in state `st`. -/
def BusStepSpec (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (a0 st ret : BitVec 64) : Prop :=
  let i := lo32 a0
  let n := hi32 a0
  let arr := (mem st).1
  let gh := (mem (st ^^^ 1#64)).2
  let p := portPtr mem arr i
  (¬ i.toNat < n.toNat → ret = st) ∧
  (i.toNat < n.toNat → BusPortOk H Q mem i p (readHash4 mem gh) ∧
    ∃ st' lo' hi', readHash4 mem st' = (arr, lo', hi', gh) ∧
      busAccAt mem lo' hi' =
        busNext H (busAccAt mem (mem st).2 (mem (st ^^^ 1#64)).1) (mem p).1 (mem p).2 (portCommit H mem p) ∧
      Q (busFirstBlock (busAccAt mem (mem st).2 (mem (st ^^^ 1#64)).1) (mem p).1 (mem p).2) ∧
      Q (busNextBlock H (busAccAt mem (mem st).2 (mem (st ^^^ 1#64)).1) (mem p).1 (mem p).2 (portCommit H mem p)) ∧
      Called CallOk 3#64 (packW (i + 1#64) n) st' ret)

theorem hash256_words {a0 a1 a2 a3 : BitVec 64} {h : Hash256} (e : (a0, a1, a2, a3) = h) :
    a0 = h.1 ∧ a1 = h.2.1 ∧ a2 = h.2.2.1 ∧ a3 = h.2.2.2 := by subst e; exact ⟨rfl, rfl, rfl, rfl⟩

theorem zlBusPortChainSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (a0 st fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlBusPortChainSrc a0 st fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlBusPortChainSrc a0 st fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    BusStepSpec H Q CallOk mem a0 st (evalSrc zlBusPortChainSrc a0 st fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlBusPortChainSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    a0 st fuelIn rs (fun ret => BusStepSpec H Q CallOk mem a0 st ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  by_cases hlt : (a0 &&& 4294967295#64).toNat < (a0 >>> 32).toNat
  · refine ⟨fun h => absurd hlt h, fun _ => ?_⟩
    zl_fire [hlt] at *
    let p := portPtr mem (mem st).1 (lo32 a0)
    have e1 : H (domDrgLinkA, domDrgLinkB, (mem p).2, (readHash4 mem (p + 4#64)).1, (readHash4 mem (p + 4#64)).2.1,
        (readHash4 mem (p + 4#64)).2.2.1, (readHash4 mem (p + 4#64)).2.2.2, 6#64) = (v56, v57, v58, v59) := he3.2.symm
    obtain ⟨q2, e2⟩ := pair_block (a := (v56, v57, v58, v59)) (b := readHash4 mem (p + 2#64)) he5
    have e3 : H (domDrgLinkA ^^^ 1#64, (mem p).2, (readHash4 mem (p + 2#64)).1 ^^^ (readHash4 mem (p + 4#64)).1,
        (readHash4 mem (p + 2#64)).2.1 ^^^ (readHash4 mem (p + 4#64)).2.1,
        (readHash4 mem (p + 2#64)).2.2.1 ^^^ (readHash4 mem (p + 4#64)).2.2.1,
        (readHash4 mem (p + 2#64)).2.2.2 ^^^ (readHash4 mem (p + 4#64)).2.2.2, v60, v61) = (v68, v69, v70, v71) := he7.2.symm
    have hC : portCommit H mem p = ⟨(v60, v61, v62, v63), v68, v69⟩ := by
      unfold portCommit drglinkBusCommit48
      dsimp only
      rw [e1, ← e2]
      dsimp only
      rw [e3]
    have f1 : H ((mem (mem st).2).1, (mem (mem st).2).2, (mem ((mem st).2 ^^^ 1#64)).1, (mem ((mem st).2 ^^^ 1#64)).2,
        (mem (mem (st ^^^ 1#64)).1).1, (mem (mem (st ^^^ 1#64)).1).2, (mem p).1, (mem p).2) = (v86, v87, v88, v89) := he11.2.symm
    have f2 : H (v86, v87, v88, v89, v60, v61, v62, v63) = (v90, v91, v92, v93) := he13.2.symm
    have f3 : H (v86 ^^^ (domDrgLinkA ^^^ 1#64), v87, v68, v69, (mem p).1, (mem p).2, v60, v62) = (v95, v96, v97, v98) := by
      rw [← hn9, ← hn10]; exact he15.2.symm
    refine ⟨⟨hn1, fun h => ?_, by rw [hC]; exact hn9.symm, by rw [hC]; exact hn10.symm, ?_⟩,
      v101, v99, v100, readHash4_of_alloc he21.1 he21.2, ?_, he11.1, ?_, ⟨_, _, he23⟩⟩
    · have h' : (mem (mem ((mem st).1 + (a0 &&& 4294967295#64))).2).1 &&& 1#64 = 0#64 := h
      zl_fire [h'] at hn2
      exact hash256_of_words hn2.1 hn2.2.1 hn2.2.2.1 hn2.2.2.2
    · intro x hx
      simp only [drglinkBusCommit48Blocks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact he3.1
      · rw [e1]; exact q2
    · rw [hC]
      unfold busAccAt busNext
      dsimp only [readHash4] at f1 ⊢
      rw [f1]
      dsimp only
      rw [f2, f3, he17.1, he17.2, he19.1]
    · rw [hC]
      unfold busAccAt busNextBlock
      dsimp only [readHash4] at f1 ⊢
      rw [f1]
      exact he13.1
  · refine ⟨fun _ => ?_, fun h => absurd h hlt⟩
    zl_fire [hlt]

/-! ## The whole chain -/

/-- The accumulator after folding ports `i, .., i + k - 1` of the array `arr`. -/
def busFold (H : Sponge64) (mem : Heap) (arr : BitVec 64) : Nat → Nat → BusAcc → BusAcc
  | _, 0, acc => acc
  | i, k + 1, acc =>
    let p := portPtr mem arr (BitVec.ofNat 64 i)
    busFold H mem arr (i + 1) k (busNext H acc (mem p).1 (mem p).2 (portCommit H mem p))

/-- The contract of `R_3`: every port from `lo32 a0` on is checked, and the returned state holds the
fold of their commitments, whose first four words are the hash of a block of `Q` if there was a port. -/
def BusChainSpec (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (a0 st ret : BitVec 64) : Prop :=
  let i := (lo32 a0).toNat
  let n := (hi32 a0).toNat
  let arr := (mem st).1
  let gh := (mem (st ^^^ 1#64)).2
  (∀ j : Nat, i ≤ j → j < n → BusPortOk H Q mem (BitVec.ofNat 64 j) (portPtr mem arr (BitVec.ofNat 64 j)) (readHash4 mem gh)) ∧
  ∃ lo' hi', readHash4 mem ret = (arr, lo', hi', gh) ∧
    busAccAt mem lo' hi' = busFold H mem arr i (n - i) (busAccAt mem (mem st).2 (mem (st ^^^ 1#64)).1) ∧
    (i < n → ∃ x, Q x ∧ (busAccAt mem lo' hi').1 = H x)

/-- With no port left the chain returns its state. -/
theorem busChain_done {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {a0 st ret : BitVec 64}
    (hstep : BusStepSpec H Q CallOk mem a0 st ret) (hge : (hi32 a0).toNat ≤ (lo32 a0).toNat) :
    BusChainSpec H Q mem a0 st ret := by
  have hlt : ¬ (lo32 a0).toNat < (hi32 a0).toNat := Nat.not_lt.mpr hge
  rw [hstep.1 hlt]
  refine ⟨fun j hj hjn => absurd (Nat.lt_of_le_of_lt hj hjn) hlt, _, _, rfl, ?_, fun h => absurd h hlt⟩
  rw [Nat.sub_eq_zero_of_le hge]; rfl

/-- **The chain contract is inductive along the tail call**, which has one port less to go. -/
theorem busChain_tail {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {a0 st ret : BitVec 64}
    (hstep : BusStepSpec H Q CallOk mem a0 st ret) (hlt : (lo32 a0).toNat < (hi32 a0).toNat)
    (hcall : ∀ a0' st' ret', Called CallOk 3#64 a0' st' ret' →
      (hi32 a0').toNat - (lo32 a0').toNat = (hi32 a0).toNat - (lo32 a0).toNat - 1 → BusChainSpec H Q mem a0' st' ret') :
    BusChainSpec H Q mem a0 st ret := by
  obtain ⟨_, hcont⟩ := hstep
  obtain ⟨hport, st', lo', hi', hst, hacc, _, hq, hc⟩ := hcont hlt
  have hn := hi32_bound a0
  have hi1 : (lo32 a0 + 1#64).toNat = (lo32 a0).toNat + 1 := by
    rw [BitVec.toNat_add]; change ((lo32 a0).toNat + 1) % 2 ^ 64 = _; omega
  obtain ⟨u1, u2⟩ := pack32_unpack (lo32 a0 + 1#64) (hi32 a0)
  have e1 : lo32 (packW (lo32 a0 + 1#64) (hi32 a0)) = lo32 a0 + 1#64 := by
    show (packW _ _) &&& 0xFFFFFFFF#64 = _
    rw [u1]; exact lo32_of_lt (by omega)
  have e2 : hi32 (packW (lo32 a0 + 1#64) (hi32 a0)) = hi32 a0 := by
    show (packW _ _) >>> 32 = _
    rw [u2]; exact lo32_of_lt hn
  have hr := hcall _ _ _ hc (by rw [e1, e2, hi1]; omega)
  simp only [BusChainSpec, e1, e2, hi1] at hr
  have s1 : (mem st').1 = (mem st).1 := congrArg (fun h : Hash256 => h.1) hst
  have s2 : (mem st').2 = lo' := congrArg (fun h : Hash256 => h.2.1) hst
  have s3 : (mem (st' ^^^ 1#64)).1 = hi' := congrArg (fun h : Hash256 => h.2.2.1) hst
  have s4 : (mem (st' ^^^ 1#64)).2 = (mem (st ^^^ 1#64)).2 := congrArg (fun h : Hash256 => h.2.2.2) hst
  rw [s1, s2, s3, s4, hacc] at hr
  obtain ⟨hall, lo'', hi'', hret, hfold, hlast⟩ := hr
  refine ⟨fun j hj hjn => ?_, lo'', hi'', hret, ?_, fun _ => ?_⟩
  · by_cases h : j = (lo32 a0).toNat
    · subst h; rw [bv64_ofNat_toNat]; exact hport
    · exact hall j (by omega) hjn
  · have hk : (hi32 a0).toNat - (lo32 a0).toNat = ((hi32 a0).toNat - ((lo32 a0).toNat + 1)) + 1 := by omega
    rw [hfold, hk, busFold, bv64_ofNat_toNat]
  · by_cases h : (lo32 a0).toNat + 1 < (hi32 a0).toNat
    · exact hlast h
    · refine ⟨_, hq, ?_⟩
      rw [hfold, show (hi32 a0).toNat - ((lo32 a0).toNat + 1) = 0 by omega]
      rfl

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlBusPortChainSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.busChain_tail
