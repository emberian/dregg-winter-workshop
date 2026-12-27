import PanZk.ZkLean.ZkLeanRegionsBus
import PanZk.ZkLean.ZkLeanRegionsExpr

/-!
# `PanZk.ZkLean.ZkLeanRegionsRoot`: `R_0` (`zklean_root`)

What an accepting run of the root checked, over any predicate on calls: the header's environment
root is the commitment to the bundle's Merkle root and depth, the three certified tables were built
at the bundle's depths, the goal is the type of a closed typing fact and its expression hashes to the
header's goal hash, and the returned record is the settled root. For a certificate without ports the
port root is zero and no bus commitment enters the settled root (`zlSettledRoot`); for one with ports the settled root holds the
accumulator that the chain of `R_3` returned (`zlSettledAcc`).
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

/-- The bundle a certificate header names. -/
abbrev hdrBundle (mem : Heap) (hdr : BitVec 64) : BitVec 64 := (mem (hdr + 2#64 ^^^ 1#64)).2

abbrev nPort (mem : Heap) (b : BitVec 64) : BitVec 64 := (mem (b + 10#64)).2 >>> 48

abbrev portArray (mem : Heap) (b : BitVec 64) := (mem ((mem (b + 11#64)).1 + 1#64)).2
abbrev portDepth (mem : Heap) (b : BitVec 64) := ((mem (b + 10#64)).1 >>> 32) &&& 0xFF#64

/-- The settled root of a certificate without ports: `H(bindPre ‖ bindGoal)` over the environment root
`(er, er4, er5)` of depth `d`, the goal hash `(gh, gh4, gh5)` and the mode. -/
def zlSettledRoot (H : Sponge64) (er : Hash256) (er4 er5 d : BitVec 64) (gh : Hash256) (gh4 gh5 mode : BitVec 64) : Hash256 :=
  let p := H (domZoleanPre, er.1, er.2.1, er.2.2.1, er.2.2.2, er4, er5, d)
  let bp := H (p.1, p.2.1, p.2.2.1, p.2.2.2, 0#64, 0#64, 0#64, 0#64)
  let bph := H (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, 0#64, 0#64, d, 0#64)
  let bg := H (domZoleanGoal, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, gh4, gh5, mode)
  H (bph.1, bph.2.1, bph.2.2.1, bph.2.2.2, bg.1, bg.2.1, bg.2.2.1, bg.2.2.2)

/-- The settled root with the bus accumulator `acc`. -/
def zlSettledAcc (H : Sponge64) (er : Hash256) (er4 er5 d : BitVec 64) (acc : BusAcc) (gh : Hash256) (gh4 gh5 mode : BitVec 64) : Hash256 :=
  let p := H (domZoleanPre, er.1, er.2.1, er.2.2.1, er.2.2.2, er4, er5, d)
  let bp := H (p.1, p.2.1, p.2.2.1, p.2.2.2, acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2)
  let bph := H (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, acc.2.1, acc.2.2, d, 0#64)
  let bg := H (domZoleanGoal, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, gh4, gh5, mode)
  H (bph.1, bph.2.1, bph.2.2.1, bph.2.2.2, bg.1, bg.2.1, bg.2.2.1, bg.2.2.2)

/-- The accumulator of no ports. -/
def zeroAcc : BusAcc := (zeroHash256, 0#64, 0#64)

theorem zlSettledAcc_zero (H : Sponge64) (er : Hash256) (er4 er5 d : BitVec 64) (gh : Hash256) (gh4 gh5 mode : BitVec 64) :
    zlSettledAcc H er er4 er5 d zeroAcc gh gh4 gh5 mode = zlSettledRoot H er er4 er5 d gh gh4 gh5 mode := rfl

/-- The blocks hashed in forming `zlSettledAcc`. -/
def zlSettledBlocks (H : Sponge64) (er : Hash256) (er4 er5 d : BitVec 64) (acc : BusAcc) (gh : Hash256) (gh4 gh5 mode : BitVec 64) :
    List Block64 :=
  let p := H (domZoleanPre, er.1, er.2.1, er.2.2.1, er.2.2.2, er4, er5, d)
  let bp := H (p.1, p.2.1, p.2.2.1, p.2.2.2, acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2)
  let bph := H (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, acc.2.1, acc.2.2, d, 0#64)
  let bg := H (domZoleanGoal, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, gh4, gh5, mode)
  [(domZoleanPre, er.1, er.2.1, er.2.2.1, er.2.2.2, er4, er5, d), (p.1, p.2.1, p.2.2.1, p.2.2.2, acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2),
    (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, acc.2.1, acc.2.2, d, 0#64), (domZoleanGoal, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, gh4, gh5, mode),
    (bph.1, bph.2.1, bph.2.2.1, bph.2.2.2, bg.1, bg.2.1, bg.2.2.1, bg.2.2.2)]

/-- Words 4 and 5 of the 48-byte environment root whose first four are `lo`: a second hash, with the depth in the low byte. -/
def envRootHi (H : Sponge64) (d count : BitVec 64) (root lo : Hash256) : BitVec 64 × BitVec 64 :=
  let h := H (domEnvRoot ^^^ 1#64, root.1, root.2.1, root.2.2.1, root.2.2.2, count, d, lo.1)
  (h.1, (h.2.1 &&& 0xFFFFFFFFFFFFFF00#64) ||| (d &&& 0xFF#64))

/-- Words 4 and 5 of the 48-byte goal digest whose first four are `gh`. -/
def goalHashHi (H : Sponge64) (gh : Hash256) : BitVec 64 × BitVec 64 :=
  let h := H (domZoleanGoal ^^^ 1#64, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, 0#64, 0#64, 0#64)
  (h.1, h.2.1)

/-- What `R_0` checks and returns. -/
structure RootSpec (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (hdr mode ret : BitVec 64) : Prop where
  small : hi32 (hdrBundle mem hdr) = 0#64
  depth : ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64).toNat < 30
  envQ : Q (domEnvRoot, (mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64, (mem (hdr + 2#64 ^^^ 1#64)).1,
    (mem (hdrBundle mem hdr)).1, (mem (hdrBundle mem hdr)).2, (mem (hdrBundle mem hdr ^^^ 1#64)).1,
    (mem (hdrBundle mem hdr ^^^ 1#64)).2, 0#64)
  envH : readHash4 mem hdr = H (domEnvRoot, (mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64, (mem (hdr + 2#64 ^^^ 1#64)).1,
    (mem (hdrBundle mem hdr)).1, (mem (hdrBundle mem hdr)).2, (mem (hdrBundle mem hdr ^^^ 1#64)).1,
    (mem (hdrBundle mem hdr ^^^ 1#64)).2, 0#64)
  nat : (mem (hdrBundle mem hdr + 11#64)).2 ≠ 0#64 →
    let np := (mem (hdrBundle mem hdr + 11#64)).2
    EnvLeaf H Q CallOk mem (hdrBundle mem hdr) (domEnvLeaf, 3#64, (mem np).1, (mem np).2,
      (mem (np + 1#64)).1, (mem (np + 1#64)).2, (mem (np + 2#64)).1, 0#64)
  lvls : nLvl mem (hdrBundle mem hdr) ≠ 0 →
    ∃ r, Called CallOk 4#64 ((((mem (hdrBundle mem hdr + 10#64)).1 >>> 8) &&& 0xFF#64) <<< 8) (hdrBundle mem hdr) r
  exprs : ∃ r, Called CallOk 4#64 (1#64 ||| (((mem (hdrBundle mem hdr + 10#64)).1 >>> 16) &&& 0xFF#64) <<< 8) (hdrBundle mem hdr) r
  cuts : nCut mem (hdrBundle mem hdr) ≠ 0 →
    ∃ r, Called CallOk 4#64 (2#64 ||| (((mem (hdrBundle mem hdr + 10#64)).1 >>> 24) &&& 0xFF#64) <<< 8) (hdrBundle mem hdr) r
  noPorts : nPort mem (hdrBundle mem hdr) = 0#64 → readHash4 mem (hdrBundle mem hdr + 8#64) = zeroHash256
  ports : nPort mem (hdrBundle mem hdr) ≠ 0#64 →
    ∃ r, Called CallOk 24#64 (portDepth mem (hdrBundle mem hdr) <<< 8) (hdrBundle mem hdr) r ∧
      readHash4 mem r = readHash4 mem (hdrBundle mem hdr + 8#64)
  goal : ∃ p e, Called CallOk 13#64 (mem (hdr + 6#64 ^^^ 1#64)).1 (packW (hdrBundle mem hdr) emptyCtxSentinel) p ∧
    factCls (readHash4 mem p) = 1#64 ∧ factG (readHash4 mem p) = emptyCtxSentinel ∧
    Called CallOk 12#64 (factB (readHash4 mem p)) (hdrBundle mem hdr) e ∧
    readHash4 mem (e + 2#64) = readHash4 mem (hdr + 4#64)
  settledAcc : ∃ acc : BusAcc,
    (nPort mem (hdrBundle mem hdr) = 0#64 → acc = zeroAcc) ∧
    (nPort mem (hdrBundle mem hdr) ≠ 0#64 → ∃ st r, Called CallOk 3#64 (packW 0#64 (nPort mem (hdrBundle mem hdr))) st r ∧
      acc = busAccAt mem (mem r).2 (mem (r ^^^ 1#64)).1 ∧
      (mem st).1 = portArray mem (hdrBundle mem hdr) ∧ (mem (st ^^^ 1#64)).2 = hdr + 4#64 ∧
      busAccAt mem (mem st).2 (mem (st ^^^ 1#64)).1 = zeroAcc) ∧
    (readHash4 mem ret = zlSettledAcc H (readHash4 mem hdr) (mem (hdr + 2#64)).1 (mem (hdr + 2#64)).2
      ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64) acc (readHash4 mem (hdr + 4#64)) (mem (hdr + 6#64)).1 (mem (hdr + 6#64)).2 mode) ∧
    ∀ x ∈ zlSettledBlocks H (readHash4 mem hdr) (mem (hdr + 2#64)).1 (mem (hdr + 2#64)).2
      ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64) acc (readHash4 mem (hdr + 4#64)) (mem (hdr + 6#64)).1 (mem (hdr + 6#64)).2 mode, Q x
  envHi : mem (hdr + 2#64) = envRootHi H ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64) (mem (hdr + 2#64 ^^^ 1#64)).1
    (readHash4 mem (hdrBundle mem hdr)) (readHash4 mem hdr)
  goalHi : mem (hdr + 6#64) = goalHashHi H (readHash4 mem (hdr + 4#64))

/-- Without ports the settled root is `zlSettledRoot`. -/
theorem RootSpec.settled {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {hdr mode ret : BitVec 64}
    (h : RootSpec H Q CallOk mem hdr mode ret) (hz : nPort mem (hdrBundle mem hdr) = 0#64) : readHash4 mem ret =
    zlSettledRoot H (readHash4 mem hdr) (mem (hdr + 2#64)).1 (mem (hdr + 2#64)).2 ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64)
      (readHash4 mem (hdr + 4#64)) (mem (hdr + 6#64)).1 (mem (hdr + 6#64)).2 mode := by
  obtain ⟨acc, h0, _, hs, _⟩ := h.settledAcc
  rw [h0 hz] at hs
  exact hs

theorem scoped_hash {H : Sponge64} {Q : Block64 → Prop} {i0 i1 i2 i3 i4 i5 i6 i7 o0 o1 o2 o3 : BitVec 64}
    (h : ScopedSemSponge H Q ([i0, i1, i2, i3, i4, i5, i6, i7] ++ [o0, o1, o2, o3])) :
    Q (i0, i1, i2, i3, i4, i5, i6, i7) ∧ (o0, o1, o2, o3) = H (i0, i1, i2, i3, i4, i5, i6, i7) := h

/-- The five hashes of the settled root, as the region's log has them. -/
theorem settled_of_hashes {H : Sponge64} {Q : Block64 → Prop} {er gh : Hash256} {er4 er5 d gh4 gh5 mode : BitVec 64} {acc : BusAcc}
    {p0 p1 p2 p3 b0 b1 b2 b3 c0 c1 c2 c3 g0 g1 g2 g3 r0 r1 r2 r3 : BitVec 64}
    (h1 : ScopedSemSponge H Q ([domZoleanPre, er.1, er.2.1, er.2.2.1, er.2.2.2, er4, er5, d] ++ [p0, p1, p2, p3]))
    (h2 : ScopedSemSponge H Q ([p0, p1, p2, p3, acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2] ++ [b0, b1, b2, b3]))
    (h3 : ScopedSemSponge H Q ([b0, b1, b2, b3, acc.2.1, acc.2.2, d, 0#64] ++ [c0, c1, c2, c3]))
    (h4 : ScopedSemSponge H Q ([domZoleanGoal, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, gh4, gh5, mode] ++ [g0, g1, g2, g3]))
    (h5 : ScopedSemSponge H Q ([c0, c1, c2, c3, g0, g1, g2, g3] ++ [r0, r1, r2, r3])) :
    (r0, r1, r2, r3) = zlSettledAcc H er er4 er5 d acc gh gh4 gh5 mode ∧
      ∀ x ∈ zlSettledBlocks H er er4 er5 d acc gh gh4 gh5 mode, Q x := by
  obtain ⟨q1, e1⟩ := scoped_hash h1
  obtain ⟨q2, e2⟩ := scoped_hash h2
  obtain ⟨q3, e3⟩ := scoped_hash h3
  obtain ⟨q4, e4⟩ := scoped_hash h4
  obtain ⟨q5, e5⟩ := scoped_hash h5
  constructor
  · unfold zlSettledAcc
    simp only [← e1, ← e2, ← e3, ← e4]
    exact e5
  · unfold zlSettledBlocks
    simp only [← e1, ← e2, ← e3, ← e4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨q1, q2, q3, q4, q5⟩

theorem zlRootSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (hdr mode fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlRootSrc hdr mode fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlRootSrc hdr mode fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    RootSpec H Q CallOk mem hdr mode (evalSrc zlRootSrc hdr mode fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlRootSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    hdr mode fuelIn rs (fun ret => RootSpec H Q CallOk mem hdr mode ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  clear hn4 hn6 hn8 hn10 hn12
  sop_prune_wires
  zl_words
  clear hok hlog
  refine ⟨hn1, hn3, (scoped_hash hhash192).1, ?_, ?_, ?_, ⟨_, _, _, hcall236⟩, ?_, ?_, ?_,
    ⟨v318, v335, ⟨_, _, hcall287⟩, hn34, hn35, ⟨_, _, hcall303⟩, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := hn13
    exact (hash256_of_words (u := (v202, v203, v204, v205)) (v := readHash4 mem hdr) e0 e1 e2 e3).symm.trans
      (scoped_hash hhash192).2
  · intro hz
    zl_fire [hz] at he16 he18 he20 he22
    obtain ⟨hq, hh⟩ := scoped_hash he16
    exact ⟨hq, v246, v249, _, _, v250, (readHash4_of_alloc he18.1 he18.2).trans hh,
      readHash4_of_alloc he20.1 he20.2, ⟨_, _, he22⟩⟩
  · intro hz
    exact ⟨_, _, _, he24 fun h => hz (congrArg BitVec.toNat h)⟩
  · intro hz
    exact ⟨_, _, _, he26 fun h => hz (congrArg BitVec.toNat h)⟩
  · intro hz
    have hz : (mem ((mem (hdr + 2#64 ^^^ 1#64)).2 + 10#64)).2 >>> 48 = 0#64 := hz
    zl_fire [hz] at hn31
    obtain ⟨e0, e1, e2, e3⟩ := hn31
    exact (hash256_of_words (u := zeroHash256) (v := readHash4 mem (hdrBundle mem hdr + 8#64)) e0 e1 e2 e3).symm
  · intro hz
    have hz : (mem ((mem (hdr + 2#64 ^^^ 1#64)).2 + 10#64)).2 >>> 48 ≠ 0#64 := hz
    zl_fire [hz] at he28 hn30
    obtain ⟨e0, e1, e2, e3⟩ := hn30
    exact ⟨_, ⟨_, _, he28⟩, hash256_of_words e0 e1 e2 e3⟩
  · obtain ⟨e0, e1, e2, e3⟩ := hn36
    exact hash256_of_words e0 e1 e2 e3
  · have fin : ∀ acc : BusAcc, ScopedSemSponge H Q ([v360, v361, v362, v363, acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2] ++
          [v364, v365, v366, v367]) →
        ScopedSemSponge H Q ([v364, v365, v366, v367, acc.2.1, acc.2.2, (mem ((mem (hdr + 2#64 ^^^ 1#64)).2 + 10#64)).1 &&& 0xFF#64, 0#64] ++
          [v368, v369, v370, v371]) → _ := fun acc g2 g3 =>
      settled_of_hashes (er := readHash4 mem hdr) (gh := readHash4 mem (hdr + 4#64)) (acc := acc) hhash325 g2 g3 hhash329 hhash330
    by_cases hz : (mem ((mem (hdr + 2#64 ^^^ 1#64)).2 + 10#64)).2 >>> 48 = 0#64
    · zl_fire [hz] at halloc272 hhash326 hhash327
      simp only [halloc272.1, halloc272.2, halloc271.1, halloc271.2] at hhash326 hhash327
      have h := fin zeroAcc hhash326 hhash327
      exact ⟨zeroAcc, fun _ => rfl, fun hn => absurd hz hn, (readHash4_of_alloc halloc331.1 halloc331.2).trans h.1, h.2⟩
    · zl_fire [hz] at halloc272 hhash326 hhash327 he32
      have h := fin (busAccAt mem (mem v299).2 (mem (v299 ^^^ 1#64)).1) hhash326 hhash327
      refine ⟨_, fun h0 => absurd h0 hz, fun _ => ⟨_, _, ⟨_, _, he32⟩, rfl, ?_, ?_, ?_⟩,
        (readHash4_of_alloc halloc331.1 halloc331.2).trans h.1, h.2⟩
      all_goals simp only [portArray, hdrBundle, busAccAt, readHash4, halloc272.1, halloc272.2, halloc271.1, halloc271.2]
      all_goals rfl
  · have h := (scoped_hash hhash203).2
    rw [hn13.1] at h
    refine Prod.ext (hn14.trans (congrArg Prod.fst h)) (hn15.trans ?_)
    rw [show v216 = _ from congrArg (fun t : Hash256 => t.2.1) h]
    rfl
  · have h := (scoped_hash hhash317).2
    rw [hn36.1, hn36.2.1, hn36.2.2.1, hn36.2.2.2] at h
    exact Prod.ext (hn37.trans (congrArg Prod.fst h)) (hn38.trans (congrArg (fun t : Hash256 => t.2.1) h))

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlRootSrc_eval_sound
