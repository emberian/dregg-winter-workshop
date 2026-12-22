import PanZk.ZkLean.ZkLeanRegionsExpr

/-!
# `PanZk.ZkLean.ZkLeanRegionsRoot`: `R_0` (`zklean_root`)

What an accepting run of the root checked, over any predicate on calls: the header's environment
root is the commitment to the bundle's Merkle root and depth, the three certified tables were built
at the bundle's depths, the goal is the type of a closed typing fact and its expression hashes to the
header's goal hash, and the returned record is the settled root. For a certificate without ports the
port root is zero and no bus commitment enters the settled root (`zlSettledRoot`).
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

/-- The settled root of a certificate without ports: `H(bindPre ‖ bindGoal)` over the environment root
`(er, er4, er5)` of depth `d`, the goal hash `(gh, gh4, gh5)` and the mode. -/
def zlSettledRoot (H : Sponge64) (er : Hash256) (er4 er5 d : BitVec 64) (gh : Hash256) (gh4 gh5 mode : BitVec 64) : Hash256 :=
  let p := H (domZoleanPre, er.1, er.2.1, er.2.2.1, er.2.2.2, er4, er5, d)
  let bp := H (p.1, p.2.1, p.2.2.1, p.2.2.2, 0#64, 0#64, 0#64, 0#64)
  let bph := H (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, 0#64, 0#64, d, 0#64)
  let bg := H (domZoleanGoal, gh.1, gh.2.1, gh.2.2.1, gh.2.2.2, gh4, gh5, mode)
  H (bph.1, bph.2.1, bph.2.2.1, bph.2.2.2, bg.1, bg.2.1, bg.2.2.1, bg.2.2.2)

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
  goal : ∃ p e, Called CallOk 13#64 (mem (hdr + 6#64 ^^^ 1#64)).1 (packW (hdrBundle mem hdr) emptyCtxSentinel) p ∧
    factCls (readHash4 mem p) = 1#64 ∧ factG (readHash4 mem p) = emptyCtxSentinel ∧
    Called CallOk 12#64 (factB (readHash4 mem p)) (hdrBundle mem hdr) e ∧
    readHash4 mem (e + 2#64) = readHash4 mem (hdr + 4#64)
  settled : nPort mem (hdrBundle mem hdr) = 0#64 → readHash4 mem ret =
    zlSettledRoot H (readHash4 mem hdr) (mem (hdr + 2#64)).1 (mem (hdr + 2#64)).2 ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64)
      (readHash4 mem (hdr + 4#64)) (mem (hdr + 6#64)).1 (mem (hdr + 6#64)).2 mode

theorem scoped_hash {H : Sponge64} {Q : Block64 → Prop} {i0 i1 i2 i3 i4 i5 i6 i7 o0 o1 o2 o3 : BitVec 64}
    (h : ScopedSemSponge H Q ([i0, i1, i2, i3, i4, i5, i6, i7] ++ [o0, o1, o2, o3])) :
    Q (i0, i1, i2, i3, i4, i5, i6, i7) ∧ (o0, o1, o2, o3) = H (i0, i1, i2, i3, i4, i5, i6, i7) := h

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
  refine ⟨hn1, hn3, (scoped_hash hhash192).1, ?_, ?_, ?_, ⟨_, _, _, hcall236⟩, ?_, ?_,
    ⟨v319, v336, ⟨_, _, hcall288⟩, hn34, hn35, ⟨_, _, hcall304⟩, ?_⟩, ?_⟩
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
  · obtain ⟨e0, e1, e2, e3⟩ := hn36
    exact hash256_of_words e0 e1 e2 e3
  · intro hz
    have hz : (mem ((mem (hdr + 2#64 ^^^ 1#64)).2 + 10#64)).2 >>> 48 = 0#64 := hz
    zl_fire [hz] at halloc273 hhash327 hhash328
    rw [readHash4_of_alloc halloc332.1 halloc332.2]
    simp only [halloc273.1, halloc273.2, halloc272.1, halloc272.2] at hhash327 hhash328
    have h1 := (scoped_hash hhash326).2
    have h2 := (scoped_hash hhash327).2
    have h3 := (scoped_hash hhash328).2
    have h4 := (scoped_hash hhash330).2
    have h5 := (scoped_hash hhash331).2
    rw [h5]
    unfold zlSettledRoot
    dsimp only [readHash4]
    change _ = H ((H _).1, _)
    rw [show H (domZoleanPre, _) = _ from h1.symm]
    dsimp only
    rw [show H (v361, _) = _ from h2.symm]
    dsimp only
    rw [show H (v365, _) = _ from h3.symm, show H (domZoleanGoal, _) = _ from h4.symm]

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlRootSrc_eval_sound
