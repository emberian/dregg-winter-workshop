import PanZk.ZkLean.SemVmBookTraps

/-!
# `PanZk.ZkLean.SemVmBookLeafBounds`: `R_6` bounds a leaf's variable index before adding to it

A `bvar` or `fvar` row of the expression table carries its index `d1` as a full 64-bit word the
prover chooses. `R_6` (`zlCheckExprLeafSrc`) derives the row's summary from `d1 + 1`: the loose
bound-variable range of `bvar d1`, the free-variable bound of `fvar d1`. It used to range-check
`d1 + 1`, a wrapping 64-bit add, so `d1 = 2^64 - 1` passed with a summary of `0`: `bvar (2^64 - 1)`
was certified as a *closed* term. With `R_10`'s `liftLoose` leaf rule, which also added without
a bound, that gave two certified results for one substitution and from there a derivation of any
goal from no axioms.

The theorems here are about the emitted `SemSrc` itself:

* `zlCheckExprLeafSrc_index_bounds`: a run of `R_6` that does not trap has `d1 < 65535` on a
  `bvar` row and `d1 < 2^32 - 1` on an `fvar` row, so `d1 + 1` is the true successor and fits
  the 16-bit range field, respectively the 32-bit bound field;
* `tooth_n1_bvar_index_out_of_range_rejected`, `tooth_n1_bvar_max_u64_rejected` and
  `tooth_n2_fvar_index_out_of_range_rejected`: the rows of the forgery trap.

They say nothing about the rest of the book. In particular they are not a soundness theorem for
the checker, and `R_10`'s own bounds on `liftLoose` have no statement here.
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

/-- What `R_6` guarantees about the index word `d1` of the leaf row at `itemPtr`, by the row's
expression tag (`0 = bvar`, `1 = fvar`). -/
def ValidLeafIndex (mem : Heap) (itemPtr : BitVec 64) : Prop :=
  let (_, mword, d1, _) := readHash4 mem itemPtr
  ((mword &&& 0xFF#64) = 0#64 → d1.toNat < 65535) ∧
  ((mword &&& 0xFF#64) = 1#64 → d1.toNat < 4294967295)

/-- A run of the emitted `R_6` that returns `status = 0` bounds the index of a `bvar` or `fvar`
row below the point where `d1 + 1` leaves its summary field or wraps. -/
theorem zlCheckExprLeafSrc_index_bounds
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (itemPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidLeafIndex mem itemPtr := by
  apply evalSrc_of_opsBWP0 zlCheckExprLeafSrc (by decide +kernel) mem sponge CallOk
    itemPtr bundlePtr fuelIn rs
    (fun _ => ValidLeafIndex mem itemPtr) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  dsimp only [ValidLeafIndex, readHash4]
  refine ⟨?_, ?_⟩
  -- `hn6` and `hn7` are the two `requireLtWhen` guards on `d1`, in the order the region states
  -- them (`sop_norm_traps` numbers the trap hypotheses in program order). If the region gains or
  -- loses a trap before them, this proof stops compiling rather than proving something else.
  · intro h0
    simpa +zetaDelta using hn6 (by simpa +zetaDelta using h0)
  · intro h1
    simpa +zetaDelta using hn7 (by simpa +zetaDelta using h1)

/-- **`N-1` tooth.** A `bvar` row whose index does not leave room for `+ 1` in the 16-bit range
field cannot pass `R_6`. -/
theorem tooth_n1_bvar_index_out_of_range_rejected
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (itemPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hBvar : ((mem itemPtr).2 &&& 0xFF#64) = 0#64)
    (hIdx : 65535 ≤ (mem (itemPtr ^^^ 1#64)).1.toNat)
    (hlog : ∀ qr ∈ (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckExprLeafSrc_index_bounds mem sponge CallOk itemPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidLeafIndex, readHash4] at hv
  have hlt := hv.1 hBvar
  omega

/-- **`N-1` tooth, the forgery's own row.** `bvar (2^64 - 1)`, whose `+ 1` wraps to a range of
`0` and so used to be certified closed, cannot pass `R_6`. -/
theorem tooth_n1_bvar_max_u64_rejected
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (itemPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hBvar : ((mem itemPtr).2 &&& 0xFF#64) = 0#64)
    (hMax : (mem (itemPtr ^^^ 1#64)).1 = 0xFFFFFFFFFFFFFFFF#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).status ≠ 0#64 :=
  tooth_n1_bvar_index_out_of_range_rejected mem sponge CallOk itemPtr bundlePtr fuelIn rs hBvar
    (by rw [hMax]; decide) hlog

/-- **`N-2` tooth.** The same wrap on an `fvar` row: an index that does not leave room for `+ 1`
in the 32-bit bound field cannot pass `R_6`. -/
theorem tooth_n2_fvar_index_out_of_range_rejected
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (itemPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hFvar : ((mem itemPtr).2 &&& 0xFF#64) = 1#64)
    (hIdx : 4294967295 ≤ (mem (itemPtr ^^^ 1#64)).1.toNat)
    (hlog : ∀ qr ∈ (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckExprLeafSrc itemPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckExprLeafSrc_index_bounds mem sponge CallOk itemPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidLeafIndex, readHash4] at hv
  have hlt := hv.2 hFvar
  omega

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.collisionAmong_or_injOn
  PanZk.ZkLean.SemVmBookSound.SpongeInjOn.hashPair_inj
  PanZk.ZkLean.SemVmBookSound.zlCheckExprLeafSrc_index_bounds
  PanZk.ZkLean.SemVmBookSound.tooth_n1_bvar_index_out_of_range_rejected
  PanZk.ZkLean.SemVmBookSound.tooth_n1_bvar_max_u64_rejected
  PanZk.ZkLean.SemVmBookSound.tooth_n2_fvar_index_out_of_range_rejected
