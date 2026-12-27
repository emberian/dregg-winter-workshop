-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Transparent320Opening
import PanZk.Zkvm.TransparentOpeningMeaning
import PanZk.Zkvm.TransparentOpeningDigestBytes

/-! # The two overlapping loads check every byte of a merged path

The registered shape sets canopy depth zero. Thus the canopy comparison
at the end of every path is directly with the absorbed commitment. -/

namespace PanZk.Zkvm.Transparent320

open TransparentRun TransparentVm TransparentVmSpec TransparentVmSumcheck
open TransparentOpeningRounds TransparentOpeningPlan TransparentOpeningNative
open TransparentOpeningBits TransparentOpeningQueries TransparentOpeningFoldSteps
open TransparentOpeningDigestBytes
open Dsig.BinField
open Dsig.Emit (turboShake256List spongeWith_bytes)
open Dsig.Emit.Duplex (wordsBytes wordAt spongeWith_keccakP12)

set_option autoImplicit false

variable {S : Streams}

/-- The 64 lanes occupy exactly 320 words before the two draws. The
word claim is derived from the preceding masked messages. It is not a
second lane array and does not consume a second block of challenges. -/
theorem laneCoins_spec {s : St bin320} (h : Inv S s) :
    Spec S s laneCoins True (fun v t =>
      HoldsL S t v.1 ((List.range 64).map fun k => extAt S 0 (s.cur.apos + 5*k)) ∧
      Holds S t v.2.1 (extAt S 1 (17*s.cur.sblocks)) ∧
      Holds S t v.2.2 (extAt S 1 (17*s.cur.sblocks+5)) ∧
      t.cur.apos = s.cur.apos+320 ∧ t.cur.sblocks = s.cur.sblocks+1 ∧ t.epos = s.epos) := by
  unfold laneCoins
  refine Spec.bindT (recv_at h 64 (by decide)) ?_
  rintro xs t e ⟨hx, -, ha, hb, hs, hp⟩
  refine Spec.bindT (challenge2_at e.inv hs) ?_
  rintro ⟨eta, alpha⟩ u d ⟨he, hy, a, b, p⟩
  rw [hb] at he hy b
  exact Spec.pure d.inv _ ⟨HoldsL.mono d hx, he, hy, a.trans ha, b, p.trans hp⟩

/-- The full set of path, address, fold, final-codeword and grinding
constraints for every draw, in draw order including duplicates. -/
theorem paths320_spec (sh : Shape) (p : Places) {s : St bin320} (h : Inv S s)
    {cs : List V} {cv : List BinExt320} {high : V} {hv : BinExt320}
    (hc : HoldsL S s cs cv) (hh : Holds S s high hv) :
    Spec S s (paths320 sh p cs high)
      (AllBitsOk S (rest320 sh p).bits ∧ QueriesOk S cv hv (rest320 sh p).qs)
      (fun _ t => Same s t) := by
  unfold paths320
  refine Spec.bind (allBitsSteps_spec _ s h) ?_
  rintro _ t e ⟨a,b⟩
  exact (queriesSteps_spec _ t e.inv (HoldsL.mono e hc) (hh.mono e)).conseq Iff.rfl
    fun _ _ _ u => ⟨u.1.trans a, u.2.trans b⟩

def digest48 (S : Streams) (st o : Nat) := wordsBytes (wordsAt S st o 6)

theorem sponge48 (len dom a : Nat) (h : SpongeAt S len dom a) :
    digest48 S 3 (a + len) = turboShake256List (wordsBytes (wordsAt S 3 a len)) (UInt8.ofNat dom) 48 := by
  let msg := wordsBytes (wordsAt S 3 a len)
  let d := UInt8.ofNat dom
  have take : (turboShake256List msg d 136).take 48 = turboShake256List msg d 48 := by
    rw [← spongeWith_keccakP12, spongeWith_bytes _ _ _ 136 (by decide), spongeWith_bytes _ _ _ 48 (by decide),
      ← List.map_take, List.take_range, Nat.min_eq_left (by decide)]
  have hw : wordsAt S 3 (a + len) 6 = (List.range 6).map (wordAt (turboShake256List msg d 136)) :=
    List.map_congr_left fun i hi => h i (by rw [List.mem_range] at hi; omega)
  have hl : (turboShake256List msg d 136).length = 136 := by
    rw [← spongeWith_keccakP12, spongeWith_bytes _ _ _ 136 (by decide), List.length_map, List.length_range]
  unfold digest48
  rw [hw, wordsBytes_wordAt _ 6 (by rw [hl]; decide)]
  exact take

theorem load5_injective (s a t b : Nat) (h : extAt (F := bin320) S s a = extAt S t b) (i : Nat) (hi : i < 5) :
    S s (a+i) = S t (b+i) := by
  have get (st o : Nat) :
      ((extAt (F := bin320) S st o).1.getD i Dsig.Piop.CommRingOps.zero).val = (S st (o+i)).toNat := by
    show (((List.range 5).map fun j => GF2_64.ofNat (((List.range 5).map fun k => (S st (o+k)).toNat).getD j 0)).getD i
      Dsig.Piop.CommRingOps.zero).val = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mod_eq_of_lt (S st (o+i)).isLt
  exact BitVec.eq_of_toNat_eq (by rw [← get, h, get])

theorem windows48 (s a t b : Nat) (h0 : extAt (F := bin320) S s a = extAt S t b)
    (h1 : extAt (F := bin320) S s (a+1) = extAt S t (b+1)) :
    digest48 S s a = digest48 S t b := by
  unfold digest48 wordsAt
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have e : S s (a+i) = S t (b+i) := by
    by_cases h : i < 5
    · exact load5_injective _ _ _ _ h0 i h
    · have : i = 5 := by omega
      subst i
      exact load5_injective _ _ _ _ h1 4 (by decide)
  rw [e]

/-- Both halves of a node are six words. The route selects one full
digest, with the same bit in the two overlapping windows. -/
theorem route48 (c : Bool) (o node : Nat)
    (h : RouteOk (F := bin320) (TransparentClosingSpec.bitc c)
      [(extAt S 3 o, extAt S 3 node, extAt S 3 (node+6)),
       (extAt S 3 (o+1), extAt S 3 (node+1), extAt S 3 (node+6+1))]) :
    digest48 S 3 o = digest48 S 3 (if c then node+6 else node) := by
  rw [TransparentOpeningMeaning.route_bit] at h
  cases c <;> simp only [TransparentOpeningMeaning.RouteIs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact windows48 _ _ _ _ h.1 h.2.1

/-- At depth zero the comparison is to the two overlapping windows of
the root in stream zero. A change confined to byte 47 is also checked. -/
theorem canopy48 (o root : Nat)
    (h : CanopyOk (F := bin320) S [] [extAt S 3 o, extAt S 3 (o+1)] [[(0,root)],[(0,root+1)]]) :
    digest48 S 3 o = digest48 S 0 root := by
  simp only [CanopyOk, valsAt, List.map_cons, List.map_nil, muxVals,
    TransparentOpeningWeight.sumE, List.foldr_cons, List.foldr_nil] at h
  apply windows48
  · exact (Dsig.Piop.LawfulCommRing.add_zero _).symm.trans h.1 |>.symm
  · exact (Dsig.Piop.LawfulCommRing.add_zero _).symm.trans h.2.1 |>.symm

#assert_std_axioms laneCoins_spec paths320_spec sponge48 load5_injective windows48 route48 canopy48

end PanZk.Zkvm.Transparent320
