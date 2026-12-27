import Dsig.Logic.WfsSingleProof
import Dsig.Logic.WfsComplete
import Dsig.Tactics.StdAxioms

/-!
# Wiring the single-rank circuit

Identify the two order inputs in the expanded dual circuit. Reuse the vacated
word of each atom for the borrow chain checking the rank against the number
of atoms. The arena and per-rule temporaries keep their original addresses.
-/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

def redirect (P : GroundProgram) (i : Nat) : Nat :=
  if i < ruleArenaOff P ∧ i % ATOM_STRIDE = 3 then i - 1 else i

private theorem redirect_sigma (P : GroundProgram) (a : Nat) :
    redirect P (atomSigma a) = atomSigma a := by
  unfold redirect atomSigma ATOM_STRIDE
  split <;> omega

private theorem redirect_ell (P : GroundProgram) (a : Nat) (ha : a < P.numAtoms) :
    redirect P (atomEllS a) = atomSigma a := by
  unfold redirect atomEllS atomSigma ruleArenaOff ATOM_STRIDE
  split <;> omega

def rewire (P : GroundProgram) (l : SlabLin) : SlabLin :=
  {l with terms := l.terms.map fun (i, op) => (redirect P i, op)}

def rewireAnd (P : GroundProgram) (r : SlabAndRow) : SlabAndRow :=
  ⟨rewire P r.a, rewire P r.b, rewire P r.c⟩

def rewireRead (P : GroundProgram) (r : ShoutReadRow) : ShoutReadRow :=
  ⟨r.tableId, rewire P r.addr, r.vals.map (rewire P)⟩

def boundRows (P : GroundProgram) (a : Nat) : List SlabAndRow :=
  [borrow64Row (.word (atomSigma a)) (.const (.ofNat 64 P.numAtoms)) (atomEllS a),
   SlabAndRow.eqLin (.shift (atomEllS a) (.srl 63)) (.const 1#64)]

/-- Each atom has one rank word and one range-check word. -/
def emitWfsSingleRankCircuit (P : GroundProgram) : SlabCircuit :=
  let d := emitWfsDualRankCircuit P
  { numWords := d.numWords
    pubIoWords := d.pubIoWords.map (redirect P)
    andRows := d.allAndRows.map (rewireAnd P) ++ (List.range P.numAtoms).flatMap (boundRows P)
    shoutTables := d.shoutTables
    shoutReads := d.allShoutReads.map (rewireRead P) }

variable {P : GroundProgram} {w : Nat → BitVec 64}

private theorem rewire_bounded {n : Nat} {l : SlabLin} (hl : l.Bounded n) :
    (rewire P l).Bounded n := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := hl y hy
  simp only [redirect]
  split <;> omega

theorem emitWfsSingleRankCircuit_wf (wf : P.WF) (hm : P.rules.length < 2^32) :
    (emitWfsSingleRankCircuit P).WF := by
  let d := emitWfsDualRankCircuit P
  obtain ⟨hp, hr, _, ht, hd⟩ := emitWfsDualRankCircuit_wf wf hm
  have hoff : ruleArenaOff P ≤ d.numWords := by
    have h := (ht ⟨ruleAddrBits P, 1, .witnessSlice (ruleArenaOff P)⟩
      (List.mem_singleton.mpr rfl)).2
    change ruleArenaOff P + 2 ^ ruleAddrBits P * 1 ≤ d.numWords at h
    omega
  refine ⟨?_, ?_, fun _ h => absurd h List.not_mem_nil, ht, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have := hp j hj
    change redirect P j < (emitWfsDualRankCircuit P).numWords
    unfold redirect
    split <;> omega
  · intro r h
    change r ∈ [] ++ (d.allAndRows.map (rewireAnd P) ++
      (List.range P.numAtoms).flatMap (boundRows P)) at h
    rw [List.nil_append] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨r, h0, rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hb,hc⟩ := hr r h0
      exact ⟨rewire_bounded ha, rewire_bounded hb, rewire_bounded hc⟩
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      have := List.mem_range.mp ha
      have hs : atomSigma a < d.numWords := by
        unfold atomSigma ATOM_STRIDE
        unfold ruleArenaOff ATOM_STRIDE at hoff
        omega
      have he : atomEllS a < d.numWords := by
        unfold atomEllS ATOM_STRIDE
        unfold ruleArenaOff ATOM_STRIDE at hoff
        omega
      simp only [boundRows, List.mem_cons, List.not_mem_nil, or_false] at h
      change r.Bounded d.numWords
      rcases h with rfl | rfl <;>
        simp [SlabAndRow.Bounded, borrow64Row, SlabAndRow.eqLin, SlabLin.Bounded,
          SlabLin.xor, SlabLin.shift, SlabLin.word, SlabLin.const, SlabLin.zero, hs, he]
  · intro r h
    change r ∈ [] ++ d.allShoutReads.map (rewireRead P) at h
    rw [List.nil_append] at h
    obtain ⟨r, h0, rfl⟩ := List.mem_map.mp h
    obtain ⟨hid, ha, hv⟩ := hd r h0
    refine ⟨hid, rewire_bounded ha, ?_⟩
    intro v hv'
    obtain ⟨v, h, rfl⟩ := List.mem_map.mp hv'
    exact rewire_bounded (hv v h)

private theorem rewire_eval (P : GroundProgram) (l : SlabLin) (w : Nat → BitVec 64) :
    (rewire P l).eval w = l.eval (w ∘ redirect P) := by
  simp only [SlabLin.eval, rewire, List.foldl_map]
  rfl

private theorem rewire_read (P : GroundProgram) (r : ShoutReadRow) (w : Nat → BitVec 64) :
    (rewireRead P r).Sat (emitWfsDualRankCircuit P).shoutTables w ↔
    r.Sat (emitWfsDualRankCircuit P).shoutTables (w ∘ redirect P) := by
  have he : ∀ t ∈ (emitWfsDualRankCircuit P).shoutTables, ∀ i j,
      t.entryWord w i j = t.entryWord (w ∘ redirect P) i j := by
    intro t ht i j
    change t ∈ [⟨ruleAddrBits P, 1, .witnessSlice (ruleArenaOff P)⟩] at ht
    obtain rfl := List.mem_singleton.mp ht
    simp only [ShoutTableDecl.entryWord, Function.comp_apply, redirect]
    rw [ite_eq_right (by omega)]
  simp only [ShoutReadRow.Sat, rewireRead, rewire_eval, List.length_map, List.getElem_map]
  apply exists_congr
  intro t
  by_cases ht : (emitWfsDualRankCircuit P).shoutTables[r.tableId]? = some t
  · simp only [he t (List.mem_of_getElem? ht)]
  · simp only [ht, false_and]

private def Bound (P : GroundProgram) (w : Nat → BitVec 64) : Prop :=
  ∀ a, a < P.numAtoms →
    borrow64Eq (w (atomSigma a)) (.ofNat 64 P.numAtoms) (w (atomEllS a)) ∧
    w (atomEllS a) >>> 63 = 1#64

private theorem sat_redirect (P : GroundProgram) (pub : List (BitVec 64)) (w : Nat → BitVec 64) :
    (emitWfsSingleRankCircuit P).Sat pub w ↔
      (emitWfsDualRankCircuit P).Sat pub (w ∘ redirect P) ∧ Bound P w := by
  let d := emitWfsDualRankCircuit P
  have ha (r : SlabAndRow) : (rewireAnd P r).Sat w ↔ r.Sat (w ∘ redirect P) := by
    simp only [SlabAndRow.Sat, rewireAnd, rewire_eval]
  have hb : (∀ r ∈ (List.range P.numAtoms).flatMap (boundRows P), r.Sat w) ↔ Bound P w := by
    simp only [List.forall_mem_flatMap, List.mem_range, boundRows, List.forall_mem_cons,
      List.not_mem_nil, false_implies, forall_const, and_true, borrow64Row_sat_iff, eval_word,
      eval_const, eqLin_sat_iff, eval_shift, eval_srl _ _ (by decide : (63 : UInt8).toNat < 64),
      show (63 : UInt8).toNat = 63 by rfl, Bound]
  rw [sat_iff_pubIo, sat_iff_pubIo]
  change (_ = (d.pubIoWords.map (redirect P)).map w ∧
    (∀ r ∈ [] ++ (d.allAndRows.map (rewireAnd P) ++ (List.range P.numAtoms).flatMap
      (boundRows P)), r.Sat w) ∧ (∀ r ∈ ([] : List SlabMul64Row), r.Sat w) ∧
    (∀ r ∈ [] ++ d.allShoutReads.map (rewireRead P), r.Sat d.shoutTables w)) ↔
    (_ ∧ _ ∧ (∀ r ∈ ([] : List SlabMul64Row), r.Sat (w ∘ redirect P)) ∧ _) ∧ _
  simp only [List.nil_append, List.map_map, forall_mem_append', List.forall_mem_map,
    ha, hb, d, rewire_read, List.not_mem_nil, false_implies, forall_const, true_and]
  exact ⟨fun ⟨p, ⟨a, b⟩, r⟩ => ⟨⟨p,a,r⟩,b⟩, fun ⟨⟨p,a,r⟩,b⟩ => ⟨p,⟨a,b⟩,r⟩⟩

private theorem nWord (wf : P.WF) : (BitVec.ofNat 64 P.numAtoms).toNat = P.numAtoms := by
  have := wf.2.1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Reading the rank column of a satisfying witness gives a bounded certificate. -/
theorem emitWfsSingleRankCircuit_decode (wf : P.WF) (hm : P.rules.length < 2^32)
    {pub : List (BitVec 64)} (hs : (emitWfsSingleRankCircuit P).Sat pub w) :
    pub = wfsPubIo P ∧
    SingleRankCert P (wfsT P) (wfsF P) (fun a => (w (atomSigma a)).toNat) := by
  obtain ⟨hs, hb⟩ := (sat_redirect P pub w).mp hs
  obtain ⟨he, hc⟩ := emitWfsDualRankCircuit_decode wf hm hs
  simp only [Function.comp_apply, redirect_sigma] at hc
  refine ⟨he, ofDual wf hc ?_ ?_⟩
  · intro a ha
    rw [redirect_ell P a ha]
  · intro a ha
    obtain ⟨borrow, top⟩ := hb a ha
    simpa only [nWord wf] using (borrow64Eq_lt_iff borrow).mp top

/-- Replace the second rank by the borrow chain. -/
private def fillBounds (P : GroundProgram) (v : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  if i < ruleArenaOff P ∧ i % ATOM_STRIDE = 3 then
    computeBorrow64 (v (i-1)) (.ofNat 64 P.numAtoms)
  else v i

private theorem fill_sigma (P : GroundProgram) (v : Nat → BitVec 64) (a : Nat) :
    fillBounds P v (atomSigma a) = v (atomSigma a) := by
  unfold fillBounds atomSigma ATOM_STRIDE
  rw [ite_eq_right (by omega)]

private theorem fill_redirect (v : Nat → BitVec 64)
    (hv : ∀ a, a < P.numAtoms → v (atomEllS a) = v (atomSigma a)) :
    fillBounds P v ∘ redirect P = v := by
  funext i
  by_cases hi : i < ruleArenaOff P ∧ i % ATOM_STRIDE = 3
  · unfold ruleArenaOff ATOM_STRIDE at hi
    let a := i / 10
    have ha : a < P.numAtoms := by unfold a; omega
    have he : i = atomEllS a := by unfold atomEllS ATOM_STRIDE a; omega
    simp only [Function.comp_apply, he, redirect_ell P a ha, fill_sigma, hv a ha]
  · simp only [Function.comp_apply, redirect, hi, ↓reduceIte, fillBounds]

/-- Every accepted rank extends to an assignment of all auxiliary words. -/
def fillSingle (wf : P.WF) (hm : P.rules.length < 2^32)
    {t f : AtomSet} {rank : Nat → Nat} (hc : SingleRankCert P t f rank) :
    { w : Nat → BitVec 64 // (emitWfsSingleRankCircuit P).Sat (wfsPubIo P) w ∧
      ∀ a, a < P.numAtoms → (w (atomSigma a)).toNat = rank a } := by
  let d := fillDual wf hm (hc.toDual wf)
  let v := d.val
  have hs := d.property.1
  have hv := d.property.2.ranks
  have hread (a : Nat) (ha : a < P.numAtoms) : (v (atomSigma a)).toNat = rank a := by
    have := hc.bounded_rank a ha
    have := wf.2.1
    unfold v
    rw [(hv a ha).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fillBounds P v, (sat_redirect _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [fill_redirect v (fun a ha => (hv a ha).2.trans (hv a ha).1.symm)]
    exact hs
  · intro a ha
    have he : fillBounds P v (atomEllS a) =
        computeBorrow64 (v (atomSigma a)) (.ofNat 64 P.numAtoms) := by
      unfold fillBounds atomEllS atomSigma ruleArenaOff ATOM_STRIDE
      rw [ite_eq_left (by omega), show 10*a + 3 - 1 = 10*a + 2 by omega]
    rw [fill_sigma, he]
    have h := computeBorrow64_spec (v (atomSigma a)) (.ofNat 64 P.numAtoms)
    refine ⟨h, (borrow64Eq_lt_iff h).mpr ?_⟩
    rw [nWord wf, hread a ha]
    exact hc.bounded_rank a ha
  · intro a ha
    rw [fill_sigma, hread a ha]

/-- Every accepted rank extends to an assignment of all auxiliary words. -/
theorem emitWfsSingleRankCircuit_complete (wf : P.WF) (hm : P.rules.length < 2^32)
    {t f : AtomSet} {rank : Nat → Nat} (hc : SingleRankCert P t f rank) :
    ∃ w, (emitWfsSingleRankCircuit P).Sat (wfsPubIo P) w ∧
      ∀ a, a < P.numAtoms → (w (atomSigma a)).toNat = rank a := by
  exact ⟨_, (fillSingle wf hm hc).property⟩

#assert_std_axioms fillSingle
#assert_std_axioms emitWfsSingleRankCircuit_wf emitWfsSingleRankCircuit_decode
  emitWfsSingleRankCircuit_complete

end Dsig.Logic.WfsSingleRank
