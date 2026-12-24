-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Regions
import PanZk.Zkvm.SemBookLookFree
import PanZk.Zkvm.SemVmBookDigest

/-!
# What a proof of one block says

* `samasikaRegion_sound`: an accepted proof of the book is `OneBlock`: the header under the root after is `Samasika.step` of the one
  under the root before, by a block whose VRF output won its slot against the seed and the stakes of the slot's epoch.
* `one_output`: a place of the stake table has one VRF output for a seed and a slot, whoever makes the proof: two blocks of one win
  carry the same `lastVrfOut`.
* `OneBlock.frozen`: past the cutoff a block does not change the next epoch's seed.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## An accepted proof -/

theorem samasikaBook_anchors_ok : checkBookAnchors samasikaBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

set_option maxRecDepth 4000 in
theorem samasikaBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ samasikaBook.srcs, RegionSatisfiesContract samasikaBook sponge (samasikaContracts H Q) src := by
  intro src m
  simp only [samasikaBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e | e <;> rw [e]
  · exact block_region hs
  · exact path_region hs samasikaBook _ fun _ _ _ _ _ => Iff.rfl

/-- **An accepted run of the book's semantics** from region `0` with status `0` is one block. -/
theorem samasikaBook_semantics {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem samasikaBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    OneBlock H Q (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 13).map (spineWord mem (mem rec.ret).2)) :=
  prove_sembook_sound samasikaBook 0 samasikaBook_anchors_ok sponge (samasikaContracts H Q) (samasikaBook_regions hs) mem rec sem entry ok

/-- **What an accepted proof of the book says.** Lanes satisfying their compiled circuits, the state entry satisfied on region `0` with
status `0`, and the link facts (as in `solanaSquaredStepBook_sound`). -/
theorem samasikaRegion_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ samasikaBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit samasikaAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord samasikaAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts samasikaAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    OneBlock H Q (dgAt (entryPreRoots.map we) 0) (dgAt (entrySettledRoots.map we) 0) ((stateEntryOuts samasikaAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract samasikaBook samasikaAbi 0 obl samasikaBook_anchors_ok sponge
    (samasikaContracts H Q) (samasikaBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
  have o : (stateEntryOuts samasikaAbi obl).map we = (List.range 13).map (spineWord mem (mem (we entryWRet0)).2) := by
    simp only [stateEntryOuts, samasikaAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)
  rw [e, o]
  exact hC

/-! ## One output a win -/

/-- Paths of one length from one place to one root begin at one leaf. -/
theorem path_inj (nb : ¬ Broken H Q) : ∀ {l m : List Dg} {i : Nat} {v w r : Dg}, l.length = m.length → Path H Q l i v r → Path H Q m i w r → v = w
  | [], [], _, _, _, _, _, h, h' => h.2.trans h'.2.symm
  | s :: l, t :: m, i, v, w, r, e, h, h' => by
    simp only [Path] at h h'
    by_cases c : i % 2 = 1
    · rw [ite_eq_left c] at h h'
      exact (block_inj nb h.1 h'.1 (path_inj nb (by simpa using e) h.2 h'.2)).2
    · rw [ite_eq_right c] at h h'
      exact (block_inj nb h.1 h'.1 (path_inj nb (by simpa using e) h.2 h'.2)).1

/-- **A place of the table has one output for a seed and a slot**, and one stake. -/
theorem one_output (nb : ¬ Broken H Q) {seed stakes out out' pk pk' : Dg} {slot stake stake' total total' : Word} {i : Nat}
    (a : Draws H Q seed stakes slot out pk i stake total) (b : Draws H Q seed stakes slot out' pk' i stake' total') :
    out = out' ∧ pk = pk' ∧ stake = stake' ∧ total = total' := by
  obtain ⟨⟨sk, k₁, k₂, _, _, k₃⟩, ⟨table, t₁, ⟨l, hl, p⟩, t₂, t₃⟩, _⟩ := a
  obtain ⟨⟨sk', k₁', k₂', _, _, k₃'⟩, ⟨table', t₁', ⟨l', hl', p'⟩, t₂', t₃'⟩, _⟩ := b
  obtain ⟨rfl, tt⟩ := block_inj nb t₂ t₂' (t₃.trans t₃'.symm)
  obtain ⟨rfl, ss⟩ := block_inj nb t₁ t₁' (path_inj nb (hl.trans hl'.symm) p p')
  obtain ⟨rfl, _⟩ := block_inj nb k₁ k₁' (k₂.trans k₂'.symm)
  simp only [Dg.mk.injEq, and_true] at tt ss
  exact ⟨k₃.trans k₃'.symm, rfl, ss, tt⟩

/-- **What a key wins at one place it wins at every place with more stake**, with the same output. So a producer that
draws by the best place under its key (`solana-squared-node/src/core/producers.rs`, `Chain::draw`) wins every slot that
its own place wins, whoever else stakes under that key. -/
theorem Draws.at_better_place {seed stakes out pk : Dg} {slot stake more total : Word} {i j : Nat}
    (d : Draws H Q seed stakes slot out pk i stake total)
    (there : ∃ table, Q pk ⟨more, 0#64, 0#64, 0#64⟩ ∧ Climb H Q stakeDepth j (stakeLeaf H pk more) table ∧
      Q table ⟨total, 0#64, 0#64, 0#64⟩ ∧ stakesOf H table total = stakes)
    (le : stake.toNat ≤ more.toNat) (within : more.toNat ≤ total.toNat) :
    Draws H Q seed stakes slot out pk j more total := by
  refine ⟨d.key, there, ?_⟩
  have w := d.wins
  simp only [PanZk.Zkvm.Samasika.wins, decide_eq_true_eq] at w ⊢
  exact Nat.lt_of_lt_of_le w (threshold_mono le within)

/-! ## The cutoff -/

theorem OneBlock.frozen {pre post : Dg} {outs : List Word} (h : OneBlock H Q pre post outs) :
    ∃ a b : Head, Opens H Q a pre ∧ Opens H Q b post ∧
      (ssqParams.inSeedRange b.clock.b.toNat = false → b.nextSeed = a.nextSeed) := by
  obtain ⟨a, b, slot, stakes, oa, ob, _, e, _⟩ := h
  refine ⟨a, b, oa, ob, fun late => ?_⟩
  have hs : b.clock.b.toNat = slot.toNat := congrArg SamasikaSummary.globalSlot e
  have hn := congrArg SamasikaSummary.nextSeedEta e
  rw [hs] at late
  simp only [step, late, Bool.false_eq_true, ite_false] at hn
  exact hn

/-- The digest that names the state book in a statement. -/
def samasikaBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List samasikaStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms samasikaBook_semantics samasikaRegion_sound one_output Draws.at_better_place OneBlock.frozen

end PanZk.Zkvm.Samasika.Book
