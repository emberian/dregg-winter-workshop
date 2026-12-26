-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lanes
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Tree
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lifts
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Entry
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Facts

/-!
# What a proof of the custody book settles

* `custodyBook_semantics`, `custodyBook_sound`: an accepted run is `SettledBy`: a closed step of the step book for the instance of the vault
  whose key is the run's argument, and a statement `s : Settled` of it whose roots are the run's and whose twenty other words are the run's
  outputs. So the 32 words that the vault reads, `s.words`, are the vault's key, the two roots and the outputs (`settled_words`).

`P` is the permutation of the sponge's aligned rows, twelve rounds; the vault's hashes are over `keccakF24`. What such a statement settles
of the kernel is `SettleV3Kernel.custody_settles`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} {cfg : Config}

/-- The book's regions, as a list of their names. -/
theorem custodyBook_srcs : custodyBook.srcs = settleSrc :: (closedSrcs ++ [close3Src, recordSrc, outSrc, nodeSrc, leafSrc]) := rfl

-- A region's number is not to be had by running its program.
attribute [local irreducible] settleProg recordProg outProg leafProg nodeProg closeProg in
/-- Every region of the book meets its contract. -/
theorem custodyBook_regions (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge) :
    ∀ src ∈ custodyBook.srcs, RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) src := by
  intro src m
  rw [custodyBook_srcs] at m
  rcases List.mem_cons.1 m with e | m
  · exact e ▸ sv3_settle_region hs hp hk
  rcases List.mem_append.1 m with m | m
  · exact sv3_closed_regions hs hp src m
  rcases List.mem_cons.1 m with e | m
  · exact e ▸ sv3_close3_region hp
  rcases List.mem_cons.1 m with e | m
  · exact e ▸ sv3_record_region hs hk
  rcases List.mem_cons.1 m with e | m
  · exact e ▸ sv3_out_region hs
  rcases List.mem_cons.1 m with e | m
  · exact e ▸ sv3_node_region hk
  rcases List.mem_cons.1 m with e | m
  · exact e ▸ sv3_leaf_region hk
  · exact absurd m List.not_mem_nil

/-- **What a statement says**, of the root `pre` and the vault's key `vault`: `Settles` without the cells. -/
def SettledBy (H : Comp) (Q : Asked) (P : Permutation) (pre vault : Dg) (s : Settled) : Prop :=
  ∃ (inst : Dg) (here : Word × Word × Word) (x : Left) (i0 : Word) (rs : List Record) (ds es : List Crossing) (prev : Dg),
    InstOf P vault inst here ∧
    BookStep H Q pre inst s.post x ∧ zeroAc.In H Q x ∧ (∃ named, RunsHere P inst named ∧ Rest H Q P inst named Dg.zero (chain H x.claims)) ∧
    (∃ (acc done reg : Dg) (held fees slot bond : Word),
      ChainIn H Q Dg.zero [acc, done, ⟨fees, i0, 0#64, 0#64⟩] ∧
      ChainIn H Q Dg.zero [chain H [acc, done, ⟨fees, i0, 0#64, 0#64⟩], reg, ⟨held, slot, bond, 0#64⟩] ∧
      chain H [chain H [acc, done, ⟨fees, i0, 0#64, 0#64⟩], reg, ⟨held, slot, bond, 0#64⟩] = pre) ∧
    Taken H s.ref i0 rs ds ∧ (∀ r ∈ rs, r.Carried Q) ∧
    ChainIn H Q Dg.zero (inBlocks ds) ∧ chain H (inBlocks ds) = chain H (inBlocks x.deposits) ∧
    ChainIn H Q Dg.zero (outBlocks es) ∧ chain H (outBlocks es) = chain H (outBlocks x.exits) ∧ es.length ≤ 2048 ∧
    s.vault = vault ∧ s.pre = pre ∧
    s.exits = exitRoot keccakF24 vault (es.map exitLeaf) ∧ s.count = w64 es.length ∧ s.total.toNat = solTotal (es.map exitLeaf) ∧
    s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs) ∧ s.consumedTo = i0 + w64 rs.length ∧ rs.length < 2 ^ 64 ∧
    (s.committee ≠ Dg.zero → Approved H Q inst s) ∧
    (s.committee = Dg.zero → s.rotation = Dg.zero ∧ w64 x.acts = w64 rs.length)

theorem Settles.settled {mem : Heap} {pre vault : Dg} {ret : Word} (h : Settles H Q P mem pre vault ret) :
    ∃ s : Settled, SettledBy H Q P pre vault s ∧ recAt mem (mem ret).1 = s.post ∧ (List.range 20).map (spineWord mem (mem ret).2) = s.outs := by
  obtain ⟨inst, here, x, i0, rs, ds, es, prev, s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23, a24⟩ := h
  exact ⟨s, ⟨inst, here, x, i0, rs, ds, es, prev, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22⟩,
    a23, a24⟩

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a settlement. -/
theorem custodyBook_semantics (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem custodyBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Settles H Q P mem (dgAt rec.carry 0) (dgAt rec.carry 4) rec.ret :=
  (prove_sembook_sound custodyBook 0 custodyBook_anchors_ok sponge (custodyContracts H Q P) (custodyBook_regions hs hp hk) mem rec sem entry ok).2

/-- **What an accepted proof of the custody book says**, under the hypotheses of `solanaSquaredStepBook_sound`: its public roots, its four
argument words and its twenty outputs are a statement that is `SettledBy`. -/
theorem custodyBook_sound (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ custodyBook.srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧ (SemReg.compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (SemReg.compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (SemReg.compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit custodyAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord custodyAbi obl).map we = (SemReg.compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts custodyAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    ∃ s : Settled, SettledBy H Q P (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs custodyAbi obl).map we) 0) s ∧
      s.post = dgAt (entrySettledRoots.map we) 0 ∧ s.outs = (stateEntryOuts custodyAbi obl).map we := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract custodyBook custodyAbi 0 obl custodyBook_anchors_ok sponge
    (custodyContracts H Q P) (custodyBook_regions hs hp hk) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨s, by_, post, outs⟩ := Settles.settled hC.2
  refine ⟨s, by_, ?_, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact post.symm
  · rw [← outs]
    simp only [stateEntryOuts, custodyAbi, List.map_map]
    exact (List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)).symm

/-- **The 32 words the vault reads** are the vault's key, the roots and the run's outputs, in that order. -/
theorem settled_words {pre vault : Dg} {s : Settled} (h : SettledBy H Q P pre vault s) : s.words = vault.words ++ pre.words ++ s.post.words ++ s.outs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev, ep, _⟩ := h
  rw [Settled.words_outs, ev, ep]

#assert_std_axioms custodyBook_regions Settles.settled custodyBook_semantics custodyBook_sound settled_words

end PanZk.Zkvm.SolanaSquared.Book
