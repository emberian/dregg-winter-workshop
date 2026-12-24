-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Program
import PanZk.Zkvm.SbpfSparseSound.Tape
import PanZk.Zkvm.SbpfChipletSound.WholeTrace
import PanZk.Zkvm.SemVmHiddenBookSound
import Dsig.Tooth

/-!
# `PanZk.Zkvm.SbpfSparseSound.WholeBook`: a proof of the sparse book is a run of the word machine

`sparseCallBook_run_sound`: an execution of `sparseCallBook` from its entry that does not trap and returns the statement's
`sparseRoot` proves the statement, `Stmt.Proves`, the same conclusion as `callBook_run_sound`: the whole program, over all
its read-only data, runs to the statement's result. Or the blocks the trace hashed and the verifier's exhibit a collision.
`sparseCallBook_trace_sound`: the same of a trace whose checks pass. `sparseCallBook_hidden_trace_sound`: the committed
table of a hiding proof is in the book's semantics, or the verifier accepts on few coins.

The teeth say what a prover cannot do: open another word of the code (`tooth_sparse_forged_untaken_branch_opcode`), go
on at the entry of another slot (`tooth_sparse_wrong_pc_key`), or load a byte outside the window
(`tooth_sparse_unopened_rodata_traps`).
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound
open Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## The structural conditions of the book -/

theorem sparseCallBook_costs : ∀ src ∈ sparseCallBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by kernel_decide

theorem sparseCallBook_plain : Plain sparseCallBook := fun src hs =>
  ⟨(sparseCallBook_costs src hs).1, (sparseCallBook_costs src hs).2, List.all_eq_true.1 sparseCallBook_noLook src hs⟩

theorem sparseCallBook_linksWF : LinksWF sparseCallBook := by kernel_decide

/-! ## A run -/

theorem sparseCallBook_run_sound {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge) (st : Stmt)
    (sized : st.Sized) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem sparseCallBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) {salt : Dig} (hroot : rec4 mem ret = sparseRoot st H salt) :
    st.Proves ∨ Clash H sponge (sparseBlocks st H salt) := by
  by_cases hno : Clash H sponge (sparseBlocks st H salt)
  · exact .inr hno
  refine .inl ?_
  have reg : ∀ {s : SemSrc} (i : Nat), sparseCallBook.srcs[i]? = some s → IsRegion sparseCallBook s := fun _ h =>
    sparse_region (List.mem_of_getElem? h)
  obtain ⟨K, hK⟩ : ∃ K, K + 1 = 2 ^ 31 := ⟨2 ^ 31 - 1, by decide⟩
  have hrun : RunsTo sparseCallBook mem sponge (K + 1) 0#64 a0 a1 [] ret := ⟨sparseCallBook_plain, fi, fo, by omega, h⟩
  obtain ⟨hok, hent⟩ := sparse_entry_of_run hH (reg 0 rfl) hrun
  obtain ⟨q1, q2, q3, rT, rO, rD, qS, qT, qP, c, out, t, top, hpart, rC, rW, hr, hqs, hqr, qC, qR⟩ := hent
  -- Where the verifier's blocks are.
  have m0 : ∀ x ∈ sparseRootBlocks H (sparseProgDigest st H) (st.regsD H) (touchedDigest st H) (tapeDigest st H) st.exitCode st.cuUsed
      (numTouched st), x ∈ sparseBlocks st H salt := fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have m1 : ∀ x ∈ progBlocks st H, x ∈ sparseBlocks st H salt := fun x hx => List.mem_cons_of_mem _ <| List.mem_append_right _ (List.mem_append_left _ hx)
  have m2 : ∀ x ∈ regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height, x ∈ sparseBlocks st H salt := fun x hx =>
    List.mem_cons_of_mem _ <| List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
  have m3 : ∀ x ∈ rowBlocks H 0 zeroD st.dict, x ∈ sparseBlocks st H salt := fun x hx =>
    List.mem_cons_of_mem _ <| List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have m4 : ∀ x ∈ callsBlock (tapeChain st H) (BitVec.ofNat 64 (tapeCells st.tape).length) ::
      cellBlocks H (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape), x ∈ sparseBlocks st H salt := fun x hx =>
    List.mem_cons_of_mem _ <| List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  rw [hr] at hroot
  have hroot := (eq_of_no_clash hno hqs List.mem_cons_self hroot).1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := sparseRootOf_inj hno hqr m0 hroot
  obtain ⟨hs, hprog⟩ := sparse_program hH sized hno m1 hok rT rO rD qS qT qP b1
  have small : ∀ v ∈ [(mem 1#64).2, (mem 9#64).1, (mem 9#64).2, (mem 10#64).1], v.toNat < 2 ^ 31 := fun v hv => hok.small v (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with h | h | h | h <;> simp [h])
  have core : HeaderCore mem :=
    { ver := hok.ver, table := Nat.lt_trans (by decide) hok.table, budget := hok.budget, lens := hok.lens, gapped := hok.gapped, small }
  -- The call records.
  obtain ⟨t1, t2⟩ := eq_of_no_clash hno qC (m4 _ List.mem_cons_self) b4
  have hcn : (mem 22#64).2 = BitVec.ofNat 64 (tapeCells st.tape).length := (Prod.mk.inj t2).1
  have htpos : 0 < (tapeCells st.tape).length := by unfold tapeCells; simp
  have hcnN : (mem 22#64).2.toNat = (tapeCells st.tape).length := by
    rw [hcn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.tape]
  have hc31 : (mem 22#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  obtain ⟨u1, u2⟩ := tapeHash_chain (d := (domCalls, 0#64, 0#64, 0#64)) hH (reg 7 rfl) (by omega) (by omega) rC
  rw [hcnN] at u1 u2
  obtain ⟨_, htape⟩ := cellChain_inj hno _ _ (heapCells_length ..) u2 (fun x hx => m4 x (List.mem_cons_of_mem _ hx)) (u1.symm.trans t1)
  refine proves_of_facts sized hK core hs.ver hprog hpart (entryState_of hno m2 qR b2) hcn htape ?_ b5 b6
  -- The touched words.
  intro cfg fits hg4 k1 k2 k3
  have hlen : (mem 9#64).1.toNat = st.dict.length := by
    rw [b7, numTouched, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.dict]
  by_cases hd : (mem 9#64).1 = 0#64
  · have hnil : st.dict = [] := by
      rw [hd] at hlen; exact List.length_eq_zero_iff.1 hlen.symm
    rw [hnil, hd]
    exact ⟨rfl, List.Pairwise.nil, fun k t h => by simp at h⟩
  · have hpos : 0 < (mem 9#64).1.toNat := Nat.pos_of_ne_zero fun h => hd (BitVec.eq_of_toNat_eq h)
    obtain ⟨rows, g1, g2, g4, g6, g7⟩ := touched_rows (cfg := cfg) (prev := 0#64) hH fits hg4 k1 k2 k3 (reg 6 rfl) hpos (rW hd)
    simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte] at b3
    obtain rfl : rows = st.dict := (rowChain_inj hno 0 _ _ (g1.trans hlen) g4 m3 (g2.symm.trans b3)).2
    exact ⟨g1, g6, g7⟩

section
variable {R : Type}

/-- **An accepted trace of the sparse book proves its statement.** The hypotheses are `trace_runs`'s, which a verifier's
checks establish; `hRoot` says that the settled root is the one it computed from `st`. -/
theorem sparseCallBook_trace_sound [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ sparseCallBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hPlain : T.stateAbi = none) (hMode : T.rootMode = .arenaHashPtr) (hEntry : (entryCircuit T.rootMode T.obl).Sat T.entry)
    (hCopy : T.RootCopy entryRecord) (hEn : T.entry entryWEn = BitVec.allOnes 64) (hRegion : T.entry entryWRegion = 0#64)
    (hStatus : T.entry entryWStatus = 0#64) (hFuel : (T.entry entryWFuelIn).toNat < 2 ^ 31) (st : Stmt) (sized : st.Sized) (salt : Dig)
    (hRoot : (T.entry (entryWSettledRoot 0), T.entry (entryWSettledRoot 1), T.entry (entryWSettledRoot 2),
      T.entry (entryWSettledRoot 3)) = sparseRoot st (spongeH rounds dom) salt) :
    st.Proves ∨ Clash (spongeH rounds dom) T.spongeRel (sparseBlocks st (spongeH rounds dom) salt) ∨
      ∃ c ∈ T.checks (R := R) sparseCallBook, c.Small S := by
  rcases trace_runs sparseCallBook sparseCallBook_linksWF sparseCallBook_costs S hS T hSat rounds dom hTab hComp hPerm hPlain hMode hEntry
    hCopy hEn hRegion hStatus with ⟨hrec, hroot, hH⟩ | hsmall
  · exact (sparseCallBook_run_sound hH st sized hFuel hrec (hroot.trans hRoot)).imp id .inl
  · exact .inr (.inr hsmall)

end

/-! ## Hiding proofs -/

section Hidden
open Dsig.Crypto.HiddenRun
open CommRingOps LawfulCommRing
open PanZk.Zkvm.HiddenLayoutWf (BookLayoutsValid)
open PanZk.Zkvm.HiddenPlacement PanZk.Zkvm.HiddenBookSound

theorem sparseCallBook_ok : BookOk sparseCallBook := bookOk_of_ops _ (by kernel_decide)

/-- The pointer links' layouts of every trace of the book are valid. -/
theorem sparseCallBook_layouts : BookLayoutsValid sparseCallBook := layouts_of_ok sparseCallBook_ok

/-- **A hiding proof of the sparse book**: the trace its committed table holds is in the book's semantics, or the verifier
accepts on at most `(linkBound + 1) / |S|` of the coins. -/
theorem sparseCallBook_hidden_trace_sound {R : Type} [LawfulField R] [DecidableEq R] (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64) (hsh : ShapeOk G (readTrace G sparseCallBook sh W))
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R)))
    (hruns : BookRuns cs node G sparseCallBook (readTrace G sparseCallBook sh W))
    (hSat : ∀ l ∈ tableLanes (readTrace G sparseCallBook sh W).tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (bank : Nat → R) (A : List R → Adv R) :
    let T := readTrace G sparseCallBook sh W
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem sparseCallBook (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem sparseCallBook (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (linkBound R G sparseCallBook T + 1) * S.length ^ Co.total cs :=
  book_hidden_trace_sound S hS h2 _ sparseCallBook_ok G sh W hW hsh Q hQ node h0 h1 hnd cs hruns hSat bank A

end Hidden

/-! ## Teeth -/

/-- **A forged slot needs a collision.** A run that returned the statement's root, whose opened nodes hold for some row
another payload than the leaf of the statement's code that the row's number names, exhibits two blocks with one digest.
It does not matter whether the run ever executes the slot: one on an untaken branch is bound as the others are. -/
#tooth tooth_sparse_forged_untaken_branch_opcode :
    ∀ {H : Dig → Dig → Dig} {sponge : SpongeRel} {st : Stmt} {salt : Dig} {n : Nat} {head : Nat → Nat} {pay : Nat → Payload} {parent : Nat → Nat},
      Opened H sponge n head pay parent → pay 0 = treeTop st H → ∀ j < n, ∀ i < 2 ^ codeDepth st, head j = 2 * 2 ^ codeDepth st + i →
        pay j ≠ codeLeaf st i → Clash H sponge (sparseBlocks st H salt) := by
  intro H sponge st salt n head pay parent hopen htop j hj i hi hh hne
  by_cases hno : Clash H sponge (sparseBlocks st H salt)
  · exact hno
  · exact absurd ((opened_leaves hno (fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hx))) hopen htop).1 j hj i hi hh) hne

/-- **The entry of another slot is refused.** A decoded cell whose successor is entry `r` of the table, while the slot goes on
at `t`, is not `SameCell` when the entry is of a slot other than `t`: the lane that compares them traps. -/
#tooth tooth_sparse_wrong_pc_key :
    ∀ {mem : Heap} {pcs m dec ctl d want r t : Word}, ctl.getLsbD 41 = false → d >>> 32 = dec + r → want >>> 32 = t →
      (mem (pcs + r)).1 ≠ t → dec + r ≠ trapCell → ¬ SameCell mem pcs m dec ctl d want := by
  intro mem pcs m dec ctl d want r t h41 hd hw hne htrap h
  have h2 := h.2
  rw [h41, ite_eq_right (by decide), hd, hw, BitVec.add_comm dec r, BitVec.add_sub_cancel] at h2
  rcases h2 with h | h
  · exact hne h.1
  · exact htrap ((BitVec.add_comm dec r).trans h)

/-- **A CALLX is refused another slot's entry**, too: what `entryCellW` finds for a slot is an entry of that slot. -/
#tooth tooth_sparse_wrong_callx_entry :
    ∀ {mem : Heap} {x : In} {t p q : Word}, EntryCell mem x t p → EntryCell mem x t q → p = q := by
  rintro mem x t p q ⟨r, _, rfl, h1⟩ ⟨r', _, rfl, h2⟩
  have e : r = r' := by
    have h := h1.symm.trans h2
    have := congrArg (fun v : Word => v - (mem x.cfg).1) h
    simpa only [BitVec.add_comm (mem x.cfg).1, BitVec.add_sub_cancel] using this
  rw [e]

/-- **A load outside the window halts**, and any load below the stack does where the window is empty. -/
#tooth tooth_sparse_unopened_rodata_traps :
    (∀ {cfg : Cfg} {va len a : Word} {mem ro : Bytes} {w : MemWidth}, ramOk cfg a w.bytes = false → roOk (withRo cfg va len) a w.bytes = false →
      load (withRo cfg va len) mem ro w a = none) ∧
    ∀ {cfg : Cfg} {va a : Word} {mem ro : Bytes} {w : MemWidth}, ramOk cfg a w.bytes = false → load (withRo cfg va 0#64) mem ro w a = none := by
  refine ⟨tooth_unopened_rodata, fun h => tooth_unopened_rodata h ?_⟩
  rename_i w
  simp only [roOk, inRegion, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine .inr ?_
  have : 0 < w.bytes := by cases w <;> decide
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_plain
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_linksWF
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_run_sound
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_trace_sound
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_ok
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_layouts
  PanZk.Zkvm.SbpfSparseSound.sparseCallBook_hidden_trace_sound
  PanZk.Zkvm.SbpfSparseSound.tooth_sparse_forged_untaken_branch_opcode
  PanZk.Zkvm.SbpfSparseSound.tooth_sparse_wrong_pc_key
  PanZk.Zkvm.SbpfSparseSound.tooth_sparse_wrong_callx_entry
  PanZk.Zkvm.SbpfSparseSound.tooth_sparse_unopened_rodata_traps
