-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparse
import PanZk.Zkvm.SbpfSparseSound.Tree

/-!
# `PanZk.Zkvm.SbpfSparseSound.Statement`: the root of a run of the sparse book

The statement of a run is `PanZk.Zkvm.SbpfChipletSound.Stmt`, the same as `callBook`'s (its bus commitment is not read).
`sparseRoot` is the digest a verifier computes from it here: of the program by its tree (`sparseProgDigest`), of the entry
state, of the touched words by one chain (`touchedDigest`) and of the call records two cells to a block (`tapeDigest`);
`sparseBlocks` are the blocks it hashes. The number of words and of cells are in the last blocks, so the chains need no
index (`rowChain_inj`, `cellChain_inj`).
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfSparse (domSparse)
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-! ## The touched words -/

/-- The block of touched word `i` after the digest `d`. -/
def rowBlock (d : Dig) (i : Nat) (t : Touched) : Payload := (d, (t.addr, t.before, t.after, BitVec.ofNat 64 i))

def rowChain (H : Dig → Dig → Dig) : Nat → Dig → List Touched → Dig
  | _, d, [] => d
  | i, d, t :: ts => rowChain H (i + 1) (H d (rowBlock d i t).2) ts

def rowBlocks (H : Dig → Dig → Dig) : Nat → Dig → List Touched → List Payload
  | _, _, [] => []
  | i, d, t :: ts => rowBlock d i t :: rowBlocks H (i + 1) (H d (rowBlock d i t).2) ts

theorem rowChain_inj {H : Dig → Dig → Dig} {sponge : SpongeRel} {bs : List Payload} (h : ¬ Clash H sponge bs) :
    ∀ {a b : List Touched} (i : Nat) (d e : Dig), a.length = b.length → (∀ x ∈ rowBlocks H i d a, Queried H sponge x) →
      (∀ x ∈ rowBlocks H i e b, x ∈ bs) → rowChain H i d a = rowChain H i e b → d = e ∧ a = b
  | [], [], _, _, _, _, _, _, e => ⟨e, rfl⟩
  | [], _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by cases hl
  | x :: a, y :: b, i, d, e, hl, hq, hm, he => by
    obtain ⟨h1, h2⟩ := rowChain_inj h (i + 1) _ _ (by simpa using hl) (fun z hz => hq z (List.mem_cons_of_mem _ hz))
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) he
    obtain ⟨h3, h4⟩ := eq_of_no_clash h (hq _ List.mem_cons_self) (hm _ List.mem_cons_self) h1
    simp only [Prod.mk.injEq] at h4
    refine ⟨h3, ?_⟩
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    dsimp only at h4
    rw [h2, h4.1, h4.2.1, h4.2.2.1]

/-! ## The call records -/

/-- A chain over cells, two to a block; the last block of an odd number ends with zeros. -/
def cellChain (H : Dig → Dig → Dig) : Dig → List Cell → Dig
  | d, [] => d
  | d, [a] => H d (a.1, a.2, 0#64, 0#64)
  | d, a :: b :: cs => cellChain H (H d (a.1, a.2, b.1, b.2)) cs

def cellBlocks (H : Dig → Dig → Dig) : Dig → List Cell → List Payload
  | _, [] => []
  | d, [a] => [(d, (a.1, a.2, 0#64, 0#64))]
  | d, a :: b :: cs => (d, (a.1, a.2, b.1, b.2)) :: cellBlocks H (H d (a.1, a.2, b.1, b.2)) cs

theorem cellChain_inj {H : Dig → Dig → Dig} {sponge : SpongeRel} {bs : List Payload} (h : ¬ Clash H sponge bs) :
    ∀ {a b : List Cell} (d e : Dig), a.length = b.length → (∀ x ∈ cellBlocks H d a, Queried H sponge x) →
      (∀ x ∈ cellBlocks H e b, x ∈ bs) → cellChain H d a = cellChain H e b → d = e ∧ a = b
  | [], [], _, _, _, _, _, e => ⟨e, rfl⟩
  | [x], [y], d, e, _, hq, hm, he => by
    obtain ⟨h3, h4⟩ := eq_of_no_clash h (hq _ List.mem_cons_self) (hm _ List.mem_cons_self) he
    simp only [Prod.mk.injEq] at h4
    exact ⟨h3, by rw [Prod.ext h4.1 h4.2.1]⟩
  | x :: x' :: a, y :: y' :: b, d, e, hl, hq, hm, he => by
    obtain ⟨h1, h2⟩ := cellChain_inj h _ _ (by simpa using hl) (fun z hz => hq z (List.mem_cons_of_mem _ hz))
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) he
    obtain ⟨h3, h4⟩ := eq_of_no_clash h (hq _ List.mem_cons_self) (hm _ List.mem_cons_self) h1
    simp only [Prod.mk.injEq] at h4
    exact ⟨h3, by rw [h2, Prod.ext h4.1 h4.2.1, Prod.ext h4.2.2.1 h4.2.2.2]⟩
  | [], _ :: _, _, _, hl, _, _, _ => by cases hl
  | _ :: _, [], _, _, hl, _, _, _ => by cases hl
  | [_], _ :: _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, _, hl, _, _, _ => by simp at hl

/-! ## The root -/

/-- The root over the digests of a run's parts, the exit code, the units and the number of touched words. -/
def sparseRootOf (H : Dig → Dig → Dig) (prog regs dict calls : Dig) (exit cu n : Word) : Dig :=
  H (H (H prog regs) (H dict calls)) (domSparse, exit, cu, n)

def sparseRootBlocks (H : Dig → Dig → Dig) (prog regs dict calls : Dig) (exit cu n : Word) : List Payload :=
  [(prog, regs), (dict, calls), (H prog regs, H dict calls), (H (H prog regs) (H dict calls), (domSparse, exit, cu, n))]

/-- **The parts of a root.** -/
theorem sparseRootOf_inj {H : Dig → Dig → Dig} {sponge : SpongeRel} {bs : List Payload} (h : ¬ Clash H sponge bs)
    {p r d c p' r' d' c' : Dig} {e u n e' u' n' : Word} (hq : ∀ x ∈ sparseRootBlocks H p r d c e u n, Queried H sponge x)
    (hm : ∀ x ∈ sparseRootBlocks H p' r' d' c' e' u' n', x ∈ bs)
    (he : sparseRootOf H p r d c e u n = sparseRootOf H p' r' d' c' e' u' n') :
    p = p' ∧ r = r' ∧ d = d' ∧ c = c' ∧ e = e' ∧ u = u' ∧ n = n' := by
  simp only [sparseRootBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq hm
  obtain ⟨q1, q2, q3, q4⟩ := hq
  obtain ⟨m1, m2, m3, m4⟩ := hm
  obtain ⟨g1, g2⟩ := eq_of_no_clash h q4 m4 he
  obtain ⟨g3, g4⟩ := eq_of_no_clash h q3 m3 g1
  obtain ⟨g5, g6⟩ := eq_of_no_clash h q1 m1 g3
  obtain ⟨g7, g8⟩ := eq_of_no_clash h q2 m2 g4
  simp only [Prod.mk.injEq] at g2
  exact ⟨g5, g6, g7, g8, g2.2.1, g2.2.2.1, g2.2.2.2⟩

section
variable (st : Stmt) (H : Dig → Dig → Dig)

def touchedDigest : Dig := rowChain H 0 zeroD st.dict
/-- The chain over the call records' cells, before the block with their number. -/
def tapeChain : Dig := cellChain H (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape)
def tapeDigest : Dig := H (tapeChain st H) (callsBlock (tapeChain st H) (BitVec.ofNat 64 (tapeCells st.tape).length)).2
def numTouched : Word := BitVec.ofNat 64 st.dict.length

/-- The root before the salt. -/
def openRoot : Dig :=
  sparseRootOf H (sparseProgDigest st H) (st.regsD H) (touchedDigest st H) (tapeDigest st H) st.exitCode st.cuUsed (numTouched st)

/-- **The settled root**, under a salt that whoever proves the run picks. A verifier who knows the run computes it. -/
def sparseRoot (salt : Dig) : Dig := H (openRoot st H) salt

/-- The blocks it hashes for that. -/
def sparseBlocks (salt : Dig) : List Payload :=
  (openRoot st H, salt) :: sparseRootBlocks H (sparseProgDigest st H) (st.regsD H) (touchedDigest st H) (tapeDigest st H) st.exitCode st.cuUsed (numTouched st) ++
    (progBlocks st H ++ (regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height ++ (rowBlocks H 0 zeroD st.dict ++
      (callsBlock (tapeChain st H) (BitVec.ofNat 64 (tapeCells st.tape).length) ::
        cellBlocks H (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape)))))

end

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms
  PanZk.Zkvm.SbpfSparseSound.rowChain_inj
  PanZk.Zkvm.SbpfSparseSound.cellChain_inj
  PanZk.Zkvm.SbpfSparseSound.sparseRootOf_inj
