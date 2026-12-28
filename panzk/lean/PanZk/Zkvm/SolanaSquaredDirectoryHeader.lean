-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrameSound
import PanZk.Zkvm.MlDsaBook.Rules

/-! Both the directory edit and gift approval read their verifier pointers
from header cell 5. Retain the words of that cell through the array lookup
so the descriptor comparison is at the address from this execution. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.MlDsaBook (wd)
open PanZk.Zkvm.SolanaSquared.Fold (dgS)

set_option autoImplicit false

variable {mem : Heap} {sp : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask}

private theorem cellsAt_bwp (d : Wire) : ∀ (k : Nat) {p : Wire} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sp C V g true n es (cellsM p k) (fun ws m _ =>
      n ≤ m ∧ (∀ w ∈ ws, w.id < m) ∧ ∀ i : Nat, i < k →
        (V (ws[2*i]?.getD d).id, V (ws[2*i+1]?.getD d).id) = mem (V p.id + BitVec.ofNat 64 i))
  | 0, _, _, _, _ => by
    unfold cellsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, by simp⟩
  | k+1, p, n, es, hp => by
    unfold cellsM
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro ⟨a, b⟩ _ _ _ ⟨_, ha, hb, read, _⟩
    obtain ⟨va, vb⟩ := read rfl
    dsimp only at ha hb va vb ⊢
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro q _ _ _ ⟨_, hq, _, vq⟩
    refine (cellsAt_bwp d k hq).step ?_
    intro rest m _ _ ⟨_, small, values⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      exact small w hw
    · intro i hi
      cases i with
      | zero =>
        change (V a.id, V b.id) = mem (V p.id + 0#64)
        rw [BitVec.add_zero, va, vb]
        rfl
      | succ i =>
        have e := values i (by omega)
        rw [vq] at e
        rw [show 2 * (i + 1) = 2 * i + 2 by omega]
        simp only [List.getElem?_cons_succ]
        rw [e]
        congr 1
        rw [BitVec.add_assoc, BitVec.add_comm 1#64, ← BitVec.ofNat_add]

/-- Every word of the loaded prefix, with the same indexing as the programs. -/
theorem header_bwp {p : Wire} {n : Nat} {es : ESt} (k : Nat) (d : Wire) (hp : p.id < n) :
    SemBWP mem sp C V g true n es (cellsM p k) (fun ws m _ =>
      n ≤ m ∧ (∀ w ∈ ws, w.id < m) ∧ ∀ j < 2*k,
        V (ws.toArray[j]?.getD d).id = wd mem (V p.id) j) := by
  refine (cellsAt_bwp d k hp).weaken ?_
  intro ws _ _ _ ⟨le, small, values⟩
  refine ⟨le, small, fun j hj => ?_⟩
  have e := values (j / 2) (by omega)
  rw [show ws.toArray[j]? = ws[j]? by simp, wd]
  split
  · rw [show 2*(j/2) = j by omega] at e
    exact congrArg Prod.fst e
  · rw [show 2*(j/2)+1 = j by omega] at e
    exact congrArg Prod.snd e

def headerBlock (mem : Heap) (p : Word) (i : Nat) : Dg := dgS (wd mem p) (4*i)

theorem headerBlock_eq {w : Nat → Wire} {p : Word} {k : Nat}
    (read : ∀ j < k, V (w j).id = wd mem p j) (i : Nat) (hi : 4*i+3 < k) :
    (⟨w (4*i), w (4*i+1), w (4*i+2), w (4*i+3)⟩ : DW).v V = headerBlock mem p i :=
  Dg.ext (read _ (by omega)) (read _ (by omega)) (read _ (by omega)) (read _ hi)

open PanZk.Zkvm.TransparentDuplex (realSponge)

/-- Keep the set of compression inputs local to the rows of the execution.
A joint opening may use the union of the checked traces. -/
def rowQueries (rows : SpongeRel) : Asked :=
  fun a b => ∃ r : Dg, rows (a.words ++ b.words ++ r.words)

def rowComp (dom : UInt8) : Comp :=
  fun a b => dgAt (SemVmLinks.spongeOutOf 12 dom (a.words ++ b.words)) 0

theorem compression_of_rows {dom : UInt8} (real : ∀ io, sp io → realSponge 12 dom io) :
    IsComp (rowComp dom) (rowQueries sp) sp := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length (real _ hr) (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩

/-- Only the receiver call needs the machine's full sponge semantics.
Its public words are unchanged by extending the allowed replies. -/
theorem Answers.on_machine {b : SemBook} {base : Word} {name cfg pre post : Dg} {dom : UInt8}
    (a : Answers (BookSem b mem sp) mem base name cfg pre post)
    (real : ∀ io, sp io → realSponge 12 dom io) :
    Answers (BookSem b mem (realSponge 12 dom)) mem base name cfg pre post :=
  ⟨Closing.Checked.mono (SemVmLinks.bookSem_mono b mem real) a.1, a.2⟩

#assert_std_axioms header_bwp headerBlock_eq compression_of_rows Answers.on_machine
end PanZk.Zkvm.SolanaSquared.DirectoryFrame
