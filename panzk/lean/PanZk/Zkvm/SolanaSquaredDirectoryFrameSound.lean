-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryLeg
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.CredentialLedger

namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

/-- All four comparisons use the very same out record of the verifier
call. In particular a proof for one request cannot answer another. -/
def Answers (C : SRec → Prop) (mem : Heap) (base : Word) (shape config pre post : Dg) : Prop :=
  Closing.Checked C mem base shape ∧
    dgS (Closing.outOf mem base) (nameWords + instAt) = config ∧
    dgS (Closing.outOf mem base) (nameWords + preAt) = pre ∧
    dgS (Closing.outOf mem base) (nameWords + settledAt) = post

theorem requireChildM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {base : Wire} {shape config pre post : DW} (hb : base.id < n)
    (hs : shape.Lt n) (hc : config.Lt n) (hp : pre.Lt n) (hq : post.Lt n) :
    SemBWP mem sponge C V g true n es (requireChildM base shape config pre post)
      (fun _ m _ => n ≤ m ∧ Answers C mem (V base.id) (shape.v V) (config.v V) (pre.v V) (post.v V)) := by
  unfold requireChildM
  refine SemBWP.step (childM_bwp hb) ?_
  intro o _ _ _ ⟨_, _, ev, lt, call, ho⟩
  have stream : heapStream mem (V o.id) = Closing.outOf mem (V base.id) := by rw [ho]; rfl
  bfrag fourM_bwp (by omega) 0 0 with name e₁
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h₁⟩
  bfrag fourM_bwp (by omega) nameWords instAt with terms e₂
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h₂⟩
  bfrag fourM_bwp (by omega) nameWords preAt with before e₃
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h₃⟩
  bfrag fourM_bwp (by omega) nameWords settledAt with after e₄
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h₄⟩
  rw [stream] at e₁ e₂ e₃ e₄
  exact ⟨by omega, ⟨ev, lt, call, ((h₁ rfl).trans e₁).symm⟩,
    ((h₂ rfl).trans e₂).symm, ((h₃ rfl).trans e₃).symm, ((h₄ rfl).trans e₄).symm⟩

/-- The descriptor and statement come from verification. As in
Closing.checked_proof, a different descriptor of that name gives the
two inputs with equal hashes. -/
theorem receiver_proof {b : SemBook} {mem : Heap} {dom : UInt8} {base : Word}
    {shape config pre post : Dg} (machine : IsMachine b)
    (h : Answers (BookSem b mem (realSponge 12 dom)) mem base shape config pre post)
    (D : List Word) (c : Child) (desc : describes D c = true)
    (pin : shape = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧
        (∀ j w, c.stated[j]? = some w → Closing.outOf mem base (nameWords + j) = S 0 w) ∧
        dgS (Closing.outOf mem base) (nameWords + instAt) = config ∧
        dgS (Closing.outOf mem base) (nameWords + preAt) = pre ∧
        dgS (Closing.outOf mem base) (nameWords + settledAt) = post := by
  rcases called_proof machine h.1.even h.1.low h.1.call (h.1.name.trans pin) c desc with e | ⟨s,p,w⟩
  · exact .inl e
  · exact .inr ⟨s,p,w,h.2⟩

variable {H : Comp} {Q : Asked}

/-- The two paths checked for a scoped admission, using every bit of
the index, from the low bit of the first limb to the high bit of the last. -/
def EntersTag (H : Comp) (Q : Asked) (scope tag before after : Dg) : Prop :=
  Q scope tag ∧ ∃ l : List Dg, l.length = 256 ∧
    Path H Q l (H scope tag).nat Dg.zero before ∧ Path H Q l (H scope tag).nat (H scope tag) after

theorem consumes (nb : ¬ Book.Broken H Q) {scope tag after : Dg} {f : Nat → Dg}
    (asked : TreeIn H Q 256 f) (h : EntersTag H Q scope tag (treeRoot H 256 f) after) :
    let i := H scope tag
    f i.nat = Dg.zero ∧ after = treeRoot H 256 (Book.set f i.nat i) ∧
    TreeIn H Q 256 (Book.set f i.nat i) := by
  obtain ⟨_, l, len, old, new⟩ := h
  obtain ⟨_, e, r, t⟩ := path_opens nb (f := f) (by rw [len]; exact asked) old new (by rw [len])
  rw [len] at r t
  exact ⟨e.symm, r, t⟩

theorem no_second_use (nb : ¬ Book.Broken H Q) {scope tag after : Dg} {f : Nat → Dg}
    (asked : TreeIn H Q 256 f) (h : EntersTag H Q scope tag (treeRoot H 256 f) after)
    (later : Dg) : ¬ EntersTag H Q scope tag after later := by
  obtain ⟨_, rfl, next⟩ := consumes nb asked h
  intro again
  have e := (consumes nb next again).1
  exact block_ne_zero nb h.1 (by simpa [Book.set] using e)

#assert_std_axioms requireChildM_bwp receiver_proof consumes no_second_use
end PanZk.Zkvm.SolanaSquared.DirectoryFrame
