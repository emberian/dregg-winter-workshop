-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrameSound
import PanZk.Zkvm.SolanaSquaredBook.SettleV3
import PanZk.Zkvm.SemVmBookDigest

/-! The edit and web name receivers both use the 19-word state statement with
four instance words and no extra outputs. Check the descriptor's fixed words
against the encoded receiver, and read its three roots from that same proof.
This stops at `IsProof`. It does not turn an accepted proof into a VM run. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryReceiver

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Answers receiver_proof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (Child describes nameOf IsProof readBy IsMachine)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SemVmBookDigest (bookDomain digestBytes)

set_option autoImplicit false

structure Descriptor where
  words : List Word
  child : Child
  header : Nat
  valid : describes words child = true
  stated : child.stated = (List.range 19).map (header + ·)

def Descriptor.name (d : Descriptor) : Dg := dgS (fun i => (nameOf 12 d.words).getD i 0#64) 0

def identity (book : SemBook) : List Word :=
  let bytes := encodeStateBook book ⟨4, 0⟩
  let digest := Dsig.Emit.turboShake256List bytes.data.toList bookDomain digestBytes
  ((List.range 6).map fun i => leWord ((digest.drop (8 * i)).take 8)) ++ [0x1f#64, 12#64]

def Descriptor.fixed (d : Descriptor) (i : Nat) (w : Word) : Bool :=
  d.child.segs.any fun seg => seg.words.contains (0, i, w)

/-- Entry zero, two zero arguments, step fuel and success status. -/
def Descriptor.forBook (d : Descriptor) (book : SemBook) : Bool :=
  let wanted := identity book
  decide (8 ≤ d.header) &&
    ((List.range 8).all fun i => d.fixed (d.header - 8 + i) (wanted.getD i 0#64)) &&
    d.fixed d.header 0#64 && d.fixed (d.header + 1) 0#64 && d.fixed (d.header + 2) 0#64 &&
    d.fixed (d.header + 3) 4294967296#64 && d.fixed (d.header + 10) 0#64

structure Header (d : Descriptor) (book : SemBook) (s : Streams) : Prop where
  room : 8 ≤ d.header
  digest : ∀ i < 8, s 0 (d.header - 8 + i) = (identity book).getD i 0#64
  entry : s 0 d.header = 0#64
  arg0 : s 0 (d.header + 1) = 0#64
  arg1 : s 0 (d.header + 2) = 0#64
  fuel : s 0 (d.header + 3) = 4294967296#64
  status : s 0 (d.header + 10) = 0#64

theorem Descriptor.header_of_proof {d : Descriptor} {book : SemBook} {s : Streams}
    (ok : d.forBook book = true) (proof : IsProof d.child s) : Header d book s := by
  have read (i : Nat) (w : Word) (fixed : d.fixed i w = true) : s 0 i = w := by
    obtain ⟨seg, hm, hw⟩ := List.any_eq_true.mp fixed
    obtain ⟨_, hs⟩ := proof.segs _ hm
    exact hs.2.2 _ (List.contains_iff_mem.mp hw)
  simp only [forBook, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨room, digest⟩, entry⟩, arg0⟩, arg1⟩, fuel⟩, status⟩ := ok
  exact ⟨room, fun i hi => read _ _ (digest i hi), read _ _ entry, read _ _ arg0,
    read _ _ arg1, read _ _ fuel, read _ _ status⟩

def Collision (d : Descriptor) (mem : Heap) (base : Word) : Prop :=
  readBy mem base.toNat ≠ d.words ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 d.words

def Accepted (d : Descriptor) (book : SemBook) (config pre settled : Dg) : Prop :=
  ∃ s : Streams, IsProof d.child s ∧ Header d book s ∧
    dgS (fun i => s 0 (d.header + i)) instAt = config ∧
    dgS (fun i => s 0 (d.header + i)) preAt = pre ∧
    dgS (fun i => s 0 (d.header + i)) settledAt = settled

theorem accepted {parent book : SemBook} {mem : Heap} {dom : UInt8} {base : Word}
    {config pre settled : Dg} {d : Descriptor} (machine : IsMachine parent)
    (answer : Answers (BookSem parent mem (realSponge 12 dom)) mem base d.name config pre settled)
    (checked : d.forBook book = true) :
    Collision d mem base ∨ Accepted d book config pre settled := by
  rcases receiver_proof machine answer d.words d.child d.valid rfl with bad | ⟨s, proof, copy, cfg, old, out⟩
  · exact .inl bad
  have same (i : Nat) (hi : i < 19) : Closing.outOf mem base (nameWords + i) = s 0 (d.header + i) :=
    copy i _ (by simp [d.stated, hi])
  have root (i : Nat) (hi : i + 3 < 19) :
      dgS (Closing.outOf mem base) (nameWords + i) = dgS (fun j => s 0 (d.header + j)) i :=
    Dg.ext (same i (by omega)) (same (i+1) (by omega)) (same (i+2) (by omega)) (same (i+3) hi)
  exact .inr ⟨s, proof, Descriptor.header_of_proof checked proof, (root instAt (by decide)).symm.trans cfg,
    (root preAt (by decide)).symm.trans old, (root settledAt (by decide)).symm.trans out⟩

#tooth wrong_status_refused : ∀ (d : Descriptor) (b : SemBook) (s : Streams),
    d.forBook b = true → s 0 (d.header + 10) ≠ 0#64 → ¬ IsProof d.child s := by
  intro d b s ok bad proof
  exact bad (Descriptor.header_of_proof ok proof).status

#tooth wrong_book_word_refused : ∀ (d : Descriptor) (b : SemBook) (s : Streams) (i : Nat),
    d.forBook b = true → i < 8 → s 0 (d.header - 8 + i) ≠ (identity b).getD i 0#64 →
    ¬ IsProof d.child s := by
  intro d b s i ok hi bad proof
  exact bad ((Descriptor.header_of_proof ok proof).digest i hi)

#assert_std_axioms Descriptor.header_of_proof accepted wrong_status_refused wrong_book_word_refused

end PanZk.Zkvm.SolanaSquared.DirectoryReceiver
