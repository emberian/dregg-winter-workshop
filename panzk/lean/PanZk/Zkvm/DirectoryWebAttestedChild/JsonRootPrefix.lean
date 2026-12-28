-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootOpen

/-! # The canonical prefix up to the first real matching field -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp Dg)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes jsonLex ser)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}

variable {key seen : Bytes} {big : SemBook} {H : Comp} {Q : Asked}

variable {a : Json.Action} {l : Bytes}

open PanZk.WitnessedCall (JObj JVal readJson)
variable {ks next : Shape} {raw : Bytes}

variable {focus : Option JVal} {name q : Bytes} {put : JObj → JObj} {v : JVal} {word : Bool}

theorem rootPrefix (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    {r : SRec} {base p count room len : Word} {acc : Dg}
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt m p (.key key))
    (path : ReadPath big m sp (fun z => selects m z = false) r x l)
    (yes : selects m x = true) :
    ValidScan m key x [.object] ∧
      ∃ q put, Ordered key none q put ∧ Outside l (q ++ memberBytes key) false := by
  have init := ValidScan.start args bound small seg
  have pc : cur r 1 = 0#64 := by unfold cur; rw [args]; rfl
  have md : cur r 4 = 0#64 := by unfold cur; rw [args]; rfl
  have depth : cur r 3 = 0#64 := by unfold cur; rw [args]; rfl
  have clear : Clean m r := by
    refine ⟨?_,?_⟩ <;> rw [depth]
    · exact .root _
    · exact Nat.zero_le _
  have initial : RootProgress m key [] r [] := by
    refine ⟨Parsed.start pc, fun _ => ⟨.scanning clear md ⟨?_⟩, ?_, fun _ => md⟩⟩
    · intro h; rw [pc] at h; contradiction
    · simp [InRoot]
  have all := validInduction hb init path (RootProgress m key) initial (by
    intro u v old new W action bs s _ e w mv st miss pos h
    exact h.advance hb hs s e w mv st miss (by omega))
  obtain ⟨shape,s,h⟩ := all
  simp only [selects, atState, activeAt, selected, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨_, state⟩, ⟨d, matchDepth⟩, fresh⟩ := yes
  rw [s.one] at d matchDepth
  obtain ⟨_,inside,outside⟩ := h.2 fresh
  have root : InRoot shape := by
    apply Classical.byContradiction; intro out
    rw [outside out] at matchDepth; contradiction
  have len := s.safe.depth
  rw [d] at len
  have same : shape = [.object] := by
    have n : shape.length = 1 := len.symm
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp n
    simp [InRoot] at root
    rw [root]
  subst shape
  exact ⟨s, (inside root).selected state matchDepth⟩

#assert_std_axioms rootPrefix
#print axioms rootPrefix
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
