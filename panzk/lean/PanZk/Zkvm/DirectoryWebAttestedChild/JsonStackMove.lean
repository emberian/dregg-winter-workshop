-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonSafeStack

/-! # Every accepted edge updates the actual stack and checks the kind of a closing delimiter -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp)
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

variable {ks : Shape}

/-- Kind two is checked at the actual top frame. Its cursor distinguishes
the first slot from the slots following a comma. -/
theorem frameTag_isArray {kind : Word} (array : kind = 2#64) (index : Nat) :
    isArray (frameTag kind index) := by
  apply isArray_iff_ne_object.mpr
  simp [frameTag, array]
  split <;> simp

private theorem popShape (mv : Move m x y V a) (w : Wiring cell m sp x y V)
    (pop : a.pop = true) (t : Shape) :
    StackMove (V 283) (frameTag (V 283) (V 287).toNat :: t) t a := by
  have eq := mv.flags
  have cases' : a = .emptyObj ∨ a = .emptyArr ∨ a = .endObj ∨ a = .endArr := by
    simpa [Json.Action.pop, or_assoc] using pop
  rcases cases' with rfl|rfl|rfl|rfl
  · have hit : bit V 332 = true := congrArg (fun bs => bs.getD 5 false) eq
    simp [StackMove, frameTag, (w.guards.closeObj hit).2]
  · have hit : bit V 350 = true := congrArg (fun bs => bs.getD 7 false) eq
    obtain ⟨_, kind, idx⟩ := w.guards.closeArr hit
    rw [idx, kind]; rfl
  · have hit : bit V 583 = true := congrArg (fun bs => bs.getD 15 false) eq
    simp [StackMove, frameTag, w.guards.endObj hit]
  · have hit : bit V 584 = true := congrArg (fun bs => bs.getD 16 false) eq
    exact ⟨_, rfl, frameTag_isArray (w.guards.endArr hit) _⟩

theorem Safe.advance (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (s : Safe m x ks) (seg : SegAt m (cur x 5) (.key key)) (len : cur x 6 = 1#64)
    (small : x.arg1.toNat < 2^32) (bound : x.arg0.toNat ≤ x.arg1.toNat) :
    ∃ next : Shape, Safe m y next ∧ StackMove (V 283) ks next a := by
  have d := s.depth
  have b := s.bound
  have match' := s.nextMatch w mv seg len small bound
  have pos := (w.consumed bound).2.1
  have inc : x.arg0.toNat ≤ y.arg0.toNat := by omega
  have out := mv.ptr
  have depth := mv.depth
  by_cases push : a.push = true
  · rw [ite_eq_left push] at out depth
    have grows : (consumed m x).length = 1 := by
      rw [mv.bytes]; cases a <;> first | contradiction | rfl
    have newDepth : (cur y 3).toNat = (cur x 3).toNat + 1 := by
      rw [depth, BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change (cur x 3).toNat + 1 < 2^64; omega)
    have mem := w.stack.pushed (mv.push.trans push)
    have stored := Stored.cons mem (by split <;> simp) s.matched (Nat.zero_le _)
      (s.stack.mono inc)
    refine ⟨_, ⟨out.symm ▸ stored, by rw [newDepth, d]; rfl, ?_, match'⟩, ?_⟩
    · rw [List.length_cons]; omega
    · rw [mv.object]
      cases a <;> first | contradiction | rfl
  · rw [ite_eq_right push] at out depth
    by_cases pop : a.pop = true
    · rw [ite_eq_left pop] at out depth
      have nz := mv.reset w (.inl pop)
      have top := s.top w small bound nz
      obtain ⟨tail, shape, sub⟩ := top.shape
      rw [shape, List.length_cons] at d b
      have newDepth : (cur y 3).toNat = tail.length := by
        rw [depth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ (cur x 3).toNat; omega))]
        change (cur x 3).toNat - 1 = _
        omega
      refine ⟨tail, ⟨by rw [out]; exact sub.mono inc, newDepth, by omega, match'⟩, ?_⟩
      rw [shape]
      exact popShape mv w pop tail
    · rw [ite_eq_right pop] at out depth
      by_cases comma : a = .comma
      · subst a
        have top := s.top w small bound (mv.reset w (.inr rfl))
        obtain ⟨tail, shape, sub⟩ := top.shape
        rcases top.kind with k|k
        · have ptr : cur y 2 = cur x 2 := by simpa [k] using out
          refine ⟨ks, ⟨by rw [ptr]; exact s.stack.mono inc, by rw [depth,d], by omega, match'⟩,
            Or.inl ⟨k,rfl,tail,?_⟩⟩
          simpa [frameTag,k] using shape
        · have ptr : cur y 2 = V 607 := by simpa [k] using out
          have mem := w.stack.bumped (by rw [mv.bump, k]; rfl)
          have read := top.index
          have more : x.arg0.toNat < x.arg1.toNat :=
            Nat.lt_of_le_of_ne bound (fun eq => w.nonend (BitVec.toNat_inj.mp eq))
          obtain ⟨idx, _, ne⟩ := frame_succ (idx := V 287) small (by omega)
          have grows : (consumed m x).length = 1 := by rw [mv.bytes]; rfl
          have stored := Stored.cons mem (Or.inr rfl) top.prev (by omega) (sub.mono inc)
          rw [show frameTag 2#64 (V 287 + 1#64).toNat = .array by
            simp [frameTag, idx]] at stored
          refine ⟨.array :: tail, ⟨by rw [ptr]; exact stored, by rw [depth,d,shape]; rfl,
            by simpa [shape] using Nat.le_trans b inc, match'⟩, Or.inr ⟨k,_,tail,shape,?_,rfl⟩⟩
          exact frameTag_isArray k _
      · have ptr : cur y 2 = cur x 2 := by simpa [comma] using out
        refine ⟨ks, ⟨by rw [ptr]; exact s.stack.mono inc, by rw [depth,d], by omega, match'⟩, ?_⟩
        cases a <;> first | contradiction | rfl

#assert_std_axioms frameTag_isArray Safe.advance
#print axioms frameTag_isArray
#print axioms Safe.advance
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
