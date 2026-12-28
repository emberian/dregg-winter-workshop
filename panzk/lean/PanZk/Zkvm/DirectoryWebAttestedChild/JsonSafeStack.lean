-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonSegment
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonBounded
import PanZk.Zkvm.PublicHttpsJsonClean
import PanZk.Zkvm.PublicHttpsJsonContext

/-! # Bounds and shape of every saved frame in a single-key run -/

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

def frameTag (k : Word) (n : Nat) : FrameTag :=
  if k = 1#64 then .object else if n = 0 then .emptyArray else .array

def oneBit (v : Word) : Prop := v = 0#64 ∨ v = 1#64

/-- The cursor of each saved frame is bounded by the number of bytes
already traversed. This prevents a wrapped index from authorizing a
closing bracket after a comma. -/
inductive Stored (m : Heap) (limit : Nat) : Word → List FrameTag → Prop where
  | nil (p : Word) : Stored m limit p []
  | cons {p prev k md i : Word} {rest : List FrameTag} (mem : m p = (frame k md i, prev))
      (kind : k = 1#64 ∨ k = 2#64) (small : oneBit md) (bound : i.toNat ≤ limit)
      (tail : Stored m limit prev rest) : Stored m limit p (frameTag k i.toNat :: rest)

variable {ks : List FrameTag}

theorem Stored.mono {n n' : Nat} {p : Word} (s : Stored m n p ks) (h : n ≤ n') :
    Stored m n' p ks := by
  induction s with
  | nil => exact .nil _
  | cons mem k md b _ ih => exact .cons mem k md (Nat.le_trans b h) ih

structure Safe (m : Heap) (x : SRec) (ks : List FrameTag) : Prop where
  stack : Stored m x.arg0.toNat (cur x 2) ks
  depth : (cur x 3).toNat = ks.length
  bound : ks.length ≤ x.arg0.toNat
  matched : oneBit (cur x 4)

/-- The installed entry has no saved frames and has matched no segment.
The stream may already have consumed an HTTP header. -/
theorem Safe.start {base p count room len : Word} {acc : Book.Dg}
    (args : x.carry = initialCarry base p 1#64 count room len acc) : Safe m x [] := by
  refine ⟨.nil _, ?_, Nat.zero_le _, .inl ?_⟩ <;> unfold cur <;> rw [args] <;> rfl

/-- A reset at nonzero depth cannot be justified by an empty stack. -/
theorem Safe.empty_iff (s : Safe m x ks) : ks = [] ↔ cur x 3 = 0#64 := by
  constructor
  · intro empty
    exact BitVec.toNat_inj.mp (s.depth.trans (List.length_eq_zero_iff.mpr empty))
  · intro zero
    exact List.length_eq_zero_iff.mp (s.depth.symm.trans (congrArg BitVec.toNat zero))

/-- Each observation is recovered from the actual read, including the
index tested in state two and the pointer used when popping. -/
structure SeenTop (m : Heap) (x : SRec) (ks : List FrameTag) (V : Val) : Prop where
  shape : ∃ rest, ks = frameTag (V 283) (V 287).toNat :: rest ∧
    Stored m x.arg0.toNat (V 281) rest
  kind : V 283 = 1#64 ∨ V 283 = 2#64
  prev : oneBit (V 286)
  index : (V 287).toNat ≤ x.arg0.toNat

theorem Safe.top (s : Safe m x ks) (w : Wiring cell m sp x y V)
    (small : x.arg1.toNat < 2^32) (bound : x.arg0.toNat ≤ x.arg1.toNat)
    (full : cur x 3 ≠ 0#64) : SeenTop m x ks V := by
  obtain ⟨read, kind, prev, idx⟩ := w.top full
  have stack := s.stack
  have depth := s.depth
  generalize cur x 2 = ptr at read stack
  cases stack with
  | nil => exact (full (BitVec.toNat_inj.mp depth)).elim
  | @cons p prevPtr k md i tail mem kinds sm b rest =>
    rw [mem, Prod.mk.injEq] at read
    obtain ⟨hk,hm⟩ := frame_fields i kinds sm
    have k' : V 283 = k := by rw [kind, read.1, hk]
    have m' : V 286 = md := by rw [prev, read.1, hm]
    have k4 : k.toNat < 4 := by rcases kinds with rfl|rfl <;> decide
    have md8 : md.toNat < 256 := by rcases sm with rfl|rfl <;> decide
    have i' : (V 287).toNat = i.toNat := by
      rw [idx, read.1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        frame, frame_exact k4 md8 (by omega), frameCode]
      omega
    refine ⟨⟨tail, ?_, ?_⟩, k'.symm ▸ kinds, m'.symm ▸ sm, by omega⟩
    · rw [k', i']
    · rw [read.2]; exact rest

theorem Safe.nextMatch (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (s : Safe m x ks) (seg : SegAt m (cur x 5) (.key key)) (len : cur x 6 = 1#64)
    (small : x.arg1.toNat < 2^32) (bound : x.arg0.toNat ≤ x.arg1.toNat) :
    oneBit (cur y 4) := by
  obtain ⟨arr, keyHit⟩ := matchScope w seg len s.matched
  rw [mv.matched]
  split
  · simpa [arr] using s.matched
  split
  · split
    · rename_i hit
      rw [(keyHit hit).1]; exact .inr rfl
    · exact s.matched
  split
  · rename_i r
    have reset : a.pop = true ∨ a = .comma := by simpa using r
    exact (s.top w small bound (mv.reset w reset)).prev
  · exact s.matched

#assert_std_axioms Safe.start Safe.empty_iff Safe.top Safe.nextMatch
#print axioms Safe.top
#print axioms Safe.nextMatch
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
