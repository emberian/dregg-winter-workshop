-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonTrail
import PanZk.Zkvm.PublicHttpsJsonCount

/-! # First selection and exact bytes of both halves of the successful run -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.WitnessedCall (Bytes isWs)
open PanZk.WitnessedCall.Resp (streamBytes_succ)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


variable {big : SemBook} {r : SRec} {H : Comp} {Q : Asked}

def remaining (m : Heap) (x : SRec) : Bytes :=
  streamBytes m (cur x 0) x.arg0.toNat (x.arg1.toNat - x.arg0.toNat)

def consumed (m : Heap) (x : SRec) : Bytes :=
  if replay (cur x 1) (currentByte m x) then [] else [currentByte m x]

def selects (m : Heap) (x : SRec) := atState m x 0 && selected x

theorem Wiring.consumed (w : Wiring cell m sp x y V) (bound : x.arg0.toNat ≤ x.arg1.toNat) :
    y.arg0.toNat ≤ y.arg1.toNat ∧
    y.arg0.toNat = x.arg0.toNat + (Json.consumed m x).length ∧
    remaining m x = Json.consumed m x ++ remaining m y := by
  have base : cur y 0 = cur x 0 := congrArg (fun h => h.2.1) w.header
  have limit : y.arg1 = x.arg1 := w.last.trans w.lim
  have ne : x.arg0.toNat ≠ x.arg1.toNat := fun h => w.nonend (BitVec.toNat_inj.mp h)
  unfold remaining Json.consumed
  rw [w.position, base, limit]
  split
  · exact ⟨bound,rfl,rfl⟩
  · have inc : (x.arg0 + 1#64).toNat = x.arg0.toNat + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change x.arg0.toNat + 1 < 2^64; omega)
    rw [inc]
    refine ⟨by omega, rfl, ?_⟩
    rw [show x.arg1.toNat - x.arg0.toNat = (x.arg1.toNat - (x.arg0.toNat + 1)) + 1 by omega,
      streamBytes_succ]
    rfl

/-- Replayed bytes contribute nothing to the list. The condition is
checked at each source record, excluding the final record. -/
inductive ReadPath (big : SemBook) (m : Heap) (sp : SpongeRel) (P : SRec → Prop) (r : SRec) :
    SRec → Bytes → Prop where
  | here : ReadPath big m sp P r r []
  | step {x y bs} (before : ReadPath big m sp P r x bs)
      (edge : Edge big m sp x y) (allow : P x) :
      ReadPath big m sp P r y (bs ++ consumed m x)

theorem ReadPath.bytes (hb : HasPublicHttps big cell) {P : SRec → Prop} {bs : Bytes}
    (path : ReadPath big m sp P r x bs) (bound : r.arg0.toNat ≤ r.arg1.toNat) :
    x.arg0.toNat ≤ x.arg1.toNat ∧ x.arg0.toNat = r.arg0.toNat + bs.length ∧
    remaining m r = bs ++ remaining m x ∧ header x = header r := by
  induction path with
  | here => exact ⟨bound, rfl, rfl, rfl⟩
  | step before edge _ ih =>
    obtain ⟨V,w⟩ := edge.wiring hb
    obtain ⟨b, pos, bytes, head⟩ := ih
    obtain ⟨b', pos', rest⟩ := w.consumed b
    exact ⟨b', by rw [pos', pos, List.length_append, Nat.add_assoc],
      by rw [bytes, rest, List.append_assoc], w.header.trans head⟩

theorem FromEntry.unselected (hb : HasPublicHttps big cell)
    (path : FromEntry big m sp r x) (fresh : cur x 10 = 0#64) :
    cur x 12 = cur r 12 ∧ ∃ bs, ReadPath big m sp (fun a => selects m a = false) r x bs := by
  refine path.transport hb (fun a => cur a 10 = 0#64 → cur a 12 = cur r 12 ∧
    ∃ bs, ReadPath big m sp (fun z => selects m z = false) r a bs)
    (fun _ => ⟨rfl, [], .here⟩) ?_ fresh
  intro a b edge prev fresh'
  obtain ⟨V,w⟩ := edge.wiring hb
  obtain ⟨f, no, count⟩ := w.fresh fresh'
  obtain ⟨same, bs, before⟩ := prev f
  exact ⟨count.trans same, _, .step before edge (w.branches.start.symm.trans no)⟩

theorem FromEntry.readAll (hb : HasPublicHttps big cell)
    (path : FromEntry big m sp r x) (bound : r.arg0.toNat ≤ r.arg1.toNat) (eof : x.arg0 = x.arg1) :
    ReadPath big m sp (fun _ => True) r x (remaining m r) := by
  obtain ⟨bs, h⟩ := path.transport hb (fun a => ∃ bs, ReadPath big m sp (fun _ => True) r a bs)
    ⟨[], .here⟩ (by
      rintro a b e ⟨bs, h⟩
      exact ⟨_, .step h e trivial⟩)
  have eq := (h.bytes hb bound).2.2.1
  have end' : remaining m x = [] := by simp [remaining, eof, streamBytes]
  rwa [eq, end', List.append_nil]

/-- The occurrence supplied by the real receipt is the first active
selection. Its continuation consumes exactly the indicated suffix. -/
theorem StartWitness.firstRead {h : Word × Word × Word × Word × Word × Word} {l t : Bytes}
    (start : StartWitness (AtToken m (OnRun big m sp r)) h (r.arg0.toNat + l.length))
    (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (splitBody : remaining m r = l ++ t) :
    ∃ x f, ReadPath big m sp (fun a => selects m a = false) r x l ∧
      header x = h ∧ cur x 12 = cur r 12 ∧ selects m x = true ∧
      ReadPath big m sp (fun _ => True) x f t ∧ f.arg0 = f.arg1 ∧
      endAt H Q (recAt m (BitVec.ofNat 64 cell)) f.carry := by
  obtain ⟨x, f, pre, post, eof, checked, head, pos, lt, st, fresh, depth, md, ws⟩ :=
    start.around hb hs
  obtain ⟨count, bs, path⟩ := pre.unselected hb fresh
  obtain ⟨bound', len, eq, _⟩ := path.bytes hb bound
  have same : bs ++ remaining m x = l ++ t := eq.symm.trans splitBody
  have left : bs = l := List.append_inj_left same (by omega)
  subst bs
  have right := List.append_cancel_left same
  have blank : white (currentByte m x) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    apply Bool.false_ne_true
    rw [← ws]
    simpa only [white, isWs, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using bad
  refine ⟨x, f, path, head, count, ?_, right ▸ post.readAll hb bound' eof, eof, checked⟩
  simp [selects, atState, activeAt, selected, st, skipSpace, blank, depth, md, fresh]

#assert_std_axioms Wiring.consumed FromEntry.unselected StartWitness.firstRead
#print axioms Wiring.consumed
#print axioms FromEntry.unselected
#print axioms StartWitness.firstRead
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
