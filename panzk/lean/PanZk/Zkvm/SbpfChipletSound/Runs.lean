-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.MemCommon
import PanZk.Zkvm.SemBookLookFree

/-!
# `PanZk.Zkvm.SbpfChipletSound.Runs`: following a chain of calls through a book

`RunsTo b mem sponge K r a0 a1 cs ret`: the book has an execution of region `r` on those inputs that
starts with less than `K` fuel, does not trap and returns `ret`. A lane pays one unit of fuel before it
calls, so its calls run at a smaller bound (`log_calls`): a chain of `K` lanes has ended.

`RunsTo.lane`: what a lane of a region has checked holds, and the calls it makes are again executions of
the book. `RunsTo.inv`: the lane itself, with the executions its calls name.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup (Derives)
open PanZk.Zkvm.SemBookLookFree (sopNoLook)
open Dsig.BinField (BinExt320)

set_option autoImplicit false

/-! ## Fuel and status along a lane -/

/-- What a logged call says once its lane has ended with status `0`: it started with at most `F` fuel and
ended with status `0`; and the lane made no static read. -/
def CallGood (F : Nat) (q : Query × Reply) : Prop :=
  match q.1 with
  | .call _ _ _ f _ => f.toNat ≤ F ∧ q.2.getD 2 0#64 = 0#64
  | .look .. | .peek _ => False
  | _ => True

/-- A call that ends with status `0` ends with no more fuel than it started with. -/
def CallShrinks (q : Query × Reply) : Prop :=
  match q.1 with
  | .call _ _ _ f _ => q.2.getD 2 0#64 = 0#64 → (q.2.getD 1 0#64).toNat ≤ f.toNat
  | _ => True

/-- One operation: a state it leaves with status `0` had status `0`, its log grows, and its fuel changes
only by a call's reply. -/
theorem estepX_calls (p : ESt × List BinExt320) (op : SOp) (F : Nat) (hno : sopNoLook op = true)
    (hst : (estepX p op).1.status = 0#64) :
    p.1.status = 0#64 ∧ p.1.log <+: (estepX p op).1.log ∧
      ((∀ q ∈ (estepX p op).1.log, CallShrinks q) → p.1.fuel.toNat ≤ F → (∀ q ∈ p.1.log, CallGood F q) →
        (estepX p op).1.fuel.toNat ≤ F ∧ ∀ q ∈ (estepX p op).1.log, CallGood F q) := by
  obtain ⟨es, xs⟩ := p
  have call : ∀ (en : Bool) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)), (en = true → es.status = 0#64) →
      (callOp en k a0 a1 cs es).status = 0#64 →
      es.status = 0#64 ∧ es.log <+: (callOp en k a0 a1 cs es).log ∧
      ((∀ q ∈ (callOp en k a0 a1 cs es).log, CallShrinks q) → es.fuel.toNat ≤ F → (∀ q ∈ es.log, CallGood F q) →
        (callOp en k a0 a1 cs es).fuel.toNat ≤ F ∧ ∀ q ∈ (callOp en k a0 a1 cs es).log, CallGood F q) := by
    intro en k a0 a1 cs hen h
    cases en with
    | false => exact ⟨h, List.prefix_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩
    | true =>
      have h2 : es.reply.getD 2 0#64 = 0#64 := h
      refine ⟨hen rfl, List.prefix_append _ _, fun hs hf hg => ?_⟩
      have hq : (.call k a0 a1 es.fuel cs, es.reply) ∈ (callOp true k a0 a1 cs es).log := by
        simp [callOp, ESt.ask, ESt.push, ESt.pushAll]
      have h1 : (es.reply.getD 1 0#64).toNat ≤ es.fuel.toNat := hs _ hq h2
      refine ⟨Nat.le_trans h1 hf, fun q hq => ?_⟩
      rcases List.mem_append.1 (show q ∈ es.log ++ [(.call k a0 a1 es.fuel cs, es.reply)] from hq) with h | h
      · exact hg q h
      · rw [List.mem_singleton.1 h]; exact ⟨hf, h2⟩
  -- An operation that is not a call.
  have other : ∀ e1 : ESt, e1.status = 0#64 → e1.status = es.status → e1.fuel = es.fuel →
      (∃ X, e1.log = es.log ++ X ∧ ∀ q ∈ X, CallGood F q) →
      es.status = 0#64 ∧ es.log <+: e1.log ∧ ((∀ q ∈ e1.log, CallShrinks q) → es.fuel.toNat ≤ F → (∀ q ∈ es.log, CallGood F q) →
        e1.fuel.toNat ≤ F ∧ ∀ q ∈ e1.log, CallGood F q) := by
    intro e1 h0 h1 h2 ⟨X, h3, h4⟩
    refine ⟨h1 ▸ h0, h3 ▸ List.prefix_append _ _, fun _ hf hg => ⟨h2 ▸ hf, fun q hq => ?_⟩⟩
    rw [h3] at hq
    exact (List.mem_append.1 hq).elim (hg q) (h4 q)
  have runs : ∀ c, es.runs c = true → es.status = 0#64 := fun c h => by
    simp only [ESt.runs, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  cases op with
  | call c k a0 a1 cs adj => exact call _ _ _ _ _ (runs _) hst
  | callRow0 c src a0 a1 cs => exact call _ _ _ _ _ (runs _) hst
  | trap c =>
    change (trapOp (es.runs (es.v c)) es).status = 0#64 at hst
    change _ ∧ es.log <+: (trapOp (es.runs (es.v c)) es).log ∧ ((∀ q ∈ (trapOp (es.runs (es.v c)) es).log, _) → _ → _ →
      (trapOp (es.runs (es.v c)) es).fuel.toNat ≤ F ∧ ∀ q ∈ (trapOp (es.runs (es.v c)) es).log, _)
    cases hr : es.runs (es.v c) with
    | true => rw [hr] at hst; exact absurd hst (by simp [trapOp])
    | false => rw [hr] at hst; exact ⟨hst, List.prefix_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩
  | look c src pos a0 a1 cs => exact absurd hno (by simp [sopNoLook])
  | peek c src pos n => exact absurd hno (by simp [sopNoLook])
  | _ =>
    clear hno
    refine other _ hst ?_ ?_ ?_ <;>
      simp only [estepX, estep, readOp, allocOp, hashReadOp, hashOp, hashAlOp, treadOp, blockOp, twistRdOp, twistWrOp]
    all_goals first
      | rfl
      | exact ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
      | exact ⟨[_], rfl, fun q hq => by rw [List.mem_singleton.1 hq]; trivial⟩
      | (split <;> first
          | rfl
          | exact ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
          | exact ⟨[_], rfl, fun q hq => by rw [List.mem_singleton.1 hq]; trivial⟩
          | exact ⟨[_, _], List.append_assoc _ [_] [_], fun q hq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h | h <;> rw [h] <;> trivial⟩)

theorem foldl_calls (F : Nat) : ∀ (ops : List SOp) (p : ESt × List BinExt320), ops.all sopNoLook = true → (ops.foldl estepX p).1.status = 0#64 →
    p.1.status = 0#64 ∧ p.1.log <+: (ops.foldl estepX p).1.log ∧
      ((∀ q ∈ (ops.foldl estepX p).1.log, CallShrinks q) → p.1.fuel.toNat ≤ F → (∀ q ∈ p.1.log, CallGood F q) →
        (ops.foldl estepX p).1.fuel.toNat ≤ F ∧ ∀ q ∈ (ops.foldl estepX p).1.log, CallGood F q)
  | [], _, _, h => ⟨h, List.prefix_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩
  | op :: ops, p, hno, h => by
    rw [List.all_cons, Bool.and_eq_true] at hno
    obtain ⟨h1, h2, h3⟩ := foldl_calls F ops (estepX p op) hno.2 h
    obtain ⟨g1, g2, g3⟩ := estepX_calls p op F hno.1 h1
    refine ⟨g1, g2.trans h2, fun hs hf hg => ?_⟩
    obtain ⟨k1, k2⟩ := g3 (fun q hq => hs q (h2.subset hq)) hf hg
    exact h3 hs k1 k2

/-- **The calls of a lane** that ends with status `0` ended with status `0` themselves and started with less
fuel than the lane, which ends with less than it started with. -/
theorem log_calls {src : SemSrc} {a0 a1 fi : BitVec 64} {cs : List (BitVec 64)} {rs : List Reply} (hc : 1 ≤ src.cost)
    (h64 : src.cost < 2 ^ 64) (hno : src.ops.all sopNoLook = true) (hst : (evalSrc src a0 a1 fi cs rs).status = 0#64)
    (hs : ∀ q ∈ (evalSrc src a0 a1 fi cs rs).log, CallShrinks q) :
    (evalSrc src a0 a1 fi cs rs).fuelOut.toNat < fi.toNat ∧ 0 < fi.toNat ∧
      ∀ q ∈ (evalSrc src a0 a1 fi cs rs).log, CallGood (fi.toNat - 1) q := by
  obtain ⟨h1, _, h3⟩ := foldl_calls (fi.toNat - 1) src.ops (einit src a0 a1 fi cs rs, []) hno hst
  have hlt : ¬ fi.toNat < src.cost := fun h => by
    simp only [einit, h, ↓reduceIte] at h1; exact absurd h1 (by decide)
  have hf : (fi - BitVec.ofNat 64 src.cost).toNat ≤ fi.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := fi.isLt; omega
  obtain ⟨k1, k2⟩ := h3 hs hf (fun q hq => absurd hq List.not_mem_nil)
  refine ⟨?_, by omega, k2⟩
  unfold evalSrc
  simp only [hlt, ↓reduceIte]
  omega

/-- Every region of the book pays for its lane, and none makes a static read. -/
def Plain (b : SemBook) : Prop := ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 ∧ src.ops.all sopNoLook = true

/-- A logged call is one of the records its lane's derivation holds. -/
theorem call_mem {log : List (Query × Reply)} {k a0 a1 f : BitVec 64} {cs : List (BitVec 64)} {r : Reply}
    (h : (.call k a0 a1 f cs, r) ∈ log) :
    (⟨k, a0, a1, f, r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, cs⟩ : SRec) ∈ log.filterMap callRec :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- An execution that ends with status `0` does not gain fuel. -/
theorem bookSem_fuel {b : SemBook} (hb : Plain b) {mem : Heap} {sponge : SpongeRel} {c : SRec}
    (h : BookSem b mem sponge c) : c.status = 0#64 → c.fuelOut.toNat ≤ c.fuelIn.toNat := by
  induction h with
  | mk c calls hr _ ih =>
    intro hst
    obtain ⟨src, hs, _, _, rs, _, e2, e3, e4, _⟩ := hr
    rw [← e3] at hst
    have := (log_calls (hb src hs).1 (hb src hs).2.1 (hb src hs).2.2 hst fun q hq => ?_).1
    · rw [← e2]; omega
    · match q, hq with
      | (.call k a0 a1 f cs, r), hq => exact fun h2 => ih _ (e4 ▸ call_mem hq) h2
      | (.read _, _), _ | (.alloc _, _), _ | (.hash _ _, _), _ | (.look .., _), _ | (.peek _, _), _ | (.table _ _, _), _
      | (.block _ _, _), _ | (.twistRd .., _), _ | (.twistWr .., _), _ => trivial

/-! ## Executions of a book -/

/-- An execution of region `r` on `(a0, a1)` and the carried words `cs` that starts with less than `K` fuel,
ends without a trap and returns `ret`. -/
def RunsTo (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (r a0 a1 : BitVec 64) (cs : List (BitVec 64))
    (ret : BitVec 64) : Prop :=
  Plain b ∧ ∃ fi fo : BitVec 64, fi.toNat < K ∧ BookSem b mem sponge ⟨r, a0, a1, fi, ret, fo, 0#64, cs⟩

/-- What a call of a lane is, when the lane is followed at the bound `K`. -/
def Enters (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (c : SRec) : Prop :=
  Plain b ∧ c.fuelIn.toNat < K ∧ BookSem b mem sponge c

theorem RunsTo.mono {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K K' : Nat} {r a0 a1 ret : BitVec 64}
    {cs : List (BitVec 64)} (h : RunsTo b mem sponge K r a0 a1 cs ret) (hK : K ≤ K') : RunsTo b mem sponge K' r a0 a1 cs ret :=
  let ⟨hb, fi, fo, h1, h2⟩ := h
  ⟨hb, fi, fo, Nat.lt_of_lt_of_le h1 hK, h2⟩

theorem regionC_id (r : Nat) (name : String) (nc : Nat) (p : SemM (W .u64)) :
    (SemM.regionC r name 1 nc p).regionId = r ∧ (SemM.regionC r name 1 nc p).ncarry = nc := by
  rw [(semRegionC_no_slots r name 1 nc p).1]
  exact ⟨rfl, rfl⟩

/-- `src` is the book's region of its number. -/
def IsRegion (b : SemBook) (src : SemSrc) : Prop :=
  ∀ s ∈ b.srcs, BitVec.ofNat 64 s.regionId = BitVec.ofNat 64 src.regionId → s = src

/-- **The lane an execution starts with**, and the executions its calls name. -/
theorem RunsTo.inv {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {src : SemSrc} {a0 a1 ret : BitVec 64}
    {cs : List (BitVec 64)} (hb : IsRegion b src)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 src.regionId) a0 a1 cs ret) :
    cs.length = src.ncarry ∧ ∃ (fi : BitVec 64) (rs : List Reply), fi.toNat < K + 1 ∧
      (evalSrc src a0 a1 fi cs rs).ret = ret ∧ (evalSrc src a0 a1 fi cs rs).status = 0#64 ∧
      ∀ q ∈ (evalSrc src a0 a1 fi cs rs).log, EnvLogOk mem sponge (Enters b mem sponge K) q ∧ CallGood K q := by
  obtain ⟨hcost, fi, fo, hfi, h⟩ := h
  cases h with
  | mk _ calls hr hc =>
    obtain ⟨src', hs, hid, hlen, rs, e1, _, e3, e4, e5⟩ := hr
    obtain rfl := hb src' hs hid
    refine ⟨hlen, fi, rs, hfi, e1, e3, ?_⟩
    have hsh : ∀ q ∈ (evalSrc src' a0 a1 fi cs rs).log, CallShrinks q := fun q hq => by
      match q, hq with
      | (.call k a0 a1 f cs, r), hq => exact bookSem_fuel hcost (hc _ (e4 ▸ call_mem hq))
      | (.read _, _), _ | (.alloc _, _), _ | (.hash _ _, _), _ | (.look .., _), _ | (.peek _, _), _ | (.table _ _, _), _
      | (.block _ _, _), _ | (.twistRd .., _), _ | (.twistWr .., _), _ => trivial
    obtain ⟨_, h0, hg⟩ := log_calls (hcost src' hs).1 (hcost src' hs).2.1 (hcost src' hs).2.2 e3 hsh
    replace h0 : 0 < fi.toNat := h0
    intro q hq
    have hgq := hg q hq
    match q, hq, hgq with
    | (.call k a0 a1 f cs, r), hq, hgq =>
      refine ⟨⟨e5 _ hq, fun c hcr => ⟨hcost, ?_, hc c (e4 ▸ List.mem_filterMap.2 ⟨_, hq, hcr⟩)⟩⟩, ?_, hgq.2⟩
      · obtain rfl := Option.some.inj hcr
        have : f.toNat ≤ fi.toNat - 1 := hgq.1
        show f.toNat < K
        omega
      · have : f.toNat ≤ fi.toNat - 1 := hgq.1
        show f.toNat ≤ K
        omega
    | (.look .., _), _, hgq | (.peek _, _), _, hgq => exact hgq.elim
    | (.read _, _), hq, _ | (.alloc _, _), hq, _ | (.hash _ _, _), hq, _ | (.table _ _, _), hq, _
    | (.block _ _, _), hq, _ | (.twistRd .., _), hq, _ | (.twistWr .., _), hq, _ =>
      exact ⟨⟨e5 _ hq, fun c hcr => nomatch hcr⟩, trivial⟩

/-- **One lane.** `hp` is the region's verification condition, in which a call is an execution of the book
with less fuel. -/
theorem RunsTo.lane1 {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {r : Nat} {name : String} {nc : Nat}
    {p : SemM (W .u64)} {a0 a1 : BitVec 64} {cs : List (BitVec 64)} {ret : BitVec 64} {Q : BitVec 64 → Prop}
    (hb : IsRegion b (SemM.regionC r name 1 nc p))
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 r) a0 a1 cs ret)
    (hp : cs.length = nc → ∀ (V : Nat → BitVec 64) (es : ESt), V 0 = a0 → V 1 = a1 →
      (∀ i < nc, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge (Enters b mem sponge K) V ⟨2 + nc⟩ true (3 + nc) es p (fun w _ _ => Q (V w.id))) : Q ret := by
  rw [← (regionC_id r name nc p).1] at h
  obtain ⟨hlen, fi, rs, _, e1, e3, hq⟩ := h.inv hb
  replace hlen : cs.length = nc := hlen.trans (regionC_id r name nc p).2
  have key := (SemM.evalSrcC_wp r name 1 nc p a0 a1 fi cs hlen rs
    (fun ret log => (∀ q ∈ log, EnvLogOk mem sponge (Enters b mem sponge K) q) → Q ret)
    (fun V es h0 h1 hcs _ => ⟨fun hl hg hgv hAg hSt hL =>
      (hp hlen V es h0 h1 hcs).hold hl hg hgv hAg hSt hL⟩) e3).2
  replace e1 : _ = ret := e1
  rw [← e1]
  exact key fun q h => (hq q h).1

/-- `lane1` at one bound. -/
theorem RunsTo.lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {r : Nat} {name : String} {nc : Nat}
    {p : SemM (W .u64)} {a0 a1 : BitVec 64} {cs : List (BitVec 64)} {ret : BitVec 64} {Q : BitVec 64 → Prop}
    (hb : IsRegion b (SemM.regionC r name 1 nc p))
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 r) a0 a1 cs ret)
    (hp : cs.length = nc → ∀ (V : Nat → BitVec 64) (es : ESt), V 0 = a0 → V 1 = a1 →
      (∀ i < nc, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge (Enters b mem sponge K) V ⟨2 + nc⟩ true (3 + nc) es p (fun w _ _ => Q (V w.id))) : Q ret :=
  (h.mono (Nat.le_succ K)).lane1 hb hp

/-- A call a lane makes. -/
theorem RunsTo.of_call {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {r a0 a1 fi ret fo : BitVec 64}
    {cs : List (BitVec 64)} (h : Enters b mem sponge K ⟨r, a0, a1, fi, ret, fo, 0#64, cs⟩) :
    RunsTo b mem sponge K r a0 a1 cs ret := ⟨h.1, fi, fo, h.2.1, h.2.2⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.bookSem_fuel
  PanZk.Zkvm.SbpfChipletSound.RunsTo.inv
  PanZk.Zkvm.SbpfChipletSound.RunsTo.lane1
