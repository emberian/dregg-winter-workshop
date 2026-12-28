-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.WitnessedCall.ValueCommitGadgets
import PanZk.Zkvm.BoundSet
import PanZk.Zkvm.BoundStateTrace
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayRegistry

/-!
# Exact selection and forwarding by BoundSet

The checked run determines the whole ordered list and the child tuple.
Compare with the registered list before using any descriptor. A mismatch
returns the two concrete inputs to the equal commitments. The registered
child theorem uses the actual 36 selectors of the matching state descriptor.
-/

namespace PanZk.Zkvm.SolanaSquared.BoundSet

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (CheckedChild stated copyOutsM_bwp compression childStatement)
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentRun (Streams)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def Row.v (V : Nat → Word) (x : Row) : Slot :=
  ⟨x.shape.v V, x.args.v V, V x.region.id⟩

structure Row.Lt (x : Row) (n : Nat) : Prop where
  shape : x.shape.Lt n
  args : x.args.Lt n
  region : x.region.id < n

theorem Row.Lt.mono {x : Row} {n m : Nat} (h : x.Lt n) (l : n ≤ m) : x.Lt m :=
  ⟨h.shape.mono l, h.args.mono l, Nat.lt_of_lt_of_le h.region l⟩

/-- Least wire count containing this row, including both four-word inputs. -/
def Row.width (x : Row) : Nat :=
  let last := fun d : DW => max (max d.a.id d.b.id) (max d.c.id d.d.id)
  max (max (last x.shape) (last x.args)) x.region.id + 1

theorem Row.width_le {x : Row} {n : Nat} : x.width ≤ n ↔ x.Lt n := by
  simp only [width, Nat.succ_le_iff, Nat.max_lt]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩,i⟩ => ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,i⟩,
    fun ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,i⟩ => ⟨⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩,i⟩⟩

theorem Row.scan_inputs (wanted : Row) (z : W .u64) :
    wanted.Lt (max wanted.width (z.id + 1)) ∧ (blank z).Lt (max wanted.width (z.id + 1)) := by
  have hz := Nat.lt_of_succ_le (Nat.le_max_right wanted.width (z.id + 1))
  exact ⟨width_le.mp (Nat.le_max_left _ _), ⟨⟨hz,hz,hz,hz⟩,⟨hz,hz,hz,hz⟩,hz⟩⟩

def trailer (mem : Heap) (i : Nat) := recAt mem (BitVec.ofNat 64 (6 + 6*i))

def readSlot (mem : Heap) (i : Nat) : Slot :=
  ⟨recAt mem (BitVec.ofNat 64 (2 + 6*i)), recAt mem (BitVec.ofNat 64 (4 + 6*i)), (trailer mem i).a⟩

def slots (mem : Heap) (i : Nat) : Nat → List Slot
  | 0 => []
  | k+1 => readSlot mem i :: slots mem (i+1) k

theorem slots_length (mem : Heap) (i k : Nat) : (slots mem i k).length = k := by
  induction k generalizing i <;> simp_all [slots]

def Reserved (mem : Heap) (i : Nat) : Prop :=
  (trailer mem i).b = 0#64 ∧ (trailer mem i).c = 0#64 ∧ (trailer mem i).d = 0#64

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem equalM_bwp {x y : Row} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge C V g true n es (equalM x y) (fun w m _ =>
      n ≤ m ∧ w.id < m ∧ ((V w.id).getLsbD 0 = true ↔ x.v V = y.v V)) := by
  obtain ⟨_, _, _⟩ := hx
  obtain ⟨_, _, _⟩ := hy
  unfold equalM
  bfrag eqDM_bwp (by dlt) (by dlt) with a ha
  bfrag eqDM_bwp (by dlt) (by dlt) with b hb
  bstep c hc
  bstep ab hab
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro w _ _ _ ⟨_, hw, _, eq⟩
  refine ⟨by omega, hw, ?_⟩
  rw [eq, hab, hc, ha, hb]
  simp only [BitVec.getLsbD_and, maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq,
    Row.v, Slot.mk.injEq, and_assoc]

theorem rowsM_bwp {z : W .u64} (hz : z.id < n) (hzero : V z.id = 0#64) (i k : Nat) :
    SemBWP mem sponge C V g true n es (rowsM z i k) (fun rows m _ =>
      n ≤ m ∧ (∀ r ∈ rows, r.Lt m) ∧ rows.map (Row.v V) = slots mem i k ∧
        ∀ j, i ≤ j → j < i + k → Reserved mem j) := by
  induction k generalizing n es i with
  | zero =>
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simp, rfl, by intros; omega⟩
  | succ k ih =>
    unfold rowsM
    bstep a ha
    bfrag readD_bwp (by wlt) with shape hshape
    bstep b hb
    bfrag readD_bwp (by wlt) with args hargs
    bstep c hc
    refine (readD_bwp (by wlt)).step ?_
    intro e _ _ _ ⟨_, el, he⟩
    replace he := he rfl
    obtain ⟨ea, eb, ec, ed⟩ := el
    bstep bb bb0
    bstep cc cc0
    bstep dd dd0
    refine SemBWP.step (ih (by omega) (i+1)) ?_
    intro rest m _ _ ⟨_, hr, values, reserved⟩
    refine .pure fun _ _ _ => ⟨by omega, List.forall_mem_cons.mpr ⟨⟨by dlt, by dlt, by wlt⟩, hr⟩, ?_, ?_⟩
    · rw [ha] at hshape
      rw [hb] at hargs
      rw [hc] at he
      simp only [List.map_cons, values, slots, readSlot, trailer, Row.v, hshape, hargs]
      rw [← he]
      rfl
    · intro j low high
      by_cases eq : j = i
      · subst j
        rw [hc] at he
        unfold Reserved trailer
        rw [← he]
        exact ⟨bb0.trans hzero, cc0.trans hzero, dd0.trans hzero⟩
      · exact reserved j (by omega) (by omega)

theorem freshM_bwp {live : W .mask} {x : Row} (prev : List Row)
    (hl : live.id < n) (hx : x.Lt n) (hp : ∀ r ∈ prev, r.Lt n) :
    SemBWP mem sponge C V g true n es (freshM live x prev) (fun _ m _ =>
      n ≤ m ∧ ((V live.id).getLsbD 0 = true → x.v V ∉ prev.map (Row.v V))) := by
  induction prev generalizing n es with
  | nil => exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simp⟩
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.forall_mem_cons.mp hp
    unfold freshM
    bfrag equalM_bwp hx hy with a ha
    bstep bad hbad
    refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).step ?_
    intro _ _ _ _ ⟨_, _, stop⟩
    refine (ih (by omega) (hx.mono (by omega)) (fun r h => (ht r h).mono (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, notin⟩
    refine ⟨by omega, fun yes => ?_⟩
    rw [List.map_cons, List.mem_cons]
    rintro (eq | h)
    · have bad0 := stop rfl
      rw [hbad, BitVec.getLsbD_and, yes, ha.mpr eq] at bad0
      contradiction
    · exact notin yes h

/-- The prefix still to be checked is disjoint from earlier slots. The
remaining suffix consists exactly of the canonical padding row. -/
structure Scanned (k : Nat) (prev xs : List Slot) (wanted pad : Slot) (hit : Bool) : Prop where
  unique : (xs.take k).Nodup
  fresh : ∀ x ∈ xs.take k, x ∉ prev
  unused : xs.drop k = List.replicate (xs.length - k) pad
  found : hit = true ↔ wanted ∈ xs.take k

theorem Scanned.cons {i count : Nat} {prev xs : List Slot} {wanted pad x : Slot}
    {rest result : Bool}
    (empty : i < count ∨ x = pad)
    (absent : i < count → x ∉ prev)
    (tail : Scanned (count - (i+1)) (x :: prev) xs wanted pad rest)
    (hit : result = true ↔ (i < count ∧ wanted = x) ∨ rest = true) :
    Scanned (count - i) prev (x :: xs) wanted pad result := by
  obtain ⟨unique, fresh, unused, found⟩ := tail
  by_cases live : i < count
  · rw [show count - i = (count - (i+1)) + 1 by omega]
    refine ⟨List.nodup_cons.mpr ⟨fun hx => fresh x hx List.mem_cons_self, unique⟩, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absent live
      · exact fun h => fresh y hy (List.mem_cons_of_mem x h)
    · simpa only [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right] using unused
    · simp [hit, live, found]
  · have e := empty.resolve_left live
    rw [show count - (i+1) = 0 by omega] at unused found
    rw [show count - i = 0 by omega]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp only [List.drop_zero, List.length_cons, Nat.sub_zero, List.replicate_succ] at unused ⊢
      rw [e, ← unused]
    · simp [hit, live, found]

theorem scanM_bwp {count : W .u64} {wanted pad : Row} (i : Nat) (prev rows : List Row)
    (hc : count.id < n) (hw : wanted.Lt n) (hb : pad.Lt n)
    (hp : ∀ r ∈ prev, r.Lt n) (hr : ∀ r ∈ rows, r.Lt n) (limit : i + rows.length ≤ capacity) :
    SemBWP mem sponge C V g true n es (scanM count wanted pad i prev rows) (fun w m _ =>
      n ≤ m ∧ w.id < m ∧ Scanned ((V count.id).toNat - i)
        (prev.map (Row.v V)) (rows.map (Row.v V)) (wanted.v V) (pad.v V) ((V w.id).getLsbD 0)) := by
  induction rows generalizing n es i prev with
  | nil =>
    unfold scanM
    refine (SemBWP.of_semWP wp_falseW).weaken ?_
    intro w _ _ _ ⟨_, hw, _, hv⟩
    exact ⟨by omega, hw, by simp, by simp, by simp, by simp [hv]⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hr
    rw [List.length_cons] at limit
    unfold scanM
    bstep idx hi
    bstep live hl
    have small : i < 2^64 := by unfold capacity at limit; omega
    have on : (V live.id).getLsbD 0 = true ↔ i < (V count.id).toNat := by
      rw [hl, hi, maskOf_getLsbD_zero, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    bfrag equalM_bwp (hx.mono (by omega)) (hb.mono (by omega)) with empty he
    bstep good hg
    bstep ok hok
    refine (freshM_bwp prev (by wlt) (hx.mono (by omega)) (fun r h => (hp r h).mono (by omega))).step ?_
    intro _ _ _ _ ⟨_, fresh⟩
    bfrag equalM_bwp (hw.mono (by omega)) (hx.mono (by omega)) with hit hh
    bstep here hhere
    refine (ih (i+1) (x :: prev) (by omega) (hw.mono (by omega)) (hb.mono (by omega))
      (List.forall_mem_cons.mpr ⟨hx.mono (by omega), fun r h => (hp r h).mono (by omega)⟩)
      (fun r h => (hxs r h).mono (by omega)) (by omega)).step ?_
    intro rest _ _ _ ⟨_, _, tail⟩
    refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
    intro w _ _ _ ⟨_, hw', _, result⟩
    refine ⟨by omega, hw', ?_⟩
    rw [List.map_cons] at tail ⊢
    refine Scanned.cons ?_ (fun yes => fresh (on.mpr yes)) tail ?_
    · rwa [hg, BitVec.getLsbD_or, Bool.or_eq_true, on, he] at hok
    · rw [result, hhere, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.or_eq_true, Bool.and_eq_true, on, hh]

def observed (mem : Heap) (count : Word) := (slots mem 0 capacity).take count.toNat

structure Binding (H : Comp) (Q : Asked) (mem : Heap) (count : Word) (wanted : Slot) (key : Dg) : Prop where
  length : (observed mem count).length = count.toNat
  positive : 0 < count.toNat
  bounded : count.toNat ≤ capacity
  unique : (observed mem count).Nodup
  reserved : ∀ j < capacity, Reserved mem j
  canonical : slots mem 0 capacity = padded (observed mem count)
  member : wanted ∈ observed mem count
  pin : key = terms H (observed mem count)
  queries : ChainIn H Q ⟨tag, count, 0#64, 0#64⟩ ((slots mem 0 capacity).flatMap Slot.blocks)

private theorem blocks_lt {z : W .u64} {rows : List Row}
    (hz : z.id < n) (hr : ∀ r ∈ rows, r.Lt n) :
    ∀ d ∈ rows.flatMap (Row.blocks z), d.Lt n := by
  intro d hd
  obtain ⟨r, h, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨s,a,e⟩ := hr r h
  simp only [Row.blocks, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact s
  · exact a
  · exact ⟨e, hz, hz, hz⟩

private theorem blocks_v {z : W .u64} (hz : V z.id = 0#64) (rows : List Row) :
    (rows.flatMap (Row.blocks z)).map (DW.v V) = (rows.map (Row.v V)).flatMap Slot.blocks := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih]
    simp [Row.blocks, Slot.blocks, Row.v, DW.v, hz]

theorem bindM_bwp (hs : IsComp H Q sponge) {z count : W .u64} {wanted : Row}
    (hn : 10 ≤ n) (hz : z.id < n) (hzero : V z.id = 0#64) (hc : count.id < n) (hw : wanted.Lt n) :
    SemBWP mem sponge C V g true n es (bindM z count wanted) (fun _ m _ =>
      n ≤ m ∧ Binding H Q mem (V count.id) (wanted.v V) ((dwAt 6).v V)) := by
  unfold bindM
  bstep pos hpos
  bstep cap hcap
  bstep lim hlim
  rw [hzero] at hpos
  rw [hcap] at hlim
  change 0 < (V count.id).toNat at hpos
  change (V count.id).toNat < 9 at hlim
  have bound : (V count.id).toNat ≤ capacity := by unfold capacity; omega
  refine (rowsM_bwp (by wlt) hzero 0 capacity).step ?_
  intro rows _ _ _ ⟨_, hr, values, reserved⟩
  have len : rows.length = capacity := by rw [← List.length_map (f := Row.v V), values, slots_length]
  have ready : max wanted.width (z.id + 1) ≤ n :=
    Nat.max_le.mpr ⟨Row.width_le.mpr hw, Nat.succ_le_of_lt hz⟩
  obtain ⟨request, pad⟩ := Row.scan_inputs wanted z
  bfrag scanM_bwp 0 [] rows (by wlt) (request.mono (by omega))
    (pad.mono (by omega)) (by simp) hr (by omega) with found check
  bstep ok hok
  bstep t ht
  bfrag chainM_bwp hs _ (by dlt) (blocks_lt (by wlt) (fun r h => (hr r h).mono (by omega))) with key hk
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, he⟩
  have htag : DW.v V ⟨t,count,z,z⟩ = ⟨tag,V count.id,0#64,0#64⟩ := Dg.ext ht rfl hzero hzero
  have pad : (blank z).v V = padding := by simp [blank, Row.v, DW.v, hzero, padding, Dg.zero]
  rw [Nat.sub_zero, values, pad] at check
  rw [blocks_v hzero, values, htag] at hk
  have size : (observed mem (V count.id)).length = (V count.id).toNat := by
    unfold observed
    rw [List.length_take_of_le (by rw [slots_length]; exact bound)]
  have canonical : slots mem 0 capacity = padded (observed mem (V count.id)) := by
    have unused := check.unused
    rw [slots_length] at unused
    rw [padded, size, ← unused, observed, List.take_append_drop]
  refine ⟨by omega, size, hpos, bound, check.unique, fun j hj => reserved j (Nat.zero_le _) hj,
    canonical, check.found.mp hok, ?_, hk.2⟩
  rw [terms, size, BitVec.ofNat_toNat, ← canonical]
  exact (he rfl).symm.trans hk.1

/-- The verified header and the entire externally visible state transition. -/
structure Forwarded (st : Nat → Word) (x : Slot) (pre post : Dg) (outs : Nat → Word) : Prop where
  region : st 0 = x.region
  arg0 : st 1 = 0#64
  arg1 : st 2 = 0#64
  fuel : st 3 = 0x100000000#64
  ok : st 10 = 0#64
  inputs : dgS st instAt = x.args
  before : dgS st preAt = pre
  after : dgS st settledAt = post
  outputs : ∀ j < 17, st (outsAt + j) = outs j

def statement (mem : Heap) (i : Nat) := stated mem base (nameWords + i)
def actual (mem : Heap) : Slot :=
  ⟨dgS (stated mem base) 0, dgS (statement mem) instAt, statement mem 0⟩
def countWord (mem : Heap) := (recAt mem 0#64).b
def opened (mem : Heap) := observed mem (countWord mem)

structure Wrapped (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (pre key : Dg) (ret : Word) : Prop where
  header : recAt mem 0#64 = ⟨base, countWord mem, 0#64, 0#64⟩
  checked : CheckedChild C mem base
  binding : Binding H Q mem (countWord mem) (actual mem) key
  forwarded : Forwarded (statement mem) (actual mem) pre (recAt mem (mem ret).1) (spineWord mem (mem ret).2)

theorem entry_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge C V ⟨10⟩ true 11 es entry (fun w _ _ =>
      Wrapped H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V w.id)) := by
  unfold entry
  bstep zero hz
  bstep fuel hfuel
  refine (readD_bwp (by wlt)).step ?_
  intro hdr _ _ _ ⟨_, ⟨ha, hb, hc, hd⟩, hv⟩
  replace hv := hv rfl
  rw [hz] at hv
  bstep p hp
  bstep ck hck
  bstep c hc0
  bstep d hd0
  bfrag childM_bwp (by wlt) with guest hguest
  obtain ⟨ge, gl, gc, gv⟩ := hguest
  bfrag fourM_bwp (by omega) _ _ with shape hshape
  bfrag fourM_bwp (by omega) _ _ with args hargs
  bfrag wordM_bwp (by omega) _ with region hregion
  refine SemBWP.step (bindM_bwp hs (by omega) (by wlt) hz (by wlt) ⟨by dlt, by dlt, by wlt⟩) ?_
  intro _ _ _ _ ⟨_, pin⟩
  bfrag wordM_bwp (by omega) _ with wA0 hwA0
  bstep okA0 hokA0
  bfrag wordM_bwp (by omega) _ with wA1 hwA1
  bstep okA1 hokA1
  bfrag wordM_bwp (by omega) _ with wFuel hwFuel
  bstep okFuel hokFuel
  bfrag wordM_bwp (by omega) _ with status hst
  bstep ok hok
  bfrag fourM_bwp (by omega) _ _ with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epre⟩
  bfrag fourM_bwp (by omega) _ _ with post hpost
  bfrag allocD_bwp (by dlt) with root hroot
  bfrag copyOutsM_bwp _ _ (by omega) (by omega) with outs hout
  bstep ret er
  refine .pure fun _ _ _ => ?_

  have atBase := hck.trans hp
  have len : V hdr.b.id = countWord mem := congrArg Dg.b hv
  have head : recAt mem 0#64 = ⟨base, countWord mem, 0#64, 0#64⟩ :=
    hv.symm.trans (Dg.ext atBase len (hc0.trans hz) (hd0.trans hz))
  rw [atBase] at ge gl gc gv
  simp only [Row.v, hshape, hargs, hregion, gv, len] at pin
  rw [gv] at hwA0 hwA1 hwFuel hst hpre hpost
  simp only [gv, Nat.zero_add] at hout
  have pos (i : Nat) : dgS (statement mem) i = dgS (stated mem base) (nameWords + i) := by
    simp only [statement, dgS, Nat.add_assoc]
  refine ⟨head, ⟨ge, gl, gc⟩, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold actual
    rw [pos]
    exact pin
  · exact hwA0.symm.trans (hokA0.trans hz)
  · exact hwA1.symm.trans (hokA1.trans hz)
  · exact hwFuel.symm.trans (hokFuel.trans hfuel)
  · exact hst.symm.trans (hok.trans hz)
  · exact (pos _).trans (hpre.symm.trans (epre rfl))
  · dsimp only [W.fromConsPtr, W.fromHashPtr] at er ⊢
    rw [er]
    exact (pos _).trans (hpost.symm.trans hroot.symm)
  · dsimp only [W.fromConsPtr, W.fromHashPtr] at er ⊢
    rw [er]
    intro j hj
    rw [statement, ← Nat.add_assoc]
    exact (hout j hj).symm

theorem book_ids : book.srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots RvCfgWrap.entryId "bound_set" 1 8 entry
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 10 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- Move the book's checked log into the postcondition before instantiating the
entry program, keeping the compiler's operation list opaque during elaboration. -/
private theorem entry_wp {p : SemM (W .u64)} {post : Word → Prop}
    (h : SemBWP mem sponge C V ⟨10⟩ true 11 es p (fun w _ _ => post (V w.id))) :
    SemWP V ⟨10⟩ true 11 es p (fun w _ final =>
      (∀ qr ∈ final.log, EnvLogOk mem sponge C qr) → post (V w.id)) :=
  ⟨fun l g b a st log => h.hold l g b a st log⟩

/-- The accepted outer entry fixes the child header and terms and forwards both roots
and the entire output spine. The only subcall is checked by the installed verifier. -/
theorem book_sound (hs : IsComp H Q sponge) (s : SRec)
    (run : BookSem book mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    Wrapped H Q (BookSem book mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  have hentry := (has_of book 10 (by decide) book_ids 9
    (SemM.regionC RvCfgWrap.entryId "bound_set" 1 8 entry) rfl).unique
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have he := hentry src hsrc (hid.trans region)
    subst he
    obtain ⟨hc, _, _, _⟩ := semRegionC_no_slots RvCfgWrap.entryId "bound_set" 1 8 entry
    have hnc : (SemM.regionC RvCfgWrap.entryId "bound_set" 1 8 entry).ncarry = 8 := by rw [hc]
    rw [hnc] at hclen
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC RvCfgWrap.entryId "bound_set" 1 8 entry) s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem book mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c h => hcalls c ?_⟩
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, h⟩
    have key := (SemM.evalSrcC_wp RvCfgWrap.entryId "bound_set" 1 8 entry s.arg0 s.arg1 s.fuelIn s.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem book mem sponge) qr) →
        Wrapped H Q (BookSem book mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) ret)
      (fun V es₁ _ _ hvc _ => by
        apply entry_wp (post := Wrapped H Q (BookSem book mem sponge) mem
          (dgAt s.carry 0) (dgAt s.carry 4))
        have hd : ∀ j (_ : j + 3 < 8), DW.v V (dwAt (2 + j)) = dgAt s.carry j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        rw [← hd 0 (by decide), ← hd 4 (by decide)]
        exact entry_bwp hs)
      (hstatus.trans ok)).2 hlog
    rw [hret] at key
    exact key

private theorem compression_real :
    IsComp compression (fun a b => ∃ r : Dg, realSponge 12 0x1f (a.words ++ b.words ++ r.words))
      (realSponge 12 0x1f) := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length hr (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩

/-! ## The actual compression calls of the two openings -/

def inputs (H : Comp) (seed : Dg) : List Dg → List (Dg × Dg)
  | [] => []
  | a :: as => (seed, a) :: inputs H (H seed a) as

def ClashAt (H : Comp) (xs ys : List (Dg × Dg)) : Prop :=
  ∃ a b c d, (a,b) ∈ xs ∧ (c,d) ∈ ys ∧ (a,b) ≠ (c,d) ∧ H a b = H c d

/-- For equal-width encodings compare the last differing input pair.
The two actual chains suffice. No collision with an arbitrary digest is used. -/
theorem chain_agrees {x y : Dg} {xs ys : List Dg}
    (len : xs.length = ys.length) (e : chainFrom H x xs = chainFrom H y ys) :
    (x = y ∧ xs = ys) ∨ ClashAt H (inputs H x xs) (inputs H y ys) := by
  induction xs generalizing x y ys with
  | nil =>
    have hy : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    subst ys
    exact .inl ⟨e, rfl⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      rcases ih (x := H x a) (y := H y b) (ys := ys) (Nat.succ.inj len) e with
        ⟨heads, tails⟩ | ⟨u,v,w,z,left,right,diff,clash⟩
      · by_cases h : (x,a) = (y,b)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact .inl ⟨rfl, by rw [tails]⟩
        · exact .inr ⟨x,a,y,b,List.mem_cons_self,List.mem_cons_self,h,heads⟩
      · exact .inr ⟨u,v,w,z,List.mem_cons_of_mem _ left,List.mem_cons_of_mem _ right,diff,clash⟩

private theorem block_length (xs : List Slot) :
    (xs.flatMap Slot.blocks).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 3 + _ = _
    omega

private theorem decode_slots {xs ys : List Slot}
    (e : xs.flatMap Slot.blocks = ys.flatMap Slot.blocks) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons b ys => simp [Slot.blocks] at e
  | cons a xs ih =>
    cases ys with
    | nil => simp [Slot.blocks] at e
    | cons b ys =>
      cases a
      cases b
      simp only [List.flatMap_cons, Slot.blocks, List.cons_append, List.nil_append,
        List.cons.injEq, Dg.mk.injEq, and_true] at e
      obtain ⟨rfl,rfl,rfl,tail⟩ := e
      exact congrArg (List.cons _) (ih tail)

def calls (H : Comp) (xs : List Slot) :=
  inputs H ⟨tag, BitVec.ofNat 64 xs.length, 0#64, 0#64⟩ ((padded xs).flatMap Slot.blocks)

theorem terms_agree {xs ys : List Slot} (hx : xs.length ≤ capacity) (hy : ys.length ≤ capacity)
    (e : terms H xs = terms H ys) :
    xs = ys ∨ ClashAt H (calls H xs) (calls H ys) := by
  have len : ((padded xs).flatMap Slot.blocks).length = ((padded ys).flatMap Slot.blocks).length := by
    simp only [block_length, padded, List.length_append, List.length_replicate]
    omega
  rcases chain_agrees len e with ⟨header, body⟩ | clash
  · have count := congrArg (fun d : Dg => d.b.toNat) header
    simp only [BitVec.toNat_ofNat] at count
    unfold capacity at hx hy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at count
    have same := congrArg (List.take xs.length) (decode_slots body)
    unfold padded at same
    rw [List.take_left, count, List.take_left] at same
    exact .inl same
  · exact .inr clash

theorem register_iff {xs : List Slot} {key : Dg} :
    register H xs = some key ↔
      0 < xs.length ∧ xs.length ≤ capacity ∧ xs.Nodup ∧ terms H xs = key := by
  simp [register, and_assoc]

/-! ## Selection of a checked program -/

/-- A program can have its own book, entry, shape and arguments. The
descriptor checker also verifies the program digest and fixed header. -/
structure Program where
  vm : SemBook
  region : Nat
  descriptor : BoundStateTrace.Registered vm region
  args : Dg

def Program.slot (p : Program) : Slot :=
  ⟨Relay.descriptorName p.descriptor.D, p.args, BitVec.ofNat 64 p.region⟩

theorem Program.slot_eq (p : Program) :
    p.slot = ⟨p.descriptor.name, p.args, BitVec.ofNat 64 p.region⟩ := by
  rw [slot, Relay.descriptorName_eq]
  rfl

def program (vm : SemBook) (region : Nat) (D : List Word) (src : BoundStateTrace.Source)
    (args : Dg) : Option Program := do
  let d ← BoundStateTrace.register vm region D src
  return ⟨vm, region, d, args⟩

theorem program_sound {vm : SemBook} {region : Nat} {D : List Word}
    {src : BoundStateTrace.Source} {args : Dg} {p : Program}
    (h : program vm region D src args = some p) :
    p.vm = vm ∧ p.region = region ∧ p.descriptor.D = D ∧ p.descriptor.src = src ∧
    p.slot = ⟨dgAt (nameOf 12 D) 0, args, BitVec.ofNat 64 region⟩ ∧
    describes D p.descriptor.child = true ∧ p.descriptor.child.stated.length = 36 := by
  unfold program at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨id, source, name, hd', _⟩ := BoundStateTrace.register_sound hd
  rw [Program.slot_eq]
  exact ⟨rfl, rfl, id, source, congrArg (fun x => Slot.mk x args (BitVec.ofNat 64 region)) name,
    hd', d.size⟩

def select (ps : List Program) (x : Slot) := ps.find? fun p => decide (p.slot = x)

private theorem selected_eq {ps : List Program} {x : Slot} {p : Program}
    (unique : (ps.map Program.slot).Nodup) (hp : p ∈ ps) (he : p.slot = x) :
    select ps x = some p := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hp with rfl | later
    · simp [select, he]
    · have ne : q.slot ≠ x := fun eq => fresh (List.mem_map.mpr ⟨p,later,he.trans eq.symm⟩)
      simpa [select, ne] using ih rest later

theorem select_unique {ps : List Program} {x : Slot}
    (unique : (ps.map Program.slot).Nodup) (member : x ∈ ps.map Program.slot) :
    ∃ p, select ps x = some p ∧ p ∈ ps ∧ x = p.slot ∧
      ∀ q ∈ ps, q.slot = x → q = p := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp member
  have found := selected_eq unique hp he
  exact ⟨p, found, hp, he.symm, fun q hq eq => Option.some.inj ((selected_eq unique hq eq).symm.trans found)⟩

def TermsCollision (mem : Heap) (ps : List Program) : Prop :=
  let xs := ps.map Program.slot
  opened mem ≠ xs ∧ terms compression (opened mem) = terms compression xs ∧
    ClashAt compression (calls compression (opened mem)) (calls compression xs)

def NameCollision (mem : Heap) (p : Program) : Prop :=
  readBy mem base.toNat ≠ p.descriptor.D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 p.descriptor.D

/-- Every one of the selected 36 words is from the absorbed proof stream.
All 17 outputs are tied to the published spine, including operation word 0. -/
def Verified (mem : Heap) (s : SRec) (p : Program) : Prop :=
  ∃ S : Streams, IsProof p.descriptor.child S ∧
    (∀ i < 36, childStatement p.descriptor.child S i = statement mem i) ∧
    Forwarded (childStatement p.descriptor.child S) p.slot (dgAt s.carry 0)
      (recAt mem (mem s.ret).1) (spineWord mem (mem s.ret).2)

private theorem transfer {s : SRec} {p : Program}
    (checked : CheckedChild (BookSem book mem (realSponge 12 0x1f)) mem base)
    (same : actual mem = p.slot)
    (f : Forwarded (statement mem) (actual mem) (dgAt s.carry 0)
      (recAt mem (mem s.ret).1) (spineWord mem (mem s.ret).2)) :
    NameCollision mem p ∨ Verified mem s p := by
  have name : dgS (stated mem base) 0 = p.descriptor.name :=
    congrArg Slot.shape (same.trans p.slot_eq)
  rw [same] at f
  rcases called_proof installed checked.even checked.low checked.run (D := p.descriptor.D)
      name p.descriptor.child p.descriptor.desc with collision | ⟨S, proof, selected⟩
  · exact .inl collision
  refine .inr ⟨S, proof, ?_⟩
  have word (i : Nat) (hi : i < 36) :
      childStatement p.descriptor.child S i = statement mem i := by
    have lt : i < p.descriptor.child.stated.length := by rw [p.descriptor.size]; exact hi
    have at_i := List.getElem?_eq_getElem lt
    unfold childStatement
    rw [List.getD_eq_getElem?_getD, at_i]
    exact (selected i _ at_i).symm
  have four (i : Nat) (hi : i + 3 < 36) :
      dgS (childStatement p.descriptor.child S) i = dgS (statement mem) i :=
    Dg.ext (word i (by omega)) (word (i + 1) (by omega)) (word (i + 2) (by omega)) (word (i + 3) hi)
  refine ⟨word, ?_⟩
  exact ⟨(word 0 (by decide)).trans f.region, (word 1 (by decide)).trans f.arg0,
    (word 2 (by decide)).trans f.arg1, (word 3 (by decide)).trans f.fuel,
    (word 10 (by decide)).trans f.ok, (four instAt (by decide)).trans f.inputs,
    (four preAt (by decide)).trans f.before, (four settledAt (by decide)).trans f.after,
    fun j hj => (word _ (by unfold outsAt; omega)).trans (f.outputs j hj)⟩

/-- The selected program is a function of the actual checked tuple. No
witness chooses which registered descriptor to use in the collision case. -/
theorem registered_child {s : SRec} (ps : List Program)
    (run : BookSem book mem (realSponge 12 0x1f) s)
    (region : s.region = 9#64) (ok : s.status = 0#64)
    (pin : register compression (ps.map Program.slot) = some (dgAt s.carry 4)) :
    TermsCollision mem ps ∨
      (opened mem = ps.map Program.slot ∧
        match select ps (actual mem) with
        | none => False
        | some p => p ∈ ps ∧ actual mem = p.slot ∧
          (∀ q ∈ ps, q.slot = actual mem → q = p) ∧ (NameCollision mem p ∨ Verified mem s p)) := by
  have w := book_sound compression_real s run region ok
  obtain ⟨_, bound, unique, key⟩ := register_iff.mp pin
  have equality : terms compression (opened mem) = terms compression (ps.map Program.slot) :=
    w.binding.pin.symm.trans key.symm
  by_cases eq : opened mem = ps.map Program.slot
  · have member : actual mem ∈ opened mem := w.binding.member
    rw [eq] at member
    obtain ⟨p, found, belongs, same, only⟩ := select_unique unique member
    refine .inr ⟨eq, ?_⟩
    rw [found]
    exact ⟨belongs, same, only, transfer w.checked same w.forwarded⟩
  · have len : (opened mem).length ≤ capacity := by
      rw [opened, w.binding.length]
      exact w.binding.bounded
    exact .inl ⟨eq, equality, (terms_agree len bound equality).resolve_left eq⟩

open PanZk.WitnessedCall.Text (lanesOf ksOf) in
/-- Materialize the 25 lanes once per round for executable registration.
The VM hash is specified as a function of the lane number. -/
def compress (a b : Dg) : Dg :=
  let init := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0#64
  let state := Dsig.Emit.keccakP12 (ksOf ((List.range 25).map init))
  dgAt ((List.range 4).map (lanesOf state)) 0

open PanZk.WitnessedCall.Text (lanesOf ksOf lanesOf_ksOf perm_lane) in
theorem compress_eq : compress = compression := by
  funext a b
  let init := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0#64
  let w := (List.range 25).map init
  have agree (j : Nat) (hj : j < 25) : init j = lanesOf (ksOf w) j := by
    rw [lanesOf_ksOf w j hj]
    simp [w, List.getD_eq_getElem?_getD, hj]
  have out : SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words) =
      (List.range 4).map (lanesOf (Dsig.Emit.keccakP12 (ksOf w))) := by
    apply List.map_congr_left
    intro i hi
    exact perm_lane init _ agree i (Nat.lt_trans (List.mem_range.mp hi) (by decide))
  exact congrArg (fun ws => dgAt ws 0) out.symm

/-! ## Linked replay -/

open PanZk.Zkvm.SemVmLinks (Trace heapOf)
open PanZk.Zkvm.SemVmField192 (over192)
open BoundStateTrace (Registered Compatible realize replay replay_of_selected checkSelected record)

theorem outer_compatible : Compatible book := by
  refine BoundStateTrace.compatible_of [SemM.regionC RvCfgWrap.entryId "bound_set" 1 8 entry] rfl ?_ ?_
  · obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots RvCfgWrap.entryId "bound_set" 1 8 entry
    rw [eq]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    refine List.all_eq_true.mpr fun op h => ?_
    have no := ops op h
    cases op <;> first | rfl | simp [SOp.noField] at no
  · obtain ⟨eq, _, _, _⟩ := semRegionC_no_slots RvCfgWrap.entryId "bound_set" 1 8 entry
    rw [eq]
    simp

/-- The witness supplies the selected child's trace. Recover the program
from the checked statement, then check the trace against that program. -/
def checkTrace (ps : List Program) (mem : Heap) (t : Trace) : Bool :=
  match select ps (actual mem) with
  | none => false
  | some p =>
    (p.vm.srcs.all fun s => over192 (SemReg.compile s) && decide (1 ≤ s.cost ∧ s.cost < 2^64)) &&
      checkSelected p.vm p.region (statement mem) t

structure Transition (p : Program) (st : Nat → Word) (m : Heap) (r : SRec) : Prop where
  run : BookSem p.vm m (realSponge 12 0x1f) r
  region : r.region = BitVec.ofNat 64 p.region
  ok : r.status = 0#64
  args : dgAt r.carry 4 = p.args
  pre : dgAt r.carry 0 = dgS st preAt
  post : recAt m (m r.ret).1 = dgS st settledAt
  outputs : ∀ j < 17, spineWord m (m r.ret).2 j = st (outsAt + j)

/-- Start at the outer proof. Both traces are checked. Neither the selected
program nor a proof or execution of that program is an input. -/
theorem checked_child {outer : Registered book 9} {S : Streams} {parent t : Trace}
    (ps : List Program)
    (proof : IsProof outer.child S) (check : replay outer S parent = true)
    (pin : register compress (ps.map Program.slot) = some (dgS (childStatement outer.child S) instAt))
    (child : checkTrace ps (heapOf parent.arena) t = true) :
    let m := heapOf parent.arena
    TermsCollision m ps ∨
      (opened m = ps.map Program.slot ∧
        match select ps (actual m) with
        | none => False
        | some p => p ∈ ps ∧ actual m = p.slot ∧ (∀ q ∈ ps, q.slot = actual m → q = p) ∧
          (NameCollision m p ∨
            (∃ U, IsProof p.descriptor.child U ∧ replay p.descriptor U t = true ∧
              Transition p (childStatement outer.child S) (heapOf t.arena) (record t)))) := by
  intro m
  have parentRun := realize outer_compatible proof check
  rw [← parentRun.args, compress_eq] at pin
  rcases registered_child ps parentRun.run parentRun.region parentRun.ok pin with collision | ⟨eq,res⟩
  · exact .inl collision
  refine .inr ⟨eq, ?_⟩
  unfold checkTrace at child
  dsimp only [m]
  cases pick : select ps (actual (heapOf parent.arena)) with
  | none => rw [pick] at child; contradiction
  | some p =>
    rw [pick] at child res
    obtain ⟨belongs, same, only, accepted⟩ := res
    refine ⟨belongs, same, only, ?_⟩
    rcases accepted with bad | ⟨U, hU, selected, forwarded⟩
    · exact .inl bad
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at child
    have compat : Compatible p.vm := ⟨fun s h => (child.1 s h).1, fun s h => (child.1 s h).2⟩
    have linked := replay_of_selected (d := p.descriptor) hU selected child.2
    have inner := realize compat hU linked
    exact .inr ⟨U, hU, linked, inner.run, inner.region, inner.ok, inner.args.trans forwarded.inputs,
      inner.pre.trans (forwarded.before.trans parentRun.pre),
      inner.post.trans (forwarded.after.trans parentRun.post),
      fun j hj => (inner.outs j hj).trans ((forwarded.outputs j hj).trans (parentRun.outs j hj))⟩

/-! ## Refusal controls on the actual machine -/

#tooth reject_count : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    ((countWord mem).toNat = 0 ∨ capacity < (countWord mem).toNat) →
    ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok bad run
  have w := (book_sound compression_real s run region ok).binding
  exact bad.elim (Nat.ne_of_gt w.positive) (Nat.not_lt_of_ge w.bounded)

#tooth reject_duplicate : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    ¬ (opened mem).Nodup → ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok repeated run
  exact repeated (book_sound compression_real s run region ok).binding.unique

#tooth reject_padding : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    slots mem 0 capacity ≠ padded (opened mem) → ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok nonzero run
  exact nonzero (book_sound compression_real s run region ok).binding.canonical

#tooth reject_reserved : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 → ∀ i < capacity,
    ¬ Reserved mem i → ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok i hi bad run
  exact bad ((book_sound compression_real s run region ok).binding.reserved i hi)

/-- Separate presence of a name, entry and argument does not suffice. -/
#tooth reject_crossed : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 →
    (∀ x ∈ opened mem, x.shape = (actual mem).shape → x.region = (actual mem).region →
      x.args ≠ (actual mem).args) → ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok bad run
  exact bad _ (book_sound compression_real s run region ok).binding.member rfl rfl rfl

#tooth reject_output : ∀ {s : SRec}, s.region = 9#64 → s.status = 0#64 → ∀ j < 17,
    statement mem (outsAt + j) ≠ spineWord mem (mem s.ret).2 j →
    ¬ BookSem book mem (realSponge 12 0x1f) s := by
  intro s region ok j hj bad run
  exact bad ((book_sound compression_real s run region ok).forwarded.outputs j hj)

end

/-! A mixed-entry registration. Even a zero-valued live slot changes the
commitment when it extends the active prefix into the padding. -/
private def first : Slot := ⟨⟨1,2,3,4⟩,⟨5,6,7,8⟩,0⟩
private def second : Slot := ⟨⟨9,10,11,12⟩,⟨13,14,15,16⟩,9⟩

#guard register compress [first, second] ==
  some ⟨11366720907524130218, 2215939152388453291, 16840762570397027442, 6172945332430257161⟩
#guard (register compress ((List.range 8).map fun i => { first with region := BitVec.ofNat 64 i })).isSome
#guard (register compress ((List.range 9).map fun i => { first with region := BitVec.ofNat 64 i })).isNone
#guard (register compress []).isNone
#guard (register compress [first, second, first]).isNone
#guard terms compress [first] != terms compress [first, padding]
#guard terms compress [first, second] != terms compress [second, first]
#guard terms compress [first, second] != terms compress [first, {second with region := 0}]
#guard terms compress [first, second] != terms compress [first, {second with args := first.args}]
#guard terms compress [first, second] != terms compress [first, {second with shape := first.shape}]

#assert_std_axioms Row.width_le Row.scan_inputs equalM_bwp rowsM_bwp freshM_bwp scanM_bwp bindM_bwp entry_bwp installed
  book_sound chain_agrees terms_agree register_iff Program.slot_eq program_sound select_unique registered_child
  compress_eq outer_compatible checked_child reject_count reject_duplicate reject_padding reject_reserved
  reject_crossed reject_output

end PanZk.Zkvm.SolanaSquared.BoundSet
