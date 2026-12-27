-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmMove

/-!
# What the words of the book stand for, and its contracts

A tick, a place and an order as words, the ticks on the heap (`Reads`), and what a run from each region says (`clmmContracts`).
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

/-! ## Words -/

/-- A number of two words. -/
def two (a b : Word) : Nat := a.toNat + 18446744073709551616 * b.toNat

def spotOf (x : Dg) : Spot := ⟨two x.a x.b, x.c.toNat, x.d.toNat⟩
def tickOf (x : Dg) : Tick := ⟨two x.a x.b, x.c.toInt⟩
def ticksOf (ks : List Dg) : List Tick := ks.map tickOf
def clmmOf (p s : Dg) (ks : List Dg) : ClmmPool := ⟨poolOf p, spotOf s, ticksOf ks⟩
def orderOf (k : Slip) : ClmmOrder := ⟨k.x.a.getLsbD 0, k.x.b.toNat, k.x.c.toNat, if k.two then some (two k.y.a k.y.b) else none⟩
/-- What an order was paid is the last word of its block. -/
def paidOf (k : Slip) : Nat := k.x.d.toNat

theorem two_inj {a b c d : Word} (h : two a b = two c d) : a = c ∧ b = d := by
  unfold two at h
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem val_two {V : Nat → Word} (a b : W .u64) : val V [a, b] = two (V a.id) (V b.id) := by
  simp only [val_cons, val_nil, two]; omega

/-! ## The ticks on the heap -/

/-- The records `ks` are on the heap from `p`. -/
def Reads (mem : Heap) : Word → List Dg → Prop
  | _, [] => True
  | p, k :: ks => recAt mem p = k ∧ Reads mem (p + 2#64) ks

theorem Reads.get {mem : Heap} : ∀ {ks : List Dg} {p : Word} {i : Nat}, Reads mem p ks → i < ks.length →
    recAt mem (p + w64 (2 * i)) = ks.getD i Dg.zero
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k :: ks, p, 0, h, _ => by
    rw [show p + w64 (2 * 0) = p from BitVec.add_zero p]; exact h.1
  | k :: ks, p, i + 1, h, l => by
    have := Reads.get h.2 (i := i) (by simpa using l)
    rw [show p + w64 (2 * (i + 1)) = p + 2#64 + w64 (2 * i) by
      rw [BitVec.add_assoc]; congr 1
      simp only [w64]; rw [show 2 * (i + 1) = 2 + 2 * i by omega, BitVec.ofNat_add]]
    exact this

/-- The `n` digest records stored on `mem` starting at `p`. -/
def readList (mem : Heap) : Word → Nat → List Dg
  | _, 0 => []
  | p, n + 1 => recAt mem p :: readList mem (p + 2#64) n

theorem readList_length (mem : Heap) : ∀ (p : Word) (n : Nat), (readList mem p n).length = n
  | _, 0 => rfl
  | p, n + 1 => by simp only [readList, List.length_cons, readList_length mem (p + 2#64) n]

theorem reads_readList (mem : Heap) : ∀ (p : Word) (n : Nat), Reads mem p (readList mem p n)
  | _, 0 => trivial
  | p, n + 1 => ⟨rfl, reads_readList mem (p + 2#64) n⟩

theorem readList_get (mem : Heap) (p : Word) {n i : Nat} (hi : i < n) :
    recAt mem (p + w64 (2 * i)) = (readList mem p n).getD i Dg.zero :=
  Reads.get (reads_readList mem p n) (by rw [readList_length]; exact hi)

theorem ticksOf_get (ks : List Dg) (i : Nat) (h : i < ks.length) : tickAt (ticksOf ks) i = tickOf (ks.getD i Dg.zero) := by
  simp only [tickAt, ticksOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

theorem ticksOf_length (ks : List Dg) : (ticksOf ks).length = ks.length := List.length_map ..

/-! ## Contracts -/

section
variable (H : Comp) (Q : Asked)

/-- A pool's commitment. -/
def commit (p s root : Dg) : Dg := H (H (H p s) root) clmmPoolTag
def CommitIn (p s root : Dg) : Prop := Q p s ∧ Q (H p s) root ∧ Q (H (H p s) root) clmmPoolTag

/-- What the last region returns: the pool's commitment, and the outputs. -/
def End (mem : Heap) (q sq root acc : Dg) (s0 s1 cnt ret : Word) : Prop :=
  CommitIn H Q q sq root ∧ recAt mem (mem ret).1 = commit H q sq root ∧
    (List.range 7).map (spineWord mem (mem ret).2) = cnt :: (q.a + q.c - s0) :: (q.b + q.d - s1) :: acc.words

/-- `n` ticks from `p` whose prices rise from `lo`, and their digest on from `acc`. -/
def Ticks (mem : Heap) (p n : Word) (lo : Nat) (acc : Dg) (ret : Word) : Prop :=
  ∃ ks : List Dg, ks.length = n.toNat ∧ Reads mem p ks ∧ Rise lo (ticksOf ks) ∧ ChainIn H Q acc ks ∧ recAt mem ret = chainFrom H acc ks

/-- The order whose record is at `op`. -/
def limitAt (mem : Heap) (op : Word) : Dg :=
  if ((recAt mem op).a >>> 1).getLsbD 0 then ⟨(mem (op + 2#64)).1, (mem (op + 2#64)).2, 0#64, 0#64⟩ else Dg.zero
def orderAt (mem : Heap) (op : Word) : ClmmOrder := orderOf ⟨recAt mem op, limitAt mem op⟩

/-- What of an order goes to the pool's curve. -/
def netOf (t : Terms) (o : ClmmOrder) : Nat := o.amount - (feeIn t o.sell).of o.amount

/-- What the order `o` comes to when it is at `cur` on its way, having put in `used` and being owed `gross`. -/
def resumed (t : Terms) (p : ClmmPool) (o : ClmmOrder) (cur : Spot) (used gross : Nat) : ClmmPool × Nat :=
  finish t p o (walk p.ticks o.sell o.limit (room p.ticks.length o.sell cur.tick) cur (netOf t o - used) gross)

theorem resumed_idle (t : Terms) (p : ClmmPool) (o : ClmmOrder) : resumed t p o p.spot 0 0 = fill t p o := by
  unfold resumed fill netOf; rw [Nat.sub_zero]

/-- A run of lanes from the order at `op`, on its way at `cur`. -/
def Orders (mem : Heap) (p sp cur t acc root : Dg) (used gross s0 s1 cnt op last ret : Word) : Prop :=
  ∀ ts : List Dg, Reads mem ticksAt ts → last.toNat + 1 = ts.length → ts.length < lim → (clmmOf p sp ts).Ok → (termsOf t).Ok →
    Placed (ticksOf ts) (spotOf cur) → used.toNat ≤ netOf (termsOf t) (orderAt mem op) → gross.toNat < lim →
    ∃ (k : Slip) (ks : List Slip) (q sq : Dg), k.Canon ∧ orderOf k = orderAt mem op ∧
      (resumed (termsOf t) (clmmOf p sp ts) (orderAt mem op) (spotOf cur) used.toNat gross.toNat).2 = paidOf k ∧
      (∀ ht : (termsOf t).Ok, (clmm (termsOf t) ht).Took orderOf paidOf
        (resumed (termsOf t) (clmmOf p sp ts) (orderAt mem op) (spotOf cur) used.toNat gross.toNat).1 ks (clmmOf q sq ts)) ∧
      ChainIn H Q acc (flat (k :: ks)) ∧ End H Q mem q sq root (chainFrom H acc (flat (k :: ks))) s0 s1 (cnt + w64 (k :: ks).length) ret

/-- **What a run says**: a pool under `pre`, orders that take it to another, and the outputs. -/
def Batch (mem : Heap) (pre t : Dg) (ret : Word) : Prop :=
  ∃ (p sp : Dg) (ts : List Dg) (ks : List Slip) (q sq : Dg), CommitIn H Q p sp (chain H ts) ∧ ChainIn H Q Dg.zero ts ∧
    commit H p sp (chain H ts) = pre ∧ (clmmOf p sp ts).Ok ∧ (termsOf t).Ok ∧ ks ≠ [] ∧
    (∀ ht : (termsOf t).Ok, (clmm (termsOf t) ht).Took orderOf paidOf (clmmOf p sp ts) ks (clmmOf q sq ts)) ∧ ChainIn H Q Dg.zero (flat ks) ∧
    End H Q mem q sq (chain H ts) (chain H (flat ks)) (p.a + p.c) (p.b + p.d) (w64 ks.length) ret

def clmmContracts : BookContracts clmmFissionBook
  | 0, mem, _, _, cs, ret => Batch H Q mem (dgAt cs 0) (dgAt cs 4) ret
  | 1, mem, p, n, cs, ret => Ticks H Q mem p n (two (cs.getD 0 0#64) (cs.getD 1 0#64)) (dgAt cs 2) ret
  | 2, mem, _, _, cs, ret => Orders H Q mem (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (dgAt cs 12) (dgAt cs 16) (dgAt cs 20) (cs.getD 24 0#64)
      (cs.getD 25 0#64) (cs.getD 26 0#64) (cs.getD 27 0#64) (cs.getD 28 0#64) (cs.getD 29 0#64) (cs.getD 30 0#64) ret
  | 3, mem, _, _, cs, ret => End H Q mem (dgAt cs 0) (dgAt cs 4) (dgAt cs 12) (dgAt cs 8) (cs.getD 16 0#64) (cs.getD 17 0#64) (cs.getD 18 0#64) ret
  | _, _, _, _, _, _ => True
end

/-! ## The parts of a lane that are the pool's own -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem pastM_bwp {zero one x0 x1 l0 l1 : W .u64} {sell limited : W .mask} {sb lb : Bool} (z : V zero.id = 0#64) (o : V one.id = 1#64)
    (es' : V sell.id = maskOf sb) (el : V limited.id = maskOf lb) (h0 : zero.id < n) (h1 : one.id < n) (h2 : x0.id < n) (h3 : x1.id < n)
    (h4 : l0.id < n) (h5 : l1.id < n) (h6 : sell.id < n) (h7 : limited.id < n) :
    SemBWP mem sponge CallOk V g true n es (pastM zero one sell limited x0 x1 l0 l1) (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
      V r.id = maskOf (past sb (if lb then some (two (V l0.id) (V l1.id)) else none) (two (V x0.id) (V x1.id)))) := by
  have bs : (V sell.id).getLsbD 0 = sb := by rw [es', maskOf_getLsbD_zero]
  have hx : Below [x0, x1] n := .cons h2 (.cons h3 .nil)
  have hl : Below [l0, l1] n := .cons h4 (.cons h5 .nil)
  unfold pastM
  refine (muxL_bwp [x0, x1] [l0, l1] h6 hx hl rfl).step ?_
  intro a _ _ _ ⟨_, ha, la, ea⟩
  have ea := muxL_val bs ea
  refine (muxL_bwp [l0, l1] [x0, x1] (by omega) (hl.mono (by omega)) (hx.mono (by omega)) rfl).step ?_
  intro b _ _ _ ⟨_, hb, lb', eb⟩
  have eb := muxL_val bs eb
  refine (ltL_bwp z o (by omega) (by omega) (ha.mono (by omega)) hb (by rw [la, lb']; rfl)).step ?_
  intro p _ _ _ ⟨_, _, ep⟩
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, _, _, er⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [er, ep, ea, eb, el, maskOf_and_val', val_two, val_two]
  congr 1
  cases sb <;> cases lb <;> simp [past]

theorem signed_sub {l t : Word} (h : l.toNat < lim) : ((l - t).toNat : Int) = (l.toNat : Int) - t.toInt ∨
    (¬ (0 < (l.toNat : Int) - t.toInt ∧ (l.toNat : Int) - t.toInt < (lim : Int)) ∧ ¬ (0 < (l - t).toNat ∧ (l - t).toNat < lim)) := by
  unfold lim at *
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  have := t.isLt
  split <;> omega

theorem signed_add {l t : Word} (h : l.toNat < lim) : ((l + t).toNat : Int) = (l.toNat : Int) + t.toInt ∨
    (¬ (0 < (l.toNat : Int) + t.toInt ∧ (l.toNat : Int) + t.toInt < (lim : Int)) ∧ ¬ (0 < (l + t).toNat ∧ (l + t).toNat < lim)) := by
  unfold lim at *
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add]
  have := t.isLt
  split <;> omega

theorem passM_bwp {zero one lim_ x0 x1 net up last : W .u64} {sell cross : W .mask} {cur : DW} {sb cb : Bool} {ts : List Tick}
    (o : V one.id = 1#64) (el : V lim_.id = 0x4000000000000000#64) (es' : V sell.id = maskOf sb) (ec : V cross.id = maskOf cb)
    (hc : cur.Lt n) (h1 : one.id < n) (h2 : lim_.id < n) (h3 : x0.id < n) (h4 : x1.id < n) (h5 : net.id < n) (h6 : up.id < n)
    (h7 : last.id < n) (h8 : sell.id < n) (h9 : cross.id < n) (pl : Placed ts (spotOf (cur.v V)))
    (eu : (V up.id).toNat = (V cur.d.id).toNat + 1) (ela : (V last.id).toNat + 1 = ts.length)
    (en : (V net.id).toInt = (tickAt ts (nextTick sb (V cur.d.id).toNat)).net) :
    SemBWP mem sponge CallOk V g true n es (passM zero one lim_ sell cross x0 x1 cur net up last) (fun r n' _ => n ≤ n' ∧
      (r.1.id < n' ∧ r.2.Lt n') ∧ V r.1.id = maskOf (goesOn ts sb (spotOf (cur.v V)) cb) ∧
      (goesOn ts sb (spotOf (cur.v V)) cb = true → spotOf (r.2.v V) = after ts sb (spotOf (cur.v V)) cb (two (V x0.id) (V x1.id)))) := by
  obtain ⟨_, _, _, _⟩ := hc
  unfold passM
  bstep down e1
  bstep top e2
  bstep notTop e3
  bstep can e4
  bstep ld e5
  bstep lu e6
  bstep lq e7
  bstep lq₁ e8
  bone (wp_ltW (by wlt) (by wlt)) with lq₂ e9
  bstep good₁ e10
  bstep good e11
  bstep stay e12
  bstep goes e13
  bstep tdown e14
  bstep tn e15
  bstep liq e16
  bstep tick e17
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by dlt⟩, ?_⟩
  obtain ⟨ht, _, _, l0, l1⟩ := pl
  have l1 : (V cur.c.id).toNat < lim := l1
  have ht : (V cur.d.id).toNat + 1 < ts.length := ht
  rw [es', maskOf_getLsbD_zero] at e4 e7 e15
  rw [ec, maskOf_getLsbD_zero] at e16 e17
  have inner : V can.id = maskOf (decide (0 < room ts.length sb (V cur.d.id).toNat)) := by
    rw [e4, e3, e2, e1, mask_not]
    cases sb
    · simp only [Bool.false_eq_true, ite_false, room]
      congr 1
      rw [← decide_not, decide_eq_decide, ← BitVec.toNat_inj, eu]; omega
    · simp only [ite_true, room]
      congr 1
      rw [decide_eq_decide, word_ne_zero]; omega
  have beh : behind ts sb (spotOf (cur.v V)) = if sb then ((V cur.c.id).toNat : Int) - (V net.id).toInt else ((V cur.c.id).toNat : Int) + (V net.id).toInt := by
    rw [en]; cases sb <;> rfl
  have two_ : ((V lq.id).toNat : Int) = behind ts sb (spotOf (cur.v V)) ∨
      (¬ (0 < behind ts sb (spotOf (cur.v V)) ∧ behind ts sb (spotOf (cur.v V)) < (lim : Int)) ∧ ¬ (0 < (V lq.id).toNat ∧ (V lq.id).toNat < lim)) := by
    rw [beh, e7, e5, e6]
    cases sb
    · exact signed_add l1
    · exact signed_sub l1
  have okl : V good.id = maskOf (decide (0 < room ts.length sb (V cur.d.id).toNat ∧ 0 < behind ts sb (spotOf (cur.v V)) ∧
      behind ts sb (spotOf (cur.v V)) < (lim : Int))) := by
    have ll : (0x4000000000000000#64 : Word).toNat = lim := rfl
    rw [e11, e10, e9, e8, inner, el, maskOf_and_val', maskOf_and_val', ll]
    congr 1
    rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide, word_ne_zero]
    omega
  have goes_ : V goes.id = maskOf (goesOn ts sb (spotOf (cur.v V)) cb) := by
    rw [e13, e12, okl, ec, mask_not, maskOf_or_val]; rfl
  refine ⟨goes_, fun gg => ?_⟩
  cases cb with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at e16 e17
    simp only [spotOf, DW.v, after, e16, e17, Bool.false_eq_true, ite_false]
  | true =>
    simp only [ite_true] at e16 e17
    simp only [goesOn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at gg
    have liq_ : (V lq.id).toNat = (behind ts sb (spotOf (cur.v V))).toNat := by omega
    show (⟨two (V x0.id) (V x1.id), (V liq.id).toNat, (V tick.id).toNat⟩ : Spot) = _
    rw [e16, e17, liq_, e15, e14, o]
    simp only [after, ite_true]
    congr 1
    cases sb
    · exact eu
    · have r0 : 0 < (V cur.d.id).toNat := gg.1
      exact sub_word (show (1#64 : Word).toNat ≤ (V cur.d.id).toNat from r0)
end

#assert_std_axioms Reads.get readList_length reads_readList readList_get pastM_bwp passM_bwp

end PanZk.Zkvm.ProofFission.Clmm
