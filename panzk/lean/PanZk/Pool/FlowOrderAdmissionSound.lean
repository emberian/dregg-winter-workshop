-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowOrderAdmissionCompact
import PanZk.Pool.FlowOrderNoise

/-! # Soundness of the compact flow admission rows

Each prime has a single 300-bit running sum. The three coordinates are exact
integers below 2^100, even at the largest allowed lot quantity. The proof uses
the existing canonical wire equivalence to turn row agreement into encryption.
-/

namespace PanZk.Pool.FlowOrderAdmission.Compact

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabSum
open PanZk.Pool.SwapClear (Word)
open PanZk.Pool.FlowKeeperSettle PanZk.Pool.FlowOrderCombine PanZk.Pool.FlowCurve
open Dsig.Spine.PrimeField Dsig.Piop.Twist

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

def Sat (w : Nat → Word) (rs : List SumRow) := ∀ r ∈ rs, r.Sat 320 w

theorem split_sat (w : Nat → Word) (rs ss : List SumRow) :
    Sat w (rs ++ ss) ↔ Sat w rs ∧ Sat w ss := by simp only [Sat, List.forall_mem_append]

theorem append_val (w : Nat → Word) (xs ys : List LinTerm) :
    linsVal w (xs ++ ys) = linsVal w xs + linsVal w ys := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem one_val {w : Nat → Word} {one : WWord} (h : (one.val w).toNat = 1) :
    (bit one).val w = 1 := by
  change (w one.idx).toNat = 1 at h
  simp [bit, BitRun.val, h]

theorem pins_sound (w : Nat → Word) :
    ∀ (xs : List WWord) (ys : List Word), xs.length = ys.length →
      SlabSound w (pins xs ys) (fun _ => vals w xs = ys)
  | [], [], _ => SlabSound.pure w _ rfl
  | x :: xs, y :: ys, len => by
    unfold pins
    apply (assertEqConstW_sound w x y).step; intro _ e
    exact (pins_sound w xs ys (Nat.succ.inj len)).weaken fun _ ok => by
      change x.val w :: vals w xs = _
      rw [e, ok]

theorem pinned_sound {w : Nat → Word} {f : Ports → List Word} {P : Ports → Prop}
    (spec : SlabSoundPub w portsM f P) {params : List Word} (len : params.length = 16) :
    SlabSoundPub w (pinned params) f (fun p => P p ∧ vals w (fixed p) = params) where
  pub_map s := by
    simp only [pinned, SlabM.run_bind, SlabM.run_pure, pins_pub]
    exact spec.pub_map s
  sound := by
    unfold pinned
    apply spec.sound.step; intro p h
    apply (pins_sound w (fixed p) params (by simp [fixed, WVec.len_eq, len])).step; intro _ eq
    exact SlabSound.pure w _ ⟨h,eq⟩

theorem chunks_sound {w : Nat → Word} {one : WWord} (h : (one.val w).toNat = 1) (last : List ProdTerm) :
    ∀ (ss : List (WVec 5)) (prev ts : List LinTerm), Sat w (chunks one last ss prev ts) →
      prodsVal w last % order 320 = (linsVal w prev + linsVal w ts) % order 320
  | [], prev, ts, hs => by rw [← append_val]; exact hs _ List.mem_cons_self
  | s :: ss, prev, ts, hs => by
    let r : BitRun := ⟨s.indices, 300⟩
    have z : r.val w % order 320 =
        (linsVal w prev + linsVal w (ts.take 960)) % order 320 := by
      rw [← append_val]
      simpa only [SumRow.Sat, prodsVal, one_val h, Nat.mul_one, Nat.one_mul, Nat.add_zero]
        using hs _ List.mem_cons_self
    have rest := chunks_sound h last ss [⟨1,r⟩] (ts.drop 960) fun y hy => hs y (List.mem_cons_of_mem _ hy)
    rw [rest, linsVal_cons, linsVal_nil, Nat.add_zero, Nat.one_mul, Nat.add_mod, z, ← Nat.add_mod, Nat.add_assoc,
      ← append_val, List.take_append_drop]

theorem terms_val (w : Nat → Word) (n : Nat) :
    ∀ (xs : List WWord) (f : Nat → Nat), (∀ x ∈ read w xs, x < 2^n) →
      linsVal w (terms n xs f) = weigh (read w xs) f
  | [], _, _ => rfl
  | x :: xs, f, h => by
    have sm : (w x.idx).toNat < 2^n := h _ List.mem_cons_self
    rw [terms, linsVal_cons, terms_val w n xs _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    change _ + _ = (w x.idx).toNat * f 0 + weigh (read w xs) _
    simp [BitRun.val, Nat.mod_eq_of_lt sm, Nat.mul_comm]

def Short (p : Ports) (w : Nat → Word) := read w p.r ++ read w p.u ++ read w p.v

structure Valid (p : Ports) (w : Nat → Word) (o : Order) : Prop where
  one : (p.one.val w).toNat = 1
  rlen : (read w p.r).length = 6400
  ulen : (read w p.u).length = 6400
  vlen : (read w p.v).length = 256
  r : Within 4 12 (read w p.r)
  u : Within 32764 98308 (read w p.u)
  v : Within 131068 393220 (read w p.v)
  lots : ∀ x ∈ read w p.lots, x ≤ o.qty.toNat
  step : ∀ f, weigh (read w p.lots) f = f (place o) * o.qty.toNat

theorem weights_val {p : Ports} {w : Nat → Word} {o : Order} (h : Valid p w o) (qty : o.qty.toNat ≤ 2^30)
    (f g : Nat → Nat) :
    linsVal w (weights p f g) = weigh (Short p w) f + g (place o) * o.qty.toNat := by
  unfold weights Short
  rw [append_val, append_val, append_val, terms_val w 4 _ _ (fun x hx => by have := h.r x hx; omega),
    terms_val w 17 _ _ (fun x hx => by have := h.u x hx; omega),
    terms_val w 19 _ _ (fun x hx => by have := h.v x hx; omega),
    terms_val w 31 _ _ (fun x hx => by have := h.lots x hx; omega),
    h.step, weigh_append, weigh_append, List.length_append, h.rlen, h.ulen]

theorem weigh_bound (q : Nat) (hq : 0 < q) (xs : List Nat) (f : Nat → Nat) (bound : ∀ x ∈ xs, x ≤ 2^19) :
    weigh xs (fun i => f i % q) ≤ xs.length * (2^19 * q) := by
  induction xs generalizing f with
  | nil => simp [weigh]
  | cons x xs ih =>
    rw [weigh, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (Nat.mul_le_mul (bound x List.mem_cons_self) (Nat.le_of_lt (Nat.mod_lt _ hq))) (ih (fun i => f (i+1)) fun y hy => bound y (List.mem_cons_of_mem _ hy))

def value (q : Nat) (o : Order) (xs : List Nat) (r : Row) :=
  weigh xs (fun i => r.coef i % q) + (r.lot (place o) % q) * o.qty.toNat

theorem weigh_pack (xs : List Nat) (a b c : Nat → Nat) :
    weigh xs (fun i => pack (a i) (b i) (c i)) = pack (weigh xs a) (weigh xs b) (weigh xs c) := by
  induction xs generalizing a b c with
  | nil => simp [weigh, pack]
  | cons x xs ih =>
    rw [weigh, ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i => c (i+1))]
    simp only [weigh, pack, Nat.mul_add, Nat.mul_left_comm x]
    omega

theorem pack_inj {a b c x y z : Nat}
    (ha : a < 2^100) (hb : b < 2^100) (hc : c < 2^100)
    (hx : x < 2^100) (hy : y < 2^100) (hz : z < 2^100)
    (eq : pack a b c % order 320 = pack x y z % order 320) :
    a = x ∧ b = y ∧ c = z := by
  unfold pack order at eq
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at eq
  have e : a = x := by omega
  subst e
  have f : b = y := by omega
  subst f
  exact ⟨rfl,rfl,by omega⟩

theorem value_bound {p : Ports} {w : Nat → Word} {o : Order} (h : Valid p w o)
    (qty : o.qty.toNat ≤ 2^30) {q : Nat} (hp : 0 < q) (hq : q < 2^61) (r : Row) :
    value q o (Short p w) r < 2^100 := by
  have bound : ∀ x ∈ Short p w, x ≤ 2^19 := by
    intro x hx
    simp only [Short, List.mem_append] at hx
    rcases hx with (e | e) | e
    · have := h.r x e; omega
    · have := h.u x e; omega
    · have := h.v x e; omega
  have b := weigh_bound q hp _ r.coef bound
  have len : (Short p w).length = 13056 := by simp [Short,h.rlen,h.ulen,h.vlen]
  rw [len] at b
  have lot := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_trans (Nat.mod_lt (r.lot (place o)) hp) hq)) qty
  unfold value
  omega

theorem holds_of_value {o : Order} {xs : List Nat} {q : Nat} {r : Row} {k : Nat}
    (h : r.side % q + q*k = value q o xs r) : r.Holds q xs (place o) o.qty.toNat := by
  have a := FlowOrderDraw.weigh_congr (q := q) xs (fun i => r.coef i % q) r.coef fun i _ => Nat.mod_mod _ _
  have e : value q o xs r % q = r.left xs (place o) o.qty.toNat % q := by
    unfold value Row.left
    rw [Nat.add_mod, Nat.mul_mod, a, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  unfold Row.Holds
  rw [← e, ← h, Nat.add_mul_mod_self_left, Nat.mod_mod]

def Passed (q : Nat) (t : Triple) (xs : List Nat) (o : Order) : Prop :=
  t.a.Holds q xs (place o) o.qty.toNat ∧ t.b.Holds q xs (place o) o.qty.toNat ∧
  t.c.Holds q xs (place o) o.qty.toNat

theorem triple_sound {p : Ports} {w : Nat → Word} {o : Order} (h : Valid p w o)
    (qty : o.qty.toNat ≤ 2^30) {q : Nat} (hp : 0 < q) (hq : q < 2^61) (aux : Aux) (t : Triple)
    (hs : Sat w (tripleRows p aux q t)) : Passed q t (Short p w) o := by
  let k := fun (x : WWord) => (BitRun.mk [x.idx] 35).val w
  have sm (x : WWord) (r : Row) : r.side % q + q * k x < 2^100 := by
    have l : k x < 2^35 := BitRun.val_lt _ _
    have b := Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt l)
    have := Nat.mod_lt r.side hp
    omega
  have hn := chunks_sound h.one _ _ _ _ hs
  rw [linsVal_nil, Nat.zero_add, weights_val h qty, weigh_pack] at hn
  have eq : pack (t.a.side % q + q*k aux.a) (t.b.side % q + q*k aux.b) (t.c.side % q + q*k aux.c) % order 320 =
      pack (value q o (Short p w) t.a) (value q o (Short p w) t.b) (value q o (Short p w) t.c) % order 320 := by
    simp only [value, pack, k, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, prodsVal, constant, times,
      one_val h.one, Nat.mul_one, Nat.add_zero] at hn ⊢
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
  obtain ⟨a,b,c⟩ := pack_inj (sm _ _) (sm _ _) (sm _ _) (value_bound h qty hp hq _)
    (value_bound h qty hp hq _) (value_bound h qty hp hq _) eq
  exact ⟨holds_of_value a, holds_of_value b, holds_of_value c⟩

def pubs (cm fee digest : List Word) := cm ++ fee ++ digest

theorem ports_sound (w : Nat → Word) (n : Nat) (cr cu cv : List Cut)
    (er : cr.length = 6400) (eu : cu.length = 6400) (ev : cv.length = 256) :
    SlabSoundPub w (portsOf n cr cu cv) (fun p => pubs (p.p.cm.vals w) (p.p.feeCm.vals w) (p.p.digest.vals w))
      (fun p => ∃ o bs, AdmittedOf (cr ++ cu ++ cv) n (p.p.market w) (p.p.ladder w) (p.p.cm.vals w) (p.p.feeCm.vals w)
        (p.p.digest.vals w) [] o bs ∧ Valid p w o ∧ Short p w = nats ((cr ++ cu ++ cv).map (Cut.of bs.flatten))) where
  pub_map s := by
    simp [portsOf, allocPubVec, pubs, List.append_assoc, chainM_pub, allocBlocks_pub]
  sound := by
    unfold portsOf
    apply (allocPubVec_sound w 4).step; intro cm _
    apply (allocPubVec_sound w 4).step; intro fee _
    apply (allocPubVec_sound w 4).step; intro dg _
    apply (allocPrivVec_sound w 4).step; intro venue _
    apply (allocPrivVec_sound w 4).step; intro money _
    apply (allocPrivVec_sound w 4).step; intro goods _
    apply (allocPrivWord_sound w).step; intro base _
    apply (allocPrivWord_sound w).step; intro step _
    apply (allocPrivWord_sound w).step; intro size _
    apply (allocPrivWord_sound w).step; intro most _
    apply (litW_sound w 1 (by decide)).step; intro one h1
    apply (orderM_sound w _).step; intro x ⟨o,gs,ok⟩
    apply (allocBlocks_sound w n).step; intro bs hb
    apply (chainM_sound w bs x.none4).step; intro d hd
    apply (assertEqVec_sound w _ d).step; intro _ he
    apply (segmentM_sound w _ x.zero ok.zero _ 4 12 (by decide) (by decide)).step; intro r ⟨hr,br⟩
    apply (segmentM_sound w _ x.zero ok.zero _ 32764 98308 (by decide) (by decide)).step; intro u ⟨hu,bu⟩
    apply (segmentM_sound w _ x.zero ok.zero _ 131068 393220 (by decide) (by decide)).step; intro v ⟨hv,bv⟩
    have masks : vals w (x.sell :: x.ticks) = (o.sell :: gs).map maskOf := by
      show x.sell.val w :: vals w x.ticks = _
      rw [ok.sell, ok.ticks]; rfl
    apply (stepsM_sound w x.zero ok.zero _ x.qty _ masks).step; intro lots ⟨_,bound,stepval⟩
    have at_ : ofBits (o.sell :: gs) = place o := by simp only [ofBits, place, ok.len, ok.tick]
    rw [ok.qty] at bound
    simp only [at_, ok.qty] at stepval
    have aux : SlabSound w auxM (fun _ => True) := ⟨fun _ _ => trivial⟩
    apply aux.step; intro low _
    apply aux.step; intro high _
    apply SlabSound.pure
    refine ⟨o, bs.map fun b => b.vals w, ⟨ok.shaped,ok.note,ok.fee,?_,ok.some_,ok.most,
      ok.least,ok.funded,by simp [hb],?_,?_,by simp⟩,⟨h1,?_,?_,?_,br,bu,bv,bound,stepval⟩,?_⟩
    · have := ofBits_lt gs; rw [ok.len] at this; rw [ok.tick]; exact this
    · intro b hm; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm; exact a.vals_length w
    · rw [he, hd, ok.none4]
    · simp [hr, nats, er]
    · simp [hu, nats, eu]
    · simp [hv, nats, ev]
    · simp only [Short, hr, hu, hv, flat_vals, nats, List.map_append]

def Bounded (bs : List (List Word)) :=
  (∀ k, IntNormLe 4 (packedR bs k)) ∧ (∀ k, IntNormLe 32772 (packedE₁ bs k)) ∧
    IntNormLe 131076 (packedE₂ bs)

theorem bounds {p : Ports} {w : Nat → Word} {o : Order} {bs : List (List Word)}
    (h : Valid p w o) (hs : Short p w = packedWords bs) : Bounded bs := by
  have idx (k : Fin flowRank) (i : Fin 256) : k.val * 256 + i.val < 6400 := by
    have := k.isLt
    unfold flowRank at this
    omega
  have mem (xs : List Nat) (i : Nat) (hi : i < xs.length) : xs[i]?.getD 0 ∈ xs := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem _
  unfold Short at hs
  rw [List.append_assoc] at hs
  refine ⟨?_,?_,?_⟩
  · intro k i
    have j := idx k i
    have sm : k.val * 256 + i.val < (read w p.r).length := h.rlen.symm ▸ j
    have b := h.r _ (mem _ _ sm)
    rw [packedR, ← hs, List.getD_eq_getElem?_getD, List.getElem?_append_left sm]
    omega
  · intro k i
    have sm : k.val * 256 + i.val < (read w p.u).length := by rw [h.ulen]; exact idx k i
    have b := h.u _ (mem _ _ sm)
    rw [packedE₁, ← hs, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [h.rlen]; omega), h.rlen, Nat.add_sub_cancel_left,
      List.getElem?_append_left sm]
    omega
  · intro i
    have sm : i.val < (read w p.v).length := by rw [h.vlen]; exact i.isLt
    have b := h.v _ (mem _ _ sm)
    rw [packedE₂, ← hs, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [h.rlen]; omega), h.rlen,
      show 12800 + i.val - 6400 = 6400 + i.val by omega,
      List.getElem?_append_right (by rw [h.ulen]; omega), h.ulen, Nat.add_sub_cancel_left]
    omega

/-- The exact two pieces of the SLBC4 statement, sharing one witness. -/
def Accepted (m : Market) (l : Ladder) (cm fee dg : List Word) (a b : Triple) (w : Nat → Word) :=
  (SlabM.build (pinned (settings m l))).Sat (pubs cm fee dg) w ∧
    Sat w (rows ((pinned (settings m l)).run SlabSt.empty).1 a b)

theorem fixed_eq {p : Ports} {w : Nat → Word} {m : Market} {l : Ladder}
    (hm : m.Shaped) (e : vals w (fixed p) = settings m l) :
    m = p.p.market w ∧ l = p.p.ladder w := by
  simp only [fixed, settings, vals, List.map_append, List.append_assoc] at e
  obtain ⟨ev,e⟩ := List.append_inj e (by simp [WVec.len_eq,hm.venue])
  obtain ⟨em,e⟩ := List.append_inj e (by simp [WVec.len_eq,hm.money])
  obtain ⟨eg,e⟩ := List.append_inj e (by simp [WVec.len_eq,hm.goods])
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at e
  obtain ⟨e1,e2,e3,e4⟩ := e
  obtain ⟨v,m,g⟩ := m
  obtain ⟨a,b,c,d⟩ := l
  simp only at ev em eg e1 e2 e3 e4
  subst ev em eg e1 e2 e3 e4
  exact ⟨rfl,rfl⟩

theorem accepted_sound {m : Market} {l : Ladder} {cm fee dg : List Word} {a b : Triple}
    (hm : m.Shaped) (hl : l.most.toNat ≤ 2^30)
    (hc : cm.length = 4) (hf : fee.length = 4)
    {w : Nat → Word} (hs : Accepted m l cm fee dg a b w) :
    ∃ o bs, Admitted m l cm fee dg [] o bs ∧ Bounded bs ∧
      Passed q0 a (packedWords bs) o ∧ Passed q1 b (packedWords bs) o := by
  obtain ⟨base, sums⟩ := hs
  have spec : SlabSoundPub w portsM (fun p => pubs (p.p.cm.vals w) (p.p.feeCm.vals w) (p.p.digest.vals w))
      (fun p => ∃ o bs, Admitted (p.p.market w) (p.p.ladder w) (p.p.cm.vals w) (p.p.feeCm.vals w)
        (p.p.digest.vals w) [] o bs ∧ Valid p w o ∧ Short p w = packedWords bs) :=
    ports_sound w blocks (cutsFrom 0 4 16 6400) (cutsFrom 400 17 3 6400) (cutsFrom 2534 19 3 256)
      (by simp [cutsFrom]) (by simp [cutsFrom]) (by simp [cutsFrom])
  have ln : (settings m l).length = 16 := by simp [settings,hm.venue,hm.money,hm.goods]
  obtain ⟨io, ⟨o, bs, ok, valid, same⟩, eq⟩ := SlabM.run_sound (pinned_sound spec ln) base
  generalize ((pinned (settings m l)).run SlabSt.empty).1 = p at sums io ok valid same eq
  rw [rows,split_sat] at sums
  obtain ⟨rfl,rfl⟩ := fixed_eq hm eq
  simp only [pubs, List.append_assoc] at io
  obtain ⟨ec,rest⟩ := List.append_inj io (by simp [hc])
  obtain ⟨ef,ed⟩ := List.append_inj rest (by simp [hf])
  subst ec ef ed
  have qty := Nat.le_trans ok.most hl
  refine ⟨o,bs,ok,bounds valid same, ?_, ?_⟩
  · rw [← same]; exact triple_sound valid qty (by decide) (by decide) _ _ sums.1
  · rw [← same]; exact triple_sound valid qty (by decide) (by decide) _ _ sums.2

/-- Three random vectors over one prime, after the order and short words are fixed. -/
structure Draw (q : Nat) where
  a : List (PField q)
  b : List (PField q)
  c : List (PField q)

def Draw.inSet {q : Nat} (d : Draw q) (s : List (List (PField q))) :=
  d.a ∈ s ∧ d.b ∈ s ∧ d.c ∈ s

def Draw.fold {q : Nat} (d : Draw q) (rs : List Row) : Triple :=
  ⟨combine (d.a.map PField.val) rs, combine (d.b.map PField.val) rs, combine (d.c.map PField.val) rs⟩

/-- A concrete failed row, with all three actual draws in the passing set. Its
cube is the cardinality of the Cartesian product of the three passing sets. -/
def Rare {q : Nat} [PrimeModulus q] (S : List (PField q)) (rs : List Row) (d : Draw q)
    (o : Order) (bs : List (List Word)) :=
  let ps := passing S rs (packedWords bs) (place o) o.qty.toNat
  (∃ r ∈ rs, ¬r.Holds q (packedWords bs) (place o) o.qty.toNat) ∧ d.inSet ps ∧
    ps.length^3 * 2^182 < (S.length ^ rs.length)^3

theorem rare_of_failure {q : Nat} [PrimeModulus q] (S : List (PField q)) (nd : S.Nodup)
    (big : 2^182 < S.length^3) (rs : List Row) (d : Draw q) (mem : d.inSet (tuples S rs.length))
    (o : Order) (bs : List (List Word)) (passed : Passed q (d.fold rs) (packedWords bs) o)
    (bad : ¬∀ r ∈ rs, r.Holds q (packedWords bs) (place o) o.qty.toNat) : Rare S rs d o bs := by
  classical
  obtain ⟨r, no⟩ := Classical.not_forall.mp bad
  have fail : ∃ r ∈ rs, ¬r.Holds q (packedWords bs) (place o) o.qty.toNat :=
    ⟨r, Classical.byContradiction fun h => no fun e => absurd e h, fun e => no fun _ => e⟩
  have memA := mem_passing.mpr ⟨mem.1, passed.1⟩
  refine ⟨fail, ⟨memA, mem_passing.mpr ⟨mem.2.1, passed.2.1⟩, mem_passing.mpr ⟨mem.2.2, passed.2.2⟩⟩, ?_⟩
  have h := Nat.pow_le_pow_left (combine_count S nd rs _ _ _ fail) 3
  rw [Nat.mul_pow] at h
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos (List.length_pos_of_mem memA))) h

/-- Each prime gets half the error budget. Even counting both passing sets
separately, 2^52 uniform trials have total failing fraction below 2^-128.
The counts are for bad systems only, zero when the rows already hold. -/
theorem trial_bound {x X y Y trials : Nat} (hx : x * 2^182 < X) (hy : y * 2^182 < Y)
    (cap : trials ≤ 2^52) :
    (x * Y + y * X) * trials * 2^128 < X * Y := by
  have half {n N : Nat} (h : n * 2^182 < N) : n * trials * 2^128 + n * trials * 2^128 < N := by
    rw [← Nat.mul_two, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_right _ cap) (by decide : 2^52 * (2^128 * 2) ≤ 2^182))) h
  have a := Nat.mul_lt_mul_of_pos_right (half hx) (Nat.zero_lt_of_lt hy)
  have b := Nat.mul_lt_mul_of_pos_right (half hy) (Nat.zero_lt_of_lt hx)
  simp only [Nat.add_mul] at a b ⊢
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a b ⊢
  omega

/-- From the specialized SLBC4 rows, with the verifier's canonical ciphertext
and drawn vectors. As in FlowOrderNoise, the random-oracle sampling assumption,
binding of the note and chain, and extraction of a satisfying trace are separate
from this finite counting statement. A failed prime is fixed by the witness and
ciphertext, independent of the sampled vectors. -/
theorem compact_admission {m : Market} {l : Ladder} {cm fee dg : List Word}
    (hm : m.Shaped) (hl : l.most.toNat ≤ 2^30) (hc : cm.length = 4) (hf : fee.length = 4)
    (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (u : CrtVecFlow) (v : CrtPoly)
    (canon : (∀ i c, (u i c).1 < q0 ∧ (u i c).2 < q1) ∧
      ∀ c, (v c).1 < q0 ∧ (v c).2 < q1)
    (S : List (PField q0)) (T : List (PField q1)) (nd : S.Nodup) (nd' : T.Nodup)
    (full : S.length = q0) (full' : T.length = q1)
    (d : Draw q0) (e : Draw q1) (hd : d.inSet (tuples S 6656)) (he : e.inSet (tuples T 6656))
    {w : Nat → Word} (hs : Accepted m l cm fee dg (d.fold (ciphertextRowsQ0 a s pk u v))
      (e.fold (ciphertextRowsQ1 a s pk u v)) w) :
    ∃ o bs, Admitted m l cm fee dg [] o bs ∧ Bounded bs ∧
      ((WireFlowOrder.mk o bs u v).matchesEntry a s pk ∨
       Rare S (ciphertextRowsQ0 a s pk u v) d o bs ∨ Rare T (ciphertextRowsQ1 a s pk u v) e o bs) := by
  classical
  obtain ⟨o,bs,ok,b,low,high⟩ := accepted_sound hm hl hc hf hs
  refine ⟨o,bs,ok,b,?_⟩
  by_cases g : ∀ r ∈ ciphertextRowsQ0 a s pk u v, r.Holds q0 (packedWords bs) (place o) o.qty.toNat
  · by_cases j : ∀ r ∈ ciphertextRowsQ1 a s pk u v, r.Holds q1 (packedWords bs) (place o) o.qty.toNat
    · exact .inl ((wire_eq_admissionEntry_iff_rows_hold a s pk ⟨o,bs,u,v⟩ canon ok.tick).mpr ⟨g,j⟩)
    · exact .inr (.inr (rare_of_failure T nd' (by rw [full']; decide) _ e
        (by rw [ciphertextRowsQ1, ciphertextRows_length]; exact he) o bs high j))
  · exact .inr (.inl (rare_of_failure S nd (by rw [full]; decide) _ d
      (by rw [ciphertextRowsQ0, ciphertextRows_length]; exact hd) o bs low g))

end PanZk.Pool.FlowOrderAdmission.Compact

#assert_std_axioms
  PanZk.Pool.FlowOrderAdmission.Compact.triple_sound
  PanZk.Pool.FlowOrderAdmission.Compact.accepted_sound
  PanZk.Pool.FlowOrderAdmission.Compact.compact_admission
  PanZk.Pool.FlowOrderAdmission.Compact.trial_bound
