-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookSharedSound

/-! # The two Merkle paths of a shared book update in the SemVM -/

namespace PanZk.Zkvm.ProofFission.Lob.Shared

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.ProofFission.Clmm (mask_not)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

structure Node where
  best : Dg
  orders : Dg
  fills : Dg

def NodeW.v (V : Nat → Word) (a : NodeW) : Node := ⟨a.best.v V, a.orders.v V, a.fills.v V⟩
def NodeW.Lt (a : NodeW) (n : Nat) := a.best.Lt n ∧ a.orders.Lt n ∧ a.fills.Lt n

theorem NodeW.Lt.mono {a : NodeW} {n m : Nat} (h : a.Lt n) (l : n ≤ m) : a.Lt m :=
  ⟨h.1.mono l,h.2.1.mono l,h.2.2.mono l⟩

macro "nlt" : tactic => `(tactic| first
  | exact NodeW.Lt.mono (by assumption) (by omega)
  | exact ⟨by dlt,by dlt,by dlt⟩)
macro "sltw" : tactic => `(tactic| first
  | exact SW.Lt.mono (by assumption) (by omega)
  | exact ⟨by wlt,by wlt,by wlt,by wlt,by wlt⟩)

def prior (p t q u : Word) : Bool :=
  decide (p.toNat < q.toNat) || (decide (p = q) && decide (t.toNat < u.toNat))

def bestOf (a b : Dg) : Dg :=
  let x := prior a.a a.b b.a b.b
  let y := prior a.c a.d b.c b.d
  ⟨if x then a.a else b.a, if x then a.b else b.b, if y then a.c else b.c, if y then a.d else b.d⟩

def pair (H : Comp) (r : Bool) (a b : Dg) := if r then H b a else H a b
def parent (H : Comp) (r : Bool) (a b : Node) : Node :=
  ⟨bestOf a.best b.best,pair H r (H a.best a.orders) (H b.best b.orders),pair H r a.fills b.fills⟩

def climb (H : Comp) : List (Bool × Node) → Node → Node
  | [], a => a
  | (r,s)::l, a => climb H l (parent H r a s)

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem readAt_bwp (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (readAt i) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = recAt mem (w64 i)) := by
  unfold readAt
  bstep p hp
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_,h,v⟩
  exact ⟨by omega,h,by rw [v rfl,hp]⟩

theorem readNode_bwp (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (readNode i) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = ⟨recAt mem (w64 i),recAt mem (w64 (i+2)),recAt mem (w64 (i+4))⟩) := by
  unfold readNode
  bfrag readAt_bwp i with a x
  bfrag readAt_bwp (i+2) with b y
  bfrag readAt_bwp (i+4) with c z
  exact .pure fun _ _ _ => ⟨by omega,by nlt,by simp only [NodeW.v,x,y,z]⟩

theorem slotAt_bwp (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (slotAt i) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ (o.v V).maker = (recAt mem (w64 i)).a) := by
  unfold slotAt
  refine (readAt_bwp i).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,x⟩
  refine (readAt_bwp (i+2)).step ?_
  intro b _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  exact .pure fun _ _ _ => ⟨by omega,by sltw,congrArg Dg.a x⟩

theorem better_bwp {p t q u : W .u64} (a : p.id < n) (b : t.id < n) (c : q.id < n) (d : u.id < n) :
    SemBWP mem sponge CallOk V g true n es (better p t q u) (fun o n' _ =>
      n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
      let test := prior (V p.id) (V t.id) (V q.id) (V u.id)
      V o.1.id = (if test then V p.id else V q.id) ∧ V o.2.id = (if test then V t.id else V u.id)) := by
  unfold better
  bstep lt l
  bstep eq e
  bstep early f
  bstep tie m
  bstep fst w
  bstep price x
  bstep time y
  rw [m,l,e,f,maskOf_and_val',maskOf_or_val] at w
  rw [w,maskOf_getLsbD_zero] at x y
  exact .pure fun _ _ _ => ⟨by omega,⟨by wlt,by wlt⟩,x,y⟩

theorem top_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge CallOk V g true n es (top a b) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = bestOf (a.v V) (b.v V)) := by
  unfold top
  refine (better_bwp ha.a ha.b hb.a hb.b).step ?_
  intro x _ _ _ ⟨_,⟨_,_⟩,xp,xt⟩
  refine (better_bwp (a := Nat.lt_of_lt_of_le ha.c (by omega)) (Nat.lt_of_lt_of_le ha.d (by omega))
    (Nat.lt_of_lt_of_le hb.c (by omega)) (Nat.lt_of_lt_of_le hb.d (by omega))).step ?_
  intro y _ _ _ ⟨_,⟨_,_⟩,yp,yt⟩
  exact .pure fun _ _ _ => ⟨by omega,by dlt,Dg.ext xp xt yp yt⟩

def PairIn (Q : Asked) (r : Bool) (a b : Dg) : Prop := if r then Q b a else Q a b

def Joined (H : Comp) (Q : Asked) (r : Bool) (a b : Node) : Prop :=
  Q a.best a.orders ∧ Q b.best b.orders ∧
    PairIn Q r (H a.best a.orders) (H b.best b.orders) ∧ PairIn Q r a.fills b.fills

def ClimbIn (H : Comp) (Q : Asked) : List (Bool × Node) → Node → Prop
  | [], _ => True
  | (r,s)::l, a => Joined H Q r a s ∧ ClimbIn H Q l (parent H r a s)

theorem joinD_bwp (hs : IsComp H Q sponge) {r : W .mask} {a b : DW} (hr : r.id < n) (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge CallOk V g true n es (joinD r a b) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = pair H ((V r.id).getLsbD 0) (a.v V) (b.v V) ∧
      PairIn Q ((V r.id).getLsbD 0) (a.v V) (b.v V)) := by
  unfold joinD
  bfrag muxD_bwp hr hb ha with l x
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with p y
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_,h,v⟩
  refine ⟨by omega,h,?_⟩
  have w := v rfl
  rw [x,y] at w
  unfold pair PairIn
  cases h : (V r.id).getLsbD 0 <;> simpa only [h,Bool.false_eq_true,ite_true,ite_false] using w

theorem up_bwp (hs : IsComp H Q sponge) {r : W .mask} {a b : NodeW} {h : DW} (hr : r.id < n)
    (ha : a.Lt n) (hb : b.Lt n) (hh : h.Lt n) (s : h.v V = H (b.best.v V) (b.orders.v V)) (sib : Q (b.best.v V) (b.orders.v V)) :
    SemBWP mem sponge CallOk V g true n es (up r a b h) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = parent H ((V r.id).getLsbD 0) (a.v V) (b.v V) ∧
      Joined H Q ((V r.id).getLsbD 0) (a.v V) (b.v V)) := by
  obtain ⟨_,_,_⟩ := ha
  obtain ⟨_,_,_⟩ := hb
  unfold up
  bfrag top_bwp (by dlt) (by dlt) with m em
  bfrag hashD_bwp hs (by dlt) (by dlt) with own eo
  bfrag joinD_bwp hs (by wlt) (by dlt) (by dlt) with o x
  bfrag joinD_bwp hs (by wlt) (by dlt) (by dlt) with f y
  refine .pure fun _ _ _ => ⟨by omega,by nlt,?_⟩
  rw [eo.1,s] at x
  refine ⟨?_,eo.2,sib,x.2,y.2⟩
  simp only [NodeW.v,parent,em,x.1,y.1]

/-- Both roots use the same eight siblings, with the same orientations. -/
theorem path_bwp (hs : IsComp H Q sponge) : ∀ (k i : Nat) {idx : W .u64} {a b : NodeW} {n : Nat} {es : ESt},
    idx.id < n → a.Lt n → b.Lt n →
    SemBWP mem sponge CallOk V g true n es (path k i idx a b) (fun o n' _ =>
      n ≤ n' ∧ (o.1.Lt n' ∧ o.2.Lt n') ∧ ∃ l : List (Bool × Node), l.length = k ∧
        o.1.v V = climb H l (a.v V) ∧ o.2.v V = climb H l (b.v V) ∧
        ClimbIn H Q l (a.v V) ∧ ClimbIn H Q l (b.v V))
  | 0, _, _, _, _, _, _, _, ha, hb =>
    .pure fun _ _ _ => ⟨Nat.le_refl _,⟨ha,hb⟩,[],rfl,rfl,rfl,trivial,trivial⟩
  | k+1, i, idx, a, b, n, es, hi, ha, hb => by
    unfold path
    refine (readNode_bwp i).step ?_
    intro s _ _ _ ⟨_,ls,_⟩
    bfrag hashD_bwp hs (ls.mono (by omega)).1 (ls.mono (by omega)).2.1 with h e
    bstep r er
    bfrag up_bwp hs (by wlt) (by nlt) (by nlt) (by dlt) e.1 e.2 with a' ea
    bfrag up_bwp hs (by wlt) (by nlt) (by nlt) (by dlt) e.1 e.2 with b' eb
    bstep j ej
    refine (path_bwp hs k (i+6) (by wlt) (by nlt) (by nlt)).weaken ?_
    intro o _ _ _ ⟨_,lo,l,len,x,y,hi₁,hi₂⟩
    rw [ea.1] at x hi₁
    rw [eb.1] at y hi₂
    exact ⟨by omega,lo,((V r.id).getLsbD 0,s.v V)::l,by simp [len],x,y,⟨ea.2,hi₁⟩,eb.2,hi₂⟩

#assert_std_axioms readAt_bwp readNode_bwp slotAt_bwp better_bwp top_bwp joinD_bwp up_bwp path_bwp


def maxW : Word := 0xffffffffffffffff#64

def leafOf (H : Comp) (owner : Dg) (once : Word) (s : SlotW) : Node :=
  let ask := s.key.getLsbD 0
  let best : Dg := if s.qty ≠ 0#64 then
    ⟨if ask then s.price else maxW, if ask then s.key else maxW,
      if ask then maxW else ~~~s.price, if ask then maxW else s.key⟩
    else ⟨maxW,maxW,maxW,maxW⟩
  ⟨best,H (if s.maker ≠ 0#64 then owner else Dg.zero) ⟨s.maker,s.price,s.qty,s.key⟩,
    ⟨s.owed,if s.maker ≠ 0#64 then once else 0#64,0#64,0#64⟩⟩

def LeafIn (Q : Asked) (owner : Dg) (s : SlotW) : Prop :=
  Q (if s.maker ≠ 0#64 then owner else Dg.zero) ⟨s.maker,s.price,s.qty,s.key⟩

theorem leaf_bwp (hs : IsComp H Q sponge) {z owner : DW} {once : W .u64} {s : SW}
    (hz : z.Lt n) (ho : owner.Lt n) (hi : once.id < n) (hx : s.Lt n) (zero : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (leaf z owner once s) (fun r n' _ =>
      n ≤ n' ∧ r.Lt n' ∧ r.v V = leafOf H (owner.v V) (V once.id) (s.v V) ∧ LeafIn Q (owner.v V) (s.v V)) := by
  have za : V z.a.id = 0#64 := congrArg Dg.a zero
  have zlt := hz.a
  obtain ⟨_,_,_,_,_⟩ := hx
  unfold leaf
  bstep inf e0
  bstep ask e1
  bstep rev e2
  bstep live e3
  bstep p e4
  bstep u e5
  bstep q e6
  bstep v e7
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with best e8
  bstep present e9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with who e10
  bstep salt e11
  bfrag hashD_bwp hs (by dlt) (by dlt) with orders e12
  refine .pure fun _ _ _ => ⟨by omega,by nlt,?_⟩
  rw [zero] at e10
  constructor
  · simp only [NodeW.v,leafOf,e8,e12.1,e10]
    simp only [DW.v,SW.v,e11,e9,e3,e4,e5,e6,e7,e2,e1,e0,
      maskOf_getLsbD_zero,decide_eq_true_eq,za,maxW] <;> rfl
  · have asked := e12.2
    rw [e10,e9,maskOf_getLsbD_zero] at asked
    by_cases he : V s.maker.id = 0#64 <;> simp [LeafIn,SW.v,DW.v,he] at asked ⊢ <;> exact asked

theorem sameIf_bwp {c : W .mask} {a b : DW} (hc : c.id < n) (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge CallOk V g true n es (sameIf c a b) (fun _ n' _ =>
      n ≤ n' ∧ ((V c.id).getLsbD 0 = true → a.v V = b.v V)) := by
  unfold sameIf
  bfrag muxD_bwp hc ha hb with x eq
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_,e⟩
  refine ⟨by omega,fun h => ?_⟩
  rw [eq,ite_eq_left h] at e
  exact e rfl

theorem bindNode_bwp {a b x : NodeW} {live : W .mask} (hx : x.Lt n) (ha : a.Lt n)
    (hb : b.Lt n) (hl : live.id < n) :
    SemBWP mem sponge CallOk V g true n es (bindNode x a b live) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ if (V live.id).getLsbD 0 then x.v V = a.v V ∧ o.v V = b.v V else o.v V = x.v V) := by
  obtain ⟨_,_,_⟩ := hx
  obtain ⟨_,_,_⟩ := ha
  obtain ⟨_,_,_⟩ := hb
  unfold bindNode
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,p⟩
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,q⟩
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,r⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m em
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with u eu
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with v ev
  refine .pure fun _ _ _ => ⟨by omega,by nlt,?_⟩
  cases h : (V live.id).getLsbD 0
  · rw [h] at em eu ev
    simp only [NodeW.v,em,eu,ev,Bool.false_eq_true,ite_false]
  · rw [h] at em eu ev
    simp only [NodeW.v,em,eu,ev,ite_true,p h,q h,r h,and_self]

/-- A transition certificate contains no claimed owner outside the path.
For a maker act the authenticated full account address must equal the actor.
Both halves of the tree use the same side bits at each level. -/
def Edit (H : Comp) (Q : Asked) (actor x y : Dg) (once : Word) (a : Node) (s t : SlotW) (b : Node) : Prop :=
  let old := decide (s.maker ≠ 0#64)
  let new := decide (t.maker ≠ 0#64)
  let used := old || new
  let side := x.a.getLsbD 0
  let maker := isQuote x.a
  let id := if new then t.maker else s.maker
  let price := if side then a.best.c else a.best.a
  let time := if side then a.best.d else a.best.b
  let px := if side then ~~~x.b else x.b
  let seq := t.key >>> 1
  ∃ (owner : Dg) (nonce : Word) (siblings : List (Bool × Node)), siblings.length = depth ∧
    LeafIn Q owner s ∧ LeafIn Q owner t ∧
    ClimbIn H Q siblings (leafOf H owner nonce s) ∧ ClimbIn H Q siblings (leafOf H owner nonce t) ∧
    (if used then a = climb H siblings (leafOf H owner nonce s) ∧ b = climb H siblings (leafOf H owner nonce t)
      else b = a) ∧
    ((!maker && used) = true →
      Dg.mk (s.price ^^^ maskOf side) s.key (maskOf ((s.key.getLsbD 0 != side) && decide (s.qty ≠ 0#64))) s.maker =
      ⟨price,time,maxW,t.maker⟩) ∧
    ((maker && used) = true → owner = actor) ∧
    ((maker && used) = true → Dg.mk (maskOf (old != new)) id x.d 0#64 = ⟨maxW,y.a,0#64,0#64⟩) ∧
    ((maker && used && new) = true → Dg.mk (maskOf (decide (px.toNat < price.toNat))) (seq + 1#64)
        (maskOf (decide (seq.toNat ≤ (0x3ffffffffffffffd#64).toNat))) nonce = ⟨maxW,id,maxW,once⟩) ∧
    ((!used) = true → Dg.mk s.price s.qty s.key s.owed = Dg.zero) ∧
    ((!used) = true → Dg.mk t.price t.qty t.key t.owed = Dg.zero)

theorem edit_bwp (hs : IsComp H Q sponge) (i : Nat) {z actor x y : DW} {once : W .u64} {a : NodeW} {s t : SW}
    (hz : z.Lt n) (hac : actor.Lt n) (hx : x.Lt n) (hy : y.Lt n) (hw : once.id < n) (ha : a.Lt n)
    (ls : s.Lt n) (lt : t.Lt n) (zero : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (edit i z actor x y once a s t) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ Edit H Q (actor.v V) (x.v V) (y.v V) (V once.id) (a.v V) (s.v V) (t.v V) (o.v V)) := by
  have za : V z.a.id = 0#64 := congrArg Dg.a zero
  have zlt := hz.a
  have al := ha
  obtain ⟨⟨_,_,_,_⟩,_,_⟩ := al
  obtain ⟨_,_,_,_⟩ := hx
  have ya := hy.a
  obtain ⟨_,_,_,_,_⟩ := ls
  obtain ⟨_,_,_,_,_⟩ := lt
  unfold edit
  bfrag readAt_bwp i with owner eo
  refine (readAt_bwp (i+2)).step ?_
  intro info _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  bstep sh e0
  bstep maker e1
  bstep side e2
  bstep take e3
  bstep old e4
  bstep new e5
  bstep used e6
  bstep hit e7
  bstep quote e8
  bstep post e9
  bstep price e10
  bstep key e11
  bone (wp_xorW (by wlt) (by wlt)) with actual e12
  bstep ask e13
  bone (wp_xorW (by wlt) (by wlt)) with opp e14
  bstep qty e15
  bstep ok e16
  bstep ones e17
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,hitEq⟩
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,ownerEq⟩
  bone (wp_xorW (by wlt) (by wlt)) with distinct e18
  bstep id e19
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,idEq⟩
  bstep other e20
  bstep rev e21
  bstep px e22
  bstep clear e23
  bstep seq e24
  bstep number e25
  bstep maxSeq e26
  bone (wp_leW (by wlt) (by wlt)) with room e27
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,postEq⟩
  bstep pad e28
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,padS⟩
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,padT⟩
  bfrag leaf_bwp hs (by dlt) (by dlt) (by wlt) (by sltw) zero with a₁ va
  bfrag leaf_bwp hs (by dlt) (by dlt) (by wlt) (by sltw) zero with b₁ vb
  refine (path_bwp hs depth (i+4) (by wlt) (by nlt) (by nlt)).step ?_
  intro pair _ _ _ ⟨_,⟨_,_⟩,l,len,ca,cb,qa,qb⟩
  refine (bindNode_bwp (by nlt) (by nlt) (by nlt) (by wlt)).weaken ?_
  intro o _ _ _ ⟨_,lo,bd⟩
  rw [ca,cb,va.1,vb.1] at bd
  rw [va.1] at qa
  rw [vb.1] at qb
  rw [zero] at padS padT
  simp only [e28,e27,e26,e25,e24,e23,e22,e21,e20,e19,e18,e17,e16,e15,e14,e13,e12,e11,e10,
    e9,e8,e7,e6,e5,e4,e3,e2,e1,e0,DW.v,za,mask_not,maskOf_or_val,maskOf_and_val',mask_xor,
    maskOf_getLsbD_zero] at bd hitEq ownerEq idEq postEq padS padT
  exact ⟨by omega,lo,owner.v V,V info.b.id,l,len,va.2,vb.2,qa,qb,bd,hitEq,ownerEq,idEq,postEq,padS,padT⟩

#assert_std_axioms leaf_bwp sameIf_bwp bindNode_bwp edit_bwp
def header (res : Dg) (next minQuote minBase : Word) (a : Node) : List Dg :=
  [res,⟨next,minQuote,minBase,tag⟩,a.best,a.orders,a.fills]

def window (a b c : SlotW) : List SlotW :=
  [a,b,c] ++ List.replicate (slotCount - width) ⟨0#64,0#64,0#64,0#64,0#64⟩

theorem commit_bwp (hs : IsComp H Q sponge) {z res : DW} {next q b : W .u64} {a : NodeW}
    (hz : z.Lt n) (hr : res.Lt n) (hn : next.id < n) (lq : q.id < n) (lb : b.id < n) (ha : a.Lt n) (zero : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (commit z res next q b a) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = chain H (header (res.v V) (V next.id) (V q.id) (V b.id) (a.v V)) ∧
      ChainIn H Q Dg.zero (header (res.v V) (V next.id) (V q.id) (V b.id) (a.v V))) := by
  obtain ⟨_,_,_⟩ := ha
  have za := hz.a
  unfold commit
  bstep d e
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o _ _ _ ⟨_,h,v⟩
  have w := v rfl
  have zz : V z.a.id = 0#64 := congrArg Dg.a zero
  rw [zero] at w
  refine ⟨by omega,h,?_⟩
  simpa only [chain,List.map_cons,List.map_nil,header,NodeW.v,DW.v,e] using w

theorem projected_bwp (hs : IsComp H Q sponge) {z res : DW} {next : W .u64} {a b c : SW}
    (hz : z.Lt n) (hr : res.Lt n) (hn : next.id < n) (ha : a.Lt n) (hb : b.Lt n) (hc : c.Lt n)
    (zero : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (projected z res next a b c) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ let l := blocksOf (res.v V) (V next.id) (window (a.v V) (b.v V) (c.v V))
      o.v V = chain H l ∧ ChainIn H Q Dg.zero l) := by
  have za := hz.a
  have zz : V z.a.id = 0#64 := congrArg Dg.a zero
  unfold projected
  bstep d e
  refine (chainM_bwp hs _ (by dlt) (blocksW_lt (by wlt) (by wlt) (by wlt) (by dlt) ?_)).weaken ?_
  · intro s h
    rcases List.mem_append.mp h with l | l
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with rfl | rfl | rfl <;> sltw
    · have eq := (List.mem_replicate.mp l).2
      subst s
      sltw
  intro o _ _ _ ⟨_,h,v⟩
  have w := v rfl
  rw [zero,blocksW_v zz e] at w
  refine ⟨by omega,h,?_⟩
  simpa only [chain,window,vs,List.map_append,List.map_replicate,List.map_cons,List.map_nil,SW.v,zz] using w

def MeetsMinimum (q b : Word) (x : Dg) : Prop :=
  isQuote x.a = true → x.c ≠ 0#64 →
    (x.a.getLsbD 0 = true → b.toNat ≤ x.c.toNat) ∧ q.toNat * scale ≤ x.b.toNat * x.c.toNat

theorem prod_le {a b c d : Word}
    (cmp : (high a b).toNat < (high c d).toNat ∨
      high a b = high c d ∧ (low a b).toNat ≤ (low c d).toNat) :
    a.toNat * b.toNat ≤ c.toNat * d.toNat := by
  have top : ∀ x y : Word, x.toNat * y.toNat ≤ 18446744073709551615 * 18446744073709551615 := fun x y =>
    Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
  have h₁ := top a b
  have h₂ := top c d
  simp only [← BitVec.toNat_inj,low,high,BitVec.toNat_ofNat] at cmp
  generalize a.toNat * b.toNat = p at *
  generalize c.toNat * d.toNat = r at *
  omega

theorem minimum_bwp {zero q b : W .u64} {x : DW} (lz : zero.id < n) (lq : q.id < n)
    (lb : b.id < n) (lx : x.Lt n) :
    SemBWP mem sponge CallOk V g true n es (minimum zero q b x) (fun _ n' _ =>
      n ≤ n' ∧ MeetsMinimum (V q.id) (V b.id) (x.v V)) := by
  obtain ⟨_,_,_,_⟩ := lx
  unfold minimum
  bstep sh e0
  bstep maker e1
  bstep adds e2
  bstep post e3
  bstep ask e4
  bstep base e5
  bstep need e6
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,bound⟩
  bstep limit e7
  bstep sc es₀
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro lo _ _ _ ⟨_,⟨_,_⟩,ll,lh⟩
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro value _ _ _ ⟨_,⟨_,_⟩,vl,vh⟩
  bstep less e8
  bstep equal e9
  bone (wp_leW (by wlt) (by wlt)) with enough e10
  bstep tie e11
  bstep ok e12
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_,_,last⟩
  refine ⟨by omega,fun mk nz => ?_⟩
  have m : (V x.a.id >>> (2 : UInt8).toNat).getLsbD 0 = true := mk
  have pos : V x.c.id ≠ 0#64 := nz
  rw [e2,e1,e0,maskOf_and_val',m,decide_eq_true pos,Bool.and_self] at e3
  constructor
  · intro askTrue
    have yes : (V x.a.id).getLsbD 0 = true := askTrue
    have h := bound rfl
    rw [e6,e5,e3,e4,yes,maskOf_and_val',maskOf_getLsbD_zero,Bool.and_self,ite_eq_left rfl] at h
    exact h
  · have h := last rfl
    rw [e12,e11,e10,e9,e8,maskOf_and_val',maskOf_or_val,maskOf_getLsbD_zero,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,
      ll,lh,vl,vh,e7,e3,maskOf_getLsbD_zero,ite_eq_left rfl,es₀] at h
    have eq := prod_le h
    rw [scale_word] at eq
    exact eq

def Said (H : Comp) (Q : Asked) (pre t post : Dg) (outs : List Word) : Prop :=
  ∃ (market actor inst r r' : Dg) (k : Slip) (nonce slot once next next' mq mb d0 d1 : Word)
      (a b c d : Node) (u v w u' v' w' : SlotW),
    pre = chain H (header r next mq mb a) ∧ ChainIn H Q Dg.zero (header r next mq mb a) ∧
    post = chain H (header r' next' mq mb d) ∧ ChainIn H Q Dg.zero (header r' next' mq mb d) ∧
    k.two = true ∧ MeetsMinimum mq mb k.x ∧ (isQuote k.x.a = true → Dg.mk k.x.d v.maker w.maker 0#64 = Dg.zero) ∧
    (if isQuote k.x.a then u.maker ^^^ u'.maker else k.x.d) ≠ 0#64 ∧
    Edit H Q actor k.x k.y once a u u' b ∧ Edit H Q actor k.x k.y once b v v' c ∧ Edit H Q actor k.x k.y once c w w' d ∧
    ChainIn H Q Dg.zero k.blocks ∧ Q (chain H k.blocks) ⟨once,0#64,0#64,0#64⟩ ∧
    Q (H (chain H k.blocks) ⟨once,0#64,0#64,0#64⟩) Dg.zero ∧
    ChainIn H Q Dg.zero (Personal.txBlocks H market actor k once) ∧
    ChainIn H Q Dg.zero (blocksOf r next (window u v w)) ∧
    ChainIn H Q Dg.zero (blocksOf r' next' (window u' v' w')) ∧
    Accepted H Q (chain H (blocksOf r next (window u v w))) t (chain H (blocksOf r' next' (window u' v' w')))
      (1#64 :: d0 :: d1 :: (chain H k.blocks).words) ∧
    outs = 1#64 :: d0 :: d1 :: ((chain H (Personal.txBlocks H market actor k once)).words ++
      (nonce :: slot :: (market.words ++ inst.words)))

def contracts (H : Comp) (Q : Asked) : BookContracts book :=
  fun i mem a b cs r => if i = 4 then cs.length = 8 ∧
    Said H Q (dgAt cs 0) (dgAt cs 4) (recAt mem (mem r).1) ((List.range 17).map (spineWord mem (mem r).2))
    else lobContracts H Q i mem a b cs r

/-- Calls in the original book carry 74 wires, so they cannot call the
eight-wire wrapper, even if the step selects another region number. -/
private theorem old_region (hs : IsComp H Q sponge) {s : SemSrc} (m : s ∈ lobFissionBook.srcs)
    (ne : s.regionId ≠ 4) (calls : s.ops.all (callsOf (· == 74)) = true) :
    RegionSatisfiesContract book sponge (contracts H Q) s := by
  intro mem a b fuel cs rs hc st log
  rw [contracts, ite_eq_right ne]
  apply lobFissionBook_regions hs s m mem a b fuel cs rs hc st
  intro qr h
  refine ⟨(log qr h).1, fun c e ok => ?_⟩
  have many : c.carry.length = 74 := by simpa using evalSrc_calls s calls a b fuel cs rs qr h c e
  have v := (log qr h).2 c e ok
  unfold contracts at v
  split at v
  · have := v.1; omega
  · exact v

private theorem unpack {mem : Heap} {before t : Dg} {ret : Word}
    (batch : Batch H Q mem before t ret) :
    Accepted H Q before t (recAt mem (mem ret).1) ((List.range 7).map (spineWord mem (mem ret).2)) := by
  obtain ⟨r, n, s, ks, r', n', s', a, b, c, d, e, f, g, h, i⟩ := batch
  exact ⟨r, n, s, ks, r', n', s', a, b, c, d, e, f, g, h.symm, i⟩

set_option maxHeartbeats 14000000 in
theorem shared_region (hs : IsComp H Q sponge) : RegionSatisfiesContract book sponge (contracts H Q) src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ program (fun r _ _ => cs.length = 8 ∧
    Said H Q (dgAt cs 0) (dgAt cs 4) (recAt mem (mem (V r.id)).1) ((List.range 17).map (spineWord mem (mem (V r.id)).2)))
  rw [← hp, ← ht]
  unfold program
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  bstep zero h0

  have zeroEq := dw0 h0
  bfrag readAt_bwp 0 with res er
  refine (readAt_bwp 2).step ?_
  intro nx _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (slotAt_bwp 4).step ?_
  intro a₀ _ _ _ ⟨_,la₀,_⟩
  have am := la₀.maker
  refine (slotAt_bwp 8).step ?_
  intro a₁ _ _ _ ⟨_,la₁,_⟩
  have bm := la₁.maker
  refine (slotAt_bwp 12).step ?_
  intro a₂ _ _ _ ⟨_,la₂,_⟩
  have cm := la₂.maker
  refine (readAt_bwp 38).step ?_
  intro time _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (readAt_bwp 40).step ?_
  intro market _ _ _ ⟨_,lm,_⟩
  obtain ⟨_,_,_,_⟩ := lm
  bfrag readAt_bwp 42 with actor va
  refine (readAt_bwp 44).step ?_
  intro inst _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (readAt_bwp 46).step ?_
  intro x _ _ _ ⟨_,lx,_⟩
  have xa := lx.a
  have xd := lx.d
  bfrag readAt_bwp 48 with y vy
  bfrag readNode_bwp 50 with tree vt
  bfrag readAt_bwp 56 with endRes endR
  refine (readAt_bwp 58).step ?_
  intro endNx _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (slotAt_bwp 60).step ?_
  intro b₀ _ _ _ ⟨_,lb₀,_⟩
  have b₀m := lb₀.maker
  bfrag slotAt_bwp 64 with b₁ bv₁
  bfrag slotAt_bwp 68 with b₂ bv₂
  bfrag commit_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by nlt) zeroEq with pre rp
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,eqp⟩
  refine (minimum_bwp (by wlt) (by wlt) (by wlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,floorOK⟩
  bstep bit1 l1
  bstep two l2
  bstep u lt
  bstep bit2 l3
  bstep quote l4
  refine (sameIf_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,guard⟩
  bone (wp_xorW (by wlt) (by wlt)) with xorWrd xx
  bstep effect eff
  bstep nz ne
  bstep checked nonzero
  refine (projected_bwp hs (by dlt) (by dlt) (by wlt) (by sltw) (by sltw) (by sltw) zeroEq).step ?_
  intro before _ _ _ ⟨_,⟨_,_,_,_⟩,beforeH⟩
  bfrag projected_bwp hs (by dlt) (by dlt) (by wlt) (by sltw) (by sltw) (by sltw) zeroEq with expected expectedH
  bfrag hashD_bwp hs (by dlt) (by dlt) with first firstH
  bfrag hashD_bwp hs (by dlt) (by dlt) with salt saltH
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro w hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> wlt
  intro inner _ _ _ ⟨_, _, call, _⟩
  have call := call rfl rfl
  dsimp only at call
  rw [h0] at call
  have batch : Batch H Q mem (before.v V) (DW.v V (dwAt 6)) (V inner.id) := call
  bstep head eh
  bfrag readD_bwp (by wlt) with after ea

  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,eqAfter⟩
  bstep count ec
  bstep one h1
  bstep ck singleton
  bstep d0 ed0
  bstep d1 ed1
  bstep a ha
  bstep b hb
  bstep c hc
  bstep d hd
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, eqs⟩
  bfrag edit_bwp hs 72 (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by nlt) (by sltw) (by sltw) zeroEq with n0 edit0
  bfrag edit_bwp hs 124 (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by nlt) (by sltw) (by sltw) zeroEq with n1 edit1
  bfrag edit_bwp hs 176 (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by nlt) (by sltw) (by sltw) zeroEq with n2 edit2
  bfrag hashD_bwp hs (by dlt) (by dlt) with uniq uniqH
  bfrag hashD_bwp hs (by dlt) (by dlt) with salted saltedH
  refine (chainM_bwp hs _ (by dlt) ?_).step ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dlt
  intro tx _ _ _ ⟨_, htx, hh⟩
  have ⟨_, _, _, _⟩ := htx
  bfrag commit_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by nlt) zeroEq with post rpost
  bfrag allocD_bwp (by dlt) with root rootEq
  bstep c16 k16
  bstep c15 k15
  bstep c14 k14
  bstep c13 k13
  bstep c12 k12
  bstep c11 k11
  bstep c10 k10
  bstep c9 k9
  bstep c8 k8
  bstep c7 k7
  bstep c6 k6
  bstep c5 k5
  bstep c4 k4
  bstep c3 k3
  bstep c2 k2
  bstep c1 k1
  bstep c0 k0
  bstep ret kr
  let k : Slip := ⟨x.v V, y.v V⟩
  have kt : k.two = true := by
    rw [l2, l1, maskOf_getLsbD_zero] at lt
    exact lt

  rw [l4,l3,maskOf_getLsbD_zero] at guard eff
  rw [ne,eff,xx,maskOf_getLsbD_zero,decide_eq_true_eq] at nonzero
  rw [zeroEq] at guard
  rw [h1] at singleton
  have z := dw0 h0
  rw [z] at firstH saltedH
  rw [firstH.1] at saltH
  have blocks : k.blocks = [x.v V, y.v V] := by rw [Slip.blocks, kt]; rfl
  have digest : salt.v V = chain H k.blocks := by rw [blocks]; exact saltH.1
  have inside : ChainIn H Q Dg.zero k.blocks := by rw [blocks]; exact ⟨firstH.2, saltH.2, trivial⟩
  have vo1 : DW.v V ⟨time.c, zero, zero, zero⟩ = ⟨V time.c.id, 0#64, 0#64, 0#64⟩ := by simp [DW.v, h0]
  rw [digest, vo1] at uniqH
  rw [uniqH.1] at saltedH
  have txH := hh rfl
  simp only [List.map_cons, List.map_nil, z, saltedH.1] at txH
  have st := unpack batch
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, ← eh.1, ← eh.2,
    ← ec.1, ← ec.2, ← ed0.1, ← ed0.2, ← ed1.1, ← ed1.2, ← ha.1, ← ha.2, ← hb.1, ← hb.2, ← hc.1, ← hc.2, ← hd.1] at st
  rw [← ea] at st
  have matchSalt := (eqs rfl).trans digest

  rw [beforeH.1,(eqAfter rfl),expectedH.1,singleton] at st
  refine .pure fun _ _ _ => ⟨hcs,market.v V,actor.v V,inst.v V,res.v V,endRes.v V,k,
    V time.a.id,V time.b.id,V time.c.id,V nx.a.id,V endNx.a.id,V nx.b.id,V nx.c.id,V d0.1.id,V d1.1.id,
    tree.v V,n0.v V,n1.v V,n2.v V,a₀.v V,a₁.v V,a₂.v V,b₀.v V,b₁.v V,b₂.v V,
    (eqp rfl).symm.trans rp.1,rp.2,?_,rpost.2,kt,floorOK,?_,nonzero,edit0,edit1,edit2,inside,
    uniqH.2,saltedH.2,txH.2,beforeH.2,expectedH.2,?_,?_⟩
  · rw [kr]; exact rootEq.trans rpost.1
  · intro hq
    have hg := guard hq
    simp only [DW.v,h0] at hg
    exact hg
  · rw [← matchSalt]; exact st
  · rw [kr, ← show tx.v V = chain H (Personal.txBlocks H (market.v V) (actor.v V) k (V time.c.id)) from txH.1]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, singleton]
    rfl

set_option maxHeartbeats 12000000 in
theorem anchors : checkBookAnchors book 4 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem regions (hs : IsComp H Q sponge) : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H Q) s := by
  intro s h
  simp only [book, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact shared_region hs

theorem semantics (hs : IsComp H Q sponge) (mem : Heap) (r : SRec) (run : BookSem book mem sponge r)
    (entry : r.region = 4#64) (ok : r.status = 0#64) :
    Said H Q (dgAt r.carry 0) (dgAt r.carry 4) (recAt mem (mem r.ret).1) ((List.range 17).map (spineWord mem (mem r.ret).2)) := by
  exact (prove_sembook_sound book 4 anchors sponge (contracts H Q) (regions hs) mem r run entry ok).2

#assert_std_axioms minimum_bwp shared_region anchors regions semantics


/-- At the VM boundary the two projected commitments are both *opened*.
This recovers the actual Lob transition, answer and reserve differences
from the operation digest, rather than accepting a host replay. -/
theorem projected_fill (nb : ¬ Broken H Q) {r r' t : Dg} {next next' d0 d1 : Word}
    {xs ys : List SlotW} {k : Slip} (two : k.two = true)
    (before : ChainIn H Q Dg.zero (blocksOf r next xs))
    (after : ChainIn H Q Dg.zero (blocksOf r' next' ys))
    (paid : ChainIn H Q Dg.zero k.blocks)
    (accepted : Accepted H Q (chain H (blocksOf r next xs)) t (chain H (blocksOf r' next' ys))
      (1#64 :: d0 :: d1 :: (chain H k.blocks).words)) :
    (bookOf r next xs).Ok ∧ (bookOf r' next' ys).Ok ∧ (termsOf t).Ok ∧
    answer (termsOf t) (bookOf r next xs) (opOf k) = (bookOf r' next' ys,answerOf k) ∧
    ∀ asset, legMoves asset d0 d1 = movesTo asset (poolOf r) (poolOf r') := by
  obtain ⟨x,n,l,ks,y,m,l',hx,ex,ok,ht,took,hin,hy,ey,e⟩ := accepted
  obtain ⟨rfl,rfl,rfl⟩ := blocks_inj (chain_eq nb hx before ex)
  obtain ⟨rfl,rfl,rfl⟩ := blocks_inj (chain_eq nb hy after ey)
  have canon : ∀ u ∈ [k], u.Canon := by simp [Slip.Canon,two]
  have one : flat [k] = k.blocks := by simp [flat]
  rw [← one] at paid e
  simp only [List.cons.injEq] at e
  obtain ⟨_,h₀,h₁,h⟩ := e
  obtain rfl : [k] = ks := flat_inj canon (took ht).canon (chain_eq nb paid hin (words_eq h))
  have run := (took ht).runs
  have ok' : (bookOf y m l').Ok := by
    have le := (lob (termsOf t) ht).runs_ok ([k].map opOf) ok
    rw [run] at le
    exact le
  have eq : answer (termsOf t) (bookOf x n l) (opOf k) = (bookOf y m l',answerOf k) := by
    exact Prod.ext (took ht).2.2 (took ht).2.1
  refine ⟨ok,ok',ht,eq,fun asset => ?_⟩
  rw [h₀,h₁,gained_word ok'.reserves.sol ok.reserves.sol,gained_word ok'.reserves.token ok.reserves.token]
  rfl

/-- The ID checked at collection is from the opened receipt. Its owner is
all four words of the account that signs the counter-leg. -/
theorem collect_owner {actor x y : Dg} {once : Word} {a b : Node} {s t : SlotW}
    (e : Edit H Q actor x y once a s t b) (maker : isQuote x.a = true)
    (old : s.maker ≠ 0#64) (gone : t.maker = 0#64) :
    s.maker = y.a ∧ ∃ nonce l, List.length l = depth ∧
      a = climb H l (leafOf H actor nonce s) ∧ b = climb H l (leafOf H actor nonce t) := by
  obtain ⟨owner,nonce,l,len,_,_,_,_,path,_,auth,num,_⟩ := e
  simp only [maker,gone,decide_eq_true old,ne_eq,not_true_eq_false,decide_false,Bool.true_or,
    Bool.true_and,ite_true,Bool.false_eq_true,ite_false,forall_const] at path auth num
  subst owner
  exact ⟨congrArg Dg.b num,nonce,l,len,path⟩

theorem single_fill (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (mem : Heap) (rec : SRec)
    (run : BookSem book mem sponge rec) (entry : rec.region = 4#64) (ok : rec.status = 0#64) :
    let t := dgAt rec.carry 4
    ∃ (market actor inst r r' : Dg) (k : Slip) (nonce slot once next next' mq mb d0 d1 : Word)
      (a b c d : Node) (u v w u' v' w' : SlotW),
      dgAt rec.carry 0 = chain H (header r next mq mb a) ∧
      recAt mem (mem rec.ret).1 = chain H (header r' next' mq mb d) ∧
      ChainIn H Q Dg.zero (header r next mq mb a) ∧ ChainIn H Q Dg.zero (header r' next' mq mb d) ∧
      k.two = true ∧ MeetsMinimum mq mb k.x ∧ (isQuote k.x.a = true → Dg.mk k.x.d v.maker w.maker 0#64 = Dg.zero) ∧
      (if isQuote k.x.a then u.maker ^^^ u'.maker else k.x.d) ≠ 0#64 ∧
      Edit H Q actor k.x k.y once a u u' b ∧ Edit H Q actor k.x k.y once b v v' c ∧ Edit H Q actor k.x k.y once c w w' d ∧
      (bookOf r next (window u v w)).Ok ∧ (bookOf r' next' (window u' v' w')).Ok ∧ (termsOf t).Ok ∧
      answer (termsOf t) (bookOf r next (window u v w)) (opOf k) =
        (bookOf r' next' (window u' v' w'),answerOf k) ∧
      (∀ asset, legMoves asset d0 d1 = movesTo asset (poolOf r) (poolOf r')) ∧
      (List.range 17).map (spineWord mem (mem rec.ret).2) =
        1#64 :: d0 :: d1 :: ((chain H (Personal.txBlocks H market actor k once)).words ++
          (nonce :: slot :: (market.words ++ inst.words))) := by
  obtain ⟨market,actor,inst,r,r',k,nonce,slot,once,next,next',mq,mb,d0,d1,a,b,c,d,u,v,w,u',v',w',
    pre,qa,post,qd,two,floorOK,guard,eff,e₁,e₂,e₃,paid,_,_,_,before,after,accepted,outs⟩ := semantics hs mem rec run entry ok
  obtain ⟨ok₁,ok₂,terms,ans,gain⟩ := projected_fill nb two before after paid accepted
  exact ⟨market,actor,inst,r,r',k,nonce,slot,once,next,next',mq,mb,d0,d1,a,b,c,d,u,v,w,u',v',w',
    pre,post,qa,qd,two,floorOK,guard,eff,e₁,e₂,e₃,ok₁,ok₂,terms,ans,gain,outs⟩

#assert_std_axioms projected_fill collect_owner single_fill

end PanZk.Zkvm.ProofFission.Lob.Shared
