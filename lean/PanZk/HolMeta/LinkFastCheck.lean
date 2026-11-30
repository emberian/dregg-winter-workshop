import PanZk.HolMeta.LinkFast

/-!
The link check over the shared store.

`linkFast` transfers every article's exports into one shared store
(`LinkFast`) and runs the checks of `linkValidate` there: equal erasures
are equal ids, so the terms are compared in constant time, and an
article's open axioms are found by looking up the exports of earlier
articles by the id of their conclusion. `linkFast_sound`: when it returns
a definition list and open axioms, `linkValidate` returns the same open
axioms for that list, so `linked_validated` and `linked_bool` apply.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

/-! ## Structural equality is reflexive -/

mutual
theorem tyBeq_refl : (a : HolType) → tyBeq a a = true
  | .mk i k => by simp only [tyBeq, beq_self_eq_true, tyKindBeq_refl k, Bool.and_self]
theorem tyKindBeq_refl : (a : TyKind) → tyKindBeq a a = true
  | .var n => by simp only [tyKindBeq, beq_self_eq_true]
  | .op n p as => by
    simp only [tyKindBeq, beq_self_eq_true, tyProvBeq_refl p, tyListBeq_refl as, Bool.and_self]
theorem tyProvBeq_refl : (a : TyProv) → tyProvBeq a a = true
  | .undef => by simp only [tyProvBeq]
  | .def pr vs => by simp only [tyProvBeq, tmBeq_refl pr, beq_self_eq_true, Bool.and_self]
theorem tyListBeq_refl : (a : List HolType) → tyListBeq a a = true
  | [] => by simp only [tyListBeq]
  | t :: ts => by simp only [tyListBeq, tyBeq_refl t, tyListBeq_refl ts, Bool.and_self]
theorem cProvBeq_refl : (a : CProv) → cProvBeq a a = true
  | .undef => by simp only [cProvBeq]
  | .def r => by simp only [cProvBeq, tmBeq_refl r]
  | .abs n p => by simp only [cProvBeq, beq_self_eq_true, tyProvBeq_refl p, Bool.and_self]
  | .rep n p => by simp only [cProvBeq, beq_self_eq_true, tyProvBeq_refl p, Bool.and_self]
theorem tmBeq_refl : (a : Term) → tmBeq a a = true
  | .mk i k => by simp only [tmBeq, beq_self_eq_true, kindBeq_refl k, Bool.and_self]
theorem kindBeq_refl : (a : TKind) → kindBeq a a = true
  | .const n p ty => by
    simp only [kindBeq, beq_self_eq_true, cProvBeq_refl p, tyBeq_refl ty, Bool.and_self]
  | .fvar n ty => by simp only [kindBeq, beq_self_eq_true, tyBeq_refl ty, Bool.and_self]
  | .bvar i ty => by simp only [kindBeq, beq_self_eq_true, tyBeq_refl ty, Bool.and_self]
  | .app f a ty => by simp only [kindBeq, tmBeq_refl f, tmBeq_refl a, tyBeq_refl ty, Bool.and_self]
  | .abs b x ty => by simp only [kindBeq, tyBeq_refl b, tmBeq_refl x, tyBeq_refl ty, Bool.and_self]
end

theorem tmBeq_iff {a b : Term} : tmBeq a b = true ↔ a = b :=
  ⟨tmBeq_eq a b, fun h => h ▸ tmBeq_refl a⟩

theorem tyBeq_iff {a b : HolType} : tyBeq a b = true ↔ a = b :=
  ⟨tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩

/-- In a well-formed store, interned terms have the same id exactly when
they erase alike. -/
theorem id_eq_iff {g : Store} (hg : StoreOk g) {a b : Term} (ha : tmImage g a)
    (hb : tmImage g b) : a.id = b.id ↔ eraseTm a = eraseTm b :=
  ⟨fun h => by rw [hg.inv.tmUniq a b ha hb h], fun h => by rw [eraseTm_inj hg ha hb h]⟩

theorem tyId_eq_iff {g : Store} (hg : StoreOk g) {a b : HolType} (ha : tyImage g a)
    (hb : tyImage g b) : a.id = b.id ↔ eraseTy a = eraseTy b :=
  ⟨fun h => by rw [hg.inv.tyUniq a b ha hb h], fun h => by rw [eraseTy_inj hg ha hb h]⟩

/-- An accepted article's exports are well-formed theorems of one store. -/
theorem checkText_store {text : String} {r : Report} (h : checkText text = .ok r) :
    ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th := by
  unfold checkText at h
  cases ht : tokenize text with
  | error e => simp [ht, bind, Except.bind] at h
  | ok toks =>
    cases hv : consumeVersion toks with
    | error e => simp [ht, hv, bind, Except.bind] at h
    | ok vt =>
      obtain ⟨v, toks'⟩ := vt
      simp only [ht, hv, bind, Except.bind] at h
      cases hd : EStateM.run (drive v toks') (Store.empty {}) with
      | error e s => simp [hd] at h
      | ok r' s' =>
        simp only [hd] at h
        cases h
        obtain ⟨hi, hexp⟩ := drive_inv empty_inv hd
        refine ⟨s', hi.ok, fun th hth => ?_⟩
        rw [hexp] at hth
        exact hi.exports th (List.mem_reverse.mp hth)

/-! ## Transferring the exports -/

/-- An article term with its transfer and its forgotten transfer. -/
structure XT where
  o : Term
  e : Term
  f : Term

def XTOk (g : Store) (x : XT) : Prop :=
  tmImage g x.e ∧ tmImage g x.f ∧ eraseTm x.e = eraseTm x.o ∧ eraseTm x.f = forgetC (eraseTm x.o)

theorem XTOk.mono {g g' : Store} (h : Ext g g') {x : XT} (hx : XTOk g x) : XTOk g' x :=
  ⟨h.tm _ hx.1, h.tm _ hx.2.1, hx.2.2⟩

structure XAx where
  ax : Ax
  c : XT
  hs : List XT

def XAxOk (g : Store) (x : XAx) : Prop :=
  x.c.o = x.ax.concl ∧ x.hs.map XT.o = x.ax.hyps ∧ XTOk g x.c ∧ ∀ h, h ∈ x.hs → XTOk g h

inductive XDef where
  | cdef (n : OTName) (r : XT)
  | tdef (d : DefTag)

def XDef.orig : XDef → DefTag
  | .cdef n r => .cdef n r.o
  | .tdef d => d

def XDefOk (g : Store) : XDef → Prop
  | .cdef _ r => XTOk g r
  | .tdef _ => True

structure XThm where
  th : Thm
  c : XT
  hs : List XT
  axs : List XAx
  defs : List XDef

def XThmOk (g : Store) (x : XThm) : Prop :=
  x.c.o = x.th.concl ∧ x.hs.map XT.o = x.th.hyps ∧ x.axs.map XAx.ax = x.th.axioms ∧
    x.defs.map XDef.orig = x.th.defs ∧ XTOk g x.c ∧ (∀ h, h ∈ x.hs → XTOk g h) ∧
    (∀ a, a ∈ x.axs → XAxOk g a) ∧ ∀ d, d ∈ x.defs → XDefOk g d

theorem XAxOk.mono {g g' : Store} (h : Ext g g') {x : XAx} (hx : XAxOk g x) : XAxOk g' x :=
  ⟨hx.1, hx.2.1, hx.2.2.1.mono h, fun y hy => (hx.2.2.2 y hy).mono h⟩

theorem XDefOk.mono {g g' : Store} (h : Ext g g') : {x : XDef} → XDefOk g x → XDefOk g' x
  | .cdef _ _, hx => XTOk.mono h hx
  | .tdef _, _ => trivial

theorem XThmOk.mono {g g' : Store} (h : Ext g g') {x : XThm} (hx : XThmOk g x) : XThmOk g' x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1.mono h,
    fun y hy => (hx.2.2.2.2.2.1 y hy).mono h, fun y hy => (hx.2.2.2.2.2.2.1 y hy).mono h,
    fun y hy => (hx.2.2.2.2.2.2.2 y hy).mono h⟩

def xMap {α β : Type} (f : α → XM β) : List α → XM (List β)
  | [] => return []
  | a :: as => return (← f a) :: (← xMap f as)

theorem xMap_ok {s : Store} {α β : Type} {f : α → XM β} {P : α → Prop} {Q : Store → β → Prop}
    {proj : β → α} (hQ : ∀ {g g' : Store} {b : β}, Ext g g' → Q g b → Q g' b)
    (hf : ∀ a, P a → ∀ {xs xs' : XS} {b : β}, XInv s xs → f a xs = .ok b xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ Q xs'.g b ∧ proj b = a) :
    ∀ (l : List α), (∀ a, a ∈ l → P a) → ∀ {xs xs' : XS} {l' : List β}, XInv s xs →
      xMap f l xs = .ok l' xs' →
        XInv s xs' ∧ Ext xs.g xs'.g ∧ (∀ b, b ∈ l' → Q xs'.g b) ∧ l'.map proj = l
  | [], _, xs, xs', l', hx, h => by
    simp only [xMap] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx, Ext.refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | a :: as, hP, xs, xs', l', hx, h => by
    simp only [xMap] at h
    obtain ⟨b, s₁, hb, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hQb, hpb⟩ := hf a (hP a List.mem_cons_self) hx hb
    obtain ⟨bs, s₂, hbs, h⟩ := xbind_ok h
    obtain ⟨hx₂, he₂, hQbs, hpbs⟩ :=
      xMap_ok (Q := Q) (proj := proj) (P := P) hQ hf as (fun a' ha' => hP a' (List.mem_cons_of_mem _ ha')) hx₁ hbs
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    refine ⟨hx₂, he₁.trans he₂, fun b' hb' => ?_, by simp only [List.map_cons, hpb, hpbs]⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hQ he₂ hQb
    · exact hQbs b' hb'

def xT (t : Term) : XM XT := do
  let e ← xTm t
  let f ← xF t
  return ⟨t, e, f⟩

theorem xT_ok {s : Store} (hs : StoreOk s) (t : Term) (ht : tmImage s t) {xs xs' : XS} {x : XT}
    (hx : XInv s xs) (h : xT t xs = .ok x xs') :
    XInv s xs' ∧ Ext xs.g xs'.g ∧ XTOk xs'.g x ∧ x.o = t := by
  simp only [xT] at h
  obtain ⟨e, s₁, he, h⟩ := xbind_ok h
  obtain ⟨hx₁, he₁, heim, hee⟩ := xTm_ok hs t hx ht he
  obtain ⟨f, s₂, hf, h⟩ := xbind_ok h
  obtain ⟨hx₂, he₂, hfim, hfe⟩ := xF_ok hs t hx₁ ht hf
  obtain ⟨rfl, rfl⟩ := xpure_ok h
  exact ⟨hx₂, he₁.trans he₂, ⟨he₂.tm _ heim, hfim, hee, hfe⟩, rfl⟩

def xAx (a : Ax) : XM XAx := do
  let c ← xT a.concl
  let hs ← xMap xT a.hyps
  return ⟨a, c, hs⟩

theorem xAx_ok {s : Store} (hs : StoreOk s) (a : Ax) (ha : AxOk s a) {xs xs' : XS} {x : XAx}
    (hx : XInv s xs) (h : xAx a xs = .ok x xs') :
    XInv s xs' ∧ Ext xs.g xs'.g ∧ XAxOk xs'.g x ∧ x.ax = a := by
  simp only [xAx] at h
  obtain ⟨c, s₁, hc, h⟩ := xbind_ok h
  obtain ⟨hx₁, he₁, hcok, hco⟩ := xT_ok hs _ ha.1 hx hc
  obtain ⟨hl, s₂, hhl, h⟩ := xbind_ok h
  obtain ⟨hx₂, he₂, hlok, hlo⟩ := xMap_ok (Q := XTOk) (proj := XT.o) (P := tmImage s)
    (fun he hq => XTOk.mono he hq) (fun t ht _ _ _ hx h => xT_ok hs t ht hx h) a.hyps ha.2 hx₁ hhl
  obtain ⟨rfl, rfl⟩ := xpure_ok h
  exact ⟨hx₂, he₁.trans he₂, ⟨hco, hlo, hcok.mono he₂, hlok⟩, rfl⟩

def xDef : DefTag → XM XDef
  | .cdef n r => return .cdef n (← xT r)
  | d => return .tdef d

theorem xDef_ok {s : Store} (hs : StoreOk s) (d : DefTag) (hd : DefOk s d) {xs xs' : XS}
    {x : XDef} (hx : XInv s xs) (h : xDef d xs = .ok x xs') :
    XInv s xs' ∧ Ext xs.g xs'.g ∧ XDefOk xs'.g x ∧ x.orig = d := by
  cases d with
  | cdef n r =>
    simp only [xDef] at h
    obtain ⟨y, s₁, hy, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hyok, hyo⟩ := xT_ok hs r hd.cdef_inv.1 hx hy
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, hyok, by simp only [XDef.orig, hyo]⟩
  | tdef =>
    simp only [xDef] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx, Ext.refl _, trivial, rfl⟩

def xThm (th : Thm) : XM XThm := do
  let c ← xT th.concl
  let hs ← xMap xT th.hyps
  let axs ← xMap xAx th.axioms
  let defs ← xMap xDef th.defs
  return ⟨th, c, hs, axs, defs⟩

theorem xThm_ok {s : Store} (hs : StoreOk s) (th : Thm) (hth : ThmOk s th) {xs xs' : XS}
    {x : XThm} (hx : XInv s xs) (h : xThm th xs = .ok x xs') :
    XInv s xs' ∧ Ext xs.g xs'.g ∧ XThmOk xs'.g x ∧ x.th = th := by
  simp only [xThm] at h
  obtain ⟨c, s₁, hc, h⟩ := xbind_ok h
  obtain ⟨hx₁, he₁, hcok, hco⟩ := xT_ok hs _ hth.concl hx hc
  obtain ⟨hl, s₂, hhl, h⟩ := xbind_ok h
  obtain ⟨hx₂, he₂, hlok, hlo⟩ := xMap_ok (Q := XTOk) (proj := XT.o) (P := tmImage s)
    (fun he hq => XTOk.mono he hq) (fun t ht _ _ _ hx h => xT_ok hs t ht hx h) th.hyps hth.hyps
    hx₁ hhl
  obtain ⟨al, s₃, hal, h⟩ := xbind_ok h
  obtain ⟨hx₃, he₃, halok, halo⟩ := xMap_ok (Q := XAxOk) (proj := XAx.ax) (P := AxOk s)
    (fun he hq => XAxOk.mono he hq) (fun a ha _ _ _ hx h => xAx_ok hs a ha hx h) th.axioms hth.axs
    hx₂ hal
  obtain ⟨dl, s₄, hdl, h⟩ := xbind_ok h
  obtain ⟨hx₄, he₄, hdlok, hdlo⟩ := xMap_ok (Q := XDefOk) (proj := XDef.orig) (P := DefOk s)
    (fun he hq => XDefOk.mono he hq) (fun d hd _ _ _ hx h => xDef_ok hs d hd hx h) th.defs hth.defs
    hx₃ hdl
  obtain ⟨rfl, rfl⟩ := xpure_ok h
  have e₂₄ := he₃.trans he₄
  exact ⟨hx₄, he₁.trans (he₂.trans e₂₄),
    ⟨hco, hlo, halo, hdlo, (hcok.mono he₂).mono e₂₄, fun y hy => (hlok y hy).mono e₂₄,
      fun y hy => (halok y hy).mono he₄, hdlok⟩, rfl⟩

/-- Every export of one article, with fresh memo tables for its ids. -/
def xReport (r : Report) : XM (List XThm) := do
  modify fun xs => { xs with mE := {}, mF := {}, mT := {} }
  xMap xThm r.exports

theorem xReport_ok {r : Report} {s : Store} (hs : StoreOk s) (hr : ∀ th, th ∈ r.exports → ThmOk s th)
    {xs xs' : XS} {l : List XThm} (hg : StoreOk xs.g) (h : xReport r xs = .ok l xs') :
    StoreOk xs'.g ∧ Ext xs.g xs'.g ∧ (∀ x, x ∈ l → XThmOk xs'.g x) ∧ l.map XThm.th = r.exports := by
  simp only [xReport] at h
  obtain ⟨u, s₁, hm, h⟩ := xbind_ok h
  have h₁ := xmodify_ok hm
  subst h₁
  have hx : XInv s { xs with mE := {}, mF := {}, mT := {} } :=
    ⟨hg, fun i T hm => by simp at hm, fun i T hm => by simp at hm, fun i T hm => by simp at hm⟩
  obtain ⟨hx', he, hok, ho⟩ := xMap_ok (Q := XThmOk) (proj := XThm.th) (P := ThmOk s)
    (fun he hq => XThmOk.mono he hq) (fun th hth _ _ _ hx h => xThm_ok hs th hth hx h) r.exports hr
    hx h
  exact ⟨hx'.g, he, hok, ho⟩

def xReports : List Report → XM (List (List XThm))
  | [] => return []
  | r :: rs => return (← xReport r) :: (← xReports rs)

theorem xReports_ok : (rs : List Report) →
    (∀ r, r ∈ rs → ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th) →
    ∀ {xs xs' : XS} {ls : List (List XThm)}, StoreOk xs.g → xReports rs xs = .ok ls xs' →
      StoreOk xs'.g ∧ Ext xs.g xs'.g ∧ (∀ l, l ∈ ls → ∀ x, x ∈ l → XThmOk xs'.g x) ∧
        ls.map (List.map XThm.th) = rs.map Report.exports
  | [], _, xs, xs', ls, hg, h => by
    simp only [xReports] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hg, Ext.refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | r :: rs, hrs, xs, xs', ls, hg, h => by
    simp only [xReports] at h
    obtain ⟨l, s₁, hl, h⟩ := xbind_ok h
    obtain ⟨s, hs, hr⟩ := hrs r List.mem_cons_self
    obtain ⟨hg₁, he₁, hlok, hlo⟩ := xReport_ok hs hr hg hl
    obtain ⟨ls', s₂, hls, h⟩ := xbind_ok h
    obtain ⟨hg₂, he₂, hlsok, hlso⟩ :=
      xReports_ok rs (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) hg₁ hls
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    refine ⟨hg₂, he₁.trans he₂, fun l' hl' x hx => ?_, by simp only [List.map_cons, hlo, hlso]⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact (hlok x hx).mono he₂
    · exact hlsok l' hl' x hx

end PanZk.HolMeta
