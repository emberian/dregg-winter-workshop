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

/-! ## Leaf scans and the definition list -/

theorem leafAllB_erase (pc : OTName → CProv → HolType → Bool) (pf : OTName → HolType → Bool)
    (pt : HolType → Bool) : (t : Term) →
    leafAllB pc pf pt (eraseTm t) =
      leafAllB (fun n p ty => pc n (eraseCProv p) (eraseTy ty)) (fun n ty => pf n (eraseTy ty))
        (fun ty => pt (eraseTy ty)) t
  | .mk _ (.const _ _ _) => rfl
  | .mk _ (.fvar _ _) => rfl
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app f a _) => by
    simp only [eraseTm, eraseTKind, leafAllB, leafAllB_erase pc pf pt f, leafAllB_erase pc pf pt a]
  | .mk _ (.abs _ x _) => by
    simp only [eraseTm, eraseTKind, leafAllB, leafAllB_erase pc pf pt x]

theorem leafAllB_congr {pc pc' : OTName → CProv → HolType → Bool} {pf pf' : OTName → HolType → Bool}
    {pt pt' : HolType → Bool} (hc : ∀ n p ty, pc n p ty = pc' n p ty)
    (hf : ∀ n ty, pf n ty = pf' n ty) (ht : ∀ ty, pt ty = pt' ty) :
    (t : Term) → leafAllB pc pf pt t = leafAllB pc' pf' pt' t
  | .mk _ (.const n p ty) => hc n p ty
  | .mk _ (.fvar n ty) => hf n ty
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app f a _) => by
    simp only [leafAllB, leafAllB_congr hc hf ht f, leafAllB_congr hc hf ht a]
  | .mk _ (.abs b x _) => by
    simp only [leafAllB, ht b, leafAllB_congr hc hf ht x]

def isUndefB : CProv → Bool
  | .undef => true
  | _ => false

theorem isUndefB_erase : (p : CProv) → isUndefB (eraseCProv p) = isUndefB p
  | .undef => rfl
  | .def _ => rfl
  | .abs _ _ => rfl
  | .rep _ _ => rfl

/-- The definition list as the checks see it: names with their right-hand
sides erased. -/
def eL (Lx : List (OTName × Term)) : List (OTName × Term) := Lx.map fun e => (e.1, eraseTm e.2)

/-- The definition list as a map from names. -/
def lmapOf (Lx : List (OTName × Term)) : HashMap OTName Term :=
  Lx.foldl (fun m e => m.insert e.1 e.2) {}

theorem foldl_insert_get {m : HashMap OTName Term} : (Lx : List (OTName × Term)) → ∀ {n T},
    (Lx.foldl (fun m e => m.insert e.1 e.2) m).get? n = some T → m.get? n = some T ∨ (n, T) ∈ Lx
  | [], _, _, h => Or.inl h
  | e :: es, n, T, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_insert_get es h with h | h
    · rw [HashMap.get?_insert] at h
      split at h
      · rename_i he
        cases h
        exact Or.inr (by rw [← eq_of_beq he]; exact List.mem_cons_self)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldl_insert_contains {m : HashMap OTName Term} : (Lx : List (OTName × Term)) → ∀ {n},
    (Lx.foldl (fun m e => m.insert e.1 e.2) m).contains n = (m.contains n || Lx.any (·.1 == n))
  | [], _ => by simp
  | e :: es, n => by
    simp only [List.foldl_cons, foldl_insert_contains es, HashMap.contains_insert, List.any_cons]
    cases m.contains n <;> cases (e.1 == n) <;> simp

theorem lmapOf_mem {Lx : List (OTName × Term)} {n : OTName} {T : Term}
    (h : (lmapOf Lx).get? n = some T) : (n, T) ∈ Lx := by
  rcases foldl_insert_get Lx h with h | h
  · simp at h
  · exact h

theorem lmapOf_contains (Lx : List (OTName × Term)) (n : OTName) :
    (lmapOf Lx).contains n = (eL Lx).any (·.1 == n) := by
  simp only [lmapOf, foldl_insert_contains, eL, List.any_map, Function.comp_def]
  simp

/-- A name listed once is what the map gives for it. -/
theorem lmapOf_get_of_nodup : {Lx : List (OTName × Term)} → (Lx.map Prod.fst).Nodup →
    ∀ {n T}, (n, T) ∈ Lx → (lmapOf Lx).get? n = some T := by
  intro Lx
  suffices ∀ (m : HashMap OTName Term), (Lx.map Prod.fst).Nodup → ∀ {n T}, (n, T) ∈ Lx →
      (Lx.foldl (fun m e => m.insert e.1 e.2) m).get? n = some T from
    fun h n T hm => this {} h hm
  induction Lx with
  | nil => intro _ _ n T h; exact absurd h List.not_mem_nil
  | cons e es ih =>
    intro m hnd n T hm
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · -- the head: no later entry has its name
      suffices ∀ (m' : HashMap OTName Term), m'.get? n = some T → (∀ e', e' ∈ es → e'.1 ≠ n) →
          (es.foldl (fun m e => m.insert e.1 e.2) m').get? n = some T from
        this _ (by simp) (fun e' he' hn => by
          have hm := List.mem_map_of_mem (f := Prod.fst) he'
          rw [hn] at hm
          exact hnd.1 hm)
      intro m' hm' hno
      clear ih hm hnd
      induction es generalizing m' with
      | nil => exact hm'
      | cons e' es' ih' =>
        simp only [List.foldl_cons]
        refine ih' _ ?_ (fun e'' he'' => hno e'' (List.mem_cons_of_mem _ he''))
        rw [HashMap.get?_insert]
        have : (e'.1 == n) = false := by
          simpa using hno e' List.mem_cons_self
        simp only [this]
        exact hm'
    · exact ih _ hnd.2 hm

/-- Every leaf constant is undefined or named in the list, on a transfer. -/
def topF (lm : HashMap OTName Term) (t : Term) : Bool :=
  leafAllB (fun n p _ => isUndefB p || lm.contains n) (fun _ _ => true) (fun _ => true) t

theorem topDefB_eq (Lx : List (OTName × Term)) {T t : Term} (he : eraseTm T = eraseTm t) :
    topDefB (eL Lx) (eraseTm t) = topF (lmapOf Lx) T := by
  rw [← he, topDefB, leafAllB_erase, topF]
  refine leafAllB_congr (fun n p ty => ?_) (fun _ _ => rfl) (fun _ => rfl) T
  rw [lmapOf_contains]
  cases p <;> rfl

/-! ## Matching types in the shared store -/

def provEqG : TyProv → TyProv → Bool
  | .undef, .undef => true
  | .def pr vs, .def pr' vs' => pr.id == pr'.id && vs == vs'
  | _, _ => false

theorem provEqG_eq {g : Store} (hg : StoreOk g) : (p q : TyProv) → TyProvOk g p → TyProvOk g q →
    provEqG p q = tyProvBeq (eraseTyProv p) (eraseTyProv q)
  | .undef, .undef, _, _ => by simp [provEqG, eraseTyProv, tyProvBeq]
  | .undef, .def _ _, _, _ => by simp [provEqG, eraseTyProv, tyProvBeq]
  | .def _ _, .undef, _, _ => by simp [provEqG, eraseTyProv, tyProvBeq]
  | .def pr vs, .def pr' vs', hp, hq => by
    simp only [provEqG, eraseTyProv, tyProvBeq]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, tmBeq_iff]
    exact id_eq_iff hg hp hq

mutual
/-- Match a pattern against a type, both in the shared store, extending an
assignment; types are compared by id. -/
def tyMatchG : HolType → HolType → List (String × HolType) → Option (List (String × HolType))
  | .mk _ (.var v), ty, acc =>
    match acc.lookup v with
    | some t => if t.id == ty.id then some acc else none
    | none => some ((v, ty) :: acc)
  | .mk _ (.op n p as), .mk _ (.op n' p' as'), acc =>
    if n == n' && provEqG p p' then tyListMatchG as as' acc else none
  | .mk _ (.op _ _ _), .mk _ (.var _), _ => none
def tyListMatchG : List HolType → List HolType → List (String × HolType) →
    Option (List (String × HolType))
  | [], [], acc => some acc
  | p :: ps, t :: ts, acc =>
    match tyMatchG p t acc with
    | some acc' => tyListMatchG ps ts acc'
    | none => none
  | _, _, _ => none
end

def eraseAcc (acc : List (String × HolType)) : List (String × HolType) :=
  acc.map fun p => (p.1, eraseTy p.2)

theorem lookup_eraseAcc (v : String) : (acc : List (String × HolType)) →
    (eraseAcc acc).lookup v = (acc.lookup v).map eraseTy
  | [] => rfl
  | p :: ps => by
    simp only [eraseAcc, List.map_cons]
    unfold List.lookup
    cases v == p.1
    · exact lookup_eraseAcc v ps
    · rfl

theorem lookup_mem {v : String} : {acc : List (String × HolType)} → {t : HolType} →
    acc.lookup v = some t → (v, t) ∈ acc
  | [], _, h => by cases h
  | p :: ps, t, h => by
    unfold List.lookup at h
    cases hb : v == p.1 with
    | true =>
      rw [hb] at h
      cases h
      exact (eq_of_beq hb) ▸ List.mem_cons_self
    | false =>
      rw [hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

def AccOk (g : Store) (acc : List (String × HolType)) : Prop := ∀ p, p ∈ acc → tyImage g p.2

mutual
theorem tyMatchG_eq {g : Store} (hg : StoreOk g) : (P T : HolType) → (acc : List (String × HolType)) →
    tyImage g P → tyImage g T → AccOk g acc →
      (tyMatchG P T acc).map eraseAcc = tyMatchE (eraseTy P) (eraseTy T) (eraseAcc acc) ∧
        ∀ r, tyMatchG P T acc = some r → AccOk g r
  | .mk i (.var v), T, acc, _, hT, hacc => by
    simp only [tyMatchG, eraseTy, eraseTyKind, tyMatchE, lookup_eraseAcc]
    cases hl : acc.lookup v with
    | none =>
      refine ⟨by simp [eraseAcc], fun r hr => ?_⟩
      simp only [Option.some.injEq] at hr
      subst hr
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hT
      · exact hacc p hp
    | some t =>
      have ht := hacc _ (lookup_mem hl)
      simp only [Option.map_some]
      have hb : (t.id == T.id) = tyBeq (eraseTy t) (eraseTy T) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, tyBeq_iff]
        exact tyId_eq_iff hg ht hT
      rw [← hb]
      refine ⟨by split <;> simp, fun r hr => ?_⟩
      split at hr
      · cases hr; exact hacc
      · cases hr
  | .mk i (.op n p as), .mk i' (.op n' p' as'), acc, hP, hT, hacc => by
    have hPk := hg.tyOk _ hP
    have hTk := hg.tyOk _ hT
    simp only [HolType.kind] at hPk hTk
    simp only [tyMatchG, eraseTy, eraseTyKind, tyMatchE, beq_self_eq_true, Bool.true_and]
    rw [← provEqG_eq hg p p' hPk.1 hTk.1]
    split
    · exact tyListMatchG_eq hg as as' acc hPk.2 hTk.2 hacc
    · exact ⟨rfl, fun r hr => by cases hr⟩
  | .mk i (.op n p as), .mk i' (.var v), acc, _, _, _ => by
    simp only [tyMatchG, eraseTy, eraseTyKind, tyMatchE]
    exact ⟨rfl, fun r hr => by cases hr⟩
theorem tyListMatchG_eq {g : Store} (hg : StoreOk g) : (Ps Ts : List HolType) →
    (acc : List (String × HolType)) → (∀ a, a ∈ Ps → tyImage g a) → (∀ a, a ∈ Ts → tyImage g a) →
    AccOk g acc →
      (tyListMatchG Ps Ts acc).map eraseAcc =
          tyListMatchE (eraseTyList Ps) (eraseTyList Ts) (eraseAcc acc) ∧
        ∀ r, tyListMatchG Ps Ts acc = some r → AccOk g r
  | [], [], acc, _, _, hacc => by
    simp only [tyListMatchG, eraseTyList, tyListMatchE, Option.map_some]
    exact ⟨trivial, fun r hr => by cases hr; exact hacc⟩
  | p :: ps, t :: ts, acc, hP, hT, hacc => by
    simp only [tyListMatchG, eraseTyList, tyListMatchE]
    obtain ⟨h₁, h₂⟩ := tyMatchG_eq hg p t acc (hP p List.mem_cons_self) (hT t List.mem_cons_self) hacc
    rw [← h₁]
    cases hm : tyMatchG p t acc with
    | none => exact ⟨rfl, fun r hr => by cases hr⟩
    | some acc' =>
      simp only [Option.map_some]
      exact tyListMatchG_eq hg ps ts acc' (fun a ha => hP a (List.mem_cons_of_mem _ ha))
        (fun a ha => hT a (List.mem_cons_of_mem _ ha)) (h₂ acc' hm)
  | [], _ :: _, acc, _, _, _ => by
    simp only [tyListMatchG, eraseTyList, tyListMatchE]
    exact ⟨rfl, fun r hr => by cases hr⟩
  | _ :: _, [], acc, _, _, _ => by
    simp only [tyListMatchG, eraseTyList, tyListMatchE]
    exact ⟨rfl, fun r hr => by cases hr⟩
end

theorem tyMatchG_isSome {g : Store} (hg : StoreOk g) {P T : HolType} (hP : tyImage g P)
    (hT : tyImage g T) :
    (tyMatchG P T []).isSome = (tyMatchE (eraseTy P) (eraseTy T) []).isSome := by
  have := (tyMatchG_eq hg P T [] hP hT (fun _ h => absurd h List.not_mem_nil)).1
  simp only [eraseAcc, List.map_nil] at this
  rw [← this]
  cases tyMatchG P T [] <;> rfl

/-! ## The checks on transfers -/

/-- Every defined leaf constant is at an instance of its definition's type. -/
def instF (lm : HashMap OTName Term) (t : Term) : Bool :=
  leafAllB (fun n _ ty => match lm.get? n with
      | none => true
      | some T => (tyMatchG T.typeOf ty []).isSome)
    (fun _ _ => true) (fun _ => true) t

theorem instF_sound {g : Store} (hg : StoreOk g) {Lx : List (OTName × Term)}
    (hnd : (Lx.map Prod.fst).Nodup) (hL : ∀ e, e ∈ Lx → tmImage g e.2) :
    (T : Term) → tmImage g T → instF (lmapOf Lx) T = true → instOkB (eL Lx) (eraseTm T) = true
  | .mk i (.const n p ty), hT, h => by
    have hk := hg.tmOk _ hT
    simp only [Term.kind] at hk
    simp only [instF, leafAllB] at h
    simp only [instOkB, eraseTm, eraseTKind, leafAllB, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq]
    intro e he
    simp only [eL, List.mem_map] at he
    obtain ⟨⟨n', T'⟩, hm, rfl⟩ := he
    by_cases hn : n' = n
    · subst hn
      right
      rw [lmapOf_get_of_nodup hnd hm] at h
      rw [typeOf_erase, ← tyMatchG_isSome hg (typeOf_image hg (hL _ hm)) hk.2.1]
      exact h
    · exact Or.inl hn
  | .mk _ (.fvar _ _), _, _ => by simp [instOkB, eraseTm, eraseTKind, leafAllB]
  | .mk _ (.bvar _ _), _, _ => by simp [instOkB, eraseTm, eraseTKind, leafAllB]
  | .mk i (.app f a ty), hT, h => by
    have hk := hg.tmOk _ hT
    simp only [Term.kind] at hk
    simp only [instF, leafAllB, Bool.and_eq_true] at h
    simp only [instOkB, eraseTm, eraseTKind, leafAllB, Bool.and_eq_true]
    exact ⟨instF_sound hg hnd hL f hk.1 h.1, instF_sound hg hnd hL a hk.2.1 h.2⟩
  | .mk i (.abs b x ty), hT, h => by
    have hk := hg.tmOk _ hT
    simp only [Term.kind] at hk
    simp only [instF, leafAllB, Bool.and_eq_true] at h
    simp only [instOkB, eraseTm, eraseTKind, leafAllB, Bool.and_eq_true]
    exact ⟨trivial, instF_sound hg hnd hL x hk.2.1 h.2⟩

/-- `sameRel` on transfers. -/
def sameRelF (lm : HashMap OTName Term) (u v : XT) : Bool :=
  topF lm u.e && topF lm v.e && u.f.id == v.f.id

theorem sameRelF_eq {g : Store} (hg : StoreOk g) (Lx : List (OTName × Term)) {u v : XT}
    (hu : XTOk g u) (hv : XTOk g v) : sameRel (eL Lx) u.o v.o = sameRelF (lmapOf Lx) u v := by
  simp only [sameRel, sameRelF, topDefB_eq Lx hu.2.2.1, topDefB_eq Lx hv.2.2.1]
  congr 1
  rw [Bool.eq_iff_iff, tmBeq_iff, beq_iff_eq, ← hu.2.2.2, ← hv.2.2.2]
  exact (id_eq_iff hg hu.2.1 hv.2.1).symm

/-- `coversB` on transfers. -/
def coversF (lm : HashMap OTName Term) (y : XThm) (a : XAx) : Bool :=
  sameRelF lm y.c a.c && y.hs.all fun h' => a.hs.any fun h => sameRelF lm h' h

theorem coversF_eq {g : Store} (hg : StoreOk g) (Lx : List (OTName × Term)) {y : XThm} {a : XAx}
    (hy : XThmOk g y) (ha : XAxOk g a) : coversB (eL Lx) y.th a.ax = coversF (lmapOf Lx) y a := by
  simp only [coversB, coversF]
  rw [← hy.1, ← ha.1, sameRelF_eq hg Lx hy.2.2.2.2.1 ha.2.2.1, ← hy.2.1, ← ha.2.1]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_map, List.any_map, List.all_eq_true, List.any_eq_true, Function.comp]
  constructor
  · intro h h' hh'
    obtain ⟨x, hx, he⟩ := h h' hh'
    exact ⟨x, hx, (sameRelF_eq hg Lx (hy.2.2.2.2.2.1 h' hh') (ha.2.2.2 x hx)) ▸ he⟩
  · intro h h' hh'
    obtain ⟨x, hx, he⟩ := h h' hh'
    exact ⟨x, hx, (sameRelF_eq hg Lx (hy.2.2.2.2.2.1 h' hh') (ha.2.2.2 x hx)).symm ▸ he⟩

/-- `defOkB` on transfers. A type definition is refused, as `defOkB` refuses it. -/
def defOkF (lm : HashMap OTName Term) : XDef → Bool
  | .cdef n r => topF lm r.e && match lm.get? n with
    | some T => T.id == r.f.id
    | none => false
  | .tdef _ => false

theorem defOkF_sound {g : Store} (hg : StoreOk g) {Lx : List (OTName × Term)}
    (hL : ∀ e, e ∈ Lx → tmImage g e.2) {d : XDef} (hd : XDefOk g d)
    (h : defOkF (lmapOf Lx) d = true) : defOkB (eL Lx) d.orig = true := by
  cases d with
  | tdef => simp [defOkF] at h
  | cdef n r =>
    simp only [defOkF, Bool.and_eq_true] at h
    obtain ⟨htop, hm⟩ := h
    simp only [XDef.orig, defOkB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨by rw [topDefB_eq Lx hd.2.2.1]; exact htop, ?_⟩
    cases hT : (lmapOf Lx).get? n with
    | none => rw [hT] at hm; cases hm
    | some T =>
      rw [hT, beq_iff_eq] at hm
      have hmem := lmapOf_mem hT
      refine ⟨(n, eraseTm T), List.mem_map_of_mem hmem, rfl, ?_⟩
      rw [tmBeq_iff, ← hd.2.2.2]
      exact (id_eq_iff hg (hL _ hmem) hd.2.1).mp hm

end PanZk.HolMeta
