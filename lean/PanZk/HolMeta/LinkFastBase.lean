import PanZk.HolMeta.LinkFastCheck
import PanZk.HolMeta.BoolDefsTrue

/-!
The base check on the shared store.

`baseOpenF` is `baseOpenB` on transfers: an open axiom's forgotten
conclusion is compared with each of `bool_defs`' axioms by `tmEqE`, which
walks the base axiom and the transfer together and erases nothing.
`linkFast_bool`: when `linkFast` succeeds and `baseOpenF` holds, the
conclusion of `linked_bool` holds for the definition list it built.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

mutual
/-- `tyBeq (eraseTy T) b`, without building the erasure. -/
def tyEqE : HolType → HolType → Bool
  | .mk _ k, .mk i' k' => 0 == i' && tyKindEqE k k'
def tyKindEqE : TyKind → TyKind → Bool
  | .var n, .var n' => n == n'
  | .op n p as, .op n' p' as' => n == n' && tyProvEqE p p' && tyListEqE as as'
  | _, _ => false
def tyProvEqE : TyProv → TyProv → Bool
  | .undef, .undef => true
  | .def pr vs, .def pr' vs' => tmEqE pr pr' && vs == vs'
  | _, _ => false
def tyListEqE : List HolType → List HolType → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => tyEqE t t' && tyListEqE ts ts'
  | _, _ => false
def cProvEqE : CProv → CProv → Bool
  | .undef, .undef => true
  | .def r, .def r' => tmEqE r r'
  | .abs n p, .abs n' p' => n == n' && tyProvEqE p p'
  | .rep n p, .rep n' p' => n == n' && tyProvEqE p p'
  | _, _ => false
/-- `tmBeq (eraseTm T) b`, without building the erasure. -/
def tmEqE : Term → Term → Bool
  | .mk _ k, .mk i' k' => 0 == i' && kindEqE k k'
def kindEqE : TKind → TKind → Bool
  | .const n p ty, .const n' p' ty' => n == n' && cProvEqE p p' && tyEqE ty ty'
  | .fvar n ty, .fvar n' ty' => n == n' && tyEqE ty ty'
  | .bvar i ty, .bvar i' ty' => i == i' && tyEqE ty ty'
  | .app f a ty, .app f' a' ty' => tmEqE f f' && tmEqE a a' && tyEqE ty ty'
  | .abs b x ty, .abs b' x' ty' => tyEqE b b' && tmEqE x x' && tyEqE ty ty'
  | _, _ => false
end

mutual
theorem tyEqE_eq : (T b : HolType) → tyEqE T b = tyBeq (eraseTy T) b
  | .mk _ k, .mk _ k' => by simp only [tyEqE, eraseTy, tyBeq, tyKindEqE_eq k k']
theorem tyKindEqE_eq : (k k' : TyKind) → tyKindEqE k k' = tyKindBeq (eraseTyKind k) k'
  | .var n, .var n' => by simp only [tyKindEqE, eraseTyKind, tyKindBeq]
  | .op n p as, .op n' p' as' => by
    simp only [tyKindEqE, eraseTyKind, tyKindBeq, tyProvEqE_eq p p', tyListEqE_eq as as']
  | .var _, .op _ _ _ => by simp only [tyKindEqE, eraseTyKind, tyKindBeq]
  | .op _ _ _, .var _ => by simp only [tyKindEqE, eraseTyKind, tyKindBeq]
theorem tyProvEqE_eq : (p p' : TyProv) → tyProvEqE p p' = tyProvBeq (eraseTyProv p) p'
  | .undef, .undef => by simp only [tyProvEqE, eraseTyProv, tyProvBeq]
  | .def pr vs, .def pr' vs' => by
    simp only [tyProvEqE, eraseTyProv, tyProvBeq, tmEqE_eq pr pr']
  | .undef, .def _ _ => by simp only [tyProvEqE, eraseTyProv, tyProvBeq]
  | .def _ _, .undef => by simp only [tyProvEqE, eraseTyProv, tyProvBeq]
theorem tyListEqE_eq : (as as' : List HolType) → tyListEqE as as' = tyListBeq (eraseTyList as) as'
  | [], [] => by simp only [tyListEqE, eraseTyList, tyListBeq]
  | t :: ts, t' :: ts' => by
    simp only [tyListEqE, eraseTyList, tyListBeq, tyEqE_eq t t', tyListEqE_eq ts ts']
  | [], _ :: _ => by simp only [tyListEqE, eraseTyList, tyListBeq]
  | _ :: _, [] => by simp only [tyListEqE, eraseTyList, tyListBeq]
theorem cProvEqE_eq : (p p' : CProv) → cProvEqE p p' = cProvBeq (eraseCProv p) p'
  | .undef, .undef => by simp only [cProvEqE, eraseCProv, cProvBeq]
  | .def r, .def r' => by simp only [cProvEqE, eraseCProv, cProvBeq, tmEqE_eq r r']
  | .abs n p, .abs n' p' => by simp only [cProvEqE, eraseCProv, cProvBeq, tyProvEqE_eq p p']
  | .rep n p, .rep n' p' => by simp only [cProvEqE, eraseCProv, cProvBeq, tyProvEqE_eq p p']
  | .undef, .def _ | .undef, .abs _ _ | .undef, .rep _ _
  | .def _, .undef | .def _, .abs _ _ | .def _, .rep _ _
  | .abs _ _, .undef | .abs _ _, .def _ | .abs _ _, .rep _ _
  | .rep _ _, .undef | .rep _ _, .def _ | .rep _ _, .abs _ _ => by
    simp only [cProvEqE, eraseCProv, cProvBeq]
theorem tmEqE_eq : (T b : Term) → tmEqE T b = tmBeq (eraseTm T) b
  | .mk _ k, .mk _ k' => by simp only [tmEqE, eraseTm, tmBeq, kindEqE_eq k k']
theorem kindEqE_eq : (k k' : TKind) → kindEqE k k' = kindBeq (eraseTKind k) k'
  | .const n p ty, .const n' p' ty' => by
    simp only [kindEqE, eraseTKind, kindBeq, cProvEqE_eq p p', tyEqE_eq ty ty']
  | .fvar n ty, .fvar n' ty' => by simp only [kindEqE, eraseTKind, kindBeq, tyEqE_eq ty ty']
  | .bvar i ty, .bvar i' ty' => by simp only [kindEqE, eraseTKind, kindBeq, tyEqE_eq ty ty']
  | .app f a ty, .app f' a' ty' => by
    simp only [kindEqE, eraseTKind, kindBeq, tmEqE_eq f f', tmEqE_eq a a', tyEqE_eq ty ty']
  | .abs b x ty, .abs b' x' ty' => by
    simp only [kindEqE, eraseTKind, kindBeq, tyEqE_eq b b', tmEqE_eq x x', tyEqE_eq ty ty']
  | .const .., .fvar .. | .const .., .bvar .. | .const .., .app .. | .const .., .abs ..
  | .fvar .., .const .. | .fvar .., .bvar .. | .fvar .., .app .. | .fvar .., .abs ..
  | .bvar .., .const .. | .bvar .., .fvar .. | .bvar .., .app .. | .bvar .., .abs ..
  | .app .., .const .. | .app .., .fvar .. | .app .., .bvar .. | .app .., .abs ..
  | .abs .., .const .. | .abs .., .fvar .. | .abs .., .bvar .. | .abs .., .app .. => by
    simp only [kindEqE, eraseTKind, kindBeq]
end

/-- `baseOpenB` on the transfers of the open axioms. -/
def baseOpenF (Lx : List (OTName × Term)) (u : List XAx) : Bool :=
  let lm := lmapOf Lx
  u.all (fun a => a.hs.isEmpty && topF lm a.c.e && BoolDefs.axioms.any fun b => tmEqE a.c.f b) &&
  BoolDefs.axioms.all fun b =>
    leafAllB (fun n p _ => isUndefB p && !(lm.contains n)) (fun _ _ => true) (fun _ => true) b

theorem baseOpenF_eq {g : Store} (Lx : List (OTName × Term)) {u : List XAx}
    (hu : ∀ a, a ∈ u → XAxOk g a) : baseOpenF Lx u = baseOpenB (eL Lx) (u.map XAx.ax) := by
  simp only [baseOpenF, baseOpenB, List.all_map]
  congr 1
  · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun a => imp_congr_right fun ha => ?_
    have ha' := hu a ha
    simp only [Function.comp]
    rw [← ha'.1, ← ha'.2.1, topDefB_eq Lx ha'.2.2.1.2.2.1, ← ha'.2.2.1.2.2.2]
    simp only [List.isEmpty_map, tmEqE_eq]
  · congr 1
    funext b
    refine leafAllB_congr (fun n p _ => ?_) (fun _ _ => rfl) (fun _ => rfl) b
    rw [lmapOf_contains]
    cases p <;> rfl

/-- The fast check with the base: every relabeled export of every article
holds in the base's model of definitions, with no hypothesis beyond the
two computations. -/
theorem linkFast_bool {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2) {order : List (List XThm) → List OTName}
    {Lx : List (OTName × Term)} {ls : List (List XThm)} {u : List XAx}
    (h : linkFast (arts.map Prod.snd) order = .ok (Lx, ls, u)) (hb : baseOpenF Lx u = true)
    (V : NeVar) :
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      Sat [relThm (envOf (eL Lx)) th] (tdModel holBase V)) ∧
    (∀ c r, envOf (eL Lx) c = some r → ∃ p, p ∈ arts ∧ ∃ th, th ∈ p.2.exports ∧
      ∃ rhs, DefTag.cdef c rhs ∈ th.defs ∧ r = relTm (envOf (eL Lx)) (eraseTm rhs)) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      InstAt (envOf (eL Lx)) (relThm (envOf (eL Lx)) th).2 ∧
        ∀ h, h ∈ (relThm (envOf (eL Lx)) th).1 → InstAt (envOf (eL Lx)) h) := by
  have hv := linkFast_sound hchk h
  -- the open axioms are transfers in the final store
  simp only [linkFast] at h
  split at h
  · cases h
  rename_i ls' xs hx
  split at h
  · rename_i u' hu'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hrs : ∀ r, r ∈ arts.map Prod.snd → ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact checkText_store (hchk p hp)
    obtain ⟨_, _, hok, _⟩ := xReports_ok _ hrs (empty_storeOk {}) hx
    have hu : ∀ a, a ∈ u' → XAxOk xs.g a := by
      intro a ha
      obtain ⟨l, hl, y, hy, hay⟩ := linkCheckX_mem hu' a ha
      exact (hok l hl y hy).2.2.2.2.2.2.1 a hay
    rw [baseOpenF_eq _ hu] at hb
    exact linked_bool hchk hv hb V
  · cases h

end PanZk.HolMeta
