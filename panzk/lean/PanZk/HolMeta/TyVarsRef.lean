import PanZk.HolMeta.Close
import Dsig.Tactics.StdAxioms

/-!
The type variables `defineConst` checks.

`collectTyVarsTy` collects exactly the variables of a type, and the memoized
`collectTyVarsTm` collects at least the variables of the type of every
constant and free variable and of every binder of an interned term. What is
proved says nothing about the annotation on a bound index; for a closed
well-typed term that annotation is a binder's type. With these, the check that the right-hand side's
variables are among the type's says the definition is invariant: two type
substitutions that agree on the type agree on the term.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

/-- The variable `n` occurs in the type. -/
def OccTy (n : String) (t : HolType) : Prop := ¬ tyVarsAll (fun m => m ≠ n) t

theorem tyVarsAll_occ {P : String → Prop} {n : String} {t : HolType}
    (h : tyVarsAll P t) (ho : OccTy n t) : P n :=
  Classical.byContradiction fun hn =>
    ho (tyVarsAll_mono (fun m hm (he : m = n) => hn (he ▸ hm)) t h)

theorem TyIn.mono {P Q : String → Prop} (h : ∀ n, P n → Q n) {t : Term} (ht : TyIn P t) :
    TyIn Q t :=
  leafAll_mono (fun _ _ ty h' => tyVarsAll_mono h ty h')
    (fun _ ty h' => tyVarsAll_mono h ty h') (fun ty h' => tyVarsAll_mono h ty h') t ht

mutual
theorem collectTyVarsTy_mono {x : String} :
    (t : HolType) → (acc : HashSet String) → acc.contains x = true →
      (collectTyVarsTy t acc).contains x = true
  | .mk _ (.var n), acc, h => by
    simp only [collectTyVarsTy, HashSet.contains_insert, h, Bool.or_true]
  | .mk _ (.op _ _ args), acc, h => by
    simp only [collectTyVarsTy]
    exact collectTyVarsTyList_mono args acc h

theorem collectTyVarsTyList_mono {x : String} :
    (ts : List HolType) → (acc : HashSet String) → acc.contains x = true →
      (collectTyVarsTyList ts acc).contains x = true
  | [], _, h => by simpa [collectTyVarsTyList] using h
  | t :: ts, acc, h => by
    simp only [collectTyVarsTyList]
    exact collectTyVarsTyList_mono ts _ (collectTyVarsTy_mono t acc h)
end

mutual
theorem collectTyVarsTy_complete :
    (t : HolType) → (acc : HashSet String) →
      tyVarsAll (fun n => (collectTyVarsTy t acc).contains n = true) t
  | .mk _ (.var n), acc => by
    simp [tyVarsAll, collectTyVarsTy, HashSet.contains_insert]
  | .mk _ (.op _ _ args), acc => by
    simp only [tyVarsAll, collectTyVarsTy]
    exact collectTyVarsTyList_complete args acc

theorem collectTyVarsTyList_complete :
    (ts : List HolType) → (acc : HashSet String) →
      tyVarsAllList (fun n => (collectTyVarsTyList ts acc).contains n = true) ts
  | [], _ => trivial
  | t :: ts, acc => by
    simp only [tyVarsAllList, collectTyVarsTyList]
    exact ⟨tyVarsAll_mono (fun n hn => collectTyVarsTyList_mono ts _ hn) t
        (collectTyVarsTy_complete t acc),
      collectTyVarsTyList_complete ts _⟩
end

mutual
theorem collectTyVarsTy_sound {n : String} :
    (t : HolType) → (acc : HashSet String) → (collectTyVarsTy t acc).contains n = true →
      acc.contains n = true ∨ OccTy n t
  | .mk _ (.var m), acc, h => by
    simp only [collectTyVarsTy, HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
    cases h with
    | inl h =>
      subst h
      exact Or.inr fun hc => hc rfl
    | inr h => exact Or.inl h
  | .mk _ (.op _ _ args), acc, h => by
    simp only [collectTyVarsTy] at h
    cases collectTyVarsTyList_sound args acc h with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr fun hc => h hc

theorem collectTyVarsTyList_sound {n : String} :
    (ts : List HolType) → (acc : HashSet String) →
      (collectTyVarsTyList ts acc).contains n = true →
      acc.contains n = true ∨ ¬ tyVarsAllList (fun m => m ≠ n) ts
  | [], _, h => Or.inl (by simpa [collectTyVarsTyList] using h)
  | t :: ts, acc, h => by
    simp only [collectTyVarsTyList] at h
    cases collectTyVarsTyList_sound ts _ h with
    | inl h' =>
      cases collectTyVarsTy_sound t acc h' with
      | inl h'' => exact Or.inl h''
      | inr h'' => exact Or.inr fun hc => h'' hc.1
    | inr h' => exact Or.inr fun hc => h' hc.2
end

/-! ## Type DAG traversal

The two accumulators need only agree on membership. Completed ids denote types
whose variables are already in the accumulator, even across different leaves of a term. -/

private def TyCacheAgrees (s : Store) (a : TyVarCache) (b : HashSet String) : Prop :=
  (∀ x, a.2.contains x = b.contains x) ∧
    ∀ u, tyImage s u → a.1.contains u.id = true → tyVarsAll (fun n => b.contains n = true) u

private theorem emptyTyCache (s : Store) (b : HashSet String) : TyCacheAgrees s (∅, b) b :=
  ⟨fun _ => rfl, fun _ _ h => by simp at h⟩

private theorem TyCacheAgrees.record {s : Store} (hs : StoreOk s) {t : HolType}
    (ht : tyImage s t) {a : TyVarCache} {b : HashSet String} (h : TyCacheAgrees s a b)
    (hall : tyVarsAll (fun n => b.contains n = true) t) :
    TyCacheAgrees s (a.1.insert t.id, a.2) b := by
  refine ⟨h.1, fun u hu hmem => ?_⟩
  simp only [HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hmem
  rcases hmem with he | he
  · exact (hs.inv.tyUniq t u ht hu he) ▸ hall
  · exact h.2 u hu he

mutual
private theorem collectTyVarsTyMemo_spec {s : Store} (hs : StoreOk s) (t : HolType)
    (ht : tyImage s t) (a : TyVarCache) (b : HashSet String) (h : TyCacheAgrees s a b) :
    TyCacheAgrees s (collectTyVarsTyMemo t a) (collectTyVarsTy t b) := by
  unfold collectTyVarsTyMemo
  split
  · rename_i hit
    refine ⟨fun x => (h.1 x).trans ?_, fun u hu hu' =>
      tyVarsAll_mono (fun _ hx => collectTyVarsTy_mono t b hx) u (h.2 u hu hu')⟩
    rw [Bool.eq_iff_iff]
    refine ⟨collectTyVarsTy_mono t b, fun hx => ?_⟩
    rcases collectTyVarsTy_sound t b hx with hx | hx
    · exact hx
    · exact tyVarsAll_occ (h.2 t ht hit) hx
  · have hn := hs.tyOk t ht
    have hall := collectTyVarsTy_complete t b
    cases t with
    | mk i k =>
      cases k with
      | var n =>
        refine TyCacheAgrees.record hs ht (a := (a.1, a.2.insert n)) ?_ hall
        rw [collectTyVarsTy]
        refine ⟨fun x => ?_, fun u hu hu' => ?_⟩
        · simp only [HashSet.contains_insert, h.1]
        · exact tyVarsAll_mono (fun _ hx => by simp [HashSet.contains_insert, hx]) u (h.2 u hu hu')
      | op name prov args =>
        refine TyCacheAgrees.record hs ht (a := collectTyVarsTyListMemo args a) ?_ hall
        rw [collectTyVarsTy]
        exact collectTyVarsTyListMemo_spec hs args hn.2 a b h
termination_by sizeOf t
decreasing_by all_goals subst_vars; simp <;> omega

private theorem collectTyVarsTyListMemo_spec {s : Store} (hs : StoreOk s) (ts : List HolType)
    (ht : ∀ t, t ∈ ts → tyImage s t) (a : TyVarCache) (b : HashSet String) (h : TyCacheAgrees s a b) :
    TyCacheAgrees s (collectTyVarsTyListMemo ts a) (collectTyVarsTyList ts b) := by
  cases ts with
  | nil => simpa only [collectTyVarsTyListMemo, collectTyVarsTyList] using h
  | cons t ts =>
    rw [collectTyVarsTyListMemo, collectTyVarsTyList]
    exact collectTyVarsTyListMemo_spec hs ts (fun u hu => ht u (List.mem_cons_of_mem _ hu)) _ _
      (collectTyVarsTyMemo_spec hs t (ht t List.mem_cons_self) a b h)
termination_by sizeOf ts
end

/-- The memoized walk collects exactly the same set, for any starting set. -/
theorem collectTyVarsTyMemo_eq {s : Store} (hs : StoreOk s) {t : HolType} (ht : tyImage s t)
    (acc : HashSet String) :
    (collectTyVarsTyMemo t (∅, acc)).2.contains = (collectTyVarsTy t acc).contains :=
  funext (collectTyVarsTyMemo_spec hs t ht _ _ (emptyTyCache s acc)).1

private theorem collectTyVarsWalk_agrees {s : Store} (hs : StoreOk s) (t : Term) (ht : tmImage s t)
    (seen : HashSet Nat) (a : TyVarCache) (b : HashSet String) (h : TyCacheAgrees s a b) :
    (collectTyVarsTm.walk collectTyVarsTyMemo t seen a).1 = (collectTyVarsTm.go t seen b).1 ∧
      TyCacheAgrees s (collectTyVarsTm.walk collectTyVarsTyMemo t seen a).2
        (collectTyVarsTm.go t seen b).2 := by
  unfold collectTyVarsTm.go
  unfold collectTyVarsTm.walk
  by_cases hit : seen.contains t.id = true
  · rw [ite_eq_left hit, ite_eq_left hit]; exact ⟨rfl, h⟩
  simp only [ite_eq_right hit]
  have hn := hs.tmOk t ht
  cases t with
  | mk i k =>
    cases k with
    | const _ _ ty => exact ⟨rfl, collectTyVarsTyMemo_spec hs ty hn.2.1 _ _ h⟩
    | fvar _ ty | bvar _ ty => exact ⟨rfl, collectTyVarsTyMemo_spec hs ty hn _ _ h⟩
    | app f arg ty =>
      dsimp only [Term.id]
      have hf := collectTyVarsWalk_agrees hs f hn.1 (seen.insert i) a b h
      rw [hf.1]
      exact collectTyVarsWalk_agrees hs arg hn.2.1 _ _ _ hf.2
    | abs ty body _ =>
      exact collectTyVarsWalk_agrees hs body hn.2.1 (seen.insert i) _ _
        (collectTyVarsTyMemo_spec hs ty hn.1 a b h)
termination_by sizeOf t
decreasing_by all_goals subst_vars; simp <;> omega

theorem collectTyVarsTm_memo_eq {s : Store} (hs : StoreOk s) {t : Term} (ht : tmImage s t) :
    (collectTyVarsTm t).contains = (collectTyVarsTm.go t ∅ ∅).2.contains :=
  funext (collectTyVarsWalk_agrees hs t ht ∅ _ _ (emptyTyCache s ∅)).2.1

/-- A visited identifier belongs to a term that is still being traversed, or
to one whose type variables are all collected. -/
def TvInv (s : Store) (seen : HashSet Nat) (acc : HashSet String) (pend : List Term) : Prop :=
  ∀ u, tmImage s u → seen.contains u.id = true →
    u ∈ pend ∨ TyIn (fun n => acc.contains n = true) u

/-- Before the traversal no identifier is visited. -/
theorem tvInv_empty (s : Store) : TvInv s ∅ ∅ [] := fun _ _ h => by simp at h

theorem collectTyVarsTm_go {s : Store} (hs : StoreOk s) : ∀ (N : Nat) (t : Term), sizeOf t ≤ N →
    ∀ (seen : HashSet Nat) (acc : HashSet String) (pend : List Term),
    tmImage s t → (∀ p, p ∈ pend → sizeOf t < sizeOf p) → TvInv s seen acc pend →
    TvInv s (collectTyVarsTm.go t seen acc).1 (collectTyVarsTm.go t seen acc).2 pend ∧
      TyIn (fun n => (collectTyVarsTm.go t seen acc).2.contains n = true) t ∧
      (∀ x, acc.contains x = true → (collectTyVarsTm.go t seen acc).2.contains x = true) := by
  intro N
  induction N with
  | zero =>
    intro t hsz
    cases t
    simp at hsz
  | succ N ih =>
    intro t hsz seen acc pend ht hp hinv
    unfold collectTyVarsTm.go
    unfold collectTyVarsTm.walk
    by_cases hc : seen.contains t.id = true
    · rw [ite_eq_left hc]
      refine ⟨hinv, ?_, fun _ h => h⟩
      cases hinv t ht hc with
      | inl h => exact absurd (hp t h) (Nat.lt_irrefl _)
      | inr h => exact h
    · rw [ite_eq_right hc]
      have hn := hs.tmOk t ht
      have hseen : ∀ u, tmImage s u → (seen.insert t.id).contains u.id = true →
          u = t ∨ seen.contains u.id = true := by
        intro u hu hcu
        rw [HashSet.contains_insert] at hcu
        cases hbeq : (t.id == u.id) with
        | true =>
          have hid : t.id = u.id := by simpa using hbeq
          exact Or.inl (hs.inv.tmUniq u t hu ht hid.symm)
        | false =>
          rw [hbeq] at hcu
          exact Or.inr (by simpa using hcu)
      -- a leaf whose type is collected
      have leaf : ∀ ty, (TyIn (fun n => (collectTyVarsTy ty acc).contains n = true) t) →
          TvInv s (seen.insert t.id) (collectTyVarsTy ty acc) pend ∧
          TyIn (fun n => (collectTyVarsTy ty acc).contains n = true) t ∧
          (∀ x, acc.contains x = true → (collectTyVarsTy ty acc).contains x = true) := by
        intro ty hleaf
        refine ⟨?_, hleaf, fun x hx => collectTyVarsTy_mono ty acc hx⟩
        intro u hu hcu
        cases hseen u hu hcu with
        | inl h => exact Or.inr (h ▸ hleaf)
        | inr h =>
          cases hinv u hu h with
          | inl h' => exact Or.inl h'
          | inr h' => exact Or.inr (h'.mono fun x hx => collectTyVarsTy_mono ty acc hx)
      obtain ⟨i, kind⟩ := t
      cases kind with
      | const m prov ty => exact leaf ty (collectTyVarsTy_complete ty acc)
      | fvar m ty => exact leaf ty (collectTyVarsTy_complete ty acc)
      | bvar j ty => exact leaf ty trivial
      | app f a ty =>
        dsimp only
        have hsz' : sizeOf (Term.mk i (.app f a ty)) =
            1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
        have hinv₁ : TvInv s (seen.insert i) acc (Term.mk i (.app f a ty) :: pend) := by
          intro u hu hcu
          cases hseen u hu hcu with
          | inl h => exact Or.inl (h ▸ List.mem_cons_self)
          | inr h =>
            cases hinv u hu h with
            | inl h' => exact Or.inl (List.mem_cons_of_mem _ h')
            | inr h' => exact Or.inr h'
        have hpf : ∀ p, p ∈ Term.mk i (.app f a ty) :: pend → sizeOf f < sizeOf p := by
          intro p hp'
          cases hp' with
          | head => omega
          | tail _ h => have := hp p h; omega
        have hpa : ∀ p, p ∈ Term.mk i (.app f a ty) :: pend → sizeOf a < sizeOf p := by
          intro p hp'
          cases hp' with
          | head => omega
          | tail _ h => have := hp p h; omega
        obtain ⟨g₁, f₁, m₁⟩ := ih f (by omega) (seen.insert i) acc _ hn.1 hpf hinv₁
        obtain ⟨g₂, f₂, m₂⟩ := ih a (by omega) _ _ _ hn.2.1 hpa g₁
        refine ⟨?_, ⟨f₁.mono fun x hx => m₂ x hx, f₂⟩, fun x hx => m₂ x (m₁ x hx)⟩
        intro u hu hcu
        cases g₂ u hu hcu with
        | inl h =>
          cases h with
          | head => exact Or.inr ⟨f₁.mono fun x hx => m₂ x hx, f₂⟩
          | tail _ h => exact Or.inl h
        | inr h => exact Or.inr h
      | abs bty body ty =>
        dsimp only
        have hsz' : sizeOf (Term.mk i (.abs bty body ty)) =
            1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
        have hinv₁ : TvInv s (seen.insert i) (collectTyVarsTy bty acc)
            (Term.mk i (.abs bty body ty) :: pend) := by
          intro u hu hcu
          cases hseen u hu hcu with
          | inl h => exact Or.inl (h ▸ List.mem_cons_self)
          | inr h =>
            cases hinv u hu h with
            | inl h' => exact Or.inl (List.mem_cons_of_mem _ h')
            | inr h' => exact Or.inr (h'.mono fun x hx => collectTyVarsTy_mono bty acc hx)
        have hpb : ∀ p, p ∈ Term.mk i (.abs bty body ty) :: pend → sizeOf body < sizeOf p := by
          intro p hp'
          cases hp' with
          | head => omega
          | tail _ h => have := hp p h; omega
        obtain ⟨g₁, f₁, m₁⟩ := ih body (by omega) (seen.insert i) _ _ hn.2.1 hpb hinv₁
        have hbty : tyVarsAll (fun n =>
            (collectTyVarsTm.go body (seen.insert i) (collectTyVarsTy bty acc)).2.contains n = true)
            bty :=
          tyVarsAll_mono (fun n hn => m₁ n hn) bty (collectTyVarsTy_complete bty acc)
        refine ⟨?_, ⟨hbty, f₁⟩, fun x hx => m₁ x (collectTyVarsTy_mono bty acc hx)⟩
        intro u hu hcu
        cases g₁ u hu hcu with
        | inl h =>
          cases h with
          | head => exact Or.inr ⟨hbty, f₁⟩
          | tail _ h => exact Or.inl h
        | inr h => exact Or.inr h

/-- `collectTyVarsTm` returns the type variables of an interned term, and of every interned term
whose identifier its traversal visited. -/
theorem collectTyVarsTm_visited {s : Store} (hs : StoreOk s) {t : Term} (ht : tmImage s t) :
    TvInv s (collectTyVarsTm.go t ∅ ∅).1 (collectTyVarsTm t) [] ∧
      TyIn (fun n => (collectTyVarsTm t).contains n = true) t := by
  have h := collectTyVarsTm_go hs (sizeOf t) t (Nat.le_refl _) ∅ ∅ [] ht (fun _ h => by cases h) (tvInv_empty s)
  unfold TvInv
  simp only [collectTyVarsTm_memo_eq hs ht]
  exact ⟨h.1, h.2.1⟩

/-- `collectTyVarsTm` returns every type variable of the types of an interned
term's constants, free variables and binders. -/
theorem collectTyVarsTm_complete {s : Store} (hs : StoreOk s) {t : Term} (ht : tmImage s t) :
    TyIn (fun n => (collectTyVarsTm t).contains n = true) t := (collectTyVarsTm_visited hs ht).2

/-!
## Erasure keeps variables
-/

mutual
theorem tyVarsAll_erase {P : String → Prop} :
    (t : HolType) → tyVarsAll P t → tyVarsAll P (eraseTy t)
  | .mk _ (.var _), h => h
  | .mk _ (.op _ _ args), h => by
    simp only [eraseTy, eraseTyKind, tyVarsAll] at h ⊢
    exact tyVarsAllList_erase args h

theorem tyVarsAllList_erase {P : String → Prop} :
    (ts : List HolType) → tyVarsAllList P ts → tyVarsAllList P (eraseTyList ts)
  | [], _ => trivial
  | t :: ts, h => ⟨tyVarsAll_erase t h.1, tyVarsAllList_erase ts h.2⟩
end

mutual
theorem tyVarsAll_of_erase {P : String → Prop} :
    (t : HolType) → tyVarsAll P (eraseTy t) → tyVarsAll P t
  | .mk _ (.var _), h => h
  | .mk _ (.op _ _ args), h => by
    simp only [eraseTy, eraseTyKind, tyVarsAll] at h ⊢
    exact tyVarsAllList_of_erase args h

theorem tyVarsAllList_of_erase {P : String → Prop} :
    (ts : List HolType) → tyVarsAllList P (eraseTyList ts) → tyVarsAllList P ts
  | [], _ => trivial
  | t :: ts, h => ⟨tyVarsAll_of_erase t h.1, tyVarsAllList_of_erase ts h.2⟩
end

theorem tyIn_erase {P : String → Prop} : (t : Term) → TyIn P t → TyIn P (eraseTm t)
  | .mk _ (.const _ _ ty), h => tyVarsAll_erase ty h
  | .mk _ (.fvar _ ty), h => tyVarsAll_erase ty h
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨tyIn_erase f h.1, tyIn_erase a h.2⟩
  | .mk _ (.abs bty body _), h => ⟨tyVarsAll_erase bty h.1, tyIn_erase body h.2⟩

/-- A term with no collected free variable has no free variable after
erasure. -/
theorem closedTm_erase {acc : HashSet TmVarKey} (hacc : ∀ x, acc.contains x = false) :
    (t : Term) → FvIn acc t → closedTm (eraseTm t)
  | .mk _ (.const _ _ _), _ => trivial
  | .mk _ (.fvar n ty), h => by
    simp only [FvIn, leafAll] at h
    rw [hacc] at h
    cases h
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨closedTm_erase hacc f h.1, closedTm_erase hacc a h.2⟩
  | .mk _ (.abs _ body _), h => ⟨trivial, closedTm_erase hacc body h.2⟩

theorem cdefWF_of_checks {s : Store} (hs : StoreOk s) {rhs : Term} (ht : TmIn s [] rhs)
    (hc₁ : (collectFree rhs).isEmpty = true)
    (hc₂ : ((collectTyVarsTm rhs).all (collectTyVarsTy rhs.typeOf ∅).contains) = true) :
    CdefWF rhs := by
  refine ⟨closedTm_erase (fun _ => HashSet.contains_of_isEmpty hc₁) rhs
    (collectFree_complete hs ht.1), ht.2, ?_⟩
  intro P hP
  have hP' := tyVarsAll_of_erase _ hP
  have hall := HashSet.all_eq_true_iff_forall_mem.mp hc₂
  refine tyIn_erase rhs ((collectTyVarsTm_complete hs ht.1).mono fun n hn => ?_)
  have hin := hall n (HashSet.mem_iff_contains.mpr hn)
  cases collectTyVarsTy_sound _ ∅ hin with
  | inl h => simp at h
  | inr h => exact tyVarsAll_occ hP' h

-- Each arrow points at its predecessor twice. The two leaves of the application
-- share the same 49 type ids, including ids also used by the term traversal.
#guard
  let ty := (List.range 48).foldl (fun t i => HolType.mk (i + 1) (.op arrowName .undef [t, t]))
    (HolType.mk 0 (.var "A"))
  let tm := Term.mk 2 (.app (.mk 0 (.bvar 0 ty)) (.mk 1 (.bvar 1 ty)) ty)
  let (terms, types, vars) := collectTyVarsTm.walk collectTyVarsTyMemo tm ∅ (∅, ∅)
  terms.size == 3 && types.size == 49 && vars.size == 1 && vars.contains "A"

#assert_std_axioms collectTyVarsTyMemo_eq
#assert_std_axioms collectTyVarsTm_memo_eq
#assert_std_axioms collectTyVarsTm_complete

end PanZk.HolMeta
