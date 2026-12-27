-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelEntries
import PanZk.ZkLean.KernelSets

/-!
Nonrecursive inductives as sums of products. A constructor selects a summand.
Its fields are elements of the previously interpreted sets, which may be empty.
The carrier includes exactly those tuples. The recursor selects the corresponding
minor premise and applies it to the fields. No default constructor is needed.
-/

namespace PanZk.ZkLean.KernelGrammar

open PanZk.ZkLean PanZk.ZkLean.KernelData
open PanZk.ZkLean.KernelModel hiding val entries constVal
open Rep

set_option autoImplicit false
set_option maxHeartbeats 800000

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-- The small subsets of the numbers, including the empty set. -/
class CodeSets (M : SetModel.{w} N) where
  carrier : (Nat → Prop) → M.V
  small : ∀ P, M.El (carrier P) (M.U 1)
  mem : ∀ P x, M.El x (carrier P) ↔ ∃ n, P n ∧ x = M.num n
  data : ∀ P, carrier P ≠ M.tr
  notPi : ∀ P f A B, M.El f (M.pi A B) → M.pi A B ≠ carrier P

namespace Concrete
open KernelSets

noncomputable def codes (P : Nat → Prop) : ZF.{3} :=
  ty (KernelSets.fam fun n : ULift.{3} {n // P n} => nm n.down.val)

theorem mem_codes (P : Nat → Prop) (x : ZF.{3}) :
    El x (codes P) ↔ ∃ n, P n ∧ x = nm n := by
  rw [codes, el_ty, mem_fam]
  exact ⟨fun ⟨⟨⟨n, h⟩⟩, e⟩ => ⟨n, h, e.symm⟩, fun ⟨n, h, e⟩ => ⟨⟨⟨n, h⟩⟩, e.symm⟩⟩

noncomputable instance : CodeSets threeUniverses where
  carrier := codes
  small := fun P => el_U.2 ⟨_, rfl, small_fam (ι := {n // P n}) (f := fun n => nm n.val)
    (fun n => (small_enc 2).pr (small_enc n.val))⟩
  mem := mem_codes
  data := fun P e => by
    have h : El pt (codes P) := e.symm ▸ (el_tr pt).2 rfl
    obtain ⟨n, _, he⟩ := (mem_codes _ _).1 h
    exact tag_ne (by decide) he
  notPi := fun P f A B hf e => by
    have he : El f (codes P) := e ▸ hf
    obtain ⟨n, _, h⟩ := (mem_codes _ _).1 he
    by_cases k : f = pt
    · exact tag_ne (by decide) (h.symm.trans k)
    · obtain ⟨G, h'⟩ := fn_of hf k
      exact tag_ne (by decide) (h.symm.trans h')

end Concrete

/-- A possible field type. Every value has a number, but not every number
has to be a value. -/
def FieldSet (M : SetModel.{w} N) (A : M.V) : Prop :=
  M.El A (M.U 1) ∧ ∀ x, M.El x A → M.El x M.nat

namespace Family

variable [CodeSets M]

abbrev Field := Nat × List Fld
abbrev Domains (M : SetModel.{w} N) := Fld → M.V

noncomputable def index (j : Nat) (xs : List M.V) : Nat :=
  pr j (tup (xs.map (r (M := M) (T := Nat))))

noncomputable def pack (j : Nat) (xs : List M.V) : M.V := M.num (index (M := M) j xs)

/-- A disjoint sum, one Cartesian product per constructor. -/
def valid (S : Data) (X : Domains M) (n : Nat) : Prop :=
  ∃ j p, S.ctors[j]? = some p ∧ ∃ xs, Els (M := M) xs (p.2.map X) ∧ n = index (M := M) j xs

def space (S : Data) (X : Domains M) : M.V := CodeSets.carrier (M := M) (valid S X)

theorem mem {S : Data} {X : Domains M} {x : M.V} : M.El x (space S X) ↔
    ∃ j p, S.ctors[j]? = some p ∧ ∃ xs, Els xs (p.2.map X) ∧ x = pack j xs := by
  rw [space, CodeSets.mem]
  exact ⟨fun ⟨_, ⟨j, p, hj, xs, hx, rfl⟩, e⟩ => ⟨j, p, hj, xs, hx, e⟩,
    fun ⟨j, p, hj, xs, hx, e⟩ => ⟨_, ⟨j, p, hj, xs, hx, rfl⟩, e⟩⟩

theorem fieldSet (S : Data) (X : Domains M) : FieldSet M (space S X) := by
  refine ⟨CodeSets.small _, fun x hx => ?_⟩
  obtain ⟨n, _, e⟩ := (CodeSets.mem _ _).1 hx
  exact (M.el_nat _).2 ⟨n, e⟩

/-- Enumerations have precisely one value per index in Fin k. This also
applies at k = 0, with no appeal to an inhabitant of the carrier. -/
theorem enumeration (S : Data) (X : Domains M) (h : ∀ p ∈ S.ctors, p.2 = []) (x : M.V) :
    M.El x (space S X) ↔ ∃ j : Fin S.n, x = pack j.val [] := by
  rw [mem]
  constructor
  · rintro ⟨j, p, hp, xs, hx, rfl⟩
    have hl := hx.len
    rw [h p (List.mem_of_getElem? hp)] at hl
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hl
    exact ⟨⟨j, (Data.fs_get hp).1⟩, rfl⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩
    refine ⟨j, _, List.getElem?_eq_getElem hj, [], ?_, rfl⟩
    rw [h _ (List.getElem_mem hj)]
    exact trivial

omit [CodeSets M] in
theorem enum_inj {a b : Nat} (h : pack (M := M) a [] = pack b []) : a = b := by
  unfold pack at h
  have e := congrArg unpr (M.num_inj _ _ h)
  simp only [index, unpr_pr, Prod.mk.injEq] at e
  exact e.1

noncomputable def tag (x : M.V) : Nat := (unpr (r (M := M) (T := Nat) x)).1
noncomputable def fields (k : Nat) (x : M.V) : List M.V :=
  (untup k (unpr (r (M := M) (T := Nat) x)).2).map M.num

omit [CodeSets M] in
theorem tag_pack (j : Nat) (xs : List M.V) : tag (M := M) (pack j xs) = j := by
  change (unpr (r (M := M) (T := Nat) (c (index (M := M) j xs)))).1 = j
  rw [rc, index, unpr_pr]

omit [CodeSets M] in
theorem fields_pack {X : Domains M} (j : Nat) {xs : List M.V} {fs : List Fld}
    (hf : ∀ f ∈ fs, FieldSet M (X f)) (hx : Els xs (fs.map X)) :
    fields (M := M) fs.length (pack j xs) = xs := by
  have hl : (xs.map (r (M := M) (T := Nat))).length = fs.length := by
    rw [List.length_map, hx.len, List.length_map]
  change (untup fs.length (unpr (r (M := M) (T := Nat) (c (index (M := M) j xs)))).2).map M.num = xs
  rw [rc, index, unpr_pr, ← hl, untup_tup]
  have aux : ∀ (ts : List Fld) (ys : List M.V), (∀ f ∈ ts, FieldSet M (X f)) →
      Els ys (ts.map X) → (ys.map (r (M := M) (T := Nat))).map M.num = ys := by
    intro ts
    induction ts with
    | nil =>
      intro ys _ hy
      cases ys with
      | nil => rfl
      | cons => exact hy.elim
    | cons f ts ih =>
      rintro (_ | ⟨y, ys⟩) h hy
      · exact hy.elim
      · have head : M.num (r (M := M) (T := Nat) y) = y :=
          cr (T := Nat) y ((h f List.mem_cons_self).2 y hy.1)
        rw [List.map_cons, List.map_cons, head, ih ys (fun g hg => h g (List.mem_cons_of_mem _ hg)) hy.2]
  exact aux fs xs hf hx

/-- The constructor of a structure is a bijection on its product of field sets. -/
theorem product (S : Data) (X : Domains M) (k : Nat) (fs : List Fld) (hs : S.ctors = [(k, fs)])
    (hf : ∀ f ∈ fs, FieldSet M (X f)) (x : M.V) :
    M.El x (space S X) ↔ ∃ xs, Els xs (fs.map X) ∧ x = pack 0 xs ∧ fields fs.length x = xs := by
  rw [mem, hs]
  constructor
  · rintro ⟨(_ | j), p, hp, xs, hx, rfl⟩
    · obtain rfl := Option.some.inj hp
      exact ⟨xs, hx, rfl, fields_pack 0 hf hx⟩
    · simp at hp
  · rintro ⟨xs, hx, e, _⟩
    exact ⟨0, _, rfl, xs, hx, e⟩

/-! ## Constructors, minor premises and elimination -/

variable (S : Data) (X : Domains M)

noncomputable def constructorV (j : Nat) (fs : List Fld) : Pt M :=
  (lamN (fs.map X) [] (pack j), piN (fs.map X) (space S X))

def motive (u : Nat) : M.V := M.pi (space S X) fun _ => M.U u

noncomputable def minor (m : M.V) (j : Nat) : List M.V → List Fld → M.V
  | xs, [] => M.app m (pack j xs)
  | xs, f :: fs => M.pi (X f) fun x => minor m j (xs ++ [x]) fs

noncomputable def minors (m : M.V) : Nat → List Field → List M.V
  | _, [] => []
  | j, p :: ps => minor X m j [] p.2 :: minors m (j + 1) ps

noncomputable def reduce (hs : List M.V) (x : M.V) : M.V :=
  let j := tag (M := M) x
  apps (M := M) (hs.getD j M.pt) (fields (S.fs j).length x)

noncomputable def recursorV (u : Nat) : Pt M :=
  (M.lam (motive S X u) fun m => lamN (minors X m 0 S.ctors) [] fun hs => M.lam (space S X) (reduce S hs),
   M.pi (motive S X u) fun m => piN (minors X m 0 S.ctors) (M.pi (space S X) (M.app m)))

variable {S X} {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-- A field is a closed constant for an already modeled type. -/
structure Realizes (C : Vals M) (S : Data) (X : Domains M) : Prop where
  type : ∀ us, C S.iT us = (space S X, M.U 1)
  field : ∀ p ∈ S.ctors, ∀ f ∈ p.2, (∃ i, f = .of i ∧ C i [] = (X f, M.U 1)) ∧ FieldSet M (X f)
  ctor : ∀ j p, S.ctors[j]? = some p → ∀ us, C p.1 us = constructorV S X j p.2
  recVal : ∀ ns, C S.iRec ns = recursorV S X (ns.getD 0 0)

variable (I : Realizes C S X)

theorem el_ctor {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) :
    M.El (constructorV S X j p.2).1 (constructorV S X j p.2).2 :=
  el_lamN fun xs hx => mem.2 ⟨j, p, hp, xs, hx, rfl⟩

omit [CodeSets M] in
theorem el_minor {m : M.V} {j : Nat} : ∀ {fs : List Fld} {xs ys : List M.V} {v : M.V},
    M.El v (minor X m j xs fs) → Els ys (fs.map X) → M.El (apps v ys) (M.app m (pack j (xs ++ ys)))
  | [], xs, [], v, hv, _ => by rw [List.append_nil]; exact hv
  | _ :: fs, xs, y :: ys, v, hv, hy => by
    have h := el_minor (m := m) (j := j) (fs := fs) (xs := xs ++ [y]) (v := M.app v y) (M.app_mem _ _ _ _ hv hy.1) hy.2
    rwa [List.append_assoc] at h

omit [CodeSets M] in
theorem el_get {m : M.V} : ∀ {ps : List Field} {i j : Nat} {hs : List M.V} {p : Field},
    Els hs (minors X m i ps) → ps[j]? = some p → M.El (hs.getD j M.pt) (minor X m (i+j) [] p.2)
  | _ :: _, _, 0, _ :: _, _, h, hp => by obtain rfl := Option.some.inj hp; exact h.1
  | _ :: ps, i, j+1, _ :: _, _, h, hp => by
    rw [show i+(j+1) = i+1+j by omega]
    exact el_get (ps := ps) (i := i+1) (j := j) h.2 hp

include I in
theorem reduce_pack {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) {xs : List M.V}
    (hx : Els xs (p.2.map X)) (hs : List M.V) :
    reduce (M := M) S hs (pack j xs) = apps (hs.getD j M.pt) xs := by
  have h := (Data.fs_get hp).2
  simp only [reduce, tag_pack, Data.fs, h, fields_pack j
    (fun f hf => (I.field p (List.mem_of_getElem? hp) f hf).2) hx]

include I in
theorem el_rec (u : Nat) : M.El (recursorV S X u).1 (recursorV S X u).2 := by
  refine M.lam_mem _ _ _ fun m _ => el_lamN fun hs hh => M.lam_mem _ _ _ fun x hx => ?_
  obtain ⟨j, p, hp, xs, hxs, rfl⟩ := mem.1 hx
  rw [List.nil_append, reduce_pack I hp hxs]
  have h := el_get hh hp
  rw [Nat.zero_add] at h
  exact el_minor h hxs

/-! ## Denotation at the generated types -/

include I in
theorem t_fld {p : Field} (hp : p ∈ S.ctors) {f : Fld} (hf : f ∈ p.2) :
    Ty M C ℓ ρ (S.fldE f) σ (X f) := by
  obtain ⟨⟨i, rfl, hi⟩, h⟩ := I.field p hp f hf
  exact h_ty (h_const (us := []) hi h.1)

include I in
theorem t_type : Ty M C ℓ ρ (nameE S.iT) σ (space S X) :=
  h_ty (h_const (I.type _) (CodeSets.small _))

include I in
theorem t_mot : Ty M C ℓ ρ S.motE σ (motive S X (ℓ 1)) :=
  ty_pi (t_type I) fun _ _ => t_sort _

include I in
theorem h_ctor {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) {us : List Level} :
    H C ℓ ρ (.const p.1 us) σ (lamN (p.2.map X) [] (pack j)) (piN (p.2.map X) (space S X)) :=
  h_const (I.ctor _ _ hp _) (el_ctor hp)

include I in
theorem t_minor {p : Field} {j u : Nat} (hp : S.ctors[j]? = some p) {m : M.V}
    (hm : M.El m (motive S X u)) :
    ∀ {fs : List Fld} {σ : List (Pt M)} {d : Nat} {is : List Nat} {xs Ts : List M.V},
      (∀ f ∈ fs, f ∈ p.2) → σ[d]? = some (m, motive S X u) → Looks σ is xs Ts →
      Ts ++ fs.map X = p.2.map X → Ty M C ℓ ρ (S.minorE p.1 d is [] fs) σ (minor X m j xs fs)
  | [], σ, d, is, xs, Ts, _, hd, hl, ht => by
    rw [List.map_nil, List.append_nil] at ht
    subst Ts
    exact h_ty (n := u) (h_app (B := fun _ => M.U u) (h_var hd hm)
      (h_redN (acc := []) (F := pack j) (h_ctor I hp (us := [])) hl.hsE))
  | f :: fs, σ, d, is, xs, Ts, hf, hd, hl, ht => by
    have h := hf f List.mem_cons_self
    obtain ⟨i, hi, _⟩ := (I.field p (List.mem_of_getElem? hp) f h).1
    subst f
    refine ty_pi (t_fld I (List.mem_of_getElem? hp) h) fun x hx =>
      t_minor hp hm (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hd
        (hl.up.snoc ⟨rfl, hx⟩) ?_
    rw [List.append_assoc]
    exact ht

include I in
theorem t_tel {m B : M.V} {u : Nat} {e : Expr} (hm : M.El m (motive S X u)) :
    ∀ {ps : List Field} {j d : Nat} {σ : List (Pt M)},
    (∀ i p, ps[i]? = some p → S.ctors[j + i]? = some p) → σ[d]? = some (m, motive S X u) →
    (∀ σ' : List (Pt M), σ'[d + ps.length]? = some (m, motive S X u) → Ty M C ℓ ρ e σ' B) →
    Ty M C ℓ ρ (S.telE .forallE d ps e) σ (piN (minors X m j ps) B)
  | [], _, _, σ, _, hd, h => h σ hd
  | p :: ps, j, d, σ, hc, hd, h =>
    ty_pi (t_minor I (hc 0 p rfl) hm (fun _ h => h) hd (Ts := []) trivial rfl) fun _ _ =>
      t_tel hm (ps := ps) (j := j + 1) (d := d + 1)
        (fun i q hq => by rw [show j + 1 + i = j + (i + 1) by omega]; exact hc (i + 1) q hq) hd
        fun σ' hσ => h σ' (by rw [show d + (p :: ps).length = d + 1 + ps.length by simp only [List.length_cons]; omega]; exact hσ)

include I in
theorem h_tel {m B : M.V} {u : Nat} {e : Expr} {F : List M.V → M.V} (hm : M.El m (motive S X u)) :
    ∀ {ps : List Field} {j d : Nat} {σ : List (Pt M)} {is : List Nat} {hs Ts : List M.V},
    (∀ i p, ps[i]? = some p → S.ctors[j + i]? = some p) → σ[d]? = some (m, motive S X u) → Looks σ is hs Ts →
    (∀ (σ' : List (Pt M)) (hs' : List M.V), σ'[d + ps.length]? = some (m, motive S X u) →
      Looks σ' (places is ps) hs' (Ts ++ minors X m j ps) → H C ℓ ρ e σ' (F hs') B) →
    H C ℓ ρ (S.telE .lam d ps e) σ (lamN (minors X m j ps) hs F) (piN (minors X m j ps) B)
  | [], _, _, σ, _, hs, Ts, _, hd, hl, h => h σ hs hd (by rw [minors, List.append_nil]; exact hl)
  | p :: ps, j, d, σ, is, hs, Ts, hc, hd, hl, h =>
    h_lam (t_minor I (hc 0 p rfl) hm (fun _ h => h) hd (Ts := []) trivial rfl) fun x hx =>
      h_tel hm (ps := ps) (j := j + 1) (d := d + 1) (is := up is ++ [0])
        (hs := hs ++ [x]) (Ts := Ts ++ [minor X m j [] p.2])
        (fun i q hq => by rw [show j + 1 + i = j + (i + 1) by omega]; exact hc (i + 1) q hq) hd
        (hl.up.snoc ⟨rfl, hx⟩)
        fun σ' hs' hσ hl' => h σ' hs' (by rw [show d + (p :: ps).length = d + 1 + ps.length by simp only [List.length_cons]; omega]; exact hσ)
          (by rw [List.append_assoc] at hl'; exact hl')

include I in
theorem t_rec : Ty M C ℓ ρ S.recTy σ (recursorV S X (ℓ 1)).2 :=
  ty_pi (t_mot I) fun m hm => t_tel I hm (fun i p h => by rwa [Nat.zero_add]) rfl fun σ' hσ =>
    ty_pi (t_type I) fun x hx => h_ty (n := ℓ 1) (h_app (B := fun _ => M.U (ℓ 1))
      (h_var (i := S.n + 1) (by rw [Nat.zero_add] at hσ; exact hσ) hm) (h_var (i := 0) rfl hx))

omit [CodeSets M] in
theorem looks_get {m : M.V} :
    ∀ {ps : List Field} {i j : Nat} {is : List Nat} {hs : List M.V} {p : Field},
      Looks σ is hs (minors X m i ps) → ps[j]? = some p →
      σ[is.getD j 0]? = some (hs.getD j M.pt, minor X m (i+j) [] p.2) ∧
        M.El (hs.getD j M.pt) (minor X m (i+j) [] p.2)
  | _ :: _, _, 0, _ :: _, _ :: _, _, h, hp => by obtain rfl := Option.some.inj hp; exact h.1
  | _ :: ps, i, j+1, _ :: _, _ :: _, _, h, hp => by
    rw [show i+(j+1) = i+1+j by omega]
    exact looks_get (ps := ps) (i := i+1) (j := j) h.2 hp
  | _ :: _, _, _, [], hs, _, h, _ => by cases hs <;> exact h.elim

omit [CodeSets M] in
theorem h_apply {m : M.V} {j : Nat} :
    ∀ {fs : List Fld} {xs ys : List M.V} {es : List Expr} {e : Expr} {v : M.V},
    H C ℓ ρ e σ v (minor X m j xs fs) → HsE C ℓ ρ σ es ys (fs.map X) →
    H C ℓ ρ (Expr.mkApps e es) σ (apps v ys) (M.app m (pack j (xs ++ ys)))
  | [], xs, [], [], _, _, h, _ => by rw [List.append_nil]; exact h
  | f :: fs, xs, y :: ys, _ :: es, _, _, h, hy => by
    have k := h_apply (m := m) (j := j) (fs := fs) (xs := xs ++ [y]) (es := es)
      (h_app (B := fun x => minor X m j (xs ++ [x]) fs) h hy.1) hy.2
    rwa [List.append_assoc] at k
  | [], _, _ :: _, es, _, _, _, h => by cases es <;> exact h.elim
  | _ :: _, _, [], es, _, _, _, h => by cases es <;> exact h.elim

include I in
/-- With no recursive fields the branch is the eta expansion of its minor. -/
theorem h_body {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) {m : M.V} :
    ∀ {fs : List Fld} {σ : List (Pt M)} {i : Nat} {ps is : List Nat} {xs : List M.V} {v : M.V},
    (∀ f ∈ fs, f ∈ p.2) →
    (∀ t (τ : List (Pt M)), (∀ k y, σ[k]? = some y → τ[k+t]? = some y) →
      H C ℓ ρ (Expr.mkApps (.bvar (i+t)) (is.map fun a => .bvar (a+t))) τ v (minor X m j xs fs)) →
    H C ℓ ρ (S.bodyE i ps is [] fs) σ v (minor X m j xs fs)
  | [], σ, _, _, _, _, _, _, k => k 0 σ fun _ _ h => h
  | f :: fs, σ, i, ps, is, xs, v, hf, k => by
    have h := hf f List.mem_cons_self
    obtain ⟨a, ha, _⟩ := (I.field p (List.mem_of_getElem? hp) f h).1
    subst f
    have hv : M.El v (M.pi (X (.of a)) fun x => minor X m j (xs ++ [x]) fs) :=
      (k 0 σ fun _ _ h => h).2
    refine (h_eq (y := v) ?_ (M.eta _ _ _ hv) rfl)
    refine h_lam (t_fld I (List.mem_of_getElem? hp) h) fun x hx =>
      h_body hp (i := i+1) (ps := up ps) (xs := xs ++ [x]) (fun g hg => hf g (List.mem_cons_of_mem _ hg)) ?_
    intro t τ ht
    have prev := k (1+t) τ fun a y hy => by rw [← Nat.add_assoc]; exact ht (a+1) y hy
    simp only [up, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil, mkApps_append, Nat.add_assoc, Expr.mkApps]
    exact h_app (B := fun x => minor X m j (xs ++ [x]) fs) prev (h_var (ht 0 _ rfl) hx)

include I in
theorem h_rhs {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) :
    H C ℓ ρ (S.rhs j p.2) []
      (M.lam (motive S X (ℓ 1)) fun m => lamN (minors X m 0 S.ctors) [] fun hs => hs.getD j M.pt)
      (M.pi (motive S X (ℓ 1)) fun m => piN (minors X m 0 S.ctors) (minor X m j [] p.2)) :=
  h_lam (t_mot I) fun m hm => h_tel I hm (is := []) (hs := []) (Ts := [])
    (fun i p h => by rwa [Nat.zero_add]) rfl trivial fun σ' hs _ hl => by
    rw [List.nil_append] at hl
    have hi := looks_get hl hp
    rw [Nat.zero_add] at hi
    exact h_body I hp (fun _ h => h) fun t τ ht => h_var (ht _ _ hi.1) hi.2

omit [CodeSets M] in
theorem only_const {k : Nat} {us : List Level} {x A : M.V}
    (e : C k (us.map (Level.eval ℓ)) = (x, A)) : Only C ℓ ρ (.const k us) x A := by
  rintro y T (h | ⟨h, _⟩)
  · exact .inl h
  · exact .inr (Prod.mk.inj (h.symm.trans e))

/-- Read the arguments back even when a projection has no arity premise.
An inhabited product cannot equal the set of constructor codes. -/
theorem invert {x : M.V} : ∀ {ts : List M.V} {es : List Expr} {e : Expr} {v : M.V},
    Only C ℓ ρ e v (piN ts (space S X)) →
    Den M C ℓ ρ (Expr.mkApps e es) [] x (space S X) → M.El x (space S X) →
    ∃ xs, HsE C ℓ ρ [] es xs ts ∧ x = apps v xs
  | [], [], _, _, h, d, _ => by
    exact ⟨[], trivial, ((h _ _ d).resolve_left (CodeSets.data _)).1⟩
  | _ :: _, [], _, _, h, d, hx => by
    have e := ((h _ _ d).resolve_left (CodeSets.data _)).2
    exact (CodeSets.notPi _ _ _ _ (e ▸ hx) e.symm).elim
  | [], a :: es, e, v, h, d, _ => by
    have no : Proof C ℓ ρ (.app e a) := by
      rintro y T (ht | ⟨A, B, f, z, hf, ef, _, ez, _, rfl⟩)
      · exact ht
      rcases h _ _ hf with ht | ⟨_, ht⟩
      · exact (M.pi_tr _ _).1 ht z ez
      · exact (CodeSets.notPi _ _ _ _ ef ht).elim
    exact absurd (spine_tr no es _ _ d) (CodeSets.data _)
  | _ :: ts, a :: es, e, v, h, d, hx => by
    rcases Only.app (a := a) h with k | ⟨b, hb, k⟩
    · exact absurd (spine_tr k es _ _ d) (CodeSets.data _)
    obtain ⟨xs, hs, he⟩ := invert (ts := ts) (es := es) k d hx
    exact ⟨b :: xs, ⟨hb, hs⟩, he⟩

include I in
theorem ctor_args {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) {x : M.V}
    {us : List Level} {es : List Expr}
    (d : Den M C ℓ ρ (Expr.mkApps (.const p.1 us) es) [] x (space S X)) (hx : M.El x (space S X)) :
    ∃ xs, HsE C ℓ ρ [] es xs (p.2.map X) ∧ x = pack j xs := by
  obtain ⟨xs, hs, he⟩ := invert (ts := p.2.map X) (v := lamN _ [] (pack j)) (only_const (I.ctor j p hp _)) d hx
  exact ⟨xs, hs, he.trans (apps_lamN hs.els)⟩

include I in
/-- The iota rule, for every branch and universe of the motive. -/
theorem rec_rule {p : Field} {j : Nat} (hp : S.ctors[j]? = some p) {l : Level} {cus : List Level}
    {pre cargs : List Expr} (h1 : pre.length = S.n + 1) {y T : M.V}
    (d : Den M C ℓ ρ (Expr.mkApps (.const S.iRec [l]) (pre ++ [Expr.mkApps (.const p.1 cus) cargs])) [] y T) :
    Den M C ℓ ρ (Expr.mkApps ((S.rhs j p.2).instLevels [1] [l]) (pre ++ cargs)) [] y T := by
  match pre, h1 with
  | em :: es, h1 =>
  have h1 : es.length = S.n := Nat.succ.inj h1
  have done : ∀ {f : Expr} {as : List Expr}, Proof C ℓ ρ f → Den M C ℓ ρ (Expr.mkApps f as) [] y T →
      Den M C ℓ ρ (Expr.mkApps ((S.rhs j p.2).instLevels [1] [l]) (em :: es ++ cargs)) [] y T := fun k d => by
    have e := spine_tr k _ _ _ d
    rw [den_pt d e, e]; exact den_esc _ _
  have o₀ : Only C ℓ ρ (.const S.iRec [l]) (recursorV S X (l.eval ℓ)).1 (recursorV S X (l.eval ℓ)).2 :=
    only_const (I.recVal _)
  rw [mkApps_append] at d
  rcases Only.app (a := em) o₀ with k | ⟨m, hm, o₁⟩
  · exact done k (by rw [← mkApps_append] at d; exact d)
  have ml : ∀ (ps : List Field) j, (minors X m j ps).length = ps.length := fun ps => by
    induction ps with
    | nil => intro _; rfl
    | cons _ _ ih => intro j; exact congrArg Nat.succ (ih (j + 1))
  rcases Only.apps (es := es) o₁ (by rw [ml]; exact h1) with k | ⟨hs, hh, o₂⟩
  · exact done k d
  rcases Only.app (a := Expr.mkApps (.const p.1 cus) cargs) o₂ with k | ⟨x, hx, o₃⟩
  · exact done (as := []) k d
  rcases o₃ _ _ d with e' | ⟨rfl, rfl⟩
  · rw [den_pt d e', e']; exact den_esc _ _
  obtain ⟨xs, ha, rfl⟩ := ctor_args I hp hx.1 hx.2
  have k := h_redN (acc := []) (F := fun hs => hs.getD j M.pt)
    (h_red (F := fun m => lamN (minors X m 0 S.ctors) [] fun hs => hs.getD j M.pt)
      (B := fun m => piN (minors X m 0 S.ctors) (minor X m j [] p.2))
      (h_inst (ℓ := ℓ) (ρ := ρ) [1] [l] (h_rhs I hp)) hm) hh
  have hk := (h_apply k ha).1
  have b1 : M.app (recursorV S X (l.eval ℓ)).1 m =
      lamN (minors X m 0 S.ctors) [] fun hs => M.lam (space S X) (reduce S hs) := M.beta _ _ _ hm.2
  rw [b1, apps_lamN hh.els, List.nil_append, M.beta _ _ _ hx.2, reduce_pack I hp ha.els, mkApps_append]
  exact hk

include I in
theorem ok_rec : EntryOk C ⟨S.iRec, [1], S.recTy, .recursor S.info⟩ := by
  refine ⟨fun ns ℓ ρ hl => ?_, ?_⟩
  · match ns, hl with
    | [n], _ =>
      show Ty M C (ext [1] [n] ℓ) ρ S.recTy [] (C S.iRec [n]).2 ∧ M.El (C S.iRec [n]).1 (C S.iRec [n]).2
      rw [I.recVal]
      exact ⟨t_rec I, el_rec I n⟩
  · intro rule hr us pre cus cargs ℓ ρ y T hl hp _ d
    obtain ⟨j, p, hj, rfl⟩ := S.of_rulesFrom hr
    match us, hl with
    | [l], _ =>
      have hp : pre.length = S.n + 1 := by simpa [Data.info, Nat.add_comm] using hp
      have k := rec_rule I hj hp d
      show Den M C ℓ ρ (Expr.mkApps _ (pre.take (0 + 1 + S.n) ++ cargs.drop 0)) [] y T
      rw [List.take_of_length_le (by omega), List.drop_zero, Nat.zero_add]
      exact k

end Family

#assert_std_axioms Family.enumeration Family.enum_inj Family.product Family.el_rec
  Family.t_rec Family.rec_rule Family.ok_rec

end PanZk.ZkLean.KernelGrammar
