import PanZk.HolMeta.Refine

/-!
The checker's inference rules produce derivable sequents.

`ThmOk s th` says the theorem object `th` is made of interned terms and its
erased sequent is derivable from its recorded axioms and definitions. Each
rule, run on a store that satisfies the invariant with the weakening options
off, returns such a theorem.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std.Do

/-- None of the options that weaken a side condition is set. -/
def Normal (s : Store) : Prop :=
  s.options.weakEqMp = false ∧ s.options.weakAbs = false ∧ s.options.weakEq = false ∧
    s.options.weakConstTerm = false

theorem Normal.mono {s s' : Store} (h : Ext s s') (hn : Normal s) : Normal s' := by
  unfold Normal
  rw [h.options]
  exact hn

def axSeq (a : Ax) : List Term × Term :=
  (a.hyps.map eraseTm, eraseTm a.concl)

/-- The first argument of a type operator application. -/
def domTy (ty : HolType) : HolType :=
  match ty.kind with
  | .op _ _ (a :: _) => a
  | _ => ty

/-- The sequents a definition contributes: the defining equation of a
constant, and the two theorems of a type definition. -/
def defSeqs : DefTag → List (List Term × Term)
  | .cdef name rhs =>
    [([], semEqTerm (.mk 0 (.const name (.def (eraseTm rhs)) (eraseTy rhs.typeOf)))
      (eraseTm rhs) (eraseTy rhs.typeOf))]
  | .tdef name absN repN vars pred _ _ _ =>
    let p := eraseTm pred
    let rTy := eraseTy (domTy pred.typeOf)
    [([], semEqTerm (tdAbsRepL name absN repN p vars rTy) (tdAbsRepR name p vars)
        (arrowAt 0 (tdTy name p vars) (tdTy name p vars))),
     ([], semEqTerm (tdRepAbsL name absN repN p vars rTy) (tdRepAbsR p rTy)
        (arrowAt 0 rTy (boolAt 0)))]

def thAxs (axs : List Ax) (defs : List DefTag) : List (List Term × Term) :=
  axs.map axSeq ++ defs.flatMap defSeqs

def AxOk (s : Store) (a : Ax) : Prop :=
  tmImage s a.concl ∧ ∀ h, h ∈ a.hyps → tmImage s h

/-- What the checker establishes about a recorded definition. A type
definition also carries its existence theorem, sound in the same sense:
the witness is interned, the theorem's axioms and definitions are well
formed, and `pred wit` is derivable from them. -/
inductive DefOk (s : Store) : DefTag → Prop where
  | cdef (n : OTName) (rhs : Term) : tmImage s rhs → CdefWF rhs → DefOk s (.cdef n rhs)
  | tdef (n a r : OTName) (vs : List String) (pred wit : Term) (waxs : List Ax)
      (wdefs : List DefTag) : tmImage s pred → TdefWF pred vs → tmImage s wit →
      (∀ x, x ∈ waxs → AxOk s x) → (∀ d, d ∈ wdefs → DefOk s d) →
      Deriv (thAxs waxs wdefs) [] (mkAppT (eraseTm pred) (eraseTm wit) (boolAt 0)) →
      DefOk s (.tdef n a r vs pred wit waxs wdefs)

theorem DefOk.cdef_inv {s : Store} {n : OTName} {rhs : Term} (h : DefOk s (.cdef n rhs)) :
    tmImage s rhs ∧ CdefWF rhs := by
  cases h with
  | cdef _ _ h₁ h₂ => exact ⟨h₁, h₂⟩

theorem DefOk.tdef_inv {s : Store} {n a r : OTName} {vs : List String} {pred wit : Term}
    {waxs : List Ax} {wdefs : List DefTag} (h : DefOk s (.tdef n a r vs pred wit waxs wdefs)) :
    tmImage s pred ∧ TdefWF pred vs ∧ tmImage s wit ∧ (∀ x, x ∈ waxs → AxOk s x) ∧
      (∀ d, d ∈ wdefs → DefOk s d) ∧
      Deriv (thAxs waxs wdefs) [] (mkAppT (eraseTm pred) (eraseTm wit) (boolAt 0)) := by
  cases h with
  | tdef _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ => exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- The interned term a definition is about: a right-hand side or a predicate. -/
theorem DefOk.image {s : Store} {d : DefTag} (h : DefOk s d) :
    tmImage s (match d with | .cdef _ rhs => rhs | .tdef _ _ _ _ pred _ _ _ => pred) := by
  cases h with
  | cdef _ _ h₁ _ => exact h₁
  | tdef _ _ _ _ _ _ _ _ h₁ _ _ _ _ _ => exact h₁

mutual
/-- The axioms a definition's existence theorems recorded, at any depth. -/
def defAxs : DefTag → List Ax
  | .cdef _ _ => []
  | .tdef _ _ _ _ _ _ waxs wdefs => waxs ++ defsAxs wdefs
def defsAxs : List DefTag → List Ax
  | [] => []
  | d :: ds => defAxs d ++ defsAxs ds
end

theorem mem_defsAxs {d : DefTag} : {ds : List DefTag} → d ∈ ds → ∀ {a}, a ∈ defAxs d →
    a ∈ defsAxs ds
  | _ :: ds, hd, a, ha => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (mem_defsAxs hd ha)

theorem mem_defsAxs_inv {a : Ax} : {ds : List DefTag} → a ∈ defsAxs ds → ∃ d, d ∈ ds ∧ a ∈ defAxs d
  | [], h => by cases h
  | d :: ds, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨d, List.mem_cons_self, h⟩
    · obtain ⟨d', hd', h'⟩ := mem_defsAxs_inv h
      exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩

structure ThmOk (s : Store) (th : Thm) : Prop where
  hyps : ∀ h, h ∈ th.hyps → tmImage s h
  concl : tmImage s th.concl
  axs : ∀ a, a ∈ th.axioms → AxOk s a
  defs : ∀ d, d ∈ th.defs → DefOk s d
  deriv : Deriv (thAxs th.axioms th.defs) (th.hyps.map eraseTm) (eraseTm th.concl)
  /-- The axioms recorded inside the definitions are among the theorem's. -/
  cover : ∀ d, d ∈ th.defs → ∀ a, a ∈ defAxs d → a ∈ th.axioms

theorem DefOk.mono {s s' : Store} (h : Ext s s') {d : DefTag} (hd : DefOk s d) : DefOk s' d := by
  induction hd with
  | cdef n rhs h₁ h₂ => exact .cdef n rhs (h.tm _ h₁) h₂
  | tdef n a r vs pred wit waxs wdefs h₁ h₂ h₃ h₄ _ h₆ ih =>
    exact .tdef n a r vs pred wit waxs wdefs (h.tm _ h₁) h₂ (h.tm _ h₃)
      (fun x hx => ⟨h.tm _ (h₄ x hx).1, fun y hy => h.tm y ((h₄ x hx).2 y hy)⟩) ih h₆

theorem ThmOk.mono {s s' : Store} {th : Thm} (h : Ext s s') (ht : ThmOk s th) : ThmOk s' th :=
  ⟨fun x hx => h.tm x (ht.hyps x hx), h.tm _ ht.concl,
    fun a ha => ⟨h.tm _ (ht.axs a ha).1, fun x hx => h.tm x ((ht.axs a ha).2 x hx)⟩,
    fun d hd => DefOk.mono h (ht.defs d hd), ht.deriv, ht.cover⟩

/-- More axioms derive at least as much. -/
theorem Deriv.mono {axs axs' : List (List Term × Term)} (hsub : ∀ a, a ∈ axs → a ∈ axs')
    {hs : List Term} {c : Term} (d : Deriv axs hs c) : Deriv axs' hs c := by
  induction d with
  | ax hs c hm hc hh => exact .ax hs c (hsub _ hm) hc hh
  | refl t α w => exact .refl t α w
  | assume t w => exact .assume t w
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ => exact .eqMp h₁ h₂ l r ih₁ ih₂
  | absThm hs l r α name ty _ hf ih => exact .absThm hs l r α name ty ih hf
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ => exact .appThm h₁ h₂ f g x y a b ih₁ ih₂
  | deduct h₁ h₂ t u _ _ ih₁ ih₂ => exact .deduct h₁ h₂ t u ih₁ ih₂
  | beta bty body cod arg wb wa => exact .beta bty body cod arg wb wa
  | instTy hs c σ _ ih => exact .instTy hs c σ ih
  | instTm hs c θ _ ih => exact .instTm hs c θ ih
  | weaken hs hs' c _ h₁ h₂ ih => exact .weaken hs hs' c ih h₁ h₂

/-!
## Hypothesis lists
-/

theorem mem_insertHyp {x z : Term} : {ys : List Term} → z ∈ insertHyp x ys → z = x ∨ z ∈ ys
  | [], h => by
    simp only [insertHyp, List.mem_singleton] at h
    exact Or.inl h
  | y :: ys, h => by
    simp only [insertHyp] at h
    split at h
    · exact Or.inr h
    · split at h
      · cases h with
        | head => exact Or.inl rfl
        | tail _ h => exact Or.inr h
      · cases h with
        | head => exact Or.inr List.mem_cons_self
        | tail _ h =>
          cases mem_insertHyp h with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem _ h)

theorem insertHyp_keeps {x z : Term} : {ys : List Term} → z ∈ ys → z ∈ insertHyp x ys
  | [], h => by cases h
  | y :: ys, h => by
    simp only [insertHyp]
    split
    · exact h
    · split
      · exact List.mem_cons_of_mem _ h
      · cases h with
        | head => exact List.mem_cons_self
        | tail _ h => exact List.mem_cons_of_mem _ (insertHyp_keeps h)

theorem insertHyp_rep (x : Term) : (ys : List Term) → ∃ z, z ∈ insertHyp x ys ∧ z.id = x.id
  | [] => ⟨x, by simp [insertHyp], rfl⟩
  | y :: ys => by
    simp only [insertHyp]
    split
    · rename_i h
      exact ⟨y, List.mem_cons_self, (by simpa using h : x.id = y.id).symm⟩
    · split
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · obtain ⟨z, hz, hid⟩ := insertHyp_rep x ys
        exact ⟨z, List.mem_cons_of_mem _ hz, hid⟩

theorem foldl_insertHyp : (xs ys : List Term) →
    (∀ z, z ∈ ys → z ∈ xs.foldl (fun acc x => insertHyp x acc) ys) ∧
    (∀ x, x ∈ xs → ∃ z, z ∈ xs.foldl (fun acc x => insertHyp x acc) ys ∧ z.id = x.id) ∧
    (∀ z, z ∈ xs.foldl (fun acc x => insertHyp x acc) ys → z ∈ xs ∨ z ∈ ys)
  | [], ys => ⟨fun _ h => h, fun _ h => (by cases h), fun _ h => Or.inr h⟩
  | x :: xs, ys => by
    obtain ⟨k, r, m⟩ := foldl_insertHyp xs (insertHyp x ys)
    simp only [List.foldl]
    refine ⟨fun z hz => k z (insertHyp_keeps hz), ?_, ?_⟩
    · intro x' hx'
      cases hx' with
      | head =>
        obtain ⟨z, hz, hid⟩ := insertHyp_rep x ys
        exact ⟨z, k z hz, hid⟩
      | tail _ h => exact r x' h
    · intro z hz
      cases m z hz with
      | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
      | inr h =>
        cases mem_insertHyp h with
        | inl h => exact Or.inl (h ▸ List.mem_cons_self)
        | inr h => exact Or.inr h

/-- On interned terms `unionHyps` is the union. -/
theorem unionHyps_mem {s : Store} (hs : StoreOk s) {xs ys : List Term}
    (hx : ∀ x, x ∈ xs → tmImage s x) (hy : ∀ y, y ∈ ys → tmImage s y) (z : Term) :
    z ∈ unionHyps xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  obtain ⟨k, r, m⟩ := foldl_insertHyp xs ys
  constructor
  · exact m z
  · intro h
    cases h with
    | inl h =>
      obtain ⟨z', hz', hid⟩ := r z h
      have himg : tmImage s z' := by
        cases m z' hz' with
        | inl h' => exact hx z' h'
        | inr h' => exact hy z' h'
      rw [← hs.inv.tmUniq z' z himg (hx z h) hid]
      exact hz'
    | inr h => exact k z h

theorem normalizeHyps_mem {s : Store} (hs : StoreOk s) {xs : List Term}
    (hx : ∀ x, x ∈ xs → tmImage s x) (z : Term) : z ∈ normalizeHyps xs ↔ z ∈ xs := by
  have h := unionHyps_mem hs hx (ys := []) (fun _ h => by cases h) z
  simp only [List.not_mem_nil, or_false] at h
  exact h

/-!
## Axiom and definition lists
-/

theorem foldl_dedup {α : Type} (eq : α → α → Bool) : (xs acc : List α) →
    (∀ y, y ∈ acc → y ∈ xs.foldl (fun acc x => if acc.any (eq x) then acc else acc ++ [x]) acc) ∧
    (∀ x, x ∈ xs → ∃ y,
      y ∈ xs.foldl (fun acc x => if acc.any (eq x) then acc else acc ++ [x]) acc ∧
        (y = x ∨ eq x y = true)) ∧
    (∀ y, y ∈ xs.foldl (fun acc x => if acc.any (eq x) then acc else acc ++ [x]) acc →
      y ∈ acc ∨ y ∈ xs)
  | [], acc => ⟨fun _ h => h, fun _ h => (by cases h), fun _ h => Or.inl h⟩
  | x :: xs, acc => by
    simp only [List.foldl]
    obtain ⟨k, r, m⟩ := foldl_dedup eq xs (if acc.any (eq x) then acc else acc ++ [x])
    have hkeep : ∀ y, y ∈ acc → y ∈ (if acc.any (eq x) then acc else acc ++ [x]) := by
      intro y hy
      split
      · exact hy
      · exact List.mem_append_left _ hy
    refine ⟨fun y hy => k y (hkeep y hy), ?_, ?_⟩
    · intro x' hx'
      cases hx' with
      | head =>
        by_cases hany : acc.any (eq x) = true
        · obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hany
          exact ⟨y, k y (hkeep y hy), Or.inr he⟩
        · refine ⟨x, k x ?_, Or.inl rfl⟩
          rw [ite_eq_right hany]
          exact List.mem_append_right _ List.mem_cons_self
      | tail _ h => exact r x' h
    · intro y hy
      cases m y hy with
      | inl h =>
        split at h
        · exact Or.inl h
        · cases List.mem_append.mp h with
          | inl h => exact Or.inl h
          | inr h =>
            simp only [List.mem_singleton] at h
            exact Or.inr (h ▸ List.mem_cons_self)
      | inr h => exact Or.inr (List.mem_cons_of_mem _ h)

theorem sameHyps_eq {s : Store} (hs : StoreOk s) : (xs ys : List Term) →
    (∀ x, x ∈ xs → tmImage s x) → (∀ y, y ∈ ys → tmImage s y) →
    sameHyps xs ys = true → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [sameHyps] at h
  | _ :: _, [], _, _, h => by simp [sameHyps] at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [sameHyps, List.length_cons, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff] at h
    rw [hs.inv.tmUniq x y (hx x List.mem_cons_self) (hy y List.mem_cons_self) h.2.1,
      sameHyps_eq hs xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (by simp only [sameHyps, Bool.and_eq_true, beq_iff_eq]; exact ⟨h.1, h.2.2⟩)]

theorem axEq_eq {s : Store} (hs : StoreOk s) {a b : Ax} (ha : AxOk s a) (hb : AxOk s b)
    (h : axEq a b = true) : a = b := by
  obtain ⟨ah, ac⟩ := a
  obtain ⟨bh, bc⟩ := b
  simp only [axEq, Bool.and_eq_true, beq_iff_eq] at h
  have hc := hs.inv.tmUniq ac bc ha.1 hb.1 h.1
  have hh := sameHyps_eq hs ah bh ha.2 hb.2 h.2
  subst hc hh
  rfl

/-- Tags `defEq` identifies define the same sequents; they may differ in the
existence theorem a type definition was made from. -/
theorem defEq_seqs {s : Store} (hs : StoreOk s) : {a b : DefTag} → DefOk s a → DefOk s b →
    defEq a b = true → defSeqs a = defSeqs b
  | .cdef n r, .cdef n' r', ha, hb, h => by
    simp only [defEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2, hs.inv.tmUniq r r' ha.cdef_inv.1 hb.cdef_inv.1 h.1]
  | .tdef n a r vs p _ _ _, .tdef n' a' r' vs' p' _ _ _, ha, hb, h => by
    simp only [defEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.2, h.1.1.2, h.1.2, h.2, hs.inv.tmUniq p p' ha.tdef_inv.1 hb.tdef_inv.1 h.1.1.1.1]
    rfl
  | .cdef _ _, .tdef _ _ _ _ _ _ _ _, _, _, h => by simp [defEq] at h
  | .tdef _ _ _ _ _ _ _ _, .cdef _ _, _, _, h => by simp [defEq] at h

theorem allEq_mem {α : Type} {eq : α → α → Bool} : {xs ys : List α} → allEq eq xs ys = true →
    ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ eq x y = true
  | [], [], _, _, h => by cases h
  | x :: xs, y :: ys, h, z, hz => by
    simp only [allEq, Bool.and_eq_true] at h
    cases hz with
    | head => exact ⟨y, List.mem_cons_self, h.1⟩
    | tail _ hz =>
      obtain ⟨w, hw, he⟩ := allEq_mem h.2 z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [allEq] at h

/-- What `mergeBy` keeps: all of the first list, a copy of each element of the second, nothing else. -/
theorem mergeBy_spec {α : Type} (eq : α → α → Bool) (a b : List α) :
    (∀ y, y ∈ a → y ∈ mergeBy eq a b) ∧
    (∀ x, x ∈ b → ∃ y, y ∈ mergeBy eq a b ∧ (y = x ∨ eq x y = true)) ∧
    (∀ y, y ∈ mergeBy eq a b → y ∈ a ∨ y ∈ b) := by
  unfold mergeBy
  split
  · next h =>
    rw [List.isEmpty_iff] at h
    subst h
    exact ⟨fun _ h => (by cases h), fun x hx => ⟨x, hx, Or.inl rfl⟩, fun _ h => Or.inr h⟩
  · split
    · next h =>
      refine ⟨fun _ h => h, fun x hx => ?_, fun _ h => Or.inl h⟩
      obtain ⟨y, hy, he⟩ := allEq_mem h x hx
      exact ⟨y, hy, Or.inr he⟩
    · exact foldl_dedup eq b a

theorem mergeAxs_mem {s : Store} (hs : StoreOk s) {a b : List Ax}
    (ha : ∀ x, x ∈ a → AxOk s x) (hb : ∀ x, x ∈ b → AxOk s x) (x : Ax) :
    x ∈ mergeAxs a b ↔ x ∈ a ∨ x ∈ b := by
  obtain ⟨k, r, m⟩ := mergeBy_spec axEq a b
  constructor
  · exact m x
  · intro h
    cases h with
    | inl h => exact k x h
    | inr h =>
      obtain ⟨y, hy, he⟩ := r x h
      cases he with
      | inl he => exact he ▸ hy
      | inr he =>
        have hyok : AxOk s y := by
          cases m y hy with
          | inl h' => exact ha y h'
          | inr h' => exact hb y h'
        rw [axEq_eq hs (hb x h) hyok he]
        exact hy

/-- Every kept tag comes from one of the lists. -/
theorem mergeDefs_sub {a b : List DefTag} (x : DefTag) (h : x ∈ mergeDefs a b) : x ∈ a ∨ x ∈ b :=
  (mergeBy_spec defEq a b).2.2 x h

/-- Every tag of either list has a kept tag with the same sequents. -/
theorem mergeDefs_cover {s : Store} (hs : StoreOk s) {a b : List DefTag}
    (ha : ∀ x, x ∈ a → DefOk s x) (hb : ∀ x, x ∈ b → DefOk s x) (x : DefTag)
    (h : x ∈ a ∨ x ∈ b) : ∃ y, y ∈ mergeDefs a b ∧ defSeqs y = defSeqs x := by
  obtain ⟨k, r, m⟩ := mergeBy_spec defEq a b
  cases h with
  | inl h => exact ⟨x, k x h, rfl⟩
  | inr h =>
    obtain ⟨y, hy, he⟩ := r x h
    refine ⟨y, hy, ?_⟩
    cases he with
    | inl he => rw [he]
    | inr he => exact (defEq_seqs hs (hb x h) ((m y hy).elim (ha y) (hb y)) he).symm

theorem thAxs_sub {axs axs' : List Ax} {defs defs' : List DefTag}
    (ha : ∀ x, x ∈ axs → x ∈ axs')
    (hd : ∀ d, d ∈ defs → ∃ d', d' ∈ defs' ∧ defSeqs d' = defSeqs d) :
    ∀ q, q ∈ thAxs axs defs → q ∈ thAxs axs' defs' := by
  intro q hq
  simp only [thAxs, List.mem_append, List.mem_map, List.mem_flatMap] at hq ⊢
  cases hq with
  | inl h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Or.inl ⟨x, ha x hx, rfl⟩
  | inr h =>
    obtain ⟨d, hd', hq⟩ := h
    obtain ⟨d', hm, he⟩ := hd d hd'
    exact Or.inr ⟨d', hm, he ▸ hq⟩

/-!
## Building a theorem
-/

theorem mkThm_rel {s s' : Store} {hyps : List Term} {concl : Term} {axs : List Ax}
    {defs : List DefTag} {th : Thm} (hs : StoreOk s)
    (h : mkThm hyps concl axs defs s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧
      th = { hyps := normalizeHyps hyps, concl := concl, axioms := axs, defs := defs } := by
  unfold mkThm at h
  split at h
  · cases h
  · rename_i b s₁ hb
    obtain ⟨hs₁, e₁, _, _⟩ := internTy_rel hs (kind := .op boolName .undef [])
      ⟨trivial, fun _ ha => by cases ha⟩ hb
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · cases h
        exact ⟨hs₁, e₁, rfl⟩

/-- A derivation whose hypotheses are among the erased `hyps` gives the
theorem object `mkThm` builds from `hyps`. -/
theorem thmOk_finish {s : Store} (hs : StoreOk s) {hyps : List Term} {concl : Term}
    {axs : List Ax} {defs : List DefTag} {D : List Term}
    (hh : ∀ h, h ∈ hyps → tmImage s h) (hc : tmImage s concl)
    (hax : ∀ a, a ∈ axs → AxOk s a) (hdf : ∀ d, d ∈ defs → DefOk s d)
    (d : Deriv (thAxs axs defs) D (eraseTm concl))
    (hsub : ∀ e, e ∈ D → e ∈ hyps.map eraseTm)
    (hb : ∀ h, h ∈ hyps → IsBool (eraseTm h))
    (hcov : ∀ d, d ∈ defs → ∀ a, a ∈ defAxs d → a ∈ axs) :
    ThmOk s { hyps := normalizeHyps hyps, concl := concl, axioms := axs, defs := defs } := by
  refine ⟨?_, hc, hax, hdf, ?_, hcov⟩
  · intro h hm
    exact hh h ((normalizeHyps_mem hs hh h).mp hm)
  · refine Deriv.weaken D _ _ d ?_ ?_
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hsub e he)
      exact List.mem_map_of_mem ((normalizeHyps_mem hs hh x).mpr hx)
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact hb x ((normalizeHyps_mem hs hh x).mp hx)

theorem bind_ok {α β : Type} {x : M α} {f : α → M β} {s s' : Store} {b : β}
    (h : (x >>= f) s = .ok b s') : ∃ a s₁, x s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a s₁ hx
    exact ⟨a, s₁, hx, h⟩
  · cases h

theorem thmOk_isBool {s : Store} {th : Thm} (ht : ThmOk s th) :
    IsBool (eraseTm th.concl) ∧ ∀ h, h ∈ th.hyps → IsBool (eraseTm h) := by
  obtain ⟨hc, hh⟩ := deriv_wt ht.deriv
  exact ⟨hc, fun h hm => hh _ (List.mem_map_of_mem hm)⟩

theorem thmOk_concl_bool {s : Store} {th : Thm} (ht : ThmOk s th) :
    eraseTy th.concl.typeOf = boolAt 0 := by
  obtain ⟨⟨w⟩, _⟩ := thmOk_isBool ht
  exact (wt_erase_typeOf w).symm

theorem thmOk_concl_in {s : Store} {th : Thm} (ht : ThmOk s th) : TmIn s [] th.concl := by
  obtain ⟨⟨w⟩, _⟩ := thmOk_isBool ht
  exact ⟨ht.concl, ⟨thmOk_concl_bool ht ▸ w⟩⟩

section Binary

variable {s : Store} {th₁ th₂ : Thm}

theorem deriv_left (hs : StoreOk s) (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂)
    {hyps : List Term} {c : Term} (d : Deriv (thAxs th₁.axioms th₁.defs) hyps c) :
    Deriv (thAxs (mergeAxs th₁.axioms th₂.axioms) (mergeDefs th₁.defs th₂.defs)) hyps c :=
  Deriv.mono (thAxs_sub
    (fun x hx => (mergeAxs_mem hs t₁.axs t₂.axs x).mpr (Or.inl hx))
    (fun x hx => mergeDefs_cover hs t₁.defs t₂.defs x (Or.inl hx))) d

theorem deriv_right (hs : StoreOk s) (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂)
    {hyps : List Term} {c : Term} (d : Deriv (thAxs th₂.axioms th₂.defs) hyps c) :
    Deriv (thAxs (mergeAxs th₁.axioms th₂.axioms) (mergeDefs th₁.defs th₂.defs)) hyps c :=
  Deriv.mono (thAxs_sub
    (fun x hx => (mergeAxs_mem hs t₁.axs t₂.axs x).mpr (Or.inr hx))
    (fun x hx => mergeDefs_cover hs t₁.defs t₂.defs x (Or.inr hx))) d

/-- The theorem a two-premise rule builds, from a derivation over the merged
axioms whose hypotheses are among the erased `hyps`. -/
theorem thmOk_binary (hs : StoreOk s) (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂)
    {hyps D : List Term} {concl : Term}
    (hh : ∀ h, h ∈ hyps → h ∈ th₁.hyps ∨ h ∈ th₂.hyps) (hc : tmImage s concl)
    (d : Deriv (thAxs (mergeAxs th₁.axioms th₂.axioms) (mergeDefs th₁.defs th₂.defs)) D
      (eraseTm concl))
    (hsub : ∀ e, e ∈ D → e ∈ hyps.map eraseTm) :
    ThmOk s
      { hyps := normalizeHyps hyps
        concl := concl
        axioms := mergeAxs th₁.axioms th₂.axioms
        defs := mergeDefs th₁.defs th₂.defs } := by
  refine thmOk_finish hs ?_ hc ?_ ?_ d hsub ?_ ?_
  rotate_left 4
  · intro x hx a ha
    cases mergeDefs_sub x hx with
    | inl h' => exact (mergeAxs_mem hs t₁.axs t₂.axs a).mpr (Or.inl (t₁.cover x h' a ha))
    | inr h' => exact (mergeAxs_mem hs t₁.axs t₂.axs a).mpr (Or.inr (t₂.cover x h' a ha))
  · intro h hm
    cases hh h hm with
    | inl h' => exact t₁.hyps h h'
    | inr h' => exact t₂.hyps h h'
  · intro a ha
    cases (mergeAxs_mem hs t₁.axs t₂.axs a).mp ha with
    | inl h' => exact t₁.axs a h'
    | inr h' => exact t₂.axs a h'
  · intro a ha
    cases mergeDefs_sub a ha with
    | inl h' => exact t₁.defs a h'
    | inr h' => exact t₂.defs a h'
  · intro h hm
    cases hh h hm with
    | inl h' => exact (thmOk_isBool t₁).2 h h'
    | inr h' => exact (thmOk_isBool t₂).2 h h'

end Binary

/-!
## The rules
-/

theorem ruleRefl_rel {s s' : Store} {t : Term} {th : Thm} (hs : StoreOk s)
    (ht : TmIn s [] t) (h : ruleRefl t s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleRefl at h
  split at h
  · cases h
  · rename_i eq s₁ heq
    obtain ⟨hs₁, e₁, hei, _, hee, _⟩ := mkEq_rel hs ht.1 ht.1 heq
    obtain ⟨hs₂, e₂, rfl⟩ := mkThm_rel hs₁ h
    refine ⟨hs₂, e₁.trans e₂, thmOk_finish hs₂ (D := []) (fun _ hm => by cases hm)
      (e₂.tm _ hei) (fun _ ha => by cases ha) (fun _ hd => by cases hd) ?_
      (fun _ he => by cases he) (fun _ hm => by cases hm) (fun _ hd => by cases hd)⟩
    rw [hee]
    obtain ⟨w⟩ := ht.2
    exact Deriv.refl _ _ ⟨w⟩

theorem ruleAssume_rel {s s' : Store} {t : Term} {th : Thm} (hs : StoreOk s)
    (ht : TmIn s [] t) (h : ruleAssume t s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleAssume at h
  split at h
  · cases h
  · rename_i b s₁ hb
    obtain ⟨hs₁, e₁, hbi, hbk⟩ := internTy_rel hs (kind := .op boolName .undef [])
      ⟨trivial, fun _ ha => by cases ha⟩ hb
    split at h
    · cases h
    · rename_i hid
      have hty : t.typeOf = b :=
        hs₁.inv.tyUniq _ _ (e₁.ty _ (typeOf_image hs ht.1)) hbi (by simpa using hid)
      obtain ⟨hs₂, e₂, rfl⟩ := mkThm_rel hs₁ h
      have hbool : IsBool (eraseTm t) := by
        obtain ⟨w⟩ := ht.2
        rw [hty, eraseTy_bool_kind hbk] at w
        exact ⟨w⟩
      have himg : tmImage s' t := e₂.tm _ (e₁.tm _ ht.1)
      refine ⟨hs₂, e₁.trans e₂, thmOk_finish hs₂ (D := [eraseTm t]) (hyps := [t])
        ?_ himg (fun _ ha => by cases ha) (fun _ hd => by cases hd)
        (Deriv.assume _ hbool) (fun e he => by simpa using he) ?_ (fun _ hd => by cases hd)⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        exact hx ▸ himg
      · intro x hx
        simp only [List.mem_singleton] at hx
        exact hx ▸ hbool

theorem ruleEqMp_rel {s s' : Store} {th₁ th₂ th : Thm} (hs : StoreOk s) (hn : Normal s)
    (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂) (h : ruleEqMp th₁ th₂ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleEqMp at h
  split at h
  · cases h
  · rename_i lhs rhs s₁ hd
    obtain ⟨⟨w₁⟩, _⟩ := thmOk_isBool t₁
    obtain ⟨rfl, hli, hri, _, hshape⟩ := destEq_rel hs t₁.concl hn.2.2.1 w₁ hd
    split at h
    · cases h
    · rename_i hchk
      simp only [hn.1, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq,
        Decidable.not_not] at hchk
      have hlhs : lhs = th₂.concl := hs.inv.tmUniq _ _ hli t₂.concl hchk
      obtain ⟨hs₂, e₂, rfl⟩ := mkThm_rel hs h
      have d₁ := t₁.deriv
      rw [hshape, hlhs, thmOk_concl_bool t₂] at d₁
      have d := Deriv.eqMp _ _ _ _ (deriv_left hs t₁ t₂ d₁) (deriv_right hs t₁ t₂ t₂.deriv)
      refine ⟨hs₂, e₂, ThmOk.mono e₂ (thmOk_binary hs t₁ t₂ ?_ hri d ?_)⟩
      · intro x hx
        exact (unionHyps_mem hs t₁.hyps t₂.hyps x).mp hx
      · intro e he
        cases List.mem_append.mp he with
        | inl he =>
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          exact List.mem_map_of_mem ((unionHyps_mem hs t₁.hyps t₂.hyps x).mpr (Or.inl hx))
        | inr he =>
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          exact List.mem_map_of_mem ((unionHyps_mem hs t₁.hyps t₂.hyps x).mpr (Or.inr hx))

theorem mem_diffHyps {x u : Term} {xs : List Term} :
    x ∈ diffHyps xs [u] ↔ x ∈ xs ∧ x.id ≠ u.id := by
  simp [diffHyps]

theorem ruleDeduct_rel {s s' : Store} {th₁ th₂ th : Thm} (hs : StoreOk s)
    (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂) (h : ruleDeduct th₁ th₂ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleDeduct at h
  dsimp only at h
  split at h
  · cases h
  · rename_i eq s₁ heq
    obtain ⟨hs₁, e₁, hei, _, hee, _⟩ := mkEq_rel hs t₁.concl t₂.concl heq
    obtain ⟨hs₂, e₂, rfl⟩ := mkThm_rel hs₁ h
    have d := Deriv.deduct _ _ _ _ (deriv_left hs t₁ t₂ t₁.deriv)
      (deriv_right hs t₁ t₂ t₂.deriv)
    rw [← thmOk_concl_bool t₁, ← hee] at d
    have hd₁ : ∀ x, x ∈ diffHyps th₁.hyps [th₂.concl] → tmImage s x :=
      fun x hx => t₁.hyps x (mem_diffHyps.mp hx).1
    have hd₂ : ∀ x, x ∈ diffHyps th₂.hyps [th₁.concl] → tmImage s x :=
      fun x hx => t₂.hyps x (mem_diffHyps.mp hx).1
    refine ⟨hs₂, e₁.trans e₂, ThmOk.mono e₂
      (thmOk_binary hs₁ (t₁.mono e₁) (t₂.mono e₁) ?_ hei d ?_)⟩
    · intro x hx
      cases (unionHyps_mem hs hd₁ hd₂ x).mp hx with
      | inl h' => exact Or.inl (mem_diffHyps.mp h').1
      | inr h' => exact Or.inr (mem_diffHyps.mp h').1
    · intro e he
      cases List.mem_append.mp he with
      | inl he =>
        obtain ⟨hm, hne⟩ := List.mem_filter.mp he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        have hid : x.id ≠ th₂.concl.id := by
          intro hid
          have := hs.inv.tmUniq _ _ (t₁.hyps x hx) t₂.concl hid
          simp [this] at hne
        exact List.mem_map_of_mem
          ((unionHyps_mem hs hd₁ hd₂ x).mpr (Or.inl (mem_diffHyps.mpr ⟨hx, hid⟩)))
      | inr he =>
        obtain ⟨hm, hne⟩ := List.mem_filter.mp he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        have hid : x.id ≠ th₁.concl.id := by
          intro hid
          have := hs.inv.tmUniq _ _ (t₂.hyps x hx) t₁.concl hid
          simp [this] at hne
        exact List.mem_map_of_mem
          ((unionHyps_mem hs hd₁ hd₂ x).mpr (Or.inr (mem_diffHyps.mpr ⟨hx, hid⟩)))

theorem ruleApp_rel {s s' : Store} {th₁ th₂ th : Thm} (hs : StoreOk s) (hn : Normal s)
    (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂) (h : ruleApp th₁ th₂ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleApp at h
  obtain ⟨⟨l₁, r₁⟩, s₁, hd₁, k₁⟩ := bind_ok h
  clear h
  obtain ⟨⟨w₁⟩, _⟩ := thmOk_isBool t₁
  obtain ⟨hs₁e, hl₁, hr₁, hty₁, hsh₁⟩ := destEq_rel hs t₁.concl hn.2.2.1 w₁ hd₁
  subst hs₁e
  dsimp only at k₁
  obtain ⟨⟨l₂, r₂⟩, s₂, hd₂, k₂⟩ := bind_ok k₁
  clear k₁
  obtain ⟨⟨w₂⟩, _⟩ := thmOk_isBool t₂
  obtain ⟨hs₂e, hl₂, hr₂, hty₂, hsh₂⟩ := destEq_rel hs t₂.concl hn.2.2.1 w₂ hd₂
  subst hs₂e
  dsimp only at k₂
  obtain ⟨a, s₃, ha, k₃⟩ := bind_ok k₂
  clear k₂
  obtain ⟨hs₃, e₃, hai, cod, hcod, hak⟩ := mkApp_rel hs hl₁ hl₂ ha
  obtain ⟨b, s₄, hb, k₄⟩ := bind_ok k₃
  clear k₃
  obtain ⟨hs₄, e₄, hbi, cod', hcod', hbk⟩ := mkApp_rel hs₃ (e₃.tm _ hr₁) (e₃.tm _ hr₂) hb
  obtain ⟨c, s₅, hc, h⟩ := bind_ok k₄
  clear k₄
  obtain ⟨hs₅, e₅, hci, _, hce, _⟩ := mkEq_rel hs₄ (e₄.tm _ hai) hbi hc
  obtain ⟨hs₆, e₆, rfl⟩ := mkThm_rel hs₅ h
  rw [← hty₁, ← hty₂, hcod] at hcod'
  simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod'
  subst hcod'
  have d₁ := t₁.deriv
  have d₂ := t₂.deriv
  rw [hsh₁, eraseTy_arrow_kind hcod] at d₁
  rw [hsh₂] at d₂
  have d := Deriv.appThm _ _ _ _ _ _ _ _ (deriv_left hs t₁ t₂ d₁) (deriv_right hs t₁ t₂ d₂)
  have hae : eraseTm a = mkAppT (eraseTm l₁) (eraseTm l₂) (eraseTy cod) := by
    rw [eraseTm_kind hak]
    rfl
  have hbe : eraseTm b = mkAppT (eraseTm r₁) (eraseTm r₂) (eraseTy cod) := by
    rw [eraseTm_kind hbk]
    rfl
  rw [← hae, ← hbe, ← typeOf_app hak, ← hce] at d
  have e₃₅ := (e₃.trans e₄).trans e₅
  refine ⟨hs₆, e₃₅.trans e₆, ThmOk.mono e₆
    (thmOk_binary hs₅ (t₁.mono e₃₅) (t₂.mono e₃₅) ?_ hci d ?_)⟩
  · intro x hx
    exact (unionHyps_mem hs t₁.hyps t₂.hyps x).mp hx
  · intro e he
    cases List.mem_append.mp he with
    | inl he =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact List.mem_map_of_mem ((unionHyps_mem hs t₁.hyps t₂.hyps x).mpr (Or.inl hx))
    | inr he =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact List.mem_map_of_mem ((unionHyps_mem hs t₁.hyps t₂.hyps x).mpr (Or.inr hx))

/-!
## Derived rules

`sym`, `trans`, `proveHyp` and the two congruence helpers are compositions of
the rules above.
-/

theorem tmIn_app {s : Store} {Γ : List HolType} {t f a : Term} {ty : HolType}
    (hs : StoreOk s) (ht : TmIn s Γ t) (hk : t.kind = .app f a ty) :
    TmIn s Γ f ∧ TmIn s Γ a := by
  have hn := hs.tmOk t ht.1
  rw [hk] at hn
  obtain ⟨w⟩ := ht.2
  rw [eraseTm_kind hk, eraseTKind, typeOf_app hk] at w
  cases w with
  | app _ _ _ dom _ iArr _ wf wa =>
    exact ⟨⟨hn.1, ⟨wt_erase_typeOf wf ▸ wf⟩⟩, ⟨hn.2.1, ⟨wt_erase_typeOf wa ▸ wa⟩⟩⟩

theorem ruleRator_rel {s s' : Store} {th₁ th : Thm} {tm : Term} (hs : StoreOk s)
    (hn : Normal s) (t₁ : ThmOk s th₁) (ht : TmIn s [] tm)
    (h : ruleRator th₁ tm s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleRator at h
  obtain ⟨th₀, s₁, h₀, k⟩ := bind_ok h
  obtain ⟨hs₁, e₁, t₀⟩ := ruleRefl_rel hs ht h₀
  obtain ⟨hs₂, e₂, t₂⟩ := ruleApp_rel hs₁ (hn.mono e₁) (t₁.mono e₁) t₀ k
  exact ⟨hs₂, e₁.trans e₂, t₂⟩

theorem ruleRand_rel {s s' : Store} {th₁ th : Thm} {tm : Term} (hs : StoreOk s)
    (hn : Normal s) (ht : TmIn s [] tm) (t₁ : ThmOk s th₁)
    (h : ruleRand tm th₁ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleRand at h
  obtain ⟨th₀, s₁, h₀, k⟩ := bind_ok h
  obtain ⟨hs₁, e₁, t₀⟩ := ruleRefl_rel hs ht h₀
  obtain ⟨hs₂, e₂, t₂⟩ := ruleApp_rel hs₁ (hn.mono e₁) t₀ (t₁.mono e₁) k
  exact ⟨hs₂, e₁.trans e₂, t₂⟩

theorem ruleProveHyp_rel {s s' : Store} {th₁ th₂ th : Thm} (hs : StoreOk s)
    (hn : Normal s) (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂)
    (h : ruleProveHyp th₁ th₂ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleProveHyp at h
  obtain ⟨th₀, s₁, h₀, k⟩ := bind_ok h
  obtain ⟨hs₁, e₁, t₀⟩ := ruleDeduct_rel hs t₁ t₂ h₀
  obtain ⟨hs₂, e₂, t₃⟩ := ruleEqMp_rel hs₁ (hn.mono e₁) t₀ (t₁.mono e₁) k
  exact ⟨hs₂, e₁.trans e₂, t₃⟩

theorem ruleTrans_rel {s s' : Store} {th₁ th₂ th : Thm} (hs : StoreOk s)
    (hn : Normal s) (t₁ : ThmOk s th₁) (t₂ : ThmOk s th₂)
    (h : ruleTrans th₁ th₂ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleTrans at h
  obtain ⟨⟨tm, x⟩, s₁, hd, k₁⟩ := bind_ok h
  clear h
  obtain ⟨hse, ty, hk⟩ := destApp_rel hd
  subst hse
  dsimp only at k₁
  obtain ⟨th₀, s₂, h₀, k₂⟩ := bind_ok k₁
  clear k₁
  obtain ⟨hs₂, e₂, t₀⟩ := ruleRefl_rel hs (tmIn_app hs (thmOk_concl_in t₁) hk).1 h₀
  obtain ⟨th₃, s₃, h₃, k₃⟩ := bind_ok k₂
  clear k₂
  obtain ⟨hs₃, e₃, t₃⟩ := ruleApp_rel hs₂ (hn.mono e₂) t₀ (t₂.mono e₂) h₃
  obtain ⟨hs₄, e₄, t₄⟩ :=
    ruleEqMp_rel hs₃ (hn.mono (e₂.trans e₃)) t₃ (t₁.mono (e₂.trans e₃)) k₃
  exact ⟨hs₄, (e₂.trans e₃).trans e₄, t₄⟩

theorem ruleSym_rel {s s' : Store} {th₁ th : Thm} (hs : StoreOk s)
    (hn : Normal s) (t₁ : ThmOk s th₁) (h : ruleSym th₁ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleSym at h
  obtain ⟨⟨eqL, x⟩, s₁, hd₁, k₁⟩ := bind_ok h
  clear h
  obtain ⟨hse, ty₁, hk₁⟩ := destApp_rel hd₁
  subst hse
  dsimp only at k₁
  obtain ⟨⟨eq, l⟩, s₂, hd₂, k₂⟩ := bind_ok k₁
  clear k₁
  obtain ⟨hse, ty₂, hk₂⟩ := destApp_rel hd₂
  subst hse
  dsimp only at k₂
  have hin := tmIn_app hs (tmIn_app hs (thmOk_concl_in t₁) hk₁).1 hk₂
  obtain ⟨th₀, s₃, h₀, k₃⟩ := bind_ok k₂
  clear k₂
  obtain ⟨hs₃, e₃, t₀⟩ := ruleRefl_rel hs hin.2 h₀
  obtain ⟨thE, s₄, hE, k₄⟩ := bind_ok k₃
  clear k₃
  obtain ⟨hs₄, e₄, tE⟩ := ruleRefl_rel hs₃ (hin.1.mono e₃) hE
  obtain ⟨thR, s₅, hR, k₅⟩ := bind_ok k₄
  clear k₄
  have e₃₄ := e₃.trans e₄
  obtain ⟨hs₅, e₅, tR⟩ := ruleApp_rel hs₄ (hn.mono e₃₄) tE (t₁.mono e₃₄) hR
  obtain ⟨th₁', s₆, h₁', k₆⟩ := bind_ok k₅
  clear k₅
  have e₃₅ := e₃₄.trans e₅
  obtain ⟨hs₆, e₆, t₁'⟩ := ruleApp_rel hs₅ (hn.mono e₃₅) tR (t₀.mono (e₄.trans e₅)) h₁'
  have e₃₆ := e₃₅.trans e₆
  obtain ⟨hs₇, e₇, t₇⟩ :=
    ruleEqMp_rel hs₆ (hn.mono e₃₆) t₁' (t₀.mono ((e₄.trans e₅).trans e₆)) k₆
  exact ⟨hs₇, e₃₆.trans e₇, t₇⟩

end PanZk.HolMeta
