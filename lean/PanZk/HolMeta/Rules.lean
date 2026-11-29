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
  s.options.weakEqMp = false ∧ s.options.weakAbs = false ∧ s.options.weakEq = false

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
  | .tdef name absN repN vars pred =>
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

def DefOk (s : Store) : DefTag → Prop
  | .cdef _ rhs => tmImage s rhs
  | .tdef _ _ _ _ pred => tmImage s pred

structure ThmOk (s : Store) (th : Thm) : Prop where
  hyps : ∀ h, h ∈ th.hyps → tmImage s h
  concl : tmImage s th.concl
  axs : ∀ a, a ∈ th.axioms → AxOk s a
  defs : ∀ d, d ∈ th.defs → DefOk s d
  deriv : Deriv (thAxs th.axioms th.defs) (th.hyps.map eraseTm) (eraseTm th.concl)

theorem DefOk.mono {s s' : Store} (h : Ext s s') : {d : DefTag} → DefOk s d → DefOk s' d
  | .cdef _ _, hd => h.tm _ hd
  | .tdef _ _ _ _ _, hd => h.tm _ hd

theorem ThmOk.mono {s s' : Store} {th : Thm} (h : Ext s s') (ht : ThmOk s th) : ThmOk s' th :=
  ⟨fun x hx => h.tm x (ht.hyps x hx), h.tm _ ht.concl,
    fun a ha => ⟨h.tm _ (ht.axs a ha).1, fun x hx => h.tm x ((ht.axs a ha).2 x hx)⟩,
    fun d hd => DefOk.mono h (ht.defs d hd), ht.deriv⟩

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

theorem defEq_eq {s : Store} (hs : StoreOk s) : {a b : DefTag} → DefOk s a → DefOk s b →
    defEq a b = true → a = b
  | .cdef n r, .cdef n' r', ha, hb, h => by
    simp only [defEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, hs.inv.tmUniq r r' ha hb h.2]
  | .tdef n a r vs p, .tdef n' a' r' vs' p', ha, hb, h => by
    simp only [defEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, hs.inv.tmUniq p p' ha hb h.2]
  | .cdef _ _, .tdef _ _ _ _ _, _, _, h => by simp [defEq] at h
  | .tdef _ _ _ _ _, .cdef _ _, _, _, h => by simp [defEq] at h

theorem mergeAxs_mem {s : Store} (hs : StoreOk s) {a b : List Ax}
    (ha : ∀ x, x ∈ a → AxOk s x) (hb : ∀ x, x ∈ b → AxOk s x) (x : Ax) :
    x ∈ mergeAxs a b ↔ x ∈ a ∨ x ∈ b := by
  obtain ⟨k, r, m⟩ := foldl_dedup axEq b a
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

theorem mergeDefs_mem {s : Store} (hs : StoreOk s) {a b : List DefTag}
    (ha : ∀ x, x ∈ a → DefOk s x) (hb : ∀ x, x ∈ b → DefOk s x) (x : DefTag) :
    x ∈ mergeDefs a b ↔ x ∈ a ∨ x ∈ b := by
  obtain ⟨_, r, m⟩ := foldl_dedup defEq (a ++ b) []
  have hall : ∀ y, y ∈ a ++ b → DefOk s y := by
    intro y hy
    cases List.mem_append.mp hy with
    | inl h => exact ha y h
    | inr h => exact hb y h
  constructor
  · intro h
    cases m x h with
    | inl h => cases h
    | inr h => exact List.mem_append.mp h
  · intro h
    obtain ⟨y, hy, he⟩ := r x (List.mem_append.mpr h)
    cases he with
    | inl he => exact he ▸ hy
    | inr he =>
      have hyok : DefOk s y := by
        cases m y hy with
        | inl h' => cases h'
        | inr h' => exact hall y h'
      rw [defEq_eq hs (hall x (List.mem_append.mpr h)) hyok he]
      exact hy

theorem thAxs_sub {axs axs' : List Ax} {defs defs' : List DefTag}
    (ha : ∀ x, x ∈ axs → x ∈ axs') (hd : ∀ d, d ∈ defs → d ∈ defs') :
    ∀ q, q ∈ thAxs axs defs → q ∈ thAxs axs' defs' := by
  intro q hq
  simp only [thAxs, List.mem_append, List.mem_map, List.mem_flatMap] at hq ⊢
  cases hq with
  | inl h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Or.inl ⟨x, ha x hx, rfl⟩
  | inr h =>
    obtain ⟨d, hd', hq⟩ := h
    exact Or.inr ⟨d, hd d hd', hq⟩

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
    (hb : ∀ h, h ∈ hyps → IsBool (eraseTm h)) :
    ThmOk s { hyps := normalizeHyps hyps, concl := concl, axioms := axs, defs := defs } := by
  refine ⟨?_, hc, hax, hdf, ?_⟩
  · intro h hm
    exact hh h ((normalizeHyps_mem hs hh h).mp hm)
  · refine Deriv.weaken D _ _ d ?_ ?_
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hsub e he)
      exact List.mem_map_of_mem ((normalizeHyps_mem hs hh x).mpr hx)
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact hb x ((normalizeHyps_mem hs hh x).mp hx)

end PanZk.HolMeta
