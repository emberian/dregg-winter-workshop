import Std

/-!
# Which hidden wires can a verifier forget?

An interface state in B can include a whole vector of shared wires. Use
the reachable subtype of B if reachability has been established. Composition
joins the prefix and continuation on the same hidden state. A lossy interface
lets each side pick its own representative of a common label.

This is an exact semantic criterion. It models no computational limit on the
party choosing representatives. Cryptographic commitments need a separate
binding or knowledge argument. Hiding a variable by existential quantification
does not establish privacy of a protocol transcript.
-/

namespace Hfhss.BonsaiContinuation

variable {A B C H D E : Type}

/-- Compose first, then hide the shared interface value. -/
def joint (f : A → B → Prop) (s : B → C → Prop) (a : A) (c : C) : Prop :=
  ∃ b, f a b ∧ s b c

/-- Hide each local representative separately, then join only their labels. -/
def viaLabel (π : B → H) (f : A → B → Prop) (s : B → C → Prop)
    (a : A) (c : C) : Prop :=
  ∃ b b', f a b ∧ π b = π b' ∧ s b' c

/-- Replacing the interface by a label preserves every prefix relation. -/
def Adequate (π : B → H) (s : B → C → Prop) : Prop :=
  ∀ (A : Type) (f : A → B → Prop) (a : A) (c : C),
    viaLabel π f s a c ↔ joint f s a c

/-- A label may forget exactly those distinctions the continuation cannot
observe. The singleton prefix in the forward proof witnesses any failure. -/
theorem adequate_iff (π : B → H) (s : B → C → Prop) :
    Adequate π s ↔ ∀ b b', π b = π b' → ∀ c, s b c ↔ s b' c := by
  have transfer (ok : Adequate π s) (b b' : B) (h : π b = π b') (c : C)
      (v : s b' c) : s b c := by
    obtain ⟨w, hw, hs⟩ := (ok Unit (fun _ x => x = b) () c).mp ⟨b, b', rfl, h, v⟩
    exact hw ▸ hs
  constructor
  · intro ok b b' h c
    exact ⟨transfer ok b' b h.symm c, transfer ok b b' h c⟩
  · intro agree _ f a c
    constructor
    · rintro ⟨b, b', hf, h, hs⟩
      exact ⟨b, hf, (agree b b' h c).mpr hs⟩
    · rintro ⟨b, hf, hs⟩
      exact ⟨b, b, hf, rfl, hs⟩

/-- Equivalently the entire continuation factors through the label. -/
theorem factors_iff (π : B → H) (s : B → C → Prop) :
    Adequate π s ↔ ∃ t : H → C → Prop, ∀ b c, s b c ↔ t (π b) c := by
  rw [adequate_iff]
  constructor
  · intro agree
    refine ⟨fun h c => ∃ b, h = π b ∧ s b c, ?_⟩
    intro b c
    constructor
    · exact fun hs => ⟨b, rfl, hs⟩
    · rintro ⟨b', h, hs⟩
      exact (agree b b' h c).mpr hs
  · rintro ⟨t, ht⟩ b b' h c
    rw [ht, ht b', h]

/-- The canonical quotient label is the set of all possible observations.
Every adequate label distinguishes states with different such sets. -/
theorem coarsest (s : B → C → Prop) :
    Adequate s s ∧ ∀ (π : B → H), Adequate π s → ∀ b b', π b = π b' → s b = s b' := by
  constructor
  · apply (adequate_iff _ _).mpr
    intro b b' h c
    rw [h]
  · intro π ok b b' h
    exact funext (fun c => propext ((adequate_iff π s).mp ok b b' h c))

/-- Soundness survives postprocessing, including hiding part of the evidence. -/
theorem postprocess {π : B → H} {s : B → C → Prop}
    (ok : Adequate π s) (r : C → D → Prop) : Adequate π (joint s r) := by
  apply (adequate_iff _ _).mpr
  intro b b' h d
  have hs := (coarsest s).2 π ok b b' h
  simp only [joint, hs]

def observe (g : B → C) (b : B) (c : C) : Prop := g b = c

theorem observe_iff (π : B → H) (g : B → C) :
    Adequate π (observe g) ↔ ∀ b b', π b = π b' → g b = g b' := by
  rw [adequate_iff]
  constructor
  · exact fun ok b b' h => (ok b b' h (g b')).mpr rfl
  · intro ok b b' h c
    simp only [observe, ok b b' h]

/-- Inference and its evidence are *joint* observations of a shared state. -/
theorem with_evidence (π : B → H) (g : B → C) (ev : B → E) :
    Adequate π (observe (fun b => (g b, ev b))) ↔
      Adequate π (observe g) ∧ Adequate π (observe ev) := by
  simp only [observe_iff, Prod.mk.injEq]
  exact ⟨fun ok => ⟨fun b b' h => (ok b b' h).1, fun b b' h => (ok b b' h).2⟩,
    fun ⟨u,v⟩ b b' h => ⟨u b b' h, v b b' h⟩⟩

/-- If any continuation can be demanded, the interface must retain everything. -/
theorem all_suffixes (π : B → H) :
    (∀ (C : Type) (s : B → C → Prop), Adequate π s) ↔ Function.Injective π := by
  constructor
  · intro ok b b' h
    exact (observe_iff π id).mp (ok B (observe id)) b b' h
  · intro inj _ s
    apply (adequate_iff _ _).mpr
    intro b b' h c
    rw [inj h]

/-- A prefix can erase the second component for inference alone. A request
for that component as evidence makes the same erasure unsound. -/
theorem hidden_example :
    Adequate (@Prod.fst Bool Bool) (observe Prod.fst) ∧
    ¬ Adequate (@Prod.fst Bool Bool) (observe (fun b => (b.1, b.2))) := by
  refine ⟨(observe_iff _ _).mpr (fun _ _ eq => eq), ?_⟩
  intro ok
  have h := (observe_iff _ _).mp ok (false, false) (false, true) rfl
  cases h

/-- If late queries separate possible states, retaining enough information to
answer every one of them exactly already determines the whole state. -/
theorem separating_queries {Q : Type} (π : B → H) (g : B → C) (query : Q → B → E)
    (separates : ∀ x y, (∀ q, query q x = query q y) → x = y) :
    (∀ q, Adequate π (observe (fun x => (g x, query q x)))) ↔ Function.Injective π := by
  constructor
  · intro ok x y h
    apply separates x y
    intro q
    have ev := ((with_evidence π g (query q)).mp (ok q)).2
    exact (observe_iff π (query q)).mp ev x y h
  · exact fun inj _ => (all_suffixes π).mpr inj _ _

/-- In particular an evaluation oracle that agrees with its input table
on every Boolean vertex can recover every coordinate. This uses only the
vertex law for multilinear extensions. It does not bound the size of a
commitment when the prover retains or can reconstruct the table. -/
theorem vertex_queries {n : Nat} {F : Type} {Q : Type}
    (π : ((Fin n → Bool) → F) → H) (g : ((Fin n → Bool) → F) → C)
    (query : Q → ((Fin n → Bool) → F) → F) (vertex : (Fin n → Bool) → Q)
    (at_vertex : ∀ i x, query (vertex i) x = x i) :
    (∀ q, Adequate π (observe (fun x => (g x, query q x)))) ↔ Function.Injective π := by
  apply separating_queries
  intro x y eq
  funext i
  exact (at_vertex i x).symm.trans ((eq (vertex i)).trans (at_vertex i y))

section Linear

-- Only the four scalar identities used by a basis-vector dot are needed.
variable {F : Type} [Zero F] [One F] [Add F] [Mul F]

def dot : {n : Nat} → (Fin n → F) → (Fin n → F) → F
  | 0, _, _ => 0
  | _+1, r, x => r 0 * x 0 + dot (fun i => r i.succ) (fun i => x i.succ)

omit [One F] in
theorem dot_zero (zm : ∀ t : F, 0 * t = 0) (za : ∀ t : F, 0 + t = t)
    {n : Nat} (x : Fin n → F) : dot (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (· + dot (fun _ => 0) (fun i : Fin n => x i.succ))
      (zm (x 0))).trans ((za _).trans (ih _))

theorem dot_basis (zm : ∀ t : F, 0 * t = 0) (om : ∀ t : F, 1 * t = t)
    (za : ∀ t : F, 0 + t = t) (az : ∀ t : F, t + 0 = t)
    {n : Nat} (j : Fin n) (x : Fin n → F) :
    dot (fun i => if i = j then 1 else 0) x = x j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have sn (i : Fin n) : i.succ ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have ns (i : Fin n) : 0 ≠ i.succ := Ne.symm (sn i)
    cases j using Fin.cases with
    | zero => simp [dot, sn, om, dot_zero zm za, az]
    | succ j =>
      simp only [dot, ns, Fin.succ_inj, ite_false, zm, za]
      exact ih j (fun i => x i.succ)

/-- The label is fixed *before* the challenge and is the only available state.
If any fresh dot-product query must be answered exactly, basis challenges alone
force it to separate every pair of distinct vectors. Retaining a witness
elsewhere, recomputing it or allowing probabilistic error changes the problem. -/
theorem all_probes (zm : ∀ t : F, 0 * t = 0) (om : ∀ t : F, 1 * t = t)
    (za : ∀ t : F, 0 + t = t) (az : ∀ t : F, t + 0 = t)
    {n : Nat} (π : (Fin n → F) → H) (g : (Fin n → F) → C) :
    (∀ r : Fin n → F, Adequate π (observe (fun x => (g x, dot r x)))) ↔
      Function.Injective π := by
  apply separating_queries
  intro x y eq
  funext j
  let r : Fin n → F := fun i => if i = j then 1 else 0
  exact (dot_basis zm om za az j x).symm.trans ((eq r).trans (dot_basis zm om za az j y))

end Linear

#print axioms adequate_iff
#print axioms factors_iff
#print axioms coarsest
#print axioms postprocess
#print axioms with_evidence
#print axioms all_suffixes
#print axioms hidden_example
#print axioms separating_queries
#print axioms vertex_queries
#print axioms all_probes

end Hfhss.BonsaiContinuation
