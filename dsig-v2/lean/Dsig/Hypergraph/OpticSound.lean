import Dsig.Hypergraph.Optic

/-! # `Dsig.Hypergraph.OpticSound`: the reverse leg evaluates to the reverse pass

* `cot ts vs g s` is what the monomials `ts` of one edge send back to source port `s` from
  target cotangents `g` at source values `vs`; `revEdge_apply` says `revEdge` clears the
  targets and adds `cot` to every source wire, and the `cot_*` lemmas evaluate it in closed form
  for every operation. `revOp_spec`: the reverse edges `revOp` lays out carry exactly `cot`.
* `Sim` is the invariant of the builder state (the edges laid out so far evaluate, fresh targets,
  residual ports and cotangent inputs keep their input values, the zero wire is `0`), `Agree`
  that the contributions listed for each wire sum to the cotangent of `revEdges`; every builder
  step keeps both (`revStep_spec`, `revSteps_spec`).

Main results:

* `toOptic_rev_eval`: for a netlist whose edges have their arity and stay below its wire count,
  the reverse leg of `toOptic net`, fed residual values `v` and output cotangent `q`, evaluates,
  and its outputs are `revEdges net.edges v (scatter net.outputs q)` on the `Field` inputs and
  `0` on the `Index` inputs;
* `toOptic_vjp`: with `rev_is_transposed_jacobian`, `⟨q, J dx⟩ = ⟨rev(v, q), dx⟩` for every `dx`.

Both hold for any primal assignment `v`, with `J` the forward tangent map `jvpEdges` at `v`. That
`jvpEdges` at an evaluation is the derivative of the evaluated function is not proved here; the
Rust tests check it numerically against the derivative of the polynomial (`tests/optic_adjoint.rs`).
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

/-! ## The cotangent of a source port -/

def termCot (vs : List Fp61) (g : Fp61) (s : Nat) : QTerm → Fp61
  | .const _ => Fp61.zero
  | .lin c i => if i = s then Fp61.mul c g else Fp61.zero
  | .bil c i j =>
    Fp61.add (if i = s then Fp61.mul (Fp61.mul c (vs.getD j Fp61.zero)) g else Fp61.zero)
      (if j = s then Fp61.mul (Fp61.mul c (vs.getD i Fp61.zero)) g else Fp61.zero)

def cot (ts : List (Nat × QTerm)) (vs : List Fp61) (g : Nat → Fp61) (s : Nat) : Fp61 :=
  ts.foldr (fun pt acc => Fp61.add (termCot vs (g pt.1) s pt.2) acc) Fp61.zero

theorem ite_add_zero {c : Prop} [Decidable c] (a b : Fp61) :
    (if c then Fp61.add a b else Fp61.zero) =
      Fp61.add (if c then a else Fp61.zero) (if c then b else Fp61.zero) := by
  split <;> simp

theorem rsum_pick (n i : Nat) (hi : i < n) (p : Nat → Prop) [DecidablePred p] (x : Fp61) :
    rsum n (fun s => if p s then (if i = s then x else Fp61.zero) else Fp61.zero) =
      if p i then x else Fp61.zero := by
  rw [rsum_single n _ i hi (fun s _ hs => by simp [Ne.symm hs])]
  simp

theorem addAt_apply (a : Assign) (w x : Nat) (y : Fp61) :
    addAt a w y x = Fp61.add (a x) (if w = x then y else Fp61.zero) := by
  by_cases h : x = w
  · subst h; simp [addAt, update]
  · simp [addAt, update, h, Ne.symm h]

theorem pushTerm_apply (srcs : List Nat) (vs : List Fp61) (g : Fp61) (a : Assign) (q : QTerm)
    (hq : q.idxLt srcs.length) (w : Nat) :
    pushTerm srcs vs g a q w =
      Fp61.add (a w) (rsum srcs.length fun s =>
        if srcs.getD s 0 = w then termCot vs g s q else Fp61.zero) := by
  cases q with
  | const c => simp [pushTerm, termCot, rsum_eq_zero]
  | lin c i =>
    simp only [QTerm.idxLt] at hq
    simp only [pushTerm, termCot, addAt_apply]
    rw [rsum_pick _ i hq (fun s => srcs.getD s 0 = w)]
  | bil c i j =>
    simp only [QTerm.idxLt] at hq
    simp only [pushTerm, termCot, addAt_apply, ite_add_zero]
    rw [rsum_add, rsum_pick _ i hq.1 (fun s => srcs.getD s 0 = w),
      rsum_pick _ j hq.2 (fun s => srcs.getD s 0 = w), fadd_assoc]

theorem pushTerms_apply (srcs : List Nat) (vs : List Fp61) (g : Nat → Fp61) (w : Nat) :
    ∀ (a : Assign) (ts : List (Nat × QTerm)), (∀ pt ∈ ts, pt.2.idxLt srcs.length) →
    pushTerms srcs vs g a ts w =
      Fp61.add (a w) (rsum srcs.length fun s =>
        if srcs.getD s 0 = w then cot ts vs g s else Fp61.zero)
  | a, [], _ => by simp [pushTerms, cot, rsum_eq_zero]
  | a, (k, q) :: ts, h => by
    simp only [pushTerms]
    rw [pushTerms_apply srcs vs g w _ ts (fun pt hpt => h pt (List.mem_cons_of_mem _ hpt)),
      pushTerm_apply srcs vs (g k) a q (h (k, q) (List.mem_cons_self ..)) w]
    simp only [cot, List.foldr_cons, ite_add_zero]
    rw [rsum_add, fadd_assoc]

theorem writeAll_zeros_apply : ∀ (a : Assign) (ws : List Nat) (w : Nat),
    writeAll a ws (ws.map fun _ => Fp61.zero) w = if w ∈ ws then Fp61.zero else a w
  | a, [], w => by simp [writeAll]
  | a, x :: ws, w => by
    simp only [List.map_cons, writeAll]
    rw [writeAll_zeros_apply _ ws w]
    by_cases h1 : w ∈ ws
    · simp [h1]
    · by_cases h2 : w = x
      · subst h2; simp [update]
      · simp [h1, h2, update]

/-- **One reverse step, per source wire.** A polynomial edge clears its targets and adds the
cotangent of every source port that is wire `w`. -/
theorem revEdge_apply (ed : Edge) (v a : Assign) (hlk : ed.op.lookupLen? = none)
    (hsl : ed.srcs.length = ed.op.arity.1) (w : Nat) :
    revEdge ed v a w =
      Fp61.add (if w ∈ ed.tgts then Fp61.zero else a w)
        (rsum ed.srcs.length fun s => if ed.srcs.getD s 0 = w then
          cot (ed.op.terms ed.pl) (ed.srcs.map v) (fun k => a (ed.tgts.getD k 0)) s else Fp61.zero) := by
  unfold revEdge
  rw [hlk]
  simp only
  rw [pushTerms_apply _ _ _ w _ _ (fun pt hpt => hsl ▸ (terms_bounds ed.op ed.pl hlk pt hpt).2),
    writeAll_zeros_apply]

theorem revEdge_lookup (ed : Edge) (v a : Assign) (len : Nat) (hlk : ed.op.lookupLen? = some len) (w : Nat) :
    revEdge ed v a w = if w ∈ ed.tgts then Fp61.zero else a w := by
  unfold revEdge
  rw [hlk]
  exact writeAll_zeros_apply a ed.tgts w

/-! ## `cot` in closed form -/

theorem cot_nil (vs : List Fp61) (g : Nat → Fp61) (s : Nat) : cot [] vs g s = Fp61.zero := rfl

theorem cot_cons (pt : Nat × QTerm) (ts : List (Nat × QTerm)) (vs : List Fp61) (g : Nat → Fp61) (s : Nat) :
    cot (pt :: ts) vs g s = Fp61.add (termCot vs (g pt.1) s pt.2) (cot ts vs g s) := rfl

theorem cot_append (l₁ l₂ : List (Nat × QTerm)) (vs : List Fp61) (g : Nat → Fp61) (s : Nat) :
    cot (l₁ ++ l₂) vs g s = Fp61.add (cot l₁ vs g s) (cot l₂ vs g s) := by
  induction l₁ with
  | nil => simp [cot_nil]
  | cons pt l ih => rw [List.cons_append, cot_cons, cot_cons, ih, fadd_assoc]

theorem cot_flatMap_range : ∀ (n : Nat) (f : Nat → List (Nat × QTerm)) (vs : List Fp61) (g : Nat → Fp61) (s : Nat),
    cot ((List.range n).flatMap f) vs g s = rsum n fun i => cot (f i) vs g s
  | 0, _, _, _, _ => rfl
  | n + 1, f, vs, g, s => by
    rw [List.range_succ, List.flatMap_append, cot_append, cot_flatMap_range n f vs g s]
    simp [rsum]

theorem cot_map_range (n : Nat) (f : Nat → Nat × QTerm) (vs : List Fp61) (g : Nat → Fp61) (s : Nat) :
    cot ((List.range n).map f) vs g s = rsum n fun i => termCot vs (g (f i).1) s (f i).2 := by
  have : (List.range n).map f = (List.range n).flatMap fun i => [f i] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.flatMap_append, ih]; simp
  rw [this, cot_flatMap_range]
  apply rsum_congr
  intro i _
  simp [cot_cons, cot_nil]

theorem cot_eq_zero (ts : List (Nat × QTerm)) (vs : List Fp61) (g : Nat → Fp61) (s : Nat)
    (h : ∀ pt ∈ ts, g pt.1 = Fp61.zero) : cot ts vs g s = Fp61.zero := by
  induction ts with
  | nil => rfl
  | cons pt ts ih =>
    rw [cot_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), h pt (List.mem_cons_self ..)]
    cases pt.2 <;> simp [termCot]

/-- A bilinear monomial `bil 1 i j`, at a port `s` that is neither source: `0`. -/
theorem termCot_bil_ne (vs : List Fp61) (g : Fp61) (s i j : Nat) (hi : i ≠ s) (hj : j ≠ s) :
    termCot vs g s (.bil Fp61.one i j) = Fp61.zero := by
  simp [termCot, hi, hj]

theorem termCot_bil_left (vs : List Fp61) (g : Fp61) (s j : Nat) (hj : j ≠ s) :
    termCot vs g s (.bil Fp61.one s j) = Fp61.mul (vs.getD j Fp61.zero) g := by
  simp [termCot, hj]

theorem termCot_bil_right (vs : List Fp61) (g : Fp61) (s i : Nat) (hi : i ≠ s) :
    termCot vs g s (.bil Fp61.one i s) = Fp61.mul (vs.getD i Fp61.zero) g := by
  simp [termCot, hi]

theorem cot_const (c : Fp61) (pl vs : List Fp61) (g : Nat → Fp61) (s : Nat) :
    cot ((Op.const c).terms pl) vs g s = Fp61.zero := by
  simp [Op.terms, cot_cons, cot_nil, termCot]

theorem cot_add (pl vs : List Fp61) (g : Nat → Fp61) {s : Nat} (hs : s < 2) :
    cot (Op.add.terms pl) vs g s = g 0 := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl <;> simp [Op.terms, cot_cons, cot_nil, termCot]

theorem cot_scale (c : Fp61) (pl vs : List Fp61) (g : Nat → Fp61) :
    cot ((Op.scale c).terms pl) vs g 0 = Fp61.mul c (g 0) := by
  simp [Op.terms, cot_cons, cot_nil, termCot]

theorem cot_mul0 (pl vs : List Fp61) (g : Nat → Fp61) :
    cot (Op.mul.terms pl) vs g 0 = Fp61.mul (vs.getD 1 Fp61.zero) (g 0) := by
  simp [Op.terms, cot_cons, cot_nil, termCot]

theorem cot_mul1 (pl vs : List Fp61) (g : Nat → Fp61) :
    cot (Op.mul.terms pl) vs g 1 = Fp61.mul (vs.getD 0 Fp61.zero) (g 0) := by
  simp [Op.terms, cot_cons, cot_nil, termCot]

theorem cot_matVec (r c o : Nat) (pl vs : List Fp61) (g : Nat → Fp61) (j : Nat) (hj : j < c) :
    cot ((Op.matVec r c o).terms pl) vs g j =
      rsum r fun i => Fp61.mul (pl.getD (i * c + j) Fp61.zero) (g i) := by
  simp only [Op.terms]
  rw [cot_flatMap_range]
  apply rsum_congr
  intro i _
  rw [cot_flatMap_range, rsum_single c _ j hj]
  · split
    · rename_i hz; rw [hz]; simp [cot_nil]
    · simp [cot_cons, cot_nil, termCot]
  · intro j' _ hne
    split
    · rfl
    · simp [cot_cons, cot_nil, termCot, hne]

theorem cot_varMatVec_m (r c : Nat) (pl vs : List Fp61) (g : Nat → Fp61) {i j : Nat} (hi : i < r) (hj : j < c) :
    cot ((Op.varMatVec r c false).terms pl) vs g (i * c + j) =
      Fp61.mul (vs.getD (r * c + j) Fp61.zero) (g i) := by
  have hs := idx_lt hi hj
  simp only [Op.terms, Bool.false_eq_true, ite_false]
  rw [cot_flatMap_range, rsum_single r _ i hi]
  · rw [cot_map_range, rsum_single c _ j hj]
    · exact termCot_bil_left _ _ _ _ (by omega)
    · intro j' hj' hne
      exact termCot_bil_ne _ _ _ _ _ (fun h => hne (idx_inj hj' hj h).2) (by omega)
  · intro i' _ hne
    rw [cot_map_range]
    apply rsum_eq_zero
    intro j' hj'
    exact termCot_bil_ne _ _ _ _ _ (fun h => hne (idx_inj hj' hj h).1) (by omega)

theorem cot_varMatVec_v (r c : Nat) (pl vs : List Fp61) (g : Nat → Fp61) {j : Nat} (hj : j < c) :
    cot ((Op.varMatVec r c false).terms pl) vs g (r * c + j) =
      rsum r fun i => Fp61.mul (vs.getD (i * c + j) Fp61.zero) (g i) := by
  simp only [Op.terms, Bool.false_eq_true, ite_false]
  rw [cot_flatMap_range]
  apply rsum_congr
  intro i hi
  rw [cot_map_range, rsum_single c _ j hj]
  · exact termCot_bil_right _ _ _ _ (by have := idx_lt hi hj; omega)
  · intro j' hj' hne
    exact termCot_bil_ne _ _ _ _ _ (by have := idx_lt hi hj'; omega) (by omega)

theorem cot_varMatVecT_m (r c : Nat) (pl vs : List Fp61) (g : Nat → Fp61) {i j : Nat} (hi : i < r) (hj : j < c) :
    cot ((Op.varMatVec r c true).terms pl) vs g (i * c + j) =
      Fp61.mul (vs.getD (r * c + i) Fp61.zero) (g j) := by
  have hs := idx_lt hi hj
  simp only [Op.terms, ite_true]
  rw [cot_flatMap_range, rsum_single r _ i hi]
  · rw [cot_map_range, rsum_single c _ j hj]
    · exact termCot_bil_left _ _ _ _ (by omega)
    · intro j' hj' hne
      exact termCot_bil_ne _ _ _ _ _ (fun h => hne (idx_inj hj' hj h).2) (by omega)
  · intro i' hi' hne
    rw [cot_map_range]
    apply rsum_eq_zero
    intro j' hj'
    exact termCot_bil_ne _ _ _ _ _ (fun h => hne (idx_inj hj' hj h).1) (by omega)

theorem cot_varMatVecT_v (r c : Nat) (pl vs : List Fp61) (g : Nat → Fp61) {i : Nat} (hi : i < r) :
    cot ((Op.varMatVec r c true).terms pl) vs g (r * c + i) =
      rsum c fun j => Fp61.mul (vs.getD (i * c + j) Fp61.zero) (g j) := by
  simp only [Op.terms, ite_true]
  rw [cot_flatMap_range, rsum_single r _ i hi]
  · rw [cot_map_range]
    apply rsum_congr
    intro j hj
    exact termCot_bil_right _ _ _ _ (by have := idx_lt hi hj; omega)
  · intro i' hi' hne
    rw [cot_map_range]
    apply rsum_eq_zero
    intro j' hj'
    exact termCot_bil_ne _ _ _ _ _ (by have := idx_lt hi' hj'; omega) (by omega)

theorem cot_outer_a (r c : Nat) (pl vs : List Fp61) (g : Nat → Fp61) {i : Nat} (hi : i < r) :
    cot ((Op.outer r c).terms pl) vs g i =
      rsum c fun j => Fp61.mul (vs.getD (r + j) Fp61.zero) (g (i * c + j)) := by
  simp only [Op.terms]
  rw [cot_flatMap_range, rsum_single r _ i hi]
  · rw [cot_map_range]
    apply rsum_congr
    intro j _
    exact termCot_bil_left _ _ _ _ (by omega)
  · intro i' _ hne
    rw [cot_map_range]
    apply rsum_eq_zero
    intro j' _
    exact termCot_bil_ne _ _ _ _ _ hne (by omega)

theorem cot_outer_b (r c : Nat) (pl vs : List Fp61) (g : Nat → Fp61) {j : Nat} (hj : j < c) :
    cot ((Op.outer r c).terms pl) vs g (r + j) =
      rsum r fun i => Fp61.mul (vs.getD i Fp61.zero) (g (i * c + j)) := by
  simp only [Op.terms]
  rw [cot_flatMap_range]
  apply rsum_congr
  intro i hi
  rw [cot_map_range, rsum_single c _ j hj]
  · exact termCot_bil_right _ _ _ _ (by omega)
  · intro j' _ hne
    exact termCot_bil_ne _ _ _ _ _ (by omega) (by omega)

/-- The monomials of `RankOneUpdate` at entry `(i, j)`. -/
theorem rankOne_terms (d : Nat) (alpha : Fp61) (pl : List Fp61) :
    (Op.rankOneUpdate d alpha).terms pl =
      (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
        (if alpha = Fp61.zero then [] else [(i * d + j, QTerm.lin alpha (i * d + j))]) ++
          [(i * d + j, QTerm.bil Fp61.one (d * d + i) (d * d + d + j))] := rfl

theorem cot_rankOne_entry (d : Nat) (alpha : Fp61) (vs : List Fp61) (g : Nat → Fp61) (s i j : Nat) :
    cot ((if alpha = Fp61.zero then [] else [(i * d + j, QTerm.lin alpha (i * d + j))]) ++
        [(i * d + j, QTerm.bil Fp61.one (d * d + i) (d * d + d + j))]) vs g s =
      Fp61.add (if i * d + j = s then Fp61.mul alpha (g (i * d + j)) else Fp61.zero)
        (termCot vs (g (i * d + j)) s (.bil Fp61.one (d * d + i) (d * d + d + j))) := by
  rw [cot_append]
  congr 1
  · split
    · rename_i ha; subst ha; split <;> simp [cot_nil]
    · simp [cot_cons, cot_nil, termCot]
  · simp [cot_cons, cot_nil]

theorem cot_rankOne_s (d : Nat) (alpha : Fp61) (pl vs : List Fp61) (g : Nat → Fp61) {i j : Nat}
    (hi : i < d) (hj : j < d) :
    cot ((Op.rankOneUpdate d alpha).terms pl) vs g (i * d + j) = Fp61.mul alpha (g (i * d + j)) := by
  have hs := idx_lt hi hj
  rw [rankOne_terms, cot_flatMap_range, rsum_single d _ i hi]
  · rw [cot_flatMap_range, rsum_single d _ j hj]
    · rw [cot_rankOne_entry, termCot_bil_ne _ _ _ _ _ (by omega) (by omega)]; simp
    · intro j' hj' hne
      rw [cot_rankOne_entry, termCot_bil_ne _ _ _ _ _ (by omega) (by omega),
        ite_of_neg (fun h => hne (idx_inj hj' hj h).2)]; simp
  · intro i' _ hne
    rw [cot_flatMap_range]
    apply rsum_eq_zero
    intro j' hj'
    rw [cot_rankOne_entry, termCot_bil_ne _ _ _ _ _ (by omega) (by omega),
      ite_of_neg (fun h => hne (idx_inj hj' hj h).1)]; simp

theorem cot_rankOne_u (d : Nat) (alpha : Fp61) (pl vs : List Fp61) (g : Nat → Fp61) {i : Nat} (hi : i < d) :
    cot ((Op.rankOneUpdate d alpha).terms pl) vs g (d * d + i) =
      rsum d fun j => Fp61.mul (vs.getD (d * d + d + j) Fp61.zero) (g (i * d + j)) := by
  rw [rankOne_terms, cot_flatMap_range, rsum_single d _ i hi]
  · rw [cot_flatMap_range]
    apply rsum_congr
    intro j hj
    have := idx_lt hi hj
    rw [cot_rankOne_entry, termCot_bil_left _ _ _ _ (by omega), ite_of_neg (by omega), fzero_add]
  · intro i' hi' hne
    rw [cot_flatMap_range]
    apply rsum_eq_zero
    intro j' hj'
    have := idx_lt hi' hj'
    rw [cot_rankOne_entry, termCot_bil_ne _ _ _ _ _ (by omega) (by omega), ite_of_neg (by omega)]; simp

theorem cot_rankOne_k (d : Nat) (alpha : Fp61) (pl vs : List Fp61) (g : Nat → Fp61) {j : Nat} (hj : j < d) :
    cot ((Op.rankOneUpdate d alpha).terms pl) vs g (d * d + d + j) =
      rsum d fun i => Fp61.mul (vs.getD (d * d + i) Fp61.zero) (g (i * d + j)) := by
  rw [rankOne_terms, cot_flatMap_range]
  apply rsum_congr
  intro i hi
  rw [cot_flatMap_range, rsum_single d _ j hj]
  · have := idx_lt hi hj
    rw [cot_rankOne_entry, termCot_bil_right _ _ _ _ (by omega), ite_of_neg (by omega), fzero_add]
  · intro j' hj' hne
    have := idx_lt hi hj'
    rw [cot_rankOne_entry, termCot_bil_ne _ _ _ _ _ (by omega) (by omega), ite_of_neg (by omega)]; simp

/-! ## Lists -/

theorem getD_append_lt {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_of_lt _ _ (by simp; omega), getD_of_lt _ _ h, List.getElem_append_left h]

theorem getD_append_ge {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_range' (s m k : Nat) (hk : k < m) : (List.range' s m).getD k 0 = s + k := by
  rw [getD_of_lt _ _ (by simp; omega), List.getElem_range']; simp

theorem getD_map_lt {α β : Type} (l : List α) (f : α → β) (d : α) (e : β) {i : Nat} (h : i < l.length) :
    (l.map f).getD i e = f (l.getD i d) := by
  rw [getD_of_lt _ _ (by simp; omega), getD_of_lt _ _ h]; simp

theorem getD_mem {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d ∈ l := by
  rw [getD_of_lt _ _ h]; exact List.getElem_mem h

theorem evalEdges_append : ∀ (l₁ l₂ : List Edge) (u : Assign),
    evalEdges (l₁ ++ l₂) u = (evalEdges l₁ u).bind (evalEdges l₂)
  | [], _, _ => rfl
  | ed :: l₁, l₂, u => by
    simp only [List.cons_append, evalEdges]
    split
    · exact evalEdges_append l₁ l₂ _
    · rfl

/-- Evaluation leaves every wire no edge targets as it was. -/
theorem evalEdges_keep : ∀ (es : List Edge) (u u' : Assign) (w : Nat), evalEdges es u = some u' →
    (∀ ed ∈ es, w ∉ ed.tgts) → u' w = u w
  | [], u, u', w, h, _ => by simp [evalEdges] at h; rw [h]
  | ed :: es, u, u', w, h, hn => by
    simp only [evalEdges] at h
    split at h
    · rw [evalEdges_keep es _ u' w h (fun e he => hn e (List.mem_cons_of_mem _ he)),
        writeAll_not_mem _ _ _ _ (hn ed (List.mem_cons_self ..))]
    · cases h

theorem writeAll_range'_lt (u : Assign) (s m : Nat) (xs : List Fp61) {w : Nat} (hw : w < s) :
    writeAll u (List.range' s m) xs w = u w :=
  writeAll_not_mem _ _ _ _ (by simp [List.mem_range']; omega)

theorem writeAll_range'_at (u : Assign) (s m : Nat) (xs : List Fp61) (hl : xs.length = m) {k : Nat} (hk : k < m) :
    writeAll u (List.range' s m) xs (s + k) = xs.getD k Fp61.zero := by
  have := writeAll_getD u (List.range' s m) xs List.nodup_range' (by simp [hl]) (k := k) (by simp; omega)
  rwa [getD_range' s m k hk] at this

/-! ## Arrays of contributions -/

theorem cget_set (c : Array (List Nat)) (w x : Nat) (l : List Nat) (hw : w < c.size) :
    cget (c.setIfInBounds w l) x = if w = x then l else cget c x := by
  simp only [cget, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> simp_all

theorem cget_cpush (c : Array (List Nat)) (w x d : Nat) (hw : w < c.size) :
    cget (cpush c w d) x = if w = x then d :: cget c x else cget c x := by
  rw [cpush, cget_set c w x _ hw]; split <;> simp_all

theorem cget_cclear (c : Array (List Nat)) (w x : Nat) :
    cget (cclear c w) x = if w = x then [] else cget c x := by
  by_cases hw : w < c.size
  · exact cget_set c w x [] hw
  · simp only [cclear, cget, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    split
    · rename_i h; subst h; simp
    · rfl

theorem size_cpush (c : Array (List Nat)) (w d : Nat) : (cpush c w d).size = c.size := by
  simp [cpush]

theorem size_cclear (c : Array (List Nat)) (w : Nat) : (cclear c w).size = c.size := by
  simp [cclear]

theorem cget_clearAll : ∀ (c : Array (List Nat)) (ts : List Nat) (x : Nat),
    cget (clearAll c ts) x = if x ∈ ts then [] else cget c x
  | c, [], x => by simp [clearAll]
  | c, t :: ts, x => by
    simp only [clearAll]
    rw [cget_clearAll _ ts x, cget_cclear]
    by_cases h1 : x ∈ ts
    · simp [h1]
    · by_cases h2 : t = x
      · subst h2; simp
      · simp [h1, h2, Ne.symm h2]

theorem size_clearAll : ∀ (c : Array (List Nat)) (ts : List Nat), (clearAll c ts).size = c.size
  | c, [] => rfl
  | c, t :: ts => by simp only [clearAll]; rw [size_clearAll, size_cclear]

/-- The value of an optional cotangent wire (`none` is `0`). -/
def oval (u : Assign) : Option Nat → Fp61
  | some d => u d
  | none => Fp61.zero

theorem rsum_succ_left : ∀ (n : Nat) (f : Nat → Fp61), rsum (n + 1) f = Fp61.add (f 0) (rsum n fun s => f (s + 1))
  | 0, f => by simp [rsum]
  | n + 1, f => by
    rw [rsum, rsum_succ_left n f, rsum, fadd_assoc]

theorem size_pushAll : ∀ (c : Array (List Nat)) (ws : List Nat) (ds : List (Option Nat)),
    (pushAll c ws ds).size = c.size
  | c, [], _ => by simp [pushAll]
  | c, _ :: _, [] => by simp [pushAll]
  | c, w :: ws, some d :: ds => by simp only [pushAll]; rw [size_pushAll, size_cpush]
  | c, w :: ws, none :: ds => by simp only [pushAll]; rw [size_pushAll]

theorem mem_pushAll : ∀ (c : Array (List Nat)) (ws : List Nat) (ds : List (Option Nat)) (x y : Nat),
    y ∈ cget (pushAll c ws ds) x → y ∈ cget c x ∨ some y ∈ ds
  | c, [], _, x, y, h => by simp [pushAll] at h; exact .inl h
  | c, _ :: _, [], x, y, h => by simp [pushAll] at h; exact .inl h
  | c, w :: ws, some d :: ds, x, y, h => by
    simp only [pushAll] at h
    rcases mem_pushAll _ ws ds x y h with h1 | h1
    · by_cases hw : w < c.size
      · rw [cget_cpush c w x d hw] at h1
        split at h1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h2
        · exact .inl h1
      · have he : cpush c w d = c := by simp [cpush, Array.setIfInBounds, hw]
        rw [he] at h1; exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)
  | c, w :: ws, none :: ds, x, y, h => by
    simp only [pushAll] at h
    rcases mem_pushAll _ ws ds x y h with h1 | h1
    · exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)

/-- Pushing the cotangent wires of the source ports adds their values to each source wire. -/
theorem lsum_pushAll (u : Assign) (x : Nat) : ∀ (c : Array (List Nat)) (ws : List Nat) (ds : List (Option Nat)),
    (∀ w ∈ ws, w < c.size) → ds.length = ws.length →
    lsum ((cget (pushAll c ws ds) x).map u) =
      Fp61.add (lsum ((cget c x).map u))
        (rsum ws.length fun s => if ws.getD s 0 = x then oval u (ds.getD s none) else Fp61.zero)
  | c, [], ds, _, _ => by simp [pushAll, rsum]
  | c, w :: ws, [], _, h => by simp at h
  | c, w :: ws, d :: ds, hw, hl => by
    have hl' : ds.length = ws.length := by simpa using hl
    have hw0 := hw w (List.mem_cons_self ..)
    rw [List.length_cons, rsum_succ_left]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    cases d with
    | some d =>
      simp only [pushAll]
      rw [lsum_pushAll u x _ ws ds (fun y hy => by rw [size_cpush]; exact hw y (List.mem_cons_of_mem _ hy)) hl',
        cget_cpush c w x d hw0]
      split
      · simp [oval, lsum, fadd_assoc, fadd_comm (u d)]
      · simp [oval]
    | none =>
      simp only [pushAll]
      rw [lsum_pushAll u x _ ws ds (fun y hy => hw y (List.mem_cons_of_mem _ hy)) hl']
      simp [oval]

/-! ## The builder invariant -/

section Sim

variable (N nout : Nat) (u0 : Assign)

/-- What the reverse-leg state guarantees about the assignment `u` its edges evaluate to from
`u0`: targets are fresh (`≥ nout`, `< nw`), residual ports and cotangent inputs keep their
`u0` values, the zero wire is `0`, and every listed id is allocated. -/
structure Sim (st : OSt) (u : Assign) : Prop where
  eval : evalEdges st.redges.reverse u0 = some u
  tgt : ∀ ed ∈ st.redges, ∀ t ∈ ed.tgts, nout ≤ t ∧ t < st.nw
  res : ∀ p ∈ st.res, nout ≤ p.2 ∧ p.2 < st.nw ∧ u p.2 = u0 p.2
  resNd : (st.res.map (·.2)).Nodup
  dys : nout ≤ st.nw ∧ ∀ k < nout, u k = u0 k
  resOf : ∀ w p, st.resOf.getD w none = some p → (w, p) ∈ st.res
  contrib : ∀ w, ∀ c ∈ cget st.contrib w, c < st.nw
  zero : ∀ z, st.zero = some z → z < st.nw ∧ u z = Fp61.zero
  csize : st.contrib.size = N

/-- A builder step: wires only get added, old wires keep their values, residuals only get
added, contributions are untouched. -/
structure Grow (st st' : OSt) (u u' : Assign) : Prop where
  nw : st.nw ≤ st'.nw
  agree : ∀ w < st.nw, u' w = u w
  res : ∃ l, st'.res = l ++ st.res
  contrib : st'.contrib = st.contrib
  zero : ∀ z, st.zero = some z → st'.zero = some z

theorem Grow.refl (st : OSt) (u : Assign) : Grow st st u u :=
  ⟨Nat.le_refl _, fun _ _ => rfl, ⟨[], rfl⟩, rfl, fun _ h => h⟩

theorem Grow.trans {st st1 st2 : OSt} {u u1 u2 : Assign} (h1 : Grow st st1 u u1) (h2 : Grow st1 st2 u1 u2) :
    Grow st st2 u u2 := by
  obtain ⟨l1, e1⟩ := h1.res
  obtain ⟨l2, e2⟩ := h2.res
  exact ⟨Nat.le_trans h1.nw h2.nw, fun w hw => by rw [h2.agree w (by have := h1.nw; omega), h1.agree w hw],
    ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc]⟩, by rw [h2.contrib, h1.contrib],
    fun z hz => h2.zero z (h1.zero z hz)⟩

/-- The residual pairs of a state all carry the primal values `v`. -/
def ResOk (v : Assign) (res : List (Nat × Nat)) : Prop := ∀ p ∈ res, u0 p.2 = v p.1

theorem ResOk.of_grow {v : Assign} {st st' : OSt} {u u' : Assign} (h : Grow st st' u u')
    (hr : ResOk u0 v st'.res) : ResOk u0 v st.res := by
  obtain ⟨l, e⟩ := h.res
  intro p hp; exact hr p (by rw [e]; exact List.mem_append_right _ hp)

theorem lsum_map_congr (l : List Nat) (u u' : Assign) (h : ∀ x ∈ l, u' x = u x) :
    lsum (l.map u') = lsum (l.map u) := by
  congr 1; exact List.map_congr_left h

theorem edge_spec {st : OSt} {u : Assign} (h : Sim N nout u0 st u) (op : Op) (pl : List Fp61) (srcs : List Nat)
    (m : Nat) (hlk : op.lookupLen? = none) (hsl : srcs.length = op.arity.1) (hm : m = op.arity.2) :
    ∃ u', Sim N nout u0 (st.edge op pl srcs m).1 u' ∧ Grow st (st.edge op pl srcs m).1 u u' ∧
      (st.edge op pl srcs m).2 = List.range' st.nw m ∧
      (st.edge op pl srcs m).1.nw = st.nw + m ∧
      ∀ k < m, u' (st.nw + k) = portVal (op.terms pl) (srcs.map u) k := by
  let outs := (List.range m).map (portVal (op.terms pl) (srcs.map u))
  have hol : outs.length = m := by simp [outs]
  refine ⟨writeAll u (List.range' st.nw m) outs, ⟨?_, ?_, ?_, h.resNd, ?_, h.resOf, ?_, ?_, h.csize⟩,
    ⟨by simp [OSt.edge], fun w hw => writeAll_range'_lt _ _ _ _ hw, ⟨[], rfl⟩, rfl, fun _ hz => hz⟩,
    rfl, rfl, fun k hk => ?_⟩
  · simp only [OSt.edge, List.reverse_cons]
    rw [evalEdges_append, h.eval]
    simp only [Option.bind_some, evalEdges, outVals, hlk, List.length_range', hsl, hm, and_self, ite_true]
    simp [outs, hm]
  · intro ed hed t ht
    simp only [OSt.edge, List.mem_cons] at hed
    rcases hed with rfl | hed
    · simp only [List.mem_range'] at ht; obtain ⟨i, hi, rfl⟩ := ht; have := h.dys.1
      simp only [OSt.edge]; omega
    · have := h.tgt ed hed t ht; simp only [OSt.edge]; omega
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := h.res p hp
    exact ⟨h1, by simp [OSt.edge]; omega, by rw [writeAll_range'_lt _ _ _ _ h2, h3]⟩
  · exact ⟨by simp [OSt.edge]; have := h.dys.1; omega,
      fun k hk => by rw [writeAll_range'_lt _ _ _ _ (by have := h.dys.1; omega), h.dys.2 k hk]⟩
  · intro w c hc; have := h.contrib w c hc; simp [OSt.edge]; omega
  · intro z hz; obtain ⟨h1, h2⟩ := h.zero z hz
    exact ⟨by simp [OSt.edge]; omega, by rw [writeAll_range'_lt _ _ _ _ h1, h2]⟩
  · rw [writeAll_range'_at _ _ _ _ hol hk]
    simp [outs, List.getD_eq_getElem?_getD, hk]

theorem edge1_spec {st : OSt} {u : Assign} (h : Sim N nout u0 st u) (op : Op) (pl : List Fp61) (srcs : List Nat)
    (hlk : op.lookupLen? = none) (hsl : srcs.length = op.arity.1) (hm : 1 = op.arity.2) :
    ∃ u', Sim N nout u0 (st.edge1 op pl srcs).1 u' ∧ Grow st (st.edge1 op pl srcs).1 u u' ∧
      (st.edge1 op pl srcs).2 = st.nw ∧ st.nw < (st.edge1 op pl srcs).1.nw ∧
      u' st.nw = portVal (op.terms pl) (srcs.map u) 0 := by
  obtain ⟨u', h1, h2, _, h4, h5⟩ := edge_spec N nout u0 h op pl srcs 1 hlk hsl hm
  exact ⟨u', h1, h2, rfl, by simp only [OSt.edge1]; omega, by simpa using h5 0 (by omega)⟩

theorem zeroW_spec {st : OSt} {u : Assign} (h : Sim N nout u0 st u) :
    ∃ u', Sim N nout u0 st.zeroW.1 u' ∧ Grow st st.zeroW.1 u u' ∧ st.zeroW.2 < st.zeroW.1.nw ∧
      u' st.zeroW.2 = Fp61.zero := by
  unfold OSt.zeroW
  split
  · rename_i z hz
    exact ⟨u, h, Grow.refl _ _, (h.zero z hz).1, (h.zero z hz).2⟩
  · rename_i hz
    obtain ⟨u', h1, h2, h3, h4, h5⟩ := edge1_spec N nout u0 h (.const Fp61.zero) [] [] rfl rfl rfl
    refine ⟨u', ⟨h1.eval, h1.tgt, h1.res, h1.resNd, h1.dys, h1.resOf, h1.contrib, ?_, h1.csize⟩,
      ⟨h2.nw, h2.agree, h2.res, h2.contrib, fun z hz' => by simp [hz] at hz'⟩, h4, ?_⟩
    · intro z hz'
      simp only [Option.some.injEq] at hz'
      subst hz'
      exact ⟨h4, by rw [h5]; exact portVal_const _ _ _⟩
    · rw [h5]; exact portVal_const _ _ _

theorem resW_spec {st : OSt} {u : Assign} (h : Sim N nout u0 st u) (w : Nat) :
    Sim N nout u0 (st.resW w).1 u ∧ Grow st (st.resW w).1 u u ∧ (w, (st.resW w).2) ∈ (st.resW w).1.res ∧
      (st.resW w).2 < (st.resW w).1.nw := by
  unfold OSt.resW
  split
  · rename_i p hp
    exact ⟨h, Grow.refl _ _, h.resOf w p hp, (h.res _ (h.resOf w p hp)).2.1⟩
  · rename_i hp
    have hkeep : u st.nw = u0 st.nw :=
      evalEdges_keep _ u0 u st.nw h.eval (fun ed hed ht => by
        have := (h.tgt ed (List.mem_reverse.mp hed) _ ht).2; omega)
    refine ⟨⟨h.eval, fun ed hed t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.csize⟩,
      ⟨by simp, fun _ _ => rfl, ⟨[(w, st.nw)], rfl⟩, rfl, fun _ hz => hz⟩, List.mem_cons_self .., by simp⟩
    · have := h.tgt ed hed t ht; exact ⟨this.1, by simp; omega⟩
    · intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact ⟨h.dys.1, by simp, hkeep⟩
      · obtain ⟨h1, h2, h3⟩ := h.res p hp'; exact ⟨h1, by simp; omega, h3⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h.resNd⟩
      obtain ⟨p, hp', he⟩ := List.mem_map.mp hm
      have := (h.res p hp').2.1; omega
    · exact ⟨by simp; have := h.dys.1; omega, h.dys.2⟩
    · intro w' p hp'
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hp'
      split at hp'
      · rename_i hw; subst hw
        split at hp'
        · simp at hp'; subst hp'; exact List.mem_cons_self ..
        · simp at hp'
      · exact List.mem_cons_of_mem _ (h.resOf w' p (by simpa [Array.getD_eq_getD_getElem?] using hp'))
    · intro w' c hc; have := h.contrib w' c hc; simp; omega
    · intro z hz; obtain ⟨h1, h2⟩ := h.zero z hz; exact ⟨by simp; omega, h2⟩

theorem resWs_spec {st : OSt} {u : Assign} (h : Sim N nout u0 st u) : ∀ ws : List Nat,
    Sim N nout u0 (st.resWs ws).1 u ∧ Grow st (st.resWs ws).1 u u ∧ (st.resWs ws).2.length = ws.length ∧
      (∀ i < ws.length, (ws.getD i 0, (st.resWs ws).2.getD i 0) ∈ (st.resWs ws).1.res) ∧
      ∀ p ∈ (st.resWs ws).2, p < (st.resWs ws).1.nw := by
  intro ws
  induction ws generalizing st with
  | nil => exact ⟨h, Grow.refl _ _, rfl, fun i hi => absurd hi (by simp), fun p hp => by simp [OSt.resWs] at hp⟩
  | cons w ws ih =>
    obtain ⟨h1, g1, m1, l1⟩ := resW_spec N nout u0 h w
    obtain ⟨h2, g2, len2, m2, l2⟩ := ih h1
    refine ⟨h2, g1.trans g2, by simp [OSt.resWs, len2], fun i hi => ?_, fun p hp => ?_⟩
    · cases i with
      | zero =>
        obtain ⟨l, e⟩ := g2.res
        simp only [OSt.resWs, List.getD_cons_zero]
        rw [e]; exact List.mem_append_right _ m1
      | succ i =>
        simp only [OSt.resWs, List.getD_cons_succ]
        exact m2 i (by simp at hi; omega)
    · simp only [OSt.resWs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Nat.lt_of_lt_of_le l1 g2.nw
      · exact l2 p hp

/-- A residual port carries the primal value of its wire. -/
theorem res_val {st : OSt} {u : Assign} {v : Assign} (h : Sim N nout u0 st u) (hr : ResOk u0 v st.res)
    {w p : Nat} (hm : (w, p) ∈ st.res) : u p = v w := by
  rw [(h.res _ hm).2.2]; exact hr _ hm

theorem addChain_spec : ∀ (cs : List Nat) {st : OSt} {u : Assign} (acc : Nat), Sim N nout u0 st u →
    acc < st.nw → (∀ c ∈ cs, c < st.nw) →
    ∃ u', Sim N nout u0 (st.addChain acc cs).1 u' ∧ Grow st (st.addChain acc cs).1 u u' ∧
      (st.addChain acc cs).2 < (st.addChain acc cs).1.nw ∧
      u' (st.addChain acc cs).2 = Fp61.add (u acc) (lsum (cs.map u))
  | [], st, u, acc, h, ha, _ => ⟨u, h, Grow.refl _ _, ha, by simp [OSt.addChain, lsum]⟩
  | c :: cs, st, u, acc, h, ha, hc => by
    obtain ⟨u1, h1, g1, _, l1, v1⟩ := edge1_spec N nout u0 h .add [] [acc, c] rfl rfl rfl
    obtain ⟨u2, h2, g2, l2, v2⟩ := addChain_spec cs st.nw h1 l1
      (fun x hx => by have := hc x (List.mem_cons_of_mem _ hx); have := g1.nw; omega)
    refine ⟨u2, h2, g1.trans g2, l2, ?_⟩
    simp only [OSt.addChain]
    rw [v2, v1, portVal_add, lsum_map_congr cs u u1 (fun x hx => g1.agree x (hc x (List.mem_cons_of_mem _ hx)))]
    simp [lsum, fadd_assoc]

theorem sumW_spec {st : OSt} {u : Assign} (h : Sim N nout u0 st u) (cs : List Nat) (hc : ∀ c ∈ cs, c < st.nw) :
    ∃ u', Sim N nout u0 (st.sumW cs).1 u' ∧ Grow st (st.sumW cs).1 u u' ∧
      oval u' (st.sumW cs).2 = lsum (cs.map u) ∧ ((st.sumW cs).2 = none → cs = []) ∧
      ∀ x, (st.sumW cs).2 = some x → x < (st.sumW cs).1.nw := by
  cases cs with
  | nil => exact ⟨u, h, Grow.refl _ _, rfl, fun _ => rfl, fun x hx => by simp [OSt.sumW] at hx⟩
  | cons c cs =>
    obtain ⟨u1, h1, g1, l1, v1⟩ := addChain_spec N nout u0 cs c h (hc c (List.mem_cons_self ..))
      (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    exact ⟨u1, h1, g1, by simp only [OSt.sumW, oval]; rw [v1]; rfl, fun hn => by simp [OSt.sumW] at hn,
      fun x hx => by simp only [OSt.sumW, Option.some.injEq] at hx; rw [← hx]; exact l1⟩

theorem sumWs_spec : ∀ (ts : List Nat) {st : OSt} {u : Assign}, Sim N nout u0 st u →
    ∃ u', Sim N nout u0 (st.sumWs ts).1 u' ∧ Grow st (st.sumWs ts).1 u u' ∧
      (st.sumWs ts).2.length = ts.length ∧
      (∀ k < ts.length, oval u' ((st.sumWs ts).2.getD k none) = lsum ((cget st.contrib (ts.getD k 0)).map u) ∧
        ((st.sumWs ts).2.getD k none = none → cget st.contrib (ts.getD k 0) = [])) ∧
      ∀ x, some x ∈ (st.sumWs ts).2 → x < (st.sumWs ts).1.nw
  | [], st, u, h => ⟨u, h, Grow.refl _ _, rfl, fun k hk => absurd hk (by simp),
      fun x hx => by simp [OSt.sumWs] at hx⟩
  | t :: ts, st, u, h => by
    obtain ⟨u1, h1, g1, v1, n1, l1⟩ := sumW_spec N nout u0 h (cget st.contrib t) (h.contrib t)
    obtain ⟨u2, h2, g2, len2, v2, l2⟩ := sumWs_spec ts h1
    refine ⟨u2, h2, g1.trans g2, by simp [OSt.sumWs, len2], fun k hk => ?_, fun x hx => ?_⟩
    · cases k with
      | zero =>
        simp only [OSt.sumWs, List.getD_cons_zero]
        refine ⟨?_, n1⟩
        rw [← v1]
        cases hs : (st.sumW (cget st.contrib t)).2 with
        | none => rfl
        | some x => simp only [oval]; exact g2.agree x (l1 x hs)
      | succ k =>
        simp only [OSt.sumWs, List.getD_cons_succ]
        obtain ⟨a1, a2⟩ := v2 k (by simp at hk; omega)
        rw [g1.contrib] at a1 a2
        refine ⟨?_, a2⟩
        rw [a1]
        exact lsum_map_congr _ _ _ (fun x hx => g1.agree x (h.contrib _ x hx))
    · simp only [OSt.sumWs, List.mem_cons] at hx
      rcases hx with hx | hx
      · exact Nat.lt_of_lt_of_le (l1 x hx.symm) g2.nw
      · exact l2 x hx

theorem fillZero_spec : ∀ (gs : List (Option Nat)) {st : OSt} {u : Assign}, Sim N nout u0 st u →
    (∀ x, some x ∈ gs → x < st.nw) →
    ∃ u', Sim N nout u0 (st.fillZero gs).1 u' ∧ Grow st (st.fillZero gs).1 u u' ∧
      (st.fillZero gs).2.length = gs.length ∧
      (∀ k < gs.length, u' ((st.fillZero gs).2.getD k 0) = oval u (gs.getD k none)) ∧
      ∀ x ∈ (st.fillZero gs).2, x < (st.fillZero gs).1.nw
  | [], st, u, h, _ => ⟨u, h, Grow.refl _ _, rfl, fun k hk => absurd hk (by simp),
      fun x hx => by simp [OSt.fillZero] at hx⟩
  | g :: gs, st, u, h, hg => by
    have step : ∃ u1, Sim N nout u0 (st.orZero g).1 u1 ∧ Grow st (st.orZero g).1 u u1 ∧
        (st.orZero g).2 < (st.orZero g).1.nw ∧ u1 (st.orZero g).2 = oval u g := by
      cases g with
      | some w => exact ⟨u, h, Grow.refl _ _, hg w (List.mem_cons_self ..), rfl⟩
      | none => exact zeroW_spec N nout u0 h
    obtain ⟨u1, h1, g1, l1, v1⟩ := step
    obtain ⟨u2, h2, g2, len2, v2, l2⟩ := fillZero_spec gs h1
      (fun x hx => by have := hg x (List.mem_cons_of_mem _ hx); have := g1.nw; omega)
    refine ⟨u2, h2, g1.trans g2, by simp [OSt.fillZero, len2], fun k hk => ?_, fun x hx => ?_⟩
    · cases k with
      | zero =>
        simp only [OSt.fillZero, List.getD_cons_zero]
        rw [g2.agree _ l1, v1]
      | succ k =>
        simp only [OSt.fillZero, List.getD_cons_succ]
        rw [v2 k (by simp at hk; omega)]
        cases hgk : gs.getD k none with
        | none => rfl
        | some x =>
          simp only [oval]
          refine g1.agree x (hg x (List.mem_cons_of_mem _ ?_))
          have hk' : k < gs.length := by simp at hk; omega
          rw [← hgk]; exact getD_mem _ _ hk'
    · simp only [OSt.fillZero, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.lt_of_lt_of_le l1 g2.nw
      · exact l2 x hx

theorem scaleWs_spec (alpha : Fp61) : ∀ (ws : List Nat) {st : OSt} {u : Assign}, Sim N nout u0 st u →
    (∀ x ∈ ws, x < st.nw) →
    ∃ u', Sim N nout u0 (st.scaleWs alpha ws).1 u' ∧ Grow st (st.scaleWs alpha ws).1 u u' ∧
      (st.scaleWs alpha ws).2.length = ws.length ∧
      (∀ k < ws.length, u' ((st.scaleWs alpha ws).2.getD k 0) = Fp61.mul alpha (u (ws.getD k 0))) ∧
      ∀ x ∈ (st.scaleWs alpha ws).2, x < (st.scaleWs alpha ws).1.nw
  | [], st, u, h, _ => ⟨u, h, Grow.refl _ _, rfl, fun k hk => absurd hk (by simp),
      fun x hx => by simp [OSt.scaleWs] at hx⟩
  | w :: ws, st, u, h, hw => by
    have step : ∃ u1, Sim N nout u0 (st.scale1 alpha w).1 u1 ∧ Grow st (st.scale1 alpha w).1 u u1 ∧
        (st.scale1 alpha w).2 < (st.scale1 alpha w).1.nw ∧
        u1 (st.scale1 alpha w).2 = Fp61.mul alpha (u w) := by
      unfold OSt.scale1
      by_cases ha : alpha = Fp61.one
      · simp only [ha, ite_true]
        exact ⟨u, h, Grow.refl _ _, hw w (List.mem_cons_self ..), by simp⟩
      · simp only [ha, ite_false]
        obtain ⟨u1, h1, g1, e1, l1, v1⟩ := edge1_spec N nout u0 h (.scale alpha) [] [w] rfl rfl rfl
        exact ⟨u1, h1, g1, by rw [e1]; exact l1, by rw [e1, v1, portVal_scale]; rfl⟩
    obtain ⟨u1, h1, g1, l1, v1⟩ := step
    obtain ⟨u2, h2, g2, len2, v2, l2⟩ := scaleWs_spec alpha ws h1
      (fun x hx => by have := hw x (List.mem_cons_of_mem _ hx); have := g1.nw; omega)
    refine ⟨u2, h2, g1.trans g2, by simp [OSt.scaleWs, len2], fun k hk => ?_, fun x hx => ?_⟩
    · cases k with
      | zero =>
        simp only [OSt.scaleWs, List.getD_cons_zero]
        rw [g2.agree _ l1, v1]
      | succ k =>
        simp only [OSt.scaleWs, List.getD_cons_succ]
        have hk' : k < ws.length := by simp at hk; omega
        rw [v2 k hk', g1.agree _ (hw _ (List.mem_cons_of_mem _ (getD_mem _ _ hk')))]
    · simp only [OSt.scaleWs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.lt_of_lt_of_le l1 g2.nw
      · exact l2 x hx

/-! ## The reverse edges of each operation -/

theorem Grow.mem_res {st st' : OSt} {u u' : Assign} (h : Grow st st' u u') {p : Nat × Nat}
    (hp : p ∈ st.res) : p ∈ st'.res := by
  obtain ⟨l, e⟩ := h.res; rw [e]; exact List.mem_append_right _ hp

theorem map_agree (l : List Nat) (u u' : Assign) (n : Nat) (hl : ∀ x ∈ l, x < n) (h : ∀ w < n, u' w = u w) :
    l.map u' = l.map u :=
  List.map_congr_left fun x hx => h x (hl x hx)

theorem resWs_vals {st : OSt} {u v : Assign} (h : Sim N nout u0 st u) (hr : ResOk u0 v st.res)
    (ws ps : List Nat) (hlen : ps.length = ws.length) (hm : ∀ i < ws.length, (ws.getD i 0, ps.getD i 0) ∈ st.res) :
    ps.map u = ws.map v := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have hi : i < ws.length := by simpa using h2
  have := res_val N nout u0 h hr (hm i hi)
  rw [getD_of_lt _ _ (by omega), getD_of_lt _ _ hi] at this
  simpa using this

theorem getD_take {α : Type} (l : List α) (d : α) {n i : Nat} (h : i < n) : (l.take n).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

theorem getD_drop {α : Type} (l : List α) (d : α) (n i : Nat) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem decomp {s r c : Nat} (hs : s < r * c) : s / c < r ∧ s % c < c ∧ s = s / c * c + s % c := by
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hs
    · exact h
  refine ⟨(Nat.div_lt_iff_lt_mul hc).mpr hs, Nat.mod_lt _ hc, ?_⟩
  have := Nat.div_add_mod s c; rw [Nat.mul_comm] at this; omega

theorem getD_range'_append (a m n k : Nat) (hk : k < m + n) :
    (List.range' a m ++ List.range' (a + m) n).getD k 0 = a + k := by
  have : List.range' a m ++ List.range' (a + m) n = List.range' a (m + n) := by
    have := @List.range'_append a m n 1; simp only [Nat.one_mul] at this; exact this
  rw [this, getD_range' _ _ _ hk]

theorem getD_map_some (l : List Nat) {k : Nat} (hk : k < l.length) :
    (l.map some).getD k none = some (l.getD k 0) := by
  rw [getD_map_lt l some 0 none hk]

theorem length_flatMap_uniform {β : Type} (f : Nat → List β) (r : Nat) (hf : ∀ j, (f j).length = r) :
    ∀ c, ((List.range c).flatMap f).length = c * r
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_uniform f r hf c]
    simp [hf, Nat.succ_mul]

theorem getD_flatMap_uniform {β : Type} (f : Nat → List β) (r : Nat) (hf : ∀ j, (f j).length = r) (d : β) :
    ∀ (c j i : Nat), j < c → i < r → ((List.range c).flatMap f).getD (j * r + i) d = (f j).getD i d
  | 0, _, _, hj, _ => absurd hj (by omega)
  | c + 1, j, i, hj, hi => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hjc : j < c
    · rw [getD_append_lt _ _ _ (by rw [length_flatMap_uniform f r hf]; exact idx_lt hjc hi),
        getD_flatMap_uniform f r hf d c j i hjc hi]
    · have hj' : j = c := by omega
      subst hj'
      rw [getD_append_ge _ _ _ (by rw [length_flatMap_uniform f r hf]; omega),
        length_flatMap_uniform f r hf]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_sub_cancel_left]

theorem transposePl_getD (r c : Nat) (pl : List Fp61) {i j : Nat} (hi : i < r) (hj : j < c) :
    (transposePl r c pl).getD (j * r + i) Fp61.zero = pl.getD (i * c + j) Fp61.zero := by
  unfold transposePl
  rw [getD_flatMap_uniform _ r (fun _ => by simp) _ c j i hj hi, getD_map_lt _ _ 0 _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- What `revOp` guarantees: the cotangent wire of each source port carries `cot`. -/
def RevOk (v : Assign) (st : OSt) (u : Assign) (op : Op) (pl : List Fp61) (srcs g : List Nat) : Prop :=
  ∃ u', Sim N nout u0 (revOp st op pl srcs g).1 u' ∧ Grow st (revOp st op pl srcs g).1 u u' ∧
    (revOp st op pl srcs g).2.length = srcs.length ∧
    (∀ s < srcs.length, oval u' ((revOp st op pl srcs g).2.getD s none) =
      cot (op.terms pl) (srcs.map v) (fun k => u (g.getD k 0)) s) ∧
    ∀ x, some x ∈ (revOp st op pl srcs g).2 → x < (revOp st op pl srcs g).1.nw

theorem revOp_add {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (pl : List Fp61) (srcs g : List Nat)
    (hsl : srcs.length = 2) (hgl : g.length = 1) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u .add pl srcs g := by
  have hg0 := hg _ (getD_mem g 0 (i := 0) (by omega))
  refine ⟨u, h, Grow.refl _ _, by simp [revOp, hsl], fun s hs => ?_, fun x hx => ?_⟩
  · rw [cot_add _ _ _ (by omega)]
    simp only [revOp]
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · simp only [revOp, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hg0

theorem revOp_scale {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (c : Fp61) (pl : List Fp61)
    (srcs g : List Nat) (hsl : srcs.length = 1) (hgl : g.length = 1) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u (.scale c) pl srcs g := by
  have hg0 := hg _ (getD_mem g 0 (i := 0) (by omega))
  unfold RevOk
  by_cases hc : c = Fp61.zero
  · simp only [revOp, hc, ite_true]
    refine ⟨u, h, Grow.refl _ _, by simp [hsl], fun s hs => ?_, fun x hx => by simp at hx⟩
    have : s = 0 := by omega
    subst this
    rw [← hc, cot_scale, hc]; simp [oval]
  · simp only [revOp, hc, ite_false]
    obtain ⟨u1, h1, g1, e1, l1, v1⟩ := edge1_spec N nout u0 h (.scale c) [] [g.getD 0 0] rfl rfl rfl
    generalize st.edge1 (.scale c) [] [g.getD 0 0] = R1 at *
    refine ⟨u1, h1, g1, by simp [hsl], fun s hs => ?_, fun x hx => ?_⟩
    · have : s = 0 := by omega
      subst this
      simp only [List.getD_cons_zero, oval]
      rw [e1, v1, portVal_scale, cot_scale]; rfl
    · simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hx
      rw [hx, e1]; exact l1

theorem revOp_mul {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (pl : List Fp61) (srcs g : List Nat)
    (hres : ResOk u0 v (revOp st .mul pl srcs g).1.res)
    (hsl : srcs.length = 2) (hgl : g.length = 1) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u .mul pl srcs g := by
  have hg0 := hg _ (getD_mem g 0 (i := 0) (by omega))
  unfold RevOk
  simp only [revOp] at hres ⊢
  obtain ⟨h1, g1, m1, l1⟩ := resW_spec N nout u0 h (srcs.getD 0 0)
  generalize st.resW (srcs.getD 0 0) = R1 at *
  obtain ⟨h2, g2, m2, l2⟩ := resW_spec N nout u0 h1 (srcs.getD 1 0)
  generalize R1.1.resW (srcs.getD 1 0) = R2 at *
  obtain ⟨u3, h3, g3, e3, l3, v3⟩ := edge1_spec N nout u0 h2 .mul [] [R2.2, g.getD 0 0] rfl rfl rfl
  generalize R2.1.edge1 .mul [] [R2.2, g.getD 0 0] = R3 at *
  obtain ⟨u4, h4, g4, e4, l4, v4⟩ := edge1_spec N nout u0 h3 .mul [] [R1.2, g.getD 0 0] rfl rfl rfl
  generalize R3.1.edge1 .mul [] [R1.2, g.getD 0 0] = R4 at *
  have hr2 : ResOk u0 v R2.1.res := ResOk.of_grow u0 (g3.trans g4) hres
  have vx : u R1.2 = v (srcs.getD 0 0) := res_val N nout u0 h2 hr2 (g2.mem_res m1)
  have vy : u R2.2 = v (srcs.getD 1 0) := res_val N nout u0 h2 hr2 m2
  have n01 := g1.nw
  have n12 := g2.nw
  have n23 := g3.nw
  refine ⟨u4, h4, g1.trans (g2.trans (g3.trans g4)), by simp [hsl], fun s hs => ?_, fun x hx => ?_⟩
  · have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · simp only [List.getD_cons_zero, oval]
      rw [cot_mul0, e3, g4.agree _ l3, v3, portVal_mul]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      rw [vy, getD_map_lt srcs v 0 _ (by omega)]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, oval]
      rw [cot_mul1, e4, v4, portVal_mul]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      rw [g3.agree _ (by omega), vx, g3.agree _ (by omega), getD_map_lt srcs v 0 _ (by omega)]
  · simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [e3]; exact Nat.lt_of_lt_of_le l3 g4.nw
    · rw [e4]; exact l4

theorem revOp_matVec {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (r c o : Nat) (pl : List Fp61)
    (srcs g : List Nat) (hsl : srcs.length = c) (hgl : g.length = r) :
    RevOk N nout u0 v st u (.matVec r c o) pl srcs g := by
  unfold RevOk
  simp only [revOp]
  obtain ⟨u1, h1, g1, e1, n1, v1⟩ := edge_spec N nout u0 h (.matVec c r 0) (transposePl r c pl) g c rfl
    (by simp [Op.arity, hgl]) rfl
  generalize st.edge (.matVec c r 0) (transposePl r c pl) g c = R1 at *
  rw [e1] at ⊢
  refine ⟨u1, h1, g1, by simp [hsl], fun s hs => ?_, fun x hx => ?_⟩
  · rw [getD_map_some _ (by simp; omega), oval, getD_range' _ _ _ (by omega), v1 s (by omega),
      portVal_matVec c r 0 _ _ (by omega), cot_matVec r c o pl _ _ s (by omega)]
    apply rsum_congr
    intro i hi
    rw [transposePl_getD r c pl hi (by omega), getD_map_lt g u 0 _ (by omega)]
  · simp only [List.mem_map, Option.some.injEq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [List.mem_range'] at hy
    omega

theorem getD_append_off {α : Type} (l₁ l₂ : List α) (d : α) (n i : Nat) (hn : l₁.length = n) :
    (l₁ ++ l₂).getD (n + i) d = l₂.getD i d := by
  rw [getD_append_ge _ _ _ (by omega)]; congr 1; omega

/-- Source values of a slice of the sources, read through `take`. -/
theorem getD_take_vals (srcs : List Nat) (v : Assign) (rest : List Fp61) {n i : Nat} (hi : i < n)
    (hn : n ≤ srcs.length) :
    ((srcs.take n).map v ++ rest).getD i Fp61.zero = v (srcs.getD i 0) := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_map_lt _ v 0 _ (by simp; omega), getD_take _ _ hi]

theorem getD_drop_vals (srcs : List Nat) (v : Assign) (front : List Fp61) (n m i : Nat) (hm : front.length = m)
    (hi : n + i < srcs.length) :
    (front ++ (srcs.drop n).map v).getD (m + i) Fp61.zero = v (srcs.getD (n + i) 0) := by
  rw [getD_append_off _ _ _ m i hm, getD_map_lt _ v 0 _ (by simp; omega), getD_drop]

theorem getD_front_vals (g : List Nat) (u : Assign) (rest : List Fp61) {i : Nat} (hi : i < g.length) :
    (g.map u ++ rest).getD i Fp61.zero = u (g.getD i 0) := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_map_lt _ u 0 _ hi]

theorem getD_back_vals (g : List Nat) (u : Assign) (front : List Fp61) (m i : Nat) (hm : front.length = m)
    (hi : i < g.length) :
    (front ++ g.map u).getD (m + i) Fp61.zero = u (g.getD i 0) := by
  rw [getD_append_off _ _ _ m i hm, getD_map_lt _ u 0 _ hi]

theorem srcs_val (srcs : List Nat) (v : Assign) {i : Nat} (hi : i < srcs.length) :
    (srcs.map v).getD i Fp61.zero = v (srcs.getD i 0) := getD_map_lt _ v 0 _ hi

theorem revOp_vmv {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (r c : Nat) (pl : List Fp61)
    (srcs g : List Nat) (hres : ResOk u0 v (revOp st (.varMatVec r c false) pl srcs g).1.res)
    (hsl : srcs.length = r * c + c) (hgl : g.length = r) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u (.varMatVec r c false) pl srcs g := by
  unfold RevOk
  simp only [revOp, Bool.false_eq_true, ite_false] at hres ⊢
  obtain ⟨h1, g1, len1, m1, l1⟩ := resWs_spec N nout u0 h (srcs.take (r * c))
  generalize st.resWs (srcs.take (r * c)) = R1 at *
  obtain ⟨h2, g2, len2, m2, l2⟩ := resWs_spec N nout u0 h1 (srcs.drop (r * c))
  generalize R1.1.resWs (srcs.drop (r * c)) = R2 at *
  have lt1 : (srcs.take (r * c)).length = r * c := by simp; omega
  have lt2 : (srcs.drop (r * c)).length = c := by simp; omega
  obtain ⟨u3, h3, g3, e3, n3, v3⟩ := edge_spec N nout u0 h2 (.outer r c) [] (g ++ R2.2) (r * c) rfl
    (by simp [Op.arity, hgl, len2, lt2]) rfl
  generalize R2.1.edge (.outer r c) [] (g ++ R2.2) (r * c) = R3 at *
  obtain ⟨u4, h4, g4, e4, n4, v4⟩ := edge_spec N nout u0 h3 (.varMatVec r c true) [] (R1.2 ++ g) c rfl
    (by simp [Op.arity, hgl, len1, lt1]) rfl
  generalize R3.1.edge (.varMatVec r c true) [] (R1.2 ++ g) c = R4 at *
  rw [e3, e4, n3]
  have hr2 : ResOk u0 v R2.1.res := ResOk.of_grow u0 (g3.trans g4) hres
  have vm : R1.2.map u = (srcs.take (r * c)).map v :=
    resWs_vals N nout u0 h2 hr2 _ _ len1 (fun i hi => g2.mem_res (m1 i hi))
  have vv : R2.2.map u = (srcs.drop (r * c)).map v := resWs_vals N nout u0 h2 hr2 _ _ len2 m2
  have a01 := g1.nw
  have a12 := g2.nw
  have vm3 : R1.2.map u3 = R1.2.map u :=
    map_agree _ _ _ R2.1.nw (fun x hx => Nat.lt_of_lt_of_le (l1 x hx) a12) g3.agree
  have vg3 : g.map u3 = g.map u := map_agree _ _ _ R2.1.nw (fun x hx => by have := hg x hx; omega) g3.agree
  have ins3 : (g ++ R2.2).map u = g.map u ++ (srcs.drop (r * c)).map v := by rw [List.map_append, vv]
  have ins4 : (R1.2 ++ g).map u3 = (srcs.take (r * c)).map v ++ g.map u := by
    rw [List.map_append, vm3, vg3, vm]
  have hgm : (g.map u).length = r := by simp [hgl]
  have htm : ((srcs.take (r * c)).map v).length = r * c := by rw [List.length_map, lt1]
  refine ⟨u4, h4, g1.trans (g2.trans (g3.trans g4)), by simp [hsl], fun s hs => ?_, fun x hx => ?_⟩
  · rw [getD_map_some _ (by simp; omega), getD_range'_append _ _ _ _ (by omega), oval]
    by_cases hsm : s < r * c
    · obtain ⟨hi, hj, hs'⟩ := decomp hsm
      rw [g4.agree _ (by rw [n3]; omega), v3 s hsm, ins3, hs', portVal_outer r c _ _ hi hj,
        getD_front_vals _ _ _ (by omega), getD_drop_vals _ _ _ _ _ _ hgm (by omega),
        cot_varMatVec_m r c pl _ _ hi hj, srcs_val _ _ (by omega), fmul_comm]
    · obtain ⟨j, rfl⟩ : ∃ j, s = r * c + j := ⟨s - r * c, by omega⟩
      have hj : j < c := by omega
      rw [← Nat.add_assoc, ← n3, v4 j hj, ins4, portVal_varMatVec_t r c _ _ hj, cot_varMatVec_v r c pl _ _ hj]
      apply rsum_congr
      intro i hi
      have := idx_lt hi hj
      rw [getD_take_vals _ _ _ this (by omega), getD_back_vals _ _ _ _ _ htm (by omega), srcs_val _ _ (by omega)]
  · simp only [List.mem_map, Option.some.injEq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [List.mem_append, List.mem_range'] at hy
    rw [n4, n3]; omega

theorem revOp_vmvT {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (r c : Nat) (pl : List Fp61)
    (srcs g : List Nat) (hres : ResOk u0 v (revOp st (.varMatVec r c true) pl srcs g).1.res)
    (hsl : srcs.length = r * c + r) (hgl : g.length = c) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u (.varMatVec r c true) pl srcs g := by
  unfold RevOk
  simp only [revOp, ite_true] at hres ⊢
  obtain ⟨h1, g1, len1, m1, l1⟩ := resWs_spec N nout u0 h (srcs.take (r * c))
  generalize st.resWs (srcs.take (r * c)) = R1 at *
  obtain ⟨h2, g2, len2, m2, l2⟩ := resWs_spec N nout u0 h1 (srcs.drop (r * c))
  generalize R1.1.resWs (srcs.drop (r * c)) = R2 at *
  have lt1 : (srcs.take (r * c)).length = r * c := by simp; omega
  have lt2 : (srcs.drop (r * c)).length = r := by simp; omega
  obtain ⟨u3, h3, g3, e3, n3, v3⟩ := edge_spec N nout u0 h2 (.outer r c) [] (R2.2 ++ g) (r * c) rfl
    (by simp [Op.arity, hgl, len2, lt2]) rfl
  generalize R2.1.edge (.outer r c) [] (R2.2 ++ g) (r * c) = R3 at *
  obtain ⟨u4, h4, g4, e4, n4, v4⟩ := edge_spec N nout u0 h3 (.varMatVec r c false) [] (R1.2 ++ g) r rfl
    (by simp [Op.arity, hgl, len1, lt1]) rfl
  generalize R3.1.edge (.varMatVec r c false) [] (R1.2 ++ g) r = R4 at *
  rw [e3, e4, n3]
  have hr2 : ResOk u0 v R2.1.res := ResOk.of_grow u0 (g3.trans g4) hres
  have vm : R1.2.map u = (srcs.take (r * c)).map v :=
    resWs_vals N nout u0 h2 hr2 _ _ len1 (fun i hi => g2.mem_res (m1 i hi))
  have vv : R2.2.map u = (srcs.drop (r * c)).map v := resWs_vals N nout u0 h2 hr2 _ _ len2 m2
  have a01 := g1.nw
  have a12 := g2.nw
  have vm3 : R1.2.map u3 = R1.2.map u :=
    map_agree _ _ _ R2.1.nw (fun x hx => Nat.lt_of_lt_of_le (l1 x hx) a12) g3.agree
  have vg3 : g.map u3 = g.map u := map_agree _ _ _ R2.1.nw (fun x hx => by have := hg x hx; omega) g3.agree
  have ins3 : (R2.2 ++ g).map u = (srcs.drop (r * c)).map v ++ g.map u := by rw [List.map_append, vv]
  have ins4 : (R1.2 ++ g).map u3 = (srcs.take (r * c)).map v ++ g.map u := by
    rw [List.map_append, vm3, vg3, vm]
  have hdm : ((srcs.drop (r * c)).map v).length = r := by rw [List.length_map, lt2]
  have htm : ((srcs.take (r * c)).map v).length = r * c := by rw [List.length_map, lt1]
  refine ⟨u4, h4, g1.trans (g2.trans (g3.trans g4)), by simp [hsl], fun s hs => ?_, fun x hx => ?_⟩
  · rw [getD_map_some _ (by simp; omega), getD_range'_append _ _ _ _ (by omega), oval]
    by_cases hsm : s < r * c
    · obtain ⟨hi, hj, hs'⟩ := decomp hsm
      have e : (srcs.drop (r * c)).map v ++ g.map u = (srcs.drop (r * c)).map v ++ g.map u := rfl
      rw [g4.agree _ (by rw [n3]; omega), v3 s hsm, ins3, hs', portVal_outer r c _ _ hi hj,
        cot_varMatVecT_m r c pl _ _ hi hj, srcs_val _ _ (by omega)]
      have h1 : ((srcs.drop (r * c)).map v ++ g.map u).getD (s / c) Fp61.zero = v (srcs.getD (r * c + s / c) 0) := by
        rw [getD_append_lt _ _ _ (by omega), getD_map_lt _ v 0 _ (by simp; omega), getD_drop]
      rw [h1, getD_back_vals _ _ _ _ _ hdm (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, s = r * c + i := ⟨s - r * c, by omega⟩
      have hi : i < r := by omega
      rw [← Nat.add_assoc, ← n3, v4 i hi, ins4, portVal_varMatVec r c _ _ hi, cot_varMatVecT_v r c pl _ _ hi]
      apply rsum_congr
      intro j hj
      have := idx_lt hi hj
      rw [getD_take_vals _ _ _ this (by omega), getD_back_vals _ _ _ _ _ htm (by omega), srcs_val _ _ (by omega)]
  · simp only [List.mem_map, Option.some.injEq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [List.mem_append, List.mem_range'] at hy
    rw [n4, n3]; omega

theorem revOp_outer {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (r c : Nat) (pl : List Fp61)
    (srcs g : List Nat) (hres : ResOk u0 v (revOp st (.outer r c) pl srcs g).1.res)
    (hsl : srcs.length = r + c) (hgl : g.length = r * c) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u (.outer r c) pl srcs g := by
  unfold RevOk
  simp only [revOp] at hres ⊢
  obtain ⟨h1, g1, len1, m1, l1⟩ := resWs_spec N nout u0 h (srcs.take r)
  generalize st.resWs (srcs.take r) = R1 at *
  obtain ⟨h2, g2, len2, m2, l2⟩ := resWs_spec N nout u0 h1 (srcs.drop r)
  generalize R1.1.resWs (srcs.drop r) = R2 at *
  have lt1 : (srcs.take r).length = r := by simp; omega
  have lt2 : (srcs.drop r).length = c := by simp; omega
  obtain ⟨u3, h3, g3, e3, n3, v3⟩ := edge_spec N nout u0 h2 (.varMatVec r c false) [] (g ++ R2.2) r rfl
    (by simp [Op.arity, hgl, len2, lt2]) rfl
  generalize R2.1.edge (.varMatVec r c false) [] (g ++ R2.2) r = R3 at *
  obtain ⟨u4, h4, g4, e4, n4, v4⟩ := edge_spec N nout u0 h3 (.varMatVec r c true) [] (g ++ R1.2) c rfl
    (by simp [Op.arity, hgl, len1, lt1]) rfl
  generalize R3.1.edge (.varMatVec r c true) [] (g ++ R1.2) c = R4 at *
  rw [e3, e4, n3]
  have hr2 : ResOk u0 v R2.1.res := ResOk.of_grow u0 (g3.trans g4) hres
  have va : R1.2.map u = (srcs.take r).map v :=
    resWs_vals N nout u0 h2 hr2 _ _ len1 (fun i hi => g2.mem_res (m1 i hi))
  have vb : R2.2.map u = (srcs.drop r).map v := resWs_vals N nout u0 h2 hr2 _ _ len2 m2
  have a01 := g1.nw
  have a12 := g2.nw
  have va3 : R1.2.map u3 = R1.2.map u :=
    map_agree _ _ _ R2.1.nw (fun x hx => Nat.lt_of_lt_of_le (l1 x hx) a12) g3.agree
  have vg3 : g.map u3 = g.map u := map_agree _ _ _ R2.1.nw (fun x hx => by have := hg x hx; omega) g3.agree
  have ins3 : (g ++ R2.2).map u = g.map u ++ (srcs.drop r).map v := by rw [List.map_append, vb]
  have ins4 : (g ++ R1.2).map u3 = g.map u ++ (srcs.take r).map v := by
    rw [List.map_append, va3, vg3, va]
  have hgm : (g.map u).length = r * c := by simp [hgl]
  refine ⟨u4, h4, g1.trans (g2.trans (g3.trans g4)), by simp [hsl], fun s hs => ?_, fun x hx => ?_⟩
  · rw [getD_map_some _ (by simp; omega), getD_range'_append _ _ _ _ (by omega), oval]
    by_cases hsm : s < r
    · rw [g4.agree _ (by rw [n3]; omega), v3 s hsm, ins3, portVal_varMatVec r c _ _ hsm, cot_outer_a r c pl _ _ hsm]
      apply rsum_congr
      intro j hj
      have := idx_lt hsm hj
      rw [getD_front_vals _ _ _ (by omega), getD_drop_vals _ _ _ _ _ _ hgm (by omega), srcs_val _ _ (by omega),
        fmul_comm]
    · obtain ⟨j, rfl⟩ : ∃ j, s = r + j := ⟨s - r, by omega⟩
      have hj : j < c := by omega
      rw [← Nat.add_assoc, ← n3, v4 j hj, ins4, portVal_varMatVec_t r c _ _ hj, cot_outer_b r c pl _ _ hj]
      apply rsum_congr
      intro i hi
      have := idx_lt hi hj
      rw [getD_front_vals _ _ _ (by omega), getD_append_off _ _ _ _ _ hgm, getD_map_lt _ v 0 _ (by simp; omega),
        getD_take _ _ hi, srcs_val _ _ (by omega), fmul_comm]
  · simp only [List.mem_map, Option.some.injEq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [List.mem_append, List.mem_range'] at hy
    rw [n4, n3]; omega

theorem oval_agree (o : Option Nat) (u u' : Assign) (n : Nat) (ho : ∀ x, o = some x → x < n)
    (h : ∀ w < n, u' w = u w) : oval u' o = oval u o := by
  cases o with
  | none => rfl
  | some x => exact h x (ho x rfl)

theorem revOp_rankOne {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (d : Nat) (alpha : Fp61)
    (pl : List Fp61) (srcs g : List Nat) (hres : ResOk u0 v (revOp st (.rankOneUpdate d alpha) pl srcs g).1.res)
    (hsl : srcs.length = d * d + 2 * d) (hgl : g.length = d * d) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u (.rankOneUpdate d alpha) pl srcs g := by
  unfold RevOk
  simp only [revOp] at hres ⊢
  obtain ⟨h1, g1, len1, m1, l1⟩ := resWs_spec N nout u0 h ((srcs.drop (d * d)).take d)
  generalize st.resWs ((srcs.drop (d * d)).take d) = R1 at *
  obtain ⟨h2, g2, len2, m2, l2⟩ := resWs_spec N nout u0 h1 (srcs.drop (d * d + d))
  generalize R1.1.resWs (srcs.drop (d * d + d)) = R2 at *
  have lt1 : ((srcs.drop (d * d)).take d).length = d := by simp; omega
  have lt2 : (srcs.drop (d * d + d)).length = d := by simp; omega
  have a01 := g1.nw
  have a12 := g2.nw
  have step3 : ∃ u3,
      Sim N nout u0 (if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
        else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)).1 u3 ∧
      Grow R2.1 (if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
        else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)).1 u u3 ∧
      (if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
        else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)).2.length = d * d ∧
      (∀ s < d * d, oval u3 ((if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
        else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)).2.getD s none) =
          Fp61.mul alpha (u (g.getD s 0))) ∧
      ∀ x, some x ∈ (if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
        else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)).2 →
        x < (if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
          else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)).1.nw := by
    by_cases ha : alpha = Fp61.zero
    · simp only [ha, ite_true]
      refine ⟨u, h2, Grow.refl _ _, by simp, fun s hs => ?_, fun x hx => by simp at hx⟩
      rw [getD_map_lt _ _ 0 none (by simpa using hs)]; simp [oval]
    · simp only [ha, ite_false]
      obtain ⟨u3, h3, g3, len3, v3, l3⟩ := scaleWs_spec N nout u0 alpha g h2
        (fun x hx => by have := hg x hx; omega)
      refine ⟨u3, h3, g3, by simp [len3, hgl], fun s hs => ?_, fun x hx => ?_⟩
      · rw [getD_map_some _ (by omega), oval, v3 s (by omega)]
      · simp only [List.mem_map, Option.some.injEq] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact l3 y hy
  generalize (if alpha = Fp61.zero then (R2.1, (List.range (d * d)).map fun _ => none)
        else ((R2.1.scaleWs alpha g).1, (R2.1.scaleWs alpha g).2.map some)) = R3 at *
  obtain ⟨u3, h3, g3, len3, v3, l3⟩ := step3
  have a23 := g3.nw
  obtain ⟨u4, h4, g4, e4, n4, v4⟩ := edge_spec N nout u0 h3 (.varMatVec d d false) [] (g ++ R2.2) d rfl
    (by simp [Op.arity, hgl, len2, lt2]) rfl
  generalize R3.1.edge (.varMatVec d d false) [] (g ++ R2.2) d = R4 at *
  obtain ⟨u5, h5, g5, e5, n5, v5⟩ := edge_spec N nout u0 h4 (.varMatVec d d true) [] (g ++ R1.2) d rfl
    (by simp [Op.arity, hgl, len1, lt1]) rfl
  generalize R4.1.edge (.varMatVec d d true) [] (g ++ R1.2) d = R5 at *
  rw [e4, e5, n4]
  have hr2 : ResOk u0 v R2.1.res := ResOk.of_grow u0 (g3.trans (g4.trans g5)) hres
  have vu : R1.2.map u = ((srcs.drop (d * d)).take d).map v :=
    resWs_vals N nout u0 h2 hr2 _ _ len1 (fun i hi => g2.mem_res (m1 i hi))
  have vk : R2.2.map u = (srcs.drop (d * d + d)).map v := resWs_vals N nout u0 h2 hr2 _ _ len2 m2
  have vu4 : R1.2.map u4 = R1.2.map u := by
    rw [map_agree _ _ _ R3.1.nw (fun x hx => by have := l1 x hx; omega) g4.agree,
      map_agree _ _ _ R2.1.nw (fun x hx => by have := l1 x hx; omega) g3.agree]
  have vk3 : R2.2.map u3 = R2.2.map u := map_agree _ _ _ R2.1.nw l2 g3.agree
  have vg3 : g.map u3 = g.map u := map_agree _ _ _ R2.1.nw (fun x hx => by have := hg x hx; omega) g3.agree
  have vg4 : g.map u4 = g.map u := by
    rw [map_agree _ _ _ R3.1.nw (fun x hx => by have := hg x hx; omega) g4.agree, vg3]
  have ins4 : (g ++ R2.2).map u3 = g.map u ++ (srcs.drop (d * d + d)).map v := by
    rw [List.map_append, vg3, vk3, vk]
  have ins5 : (g ++ R1.2).map u4 = g.map u ++ ((srcs.drop (d * d)).take d).map v := by
    rw [List.map_append, vg4, vu4, vu]
  have hgm : (g.map u).length = d * d := by simp [hgl]
  refine ⟨u5, h5, g1.trans (g2.trans (g3.trans (g4.trans g5))), by simp [len3, hsl]; omega,
    fun s hs => ?_, fun x hx => ?_⟩
  · by_cases hss : s < d * d
    · rw [getD_append_lt _ _ _ (by omega),
        oval_agree _ _ _ R3.1.nw (fun x hx => l3 x (by rw [← hx]; exact getD_mem _ _ (by omega)))
          (fun w hw => by rw [g5.agree w (by omega), g4.agree w hw]),
        v3 s hss]
      obtain ⟨hi, hj, hs'⟩ := decomp hss
      rw [hs', cot_rankOne_s d alpha pl _ _ hi hj, ← hs']
    · rw [getD_append_ge _ _ _ (by omega), len3, getD_map_some _ (by simp; omega),
        getD_range'_append _ _ _ _ (by omega), oval]
      by_cases hsu : s < d * d + d
      · obtain ⟨i, rfl⟩ : ∃ i, s = d * d + i := ⟨s - d * d, by omega⟩
        have hi : i < d := by omega
        rw [Nat.add_sub_cancel_left, g5.agree _ (by rw [n4]; omega), v4 i hi, ins4,
          portVal_varMatVec d d _ _ hi, cot_rankOne_u d alpha pl _ _ hi]
        apply rsum_congr
        intro j hj
        have := idx_lt hi hj
        rw [getD_front_vals _ _ _ (by omega), getD_drop_vals _ _ _ _ _ _ hgm (by omega),
          srcs_val _ _ (by omega), fmul_comm]
      · obtain ⟨j, rfl⟩ : ∃ j, s = d * d + d + j := ⟨s - (d * d + d), by omega⟩
        have hj : j < d := by omega
        rw [show d * d + d + j - d * d = d + j by omega, ← Nat.add_assoc, ← n4, v5 j hj, ins5,
          portVal_varMatVec_t d d _ _ hj, cot_rankOne_k d alpha pl _ _ hj]
        apply rsum_congr
        intro i hi
        have := idx_lt hi hj
        rw [getD_front_vals _ _ _ (by omega), getD_append_off _ _ _ _ _ hgm,
          getD_map_lt _ v 0 _ (by simp; omega), getD_take _ _ hi, getD_drop, srcs_val _ _ (by omega), fmul_comm]
  · simp only [List.mem_append, List.mem_map, Option.some.injEq] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have := l3 x hx; have := g4.nw; have := g5.nw; omega
    · simp only [List.mem_range'] at hy
      rw [n5, n4]; omega

theorem revOp_spec {st : OSt} {u : Assign} (v : Assign) (h : Sim N nout u0 st u) (op : Op) (pl : List Fp61)
    (srcs g : List Nat) (hres : ResOk u0 v (revOp st op pl srcs g).1.res) (hlk : op.lookupLen? = none)
    (hsl : srcs.length = op.arity.1) (hgl : g.length = op.arity.2) (hg : ∀ x ∈ g, x < st.nw) :
    RevOk N nout u0 v st u op pl srcs g := by
  cases op with
  | const c =>
    have h0 : srcs.length = 0 := by simpa [Op.arity] using hsl
    exact ⟨u, h, Grow.refl _ _, by simp [revOp, h0], fun s hs => absurd hs (by omega),
      fun x hx => by simp [revOp] at hx⟩
  | lookup len o => simp [Op.lookupLen?] at hlk
  | add => exact revOp_add N nout u0 v h pl srcs g hsl hgl hg
  | scale c => exact revOp_scale N nout u0 v h c pl srcs g hsl hgl hg
  | mul => exact revOp_mul N nout u0 v h pl srcs g hres hsl hgl hg
  | gateIndex => exact revOp_mul N nout u0 v h pl srcs g hres hsl hgl hg
  | matVec r c o => exact revOp_matVec N nout u0 v h r c o pl srcs g hsl hgl
  | varMatVec r c t =>
    cases t with
    | false =>
      exact revOp_vmv N nout u0 v h r c pl srcs g hres (by simpa [Op.arity] using hsl)
        (by simpa [Op.arity] using hgl) hg
    | true =>
      exact revOp_vmvT N nout u0 v h r c pl srcs g hres (by simpa [Op.arity] using hsl)
        (by simpa [Op.arity] using hgl) hg
  | outer r c => exact revOp_outer N nout u0 v h r c pl srcs g hres hsl hgl hg
  | rankOneUpdate d alpha => exact revOp_rankOne N nout u0 v h d alpha pl srcs g hres hsl hgl hg

/-! ## Residuals only grow -/

/-- `st'` has the residuals of `st`, and maybe more. -/
def Ext (st st' : OSt) : Prop := ∃ l, st'.res = l ++ st.res

theorem Ext.refl (st : OSt) : Ext st st := ⟨[], rfl⟩

theorem Ext.of_eq {st st' : OSt} (h : st'.res = st.res) : Ext st st' := ⟨[], by rw [h]; rfl⟩

theorem Ext.trans {a b c : OSt} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨l1, e1⟩ := h1; obtain ⟨l2, e2⟩ := h2
  exact ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc]⟩

theorem ResOk.of_ext {v : Assign} {st st' : OSt} (h : Ext st st') (hr : ResOk u0 v st'.res) : ResOk u0 v st.res := by
  obtain ⟨l, e⟩ := h
  intro p hp; exact hr p (by rw [e]; exact List.mem_append_right _ hp)

theorem edge_res (st : OSt) (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) :
    (st.edge op pl srcs m).1.res = st.res := rfl

theorem zeroW_res (st : OSt) : st.zeroW.1.res = st.res := by unfold OSt.zeroW; split <;> rfl

theorem resW_ext (st : OSt) (w : Nat) : Ext st (st.resW w).1 := by
  unfold OSt.resW; split
  · exact Ext.refl _
  · exact ⟨[(w, st.nw)], rfl⟩

theorem resWs_ext : ∀ (st : OSt) (ws : List Nat), Ext st (st.resWs ws).1
  | _, [] => Ext.refl _
  | st, w :: ws => (resW_ext st w).trans (resWs_ext _ ws)

theorem addChain_res : ∀ (st : OSt) (acc : Nat) (cs : List Nat), (st.addChain acc cs).1.res = st.res
  | st, acc, [] => rfl
  | st, acc, c :: cs => by simp only [OSt.addChain]; rw [addChain_res]; rfl

theorem sumW_res (st : OSt) (cs : List Nat) : (st.sumW cs).1.res = st.res := by
  cases cs with
  | nil => rfl
  | cons c cs => exact addChain_res st c cs

theorem sumWs_res : ∀ (st : OSt) (ts : List Nat), (st.sumWs ts).1.res = st.res
  | st, [] => rfl
  | st, t :: ts => by simp only [OSt.sumWs]; rw [sumWs_res, sumW_res]

theorem orZero_res (st : OSt) (g : Option Nat) : (st.orZero g).1.res = st.res := by
  cases g with
  | some w => rfl
  | none => exact zeroW_res st

theorem fillZero_res : ∀ (st : OSt) (gs : List (Option Nat)), (st.fillZero gs).1.res = st.res
  | st, [] => rfl
  | st, g :: gs => by simp only [OSt.fillZero]; rw [fillZero_res, orZero_res]

theorem scaleWs_res (alpha : Fp61) : ∀ (st : OSt) (ws : List Nat), (st.scaleWs alpha ws).1.res = st.res
  | st, [] => rfl
  | st, w :: ws => by
    simp only [OSt.scaleWs]; rw [scaleWs_res]
    unfold OSt.scale1; split <;> rfl

theorem revOp_ext (st : OSt) (op : Op) (pl : List Fp61) (srcs g : List Nat) : Ext st (revOp st op pl srcs g).1 := by
  cases op with
  | const c => exact Ext.refl _
  | lookup len o => exact Ext.refl _
  | add => exact Ext.refl _
  | scale c => simp only [revOp]; split <;> exact Ext.of_eq rfl
  | mul =>
    simp only [revOp]
    exact ((resW_ext _ _).trans (resW_ext _ _)).trans (Ext.of_eq rfl)
  | gateIndex =>
    simp only [revOp]
    exact ((resW_ext _ _).trans (resW_ext _ _)).trans (Ext.of_eq rfl)
  | matVec r c o => exact Ext.refl _
  | varMatVec r c t =>
    obtain ⟨l1, e1⟩ := resWs_ext st (srcs.take (r * c))
    obtain ⟨l2, e2⟩ := resWs_ext (st.resWs (srcs.take (r * c))).1 (srcs.drop (r * c))
    refine ⟨l2 ++ l1, ?_⟩
    cases t <;> simp only [revOp, ite_true, Bool.false_eq_true, ite_false, edge_res] <;>
      rw [e2, e1, List.append_assoc]
  | outer r c =>
    simp only [revOp]
    exact ((resWs_ext _ _).trans (resWs_ext _ _)).trans (Ext.of_eq rfl)
  | rankOneUpdate d alpha =>
    obtain ⟨l1, e1⟩ := resWs_ext st ((srcs.drop (d * d)).take d)
    obtain ⟨l2, e2⟩ := resWs_ext (st.resWs ((srcs.drop (d * d)).take d)).1 (srcs.drop (d * d + d))
    refine ⟨l2 ++ l1, ?_⟩
    simp only [revOp, edge_res]
    split
    · rw [e2, e1, List.append_assoc]
    · rw [scaleWs_res, e2, e1, List.append_assoc]

theorem revStep_ext (ed : Edge) (st : OSt) : Ext st (revStep ed st) := by
  unfold revStep
  split
  · exact Ext.refl _
  · simp only
    split
    · exact Ext.of_eq (sumWs_res st ed.tgts)
    · obtain ⟨l, e⟩ := revOp_ext ((st.sumWs ed.tgts).1.fillZero (st.sumWs ed.tgts).2).1 ed.op ed.pl ed.srcs
        ((st.sumWs ed.tgts).1.fillZero (st.sumWs ed.tgts).2).2
      exact ⟨l, by simp only; rw [e, fillZero_res, sumWs_res]⟩

theorem revSteps_ext : ∀ (es : List Edge) (st : OSt), Ext st (revSteps es st)
  | [], _ => Ext.refl _
  | ed :: es, st => (revSteps_ext es st).trans (revStep_ext ed _)

/-! ## One reverse step -/

/-- The contributions listed for each wire `< N` sum to the cotangent `a`. -/
def Agree (st : OSt) (u a : Assign) : Prop := ∀ w < N, lsum ((cget st.contrib w).map u) = a w

theorem Agree.of_grow {st st' : OSt} {u u' a : Assign} (h : Sim N nout u0 st u) (hA : Agree N st u a)
    (g : Grow st st' u u') : Agree N st' u' a := by
  intro w hw
  rw [g.contrib, lsum_map_congr _ _ _ (fun x hx => g.agree x (h.contrib w x hx))]
  exact hA w hw

theorem Sim.with_contrib {st : OSt} {u : Assign} (h : Sim N nout u0 st u) (c : Array (List Nat))
    (hs : c.size = N) (hc : ∀ w, ∀ x ∈ cget c w, x < st.nw) : Sim N nout u0 { st with contrib := c } u :=
  ⟨h.eval, h.tgt, h.res, h.resNd, h.dys, h.resOf, hc, h.zero, hs⟩

theorem cot_congr (ts : List (Nat × QTerm)) (vs : List Fp61) (g g' : Nat → Fp61) (s : Nat)
    (h : ∀ pt ∈ ts, g pt.1 = g' pt.1) : cot ts vs g s = cot ts vs g' s := by
  induction ts with
  | nil => rfl
  | cons pt ts ih => rw [cot_cons, cot_cons, h pt (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- The edge-shape facts a reverse step needs. -/
def StepShaped (ed : Edge) : Prop :=
  (∀ w ∈ ed.srcs, w < N) ∧ (∀ w ∈ ed.tgts, w < N) ∧
  (ed.op.lookupLen? = none → ed.srcs.length = ed.op.arity.1 ∧ ed.tgts.length = ed.op.arity.2)

theorem revStep_spec {st : OSt} {u a : Assign} (v : Assign) (h : Sim N nout u0 st u) (hA : Agree N st u a)
    (ed : Edge) (hsh : StepShaped N ed) (hres : ResOk u0 v (revStep ed st).res) :
    ∃ u', Sim N nout u0 (revStep ed st) u' ∧ Agree N (revStep ed st) u' (revEdge ed v a) := by
  obtain ⟨hs, ht, hshape⟩ := hsh
  unfold revStep at hres ⊢
  split
  · rename_i hc
    refine ⟨u, h.with_contrib N nout u0 _ (by rw [size_clearAll, h.csize]) (fun w x hx => ?_), fun w hw => ?_⟩
    · rw [cget_clearAll] at hx; split at hx
      · simp at hx
      · exact h.contrib w x hx
    · simp only
      rw [cget_clearAll]
      cases hlk : ed.op.lookupLen? with
      | some len =>
        rw [revEdge_lookup ed v a len hlk]
        split
        · rfl
        · exact hA w hw
      | none =>
        have h0 : ed.srcs.length = 0 := by
          simp only [hlk, Option.isSome_none, Bool.false_or, List.isEmpty_iff] at hc; simp [hc]
        rw [revEdge_apply ed v a hlk (hshape hlk).1 w, h0]
        simp only [rsum, fadd_zero]
        split
        · rfl
        · exact hA w hw
  · rename_i hc
    have hlk : ed.op.lookupLen? = none := by
      cases hl : ed.op.lookupLen? with
      | none => rfl
      | some _ => simp [hl] at hc
    obtain ⟨hsl, htl⟩ := hshape hlk
    rw [ite_of_neg hc] at hres
    obtain ⟨u1, h1, g1, len1, v1, l1⟩ := sumWs_spec N nout u0 ed.tgts h
    have hA1 := hA.of_grow N nout u0 h g1
    simp only at hres ⊢
    generalize st.sumWs ed.tgts = S1 at *
    have hS1c := g1.contrib
    -- every target's cotangent, read through `S1`
    have ga : ∀ k < ed.tgts.length, oval u1 (S1.2.getD k none) = a (ed.tgts.getD k 0) := fun k hk => by
      rw [(v1 k hk).1]; exact hA _ (ht _ (getD_mem _ _ hk))
    split
    · rename_i hall
      have hz : ∀ k < ed.tgts.length, a (ed.tgts.getD k 0) = Fp61.zero := by
        intro k hk
        have hn : S1.2.getD k none = none := by
          have hm := getD_mem S1.2 none (i := k) (by omega)
          have := List.all_eq_true.mp hall _ hm
          simpa using this
        rw [← ga k hk, hn]; rfl
      refine ⟨u1, h1.with_contrib N nout u0 _ (by rw [size_clearAll, h1.csize]) (fun w x hx => ?_), fun w hw => ?_⟩
      · rw [cget_clearAll] at hx; split at hx
        · simp at hx
        · exact h1.contrib w x hx
      · simp only
        rw [cget_clearAll, revEdge_apply ed v a hlk hsl w]
        rw [rsum_eq_zero _ _ (fun s _ => by
          rw [cot_eq_zero _ _ _ _ (fun pt hpt => by
            have := (terms_bounds ed.op ed.pl hlk pt hpt).1; exact hz _ (by omega))]
          split <;> rfl), fadd_zero]
        split
        · rfl
        · rw [← hA1 w hw]
    · rename_i hall
      rw [ite_of_neg hall] at hres
      obtain ⟨u2, h2, g2, len2, v2, l2⟩ := fillZero_spec N nout u0 S1.2 h1 l1
      generalize S1.1.fillZero S1.2 = S2 at *
      have hrev := revOp_spec N nout u0 v h2 ed.op ed.pl ed.srcs S2.2 hres hlk hsl
        (by rw [len2, len1, htl]) l2
      obtain ⟨u3, h3, g3, len3, v3, l3⟩ := hrev
      generalize revOp S2.1 ed.op ed.pl ed.srcs S2.2 = S3 at *
      have hc3 : S3.1.contrib = st.contrib := by rw [g3.contrib, g2.contrib, hS1c]
      have a01 := g1.nw
      have a12 := g2.nw
      have a23 := g3.nw
      refine ⟨u3, h3.with_contrib N nout u0 _ (by rw [size_pushAll, size_clearAll, h3.csize]) (fun w x hx => ?_),
        fun w hw => ?_⟩
      · rcases mem_pushAll _ _ _ w x hx with hx | hx
        · rw [cget_clearAll] at hx; split at hx
          · simp at hx
          · exact h3.contrib w x hx
        · exact l3 x hx
      · simp only
        rw [lsum_pushAll u3 w _ ed.srcs S3.2 (fun y hy => by rw [size_clearAll, h3.csize]; exact hs y hy)
            (by rw [len3]),
          cget_clearAll, revEdge_apply ed v a hlk hsl w]
        congr 1
        · split
          · rfl
          · rw [hc3, lsum_map_congr _ _ _ (fun x hx => by
              rw [g3.agree x (by have := h.contrib w x hx; omega), g2.agree x (by have := h.contrib w x hx; omega),
                g1.agree x (h.contrib w x hx)])]
            exact hA w hw
        · apply rsum_congr
          intro s hsx
          split
          · rw [v3 s hsx]
            apply cot_congr
            intro pt hpt
            have hk := (terms_bounds ed.op ed.pl hlk pt hpt).1
            rw [v2 pt.1 (by omega), ← ga pt.1 (by omega)]
          · rfl

theorem revSteps_spec (v : Assign) : ∀ (es : List Edge) (st : OSt) (u a : Assign), Sim N nout u0 st u →
    Agree N st u a → (∀ ed ∈ es, StepShaped N ed) → ResOk u0 v (revSteps es st).res →
    ∃ u', Sim N nout u0 (revSteps es st) u' ∧ Agree N (revSteps es st) u' (revEdges es v a)
  | [], st, u, a, h, hA, _, _ => ⟨u, h, hA⟩
  | ed :: es, st, u, a, h, hA, hsh, hres => by
    obtain ⟨u1, h1, hA1⟩ := revSteps_spec v es st u a h hA (fun e he => hsh e (List.mem_cons_of_mem _ he))
      (ResOk.of_ext u0 (revStep_ext ed _) hres)
    exact revStep_spec N nout u0 v h1 hA1 ed (hsh ed (List.mem_cons_self ..)) hres

/-! ## The outputs of the reverse leg -/

theorem inputCot_res (st : OSt) (field : Bool) (w : Nat) : (st.inputCot field w).1.res = st.res := by
  unfold OSt.inputCot
  split
  · simp only; rw [orZero_res, sumW_res]
  · exact zeroW_res st

theorem inputCots_res (wires : List WSort) : ∀ (st : OSt) (ws : List Nat), (inputCots wires st ws).1.res = st.res
  | st, [] => rfl
  | st, w :: ws => by simp only [inputCots]; rw [inputCots_res, inputCot_res]

theorem inputCot_spec {st : OSt} {u a : Assign} (h : Sim N nout u0 st u) (hA : Agree N st u a) (field : Bool)
    (w : Nat) (hw : w < N) :
    ∃ u', Sim N nout u0 (st.inputCot field w).1 u' ∧ Grow st (st.inputCot field w).1 u u' ∧
      (st.inputCot field w).2 < (st.inputCot field w).1.nw ∧
      u' (st.inputCot field w).2 = if field then a w else Fp61.zero := by
  unfold OSt.inputCot
  cases field with
  | false => simpa using zeroW_spec N nout u0 h
  | true =>
    simp only [ite_true]
    obtain ⟨u1, h1, g1, v1, n1, l1⟩ := sumW_spec N nout u0 h (cget st.contrib w) (h.contrib w)
    generalize st.sumW (cget st.contrib w) = S at *
    cases ho : S.2 with
    | some o =>
      rw [ho] at v1
      exact ⟨u1, h1, g1, l1 o ho, by rw [← hA w hw]; exact v1⟩
    | none =>
      simp only [OSt.orZero]
      obtain ⟨u2, h2, g2, l2, v2⟩ := zeroW_spec N nout u0 h1
      refine ⟨u2, h2, g1.trans g2, l2, ?_⟩
      rw [v2, ← hA w hw, n1 ho]; rfl

theorem inputCots_spec (wires : List WSort) {a : Assign} : ∀ (ws : List Nat) (st : OSt) (u : Assign),
    Sim N nout u0 st u → Agree N st u a → (∀ w ∈ ws, w < N) →
    ∃ u', Sim N nout u0 (inputCots wires st ws).1 u' ∧ Grow st (inputCots wires st ws).1 u u' ∧
      (∀ o ∈ (inputCots wires st ws).2, o < (inputCots wires st ws).1.nw) ∧
      (inputCots wires st ws).2.map u' =
        ws.map fun w => if wires.getD w .index = .field then a w else Fp61.zero
  | [], st, u, h, _, _ => ⟨u, h, Grow.refl _ _, fun o ho => by simp [inputCots] at ho, rfl⟩
  | w :: ws, st, u, h, hA, hw => by
    obtain ⟨u1, h1, g1, l1, v1⟩ := inputCot_spec N nout u0 h hA (decide (wires.getD w .index = .field)) w
      (hw w (List.mem_cons_self ..))
    obtain ⟨u2, h2, g2, l2, v2⟩ := inputCots_spec wires ws _ u1 h1 (hA.of_grow N nout u0 h g1)
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    refine ⟨u2, h2, g1.trans g2, fun o ho => ?_, ?_⟩
    · simp only [inputCots, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Nat.lt_of_lt_of_le l1 g2.nw
      · exact l2 o ho
    · simp only [inputCots, List.map_cons]
      rw [v2, g2.agree _ l1, v1]
      simp

/-! ## The initial state -/

theorem cget_cpush_mem (c : Array (List Nat)) (w d y x : Nat) (hx : x ∈ cget (cpush c w d) y) :
    x = d ∨ x ∈ cget c y := by
  by_cases hw : w < c.size
  · rw [cget_cpush c w y d hw] at hx
    split at hx
    · exact List.mem_cons.mp hx
    · exact .inr hx
  · have he : cpush c w d = c := by simp [cpush, Array.setIfInBounds, hw]
    rw [he] at hx; exact .inr hx

theorem initContrib_foldl (n : Nat) (u : Assign) : ∀ (ps : List (Nat × Nat)) (c : Array (List Nat)) (a : Assign),
    c.size = n → (∀ p ∈ ps, p.1 < n) → (∀ w < n, lsum ((cget c w).map u) = a w) →
    (ps.foldl (fun c p => cpush c p.1 p.2) c).size = n ∧
    ∀ w < n, lsum ((cget (ps.foldl (fun c p => cpush c p.1 p.2) c) w).map u) =
      (ps.foldl (fun a p => addAt a p.1 (u p.2)) a) w
  | [], c, a, hs, _, hA => ⟨hs, hA⟩
  | p :: ps, c, a, hs, hp, hA => by
    simp only [List.foldl_cons]
    refine initContrib_foldl n u ps _ _ (by rw [size_cpush, hs]) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (fun w hw => ?_)
    rw [cget_cpush c p.1 w p.2 (by rw [hs]; exact hp p (List.mem_cons_self ..)), addAt_apply, ← hA w hw]
    split
    · simp [lsum, fadd_comm]
    · simp

theorem initContrib_bound (n : Nat) : ∀ (ps : List (Nat × Nat)) (c : Array (List Nat)),
    (∀ w, ∀ x ∈ cget c w, x < n) → (∀ p ∈ ps, p.2 < n) →
    ∀ w, ∀ x ∈ cget (ps.foldl (fun c p => cpush c p.1 p.2) c) w, x < n
  | [], c, hc, _ => hc
  | p :: ps, c, hc, hp => by
    simp only [List.foldl_cons]
    refine initContrib_bound n ps _ (fun w x hx => ?_) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rcases cget_cpush_mem _ _ _ _ _ hx with rfl | hx
    · exact hp p (List.mem_cons_self ..)
    · exact hc w x hx

theorem size_foldl_cpush (n : Nat) : ∀ (ps : List (Nat × Nat)) (c : Array (List Nat)), c.size = n →
    (ps.foldl (fun c p => cpush c p.1 p.2) c).size = n
  | [], c, h => h
  | p :: ps, c, h => by simp only [List.foldl_cons]; exact size_foldl_cpush n ps _ (by rw [size_cpush, h])

theorem cget_replicate (n w : Nat) : cget (Array.replicate n []) w = [] := by
  simp only [cget, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem initSt_sim (net : Net) (u0 : Assign) :
    Sim net.wires.length net.outputs.length u0 (initSt net) u0 := by
  have hz : ∀ p ∈ net.outputs.zipIdx, p.2 < net.outputs.length := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zipIdx]; simp at hi ⊢; omega
  refine ⟨rfl, fun ed hed => by simp [initSt] at hed, fun p hp => by simp [initSt] at hp, List.nodup_nil,
    ⟨Nat.le_refl _, fun _ _ => rfl⟩, fun w p hp => ?_, ?_, fun z hz => by simp [initSt] at hz, ?_⟩
  · simp [initSt, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hp
    split at hp <;> simp at hp
  · exact initContrib_bound _ _ _ (fun w x hx => by rw [cget_replicate] at hx; simp at hx) hz
  · simp only [initSt, initContrib]
    exact size_foldl_cpush _ _ _ (by simp)

end Sim

theorem initSt_agree (net : Net) (q : List Fp61) (u0 : Assign) (hq : q.length = net.outputs.length)
    (hu0 : ∀ k < net.outputs.length, u0 k = q.getD k Fp61.zero) (hout : ∀ w ∈ net.outputs, w < net.wires.length) :
    Agree net.wires.length (initSt net) u0 (scatter net.outputs q) := by
  have hzip : net.outputs.zip q = net.outputs.zipIdx.map fun p => (p.1, u0 p.2) := by
    apply List.ext_getElem (by simp [hq])
    intro i h1 h2
    have hi : i < net.outputs.length := by simpa using h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [hu0 i hi, getD_of_lt _ _ (by omega)]
  have := (initContrib_foldl net.wires.length u0 net.outputs.zipIdx (Array.replicate net.wires.length [])
    (fun _ => Fp61.zero) (by simp)
    (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zipIdx]; exact hout _ (List.getElem_mem _))
    (fun w _ => by rw [cget_replicate]; rfl)).2
  intro w hw
  simp only [initSt, initContrib]
  rw [this w hw, scatter, hzip, List.foldl_map]

 theorem lsum_map_zero (l : List Nat) : lsum (l.map fun _ => Fp61.zero) = Fp61.zero := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, lsum, List.foldr_cons] at ih ⊢; rw [ih]; simp

theorem nodup_reverse' {α : Type} (l : List α) (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (h.imp fun hne heq => hne heq.symm)

/-- **The reverse leg evaluates to the reverse pass.** For a netlist whose edges have their
arity and stay below its wire count, on any primal assignment `v` and output cotangent `q`:
the reverse leg of `toOptic net`, fed the residual values `v` and `q`, evaluates, and its
outputs are the reverse cotangents `revEdges net.edges v (scatter net.outputs q)` on the
`Field` inputs of `net` and `0` on its `Index` inputs. -/
theorem toOptic_rev_eval (net : Net) (v : Assign) (q : List Fp61) (hq : q.length = net.outputs.length)
    (hed : ∀ ed ∈ net.edges, StepShaped net.wires.length ed)
    (hout : ∀ w ∈ net.outputs, w < net.wires.length) (hin : ∀ w ∈ net.inputs, w < net.wires.length) :
    ∃ u, (toOptic net).rev.evalWires ((toOptic net).residuals.map v ++ q) = some u ∧
      (toOptic net).rev.outputs.map u = net.inputs.map fun w =>
        if net.wires.getD w .index = .field then revEdges net.edges v (scatter net.outputs q) w
        else Fp61.zero := by
  let N := net.wires.length
  let nout := net.outputs.length
  let st1 := revSteps net.edges (initSt net)
  let S2 := inputCots net.wires st1 net.inputs
  have hR2 : S2.1.res = st1.res := inputCots_res _ _ _
  let ports := S2.1.res.reverse.map (·.2)
  let ins := ports ++ List.range nout
  let x := (S2.1.res.reverse.map (·.1)).map v ++ q
  let u0 := writeAll (fun _ => Fp61.zero) ins x
  have hpl : ports.length = S2.1.res.length := by simp [ports]
  have hxl : x.length = ins.length := by simp [x, ins, ports, hq, nout]
  -- the structure of the residual list, from a run of the invariant at `u0 = 0`, `v = 0`
  have zres : ResOk (fun _ => Fp61.zero) (fun _ => Fp61.zero) S2.1.res := fun _ _ => rfl
  have zA : Agree N (initSt net) (fun _ => Fp61.zero) (fun _ => Fp61.zero) := fun w _ => lsum_map_zero _
  obtain ⟨z1, hz1, hzA⟩ := revSteps_spec N nout (fun _ => Fp61.zero) (fun _ => Fp61.zero) net.edges (initSt net)
    _ _ (initSt_sim net _) zA hed (by rw [← hR2]; exact zres)
  obtain ⟨z2, hz2, -, -, -⟩ := inputCots_spec N nout (fun _ => Fp61.zero) net.wires net.inputs st1 z1 hz1 hzA hin
  have hnd : ins.Nodup := by
    refine List.nodup_append.mpr ⟨?_, List.nodup_range, fun a ha b hb => ?_⟩
    · simp only [ports, List.map_reverse]; exact nodup_reverse' _ hz2.resNd
    · simp only [ports, List.mem_map, List.mem_reverse] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      have := (hz2.res p hp).1
      simp at hb; omega
  have hR : ResOk u0 v S2.1.res := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hp)
    have hi1 : i < ports.length := by simp only [ports, List.length_map]; exact hi
    have hil : i < ins.length := by simp only [ins, List.length_append]; omega
    have := writeAll_getElem (fun _ => Fp61.zero) ins x hnd hxl i hil
    have e1 : ins[i]'hil = p.2 := by
      simp only [ins]; rw [List.getElem_append_left hi1]; simp only [ports, List.getElem_map, hpi]
    have e2 : x[i]'(by omega) = v p.1 := by
      simp only [x]; rw [List.getElem_append_left (by simpa using hi)]; simp only [List.getElem_map, hpi]
    rw [e1, e2] at this; exact this
  have hq0 : ∀ k < nout, u0 k = q.getD k Fp61.zero := by
    intro k hk
    have hi' : ports.length + k < ins.length := by simp [ins]; omega
    have := writeAll_getElem (fun _ => Fp61.zero) ins x hnd hxl _ hi'
    have e1 : ins[ports.length + k] = k := by
      simp only [ins]; rw [List.getElem_append_right (by omega)]; simp
    have e2 : x[ports.length + k]'(by omega) = q.getD k Fp61.zero := by
      simp only [x]; rw [List.getElem_append_right (by simp [hpl])]
      rw [getD_of_lt _ _ (by omega)]; congr 1; simp [hpl]
    rw [e1, e2] at this; exact this
  obtain ⟨u1, h1, hA1⟩ := revSteps_spec N nout u0 v net.edges (initSt net) u0 _ (initSt_sim net u0)
    (initSt_agree net q u0 hq hq0 hout) hed (by rw [← hR2]; exact hR)
  obtain ⟨u2, h2, -, -, hv⟩ := inputCots_spec N nout u0 net.wires net.inputs st1 u1 h1 hA1 hin
  refine ⟨u2, ?_, ?_⟩
  · have hl : ((toOptic net).residuals.map v ++ q).length = (toOptic net).rev.inputs.length := hxl
    unfold Net.evalWires
    rw [ite_of_pos hl]
    exact h2.eval
  · exact hv

theorem lsum_cons (a : Fp61) (l : List Fp61) : lsum (a :: l) = Fp61.add a (lsum l) := rfl

theorem lsum_mask (P : Nat → Prop) [DecidablePred P] (f : Nat → Fp61) : ∀ (ins : List Nat) (dx : List Fp61),
    lsum (List.zipWith (fun w x => Fp61.mul (f w) x) ins (List.zipWith (fun w x => if P w then x else Fp61.zero) ins dx)) =
      lsum (List.zipWith (fun w x => Fp61.mul (if P w then f w else Fp61.zero) x) ins dx)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | w :: ins, x :: dx => by
    simp only [List.zipWith_cons_cons]
    rw [lsum_cons, lsum_cons, lsum_mask P f ins dx]
    congr 1
    split <;> simp

/-- **The reverse leg computes `Jᵀ q`.** With `toOptic_rev_eval` and
`rev_is_transposed_jacobian`: for every input direction `dx`, the forward tangent along `dx`
(masked on `Index` inputs, as Rust `jvp`) paired with `q` equals the reverse leg's outputs
paired with `dx`: `⟨q, J dx⟩ = ⟨rev(v, q), dx⟩`. -/
theorem toOptic_vjp (net : Net) (v : Assign) (q dx : List Fp61) (hq : q.length = net.outputs.length)
    (hdx : dx.length = net.inputs.length) (hinNd : net.inputs.Nodup)
    (hed : ∀ ed ∈ net.edges, EdgeShaped net.wires.length ed)
    (hout : ∀ w ∈ net.outputs, w < net.wires.length) (hin : ∀ w ∈ net.inputs, w < net.wires.length) :
    ∃ u, (toOptic net).rev.evalWires ((toOptic net).residuals.map v ++ q) = some u ∧
      lsum ((net.outputs.zip q).map fun wq =>
          Fp61.mul wq.2 (jvpEdges net.edges v (writeAll (fun _ => Fp61.zero) net.inputs (fieldMask net dx)) wq.1)) =
        lsum (List.zipWith (fun o x => Fp61.mul (u o) x) (toOptic net).rev.outputs dx) := by
  obtain ⟨u, he, hv⟩ := toOptic_rev_eval net v q hq
    (fun ed hed' => let h := hed ed hed'; ⟨h.2.1, h.2.2.1, h.2.2.2⟩) hout hin
  refine ⟨u, he, ?_⟩
  rw [rev_is_transposed_jacobian net net.wires.length v q dx hdx hinNd hin hout hed]
  have : List.zipWith (fun o x => Fp61.mul (u o) x) (toOptic net).rev.outputs dx =
      List.zipWith (fun y x => Fp61.mul y x) ((toOptic net).rev.outputs.map u) dx := by
    rw [List.zipWith_map_left]
  rw [this, hv, List.zipWith_map_left]
  unfold fieldMask
  exact lsum_mask (fun w => net.wires.getD w .index = .field) _ net.inputs dx

/-- The edge and boundary facts `toOptic_vjp` assumes, as a decidable check. -/
def opticHyps (net : Net) : Bool :=
  decide net.inputs.Nodup && net.inputs.all (· < net.wires.length) &&
  net.outputs.all (· < net.wires.length) &&
  net.edges.all fun ed =>
    decide ed.tgts.Nodup && ed.srcs.all (· < net.wires.length) && ed.tgts.all (· < net.wires.length) &&
    (ed.op.lookupLen?.isSome || (ed.srcs.length == ed.op.arity.1 && ed.tgts.length == ed.op.arity.2))

/-- `opticHyps` with the wire count computed once and the duplicate checks hashed: the compiled
`opticHyps` (`opticHyps_eq_fast`). -/
def opticHypsFast (net : Net) : Bool :=
  let nw := net.wires.length
  nodupHash net.inputs && net.inputs.all (· < nw) && net.outputs.all (· < nw) &&
  net.edges.all fun ed =>
    nodupHash ed.tgts && ed.srcs.all (· < nw) && ed.tgts.all (· < nw) &&
    (ed.op.lookupLen?.isSome || (ed.srcs.length == ed.op.arity.1 && ed.tgts.length == ed.op.arity.2))

@[csimp] theorem opticHyps_eq_fast : @opticHyps = @opticHypsFast := by
  funext net
  simp only [opticHyps, opticHypsFast, nodupHash_eq]

theorem opticHyps_spec (net : Net) (h : opticHyps net = true) :
    net.inputs.Nodup ∧ (∀ w ∈ net.inputs, w < net.wires.length) ∧ (∀ w ∈ net.outputs, w < net.wires.length) ∧
      ∀ ed ∈ net.edges, EdgeShaped net.wires.length ed := by
  simp only [opticHyps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hnd, hin⟩, hout⟩, hed⟩ := h
  refine ⟨hnd, fun w hw => by simpa using hin w hw, fun w hw => by simpa using hout w hw, fun ed hed' => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hed ed hed'
  refine ⟨h1, fun w hw => by simpa using h2 w hw, fun w hw => by simpa using h3 w hw, fun hlk => ?_⟩
  simp only [hlk, Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h4
  exact h4

/-! ## Falsifiers -/

/-- `z = x y`: the reverse leg saves `x, y` and sends `q y` to `x`, `q x` to `y`. A layout that
multiplied each cotangent by its own source's residual would give `(2, 3)` at `x = 2, y = 3`. -/
example :
    let net : Net := ⟨[.field, .field, .field], [⟨.mul, [], [0, 1], [2]⟩], [0, 1], [2]⟩
    (toOptic net).residuals = [0, 1] ∧
    ((toOptic net).rev.evalWires [Fp61.ofNat 2, Fp61.ofNat 3, Fp61.one]).map
      (fun u => (toOptic net).rev.outputs.map u) = some [Fp61.ofNat 3, Fp61.ofNat 2] := by decide

/-- `y = M x` with `M = [[1, 2, 3], [4, 5, 6]]` saves nothing and computes `Mᵀ q`: at
`q = (1, 10)` that is `(41, 52, 63)`; `M q` is not even defined, and a row-major reading of the
payload as `3 × 2` would give `(21, 43, 65)`. -/
example :
    let net : Net := ⟨List.replicate 5 .field,
      [⟨.matVec 2 3 0, [1, 2, 3, 4, 5, 6].map Fp61.ofNat, [0, 1, 2], [3, 4]⟩], [0, 1, 2], [3, 4]⟩
    (toOptic net).residuals = [] ∧
    ((toOptic net).rev.evalWires [Fp61.one, Fp61.ofNat 10]).map
      (fun u => (toOptic net).rev.outputs.map u) = some ([41, 52, 63].map Fp61.ofNat) := by decide

/-- `t = T[i]`, `y = t x` with `i` an `Index` input: the cotangent of `i` is `0` and that of
`x` is `T[i] q` (`T = (7, 8, 9, 10)`, `i = 2`, `x = 5`, `q = 1`). -/
example :
    let net : Net := ⟨[.index, .field, .field, .field],
      [⟨.lookup 4 0, [7, 8, 9, 10].map Fp61.ofNat, [0], [2]⟩, ⟨.mul, [], [2, 1], [3]⟩], [0, 1], [3]⟩
    (toOptic net).residuals = [2, 1] ∧
    ((toOptic net).rev.evalWires [Fp61.ofNat 9, Fp61.ofNat 5, Fp61.one]).map
      (fun u => (toOptic net).rev.outputs.map u) = some [Fp61.zero, Fp61.ofNat 9] := by decide

end Dsig.Hypergraph
