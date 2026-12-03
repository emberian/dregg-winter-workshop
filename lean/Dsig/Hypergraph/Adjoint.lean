import Dsig.Hypergraph.Net
import Dsig.Hypergraph.Terms

/-! # `Dsig.Hypergraph.Adjoint`: reverse accumulation over hypergraph terms is `Jᵀ`

The forward derivative of a hypergraph and the reverse pass, both read off the monomials of each
edge (`Op.terms`, Rust `for_each_term`), and the theorem that the reverse pass computes the
transposed Jacobian.

* `jvpEdges es v t`: tangents edge by edge at primal values `v`; a target port's tangent is the
  product-rule derivative of its monomials (`lin c a ↦ c ṫ_a`, `bil c a b ↦ c (ṫ_a v_b + v_a ṫ_b)`),
  and a `Lookup` target's tangent is `0`.
* `revEdges es v a`: cotangents, last edge first; an edge reads the cotangents of its targets,
  clears them, and adds `c g` (linear) or `c v_b g`, `c v_a g` (bilinear) to its sources.
* `pair_jvp_eq_pair_rev`: `⟨a, jvp t⟩ = ⟨rev a, t⟩` on every wire `< n`, for every edge list
  whose edges are `EdgeShaped` (distinct targets, wires `< n`, the arity of their op).
  `edgeShaped_of_wf_ordered` derives `EdgeShaped` from `Hg.wf` (bounds and arities) together with
  `Hg.ordered` (distinct target ports); `wf_alone_allows_duplicate_targets` and
  `duplicate_target_port_breaks_naive_rev` show `Hg.wf` alone is insufficient.
* `rev_is_transposed_jacobian` and `revInputCotangents_is_transposed_jacobian`: for a netlist with
  shaped edges, scatter `q` on the outputs and read the reverse pass on the inputs; that is `Jᵀ q`:
  `Σ_k q_k (J dx)_k = Σ_i (Jᵀ q)_i dx_i` for every `dx`. As in Rust, an `Index` input receives no
  initial tangent in `jvp` (`fieldMask`) and zero cotangent in `revInputCotangents` / `toOptic`
  (`index_wire_cotangent_zero`), while `GateIndex` propagates its `Field` gate's tangent onto its
  gated `Index` target until cut by `Lookup` (`gateIndex_propagates_tangent_and_cotangent`,
  `revEdges_index_zero_without_gateIndex`).

`Dsig.Hypergraph.Optic` lays the reverse pass out as a hypergraph and
`Dsig.Hypergraph.OpticSound.toOptic_rev_eval` proves that evaluating it gives `revEdges`.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

theorem fadd_comm (a b : Fp61) : Fp61.add a b = Fp61.add b a := LawfulCommRing.add_comm a b
theorem fmul_comm (a b : Fp61) : Fp61.mul a b = Fp61.mul b a := LawfulCommRing.mul_comm a b
theorem fmul_assoc (a b c : Fp61) : Fp61.mul (Fp61.mul a b) c = Fp61.mul a (Fp61.mul b c) :=
  LawfulCommRing.mul_assoc a b c
theorem fmul_add (a b c : Fp61) : Fp61.mul a (Fp61.add b c) = Fp61.add (Fp61.mul a b) (Fp61.mul a c) :=
  LawfulCommRing.left_distrib a b c
theorem fadd_mul (a b c : Fp61) : Fp61.mul (Fp61.add a b) c = Fp61.add (Fp61.mul a c) (Fp61.mul b c) :=
  LawfulCommRing.right_distrib a b c
theorem fadd_add_add_comm (a b c d : Fp61) :
    Fp61.add (Fp61.add a b) (Fp61.add c d) = Fp61.add (Fp61.add a c) (Fp61.add b d) := by
  rw [fadd_assoc, fadd_assoc, ← fadd_assoc b c d, fadd_comm b c, fadd_assoc c b d]

/-! ## Forward and reverse -/

/-- The derivative of one monomial at source values `vs`, along source tangents `ts`. -/
def QTerm.tan (vs ts : List Fp61) : QTerm → Fp61
  | .const _ => Fp61.zero
  | .lin c a => Fp61.mul c (ts.getD a Fp61.zero)
  | .bil c a b => Fp61.mul c (Fp61.add (Fp61.mul (ts.getD a Fp61.zero) (vs.getD b Fp61.zero))
      (Fp61.mul (vs.getD a Fp61.zero) (ts.getD b Fp61.zero)))

def portTan (ts : List (Nat × QTerm)) (vs dts : List Fp61) (k : Nat) : Fp61 :=
  ts.foldr (fun pt acc => if pt.1 = k then Fp61.add (pt.2.tan vs dts) acc else acc) Fp61.zero

/-- The tangent step of one edge: its targets get their tangents (zero for a lookup). -/
def tanEdge (ed : Edge) (v t : Assign) : Assign :=
  match ed.op.lookupLen? with
  | some _ => writeAll t ed.tgts (ed.tgts.map fun _ => Fp61.zero)
  | none => writeAll t ed.tgts
      ((List.range ed.tgts.length).map (portTan (ed.op.terms ed.pl) (ed.srcs.map v) (ed.srcs.map t)))

def jvpEdges : List Edge → Assign → Assign → Assign
  | [], _, t => t
  | ed :: es, v, t => jvpEdges es v (tanEdge ed v t)

def addAt (a : Assign) (w : Nat) (x : Fp61) : Assign := update a w (Fp61.add (a w) x)

/-- What one monomial of port cotangent `g` sends back to the sources. -/
def pushTerm (srcs : List Nat) (vs : List Fp61) (g : Fp61) (a : Assign) : QTerm → Assign
  | .const _ => a
  | .lin c i => addAt a (srcs.getD i 0) (Fp61.mul c g)
  | .bil c i j =>
    addAt (addAt a (srcs.getD i 0) (Fp61.mul (Fp61.mul c (vs.getD j Fp61.zero)) g))
      (srcs.getD j 0) (Fp61.mul (Fp61.mul c (vs.getD i Fp61.zero)) g)

def pushTerms (srcs : List Nat) (vs : List Fp61) (g : Nat → Fp61) : Assign → List (Nat × QTerm) → Assign
  | a, [] => a
  | a, (k, t) :: ts => pushTerms srcs vs g (pushTerm srcs vs (g k) a t) ts

/-- The reverse step of one edge: read the target cotangents, clear them, push to the sources. -/
def revEdge (ed : Edge) (v a : Assign) : Assign :=
  let a0 := writeAll a ed.tgts (ed.tgts.map fun _ => Fp61.zero)
  match ed.op.lookupLen? with
  | some _ => a0
  | none => pushTerms ed.srcs (ed.srcs.map v) (fun k => a (ed.tgts.getD k 0)) a0 (ed.op.terms ed.pl)

/-- Reverse accumulation, last edge first. -/
def revEdges : List Edge → Assign → Assign → Assign
  | [], _, a => a
  | ed :: es, v, a => revEdge ed v (revEdges es v a)

/-- `⟨a, t⟩` over the wires `< n`. -/
def pair (n : Nat) (a t : Assign) : Fp61 := rsum n fun w => Fp61.mul (a w) (t w)

/-! ## Sums -/

def lsum (l : List Fp61) : Fp61 := l.foldr Fp61.add Fp61.zero

theorem fmul_left_comm (a b c : Fp61) : Fp61.mul a (Fp61.mul b c) = Fp61.mul b (Fp61.mul a c) := by
  rw [← fmul_assoc, fmul_comm a b, fmul_assoc]

theorem lsum_append (l₁ l₂ : List Fp61) : lsum (l₁ ++ l₂) = Fp61.add (lsum l₁) (lsum l₂) := by
  induction l₁ with
  | nil => simp [lsum]
  | cons x l ih => simp only [List.cons_append, lsum, List.foldr_cons] at ih ⊢; rw [ih, fadd_assoc]

theorem rsum_eq_lsum : ∀ (m : Nat) (f : Nat → Fp61), rsum m f = lsum ((List.range m).map f)
  | 0, _ => rfl
  | m + 1, f => by rw [rsum, List.range_succ, List.map_append, lsum_append, ← rsum_eq_lsum m f]; simp [lsum]

theorem rsum_add : ∀ (n : Nat) (f g : Nat → Fp61),
    rsum n (fun i => Fp61.add (f i) (g i)) = Fp61.add (rsum n f) (rsum n g)
  | 0, _, _ => by simp [rsum]
  | n + 1, f, g => by simp only [rsum, rsum_add n f g, fadd_add_add_comm]

theorem rsum_ite (n : Nat) (f : Nat → Fp61) {w : Nat} (hw : w < n) (x : Fp61) :
    rsum n (fun u => Fp61.add (f u) (if u = w then x else Fp61.zero)) = Fp61.add (rsum n f) x := by
  rw [rsum_add, rsum_single n (fun u => if u = w then x else Fp61.zero) w hw
    (fun i _ hi => by simp only [hi]; rfl)]
  rw [ite_of_pos rfl]

/-! ## Pairing lemmas -/

theorem pair_addAt (n : Nat) (a t : Assign) {w : Nat} (hw : w < n) (x : Fp61) :
    pair n (addAt a w x) t = Fp61.add (pair n a t) (Fp61.mul x (t w)) := by
  unfold pair
  have : (fun u => Fp61.mul (addAt a w x u) (t u)) =
      fun u => Fp61.add (Fp61.mul (a u) (t u)) (if u = w then Fp61.mul x (t w) else Fp61.zero) := by
    funext u
    by_cases h : u = w
    · subst h; simp [addAt, update, fadd_mul]
    · simp [addAt, update, h]
  rw [this, rsum_ite n _ hw]

theorem pair_update_right (n : Nat) (a t : Assign) {w : Nat} (hw : w < n) (x : Fp61) :
    pair n a (update t w x) = Fp61.add (pair n (update a w Fp61.zero) t) (Fp61.mul (a w) x) := by
  unfold pair
  have : (fun u => Fp61.mul (a u) (update t w x u)) =
      fun u => Fp61.add (Fp61.mul (update a w Fp61.zero u) (t u)) (if u = w then Fp61.mul (a w) x else Fp61.zero) := by
    funext u
    by_cases h : u = w
    · subst h; simp [update]
    · simp [update, h]
  rw [this, rsum_ite n _ hw]

theorem writeAll_congr : ∀ (b b' : Assign) (ws : List Nat) (xs : List Fp61) (w u : Nat),
    (∀ u', u' ≠ w → b u' = b' u') → u ≠ w → writeAll b ws xs u = writeAll b' ws xs u
  | b, b', [], _, _, u, h, hu => by simp [writeAll, h u hu]
  | b, b', _ :: _, [], _, u, h, hu => by simp [writeAll, h u hu]
  | b, b', v :: vs, y :: ys, w, u, h, hu => by
    simp only [writeAll]
    refine writeAll_congr _ _ vs ys w u (fun u' hu' => ?_) hu
    simp only [update]; split <;> simp_all

theorem writeAll_update_comm (b : Assign) (ws : List Nat) (xs : List Fp61) {w : Nat} (hw : w ∉ ws) (y : Fp61) :
    writeAll (update b w y) ws xs = update (writeAll b ws xs) w y := by
  funext u
  by_cases hu : u = w
  · subst hu; rw [writeAll_not_mem _ ws xs _ hw]; simp [update]
  · rw [writeAll_congr (update b w y) b ws xs w u (fun u' hu' => by simp [update, hu']) hu]
    simp [update, hu]

/-- Writing values on distinct wires `< n`: the pairing is the cleared cotangent against the old
tangent, plus the written values against the cotangent. -/
theorem pair_writeAll : ∀ (n : Nat) (a t : Assign) (ws : List Nat) (xs : List Fp61),
    ws.Nodup → xs.length = ws.length → (∀ w ∈ ws, w < n) →
    pair n a (writeAll t ws xs) =
      Fp61.add (pair n (writeAll a ws (ws.map fun _ => Fp61.zero)) t)
        (lsum (List.zipWith (fun w x => Fp61.mul (a w) x) ws xs))
  | n, a, t, [], xs, _, _, _ => by simp [writeAll, lsum]
  | n, a, t, w :: ws, [], _, h, _ => by simp at h
  | n, a, t, w :: ws, x :: xs, hnd, hl, hlt => by
    rw [List.nodup_cons] at hnd
    have hl' : xs.length = ws.length := by simpa using hl
    have hw := hlt w (List.mem_cons_self ..)
    simp only [writeAll, List.map_cons, List.zipWith_cons_cons, lsum, List.foldr_cons]
    rw [pair_writeAll n a (update t w x) ws xs hnd.2 hl' (fun u hu => hlt u (List.mem_cons_of_mem _ hu)),
      pair_update_right n _ t hw, writeAll_not_mem a ws _ w hnd.1,
      writeAll_update_comm a ws _ hnd.1]
    simp only [lsum, fadd_assoc]

/-! ## Monomials stay in range -/

def QTerm.idxLt (m : Nat) : QTerm → Prop
  | .const _ => True
  | .lin _ a => a < m
  | .bil _ a b => a < m ∧ b < m

theorem terms_bounds (op : Op) (pl : List Fp61) (hnl : op.lookupLen? = none) :
    ∀ pt ∈ op.terms pl, pt.1 < op.arity.2 ∧ pt.2.idxLt op.arity.1 := by
  intro pt hpt
  cases op with
  | lookup len off => simp [Op.lookupLen?] at hnl
  | const c => simp [Op.terms] at hpt; subst hpt; simp [Op.arity, QTerm.idxLt]
  | add => simp [Op.terms] at hpt; rcases hpt with rfl | rfl <;> simp [Op.arity, QTerm.idxLt]
  | scale c => simp [Op.terms] at hpt; subst hpt; simp [Op.arity, QTerm.idxLt]
  | mul => simp [Op.terms] at hpt; subst hpt; simp [Op.arity, QTerm.idxLt]
  | gateIndex => simp [Op.terms] at hpt; subst hpt; simp [Op.arity, QTerm.idxLt]
  | matVec r c o =>
    simp only [Op.terms, List.mem_flatMap, List.mem_range] at hpt
    obtain ⟨i, hi, j, hj, hm⟩ := hpt
    split at hm
    · simp at hm
    · simp at hm; subst hm; simp [Op.arity, QTerm.idxLt, hi, hj]
  | varMatVec r c t =>
    simp only [Op.terms, List.mem_flatMap, List.mem_range, List.mem_map] at hpt
    obtain ⟨i, hi, j, hj, hm⟩ := hpt
    have h1 := idx_lt hi hj
    cases t <;> simp at hm <;> subst hm <;> simp [Op.arity, QTerm.idxLt] <;> omega
  | outer r c =>
    simp only [Op.terms, List.mem_flatMap, List.mem_range, List.mem_map] at hpt
    obtain ⟨i, hi, j, hj, hm⟩ := hpt
    subst hm
    simp [Op.arity, QTerm.idxLt, idx_lt hi hj]; omega
  | rankOneUpdate d alpha =>
    simp only [Op.terms, List.mem_flatMap, List.mem_range] at hpt
    obtain ⟨i, hi, j, hj, hm⟩ := hpt
    have h1 := idx_lt hi hj
    simp only [List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · simp at hm; subst hm; simp [Op.arity, QTerm.idxLt]; omega
    · simp at hm; subst hm; simp [Op.arity, QTerm.idxLt]; omega

/-! ## One edge -/

theorem getD_map_of_lt {l : List Nat} {f : Nat → Fp61} {i : Nat} (h : i < l.length) :
    (l.map f).getD i Fp61.zero = f (l.getD i 0) := by
  simp [List.getD, h]

/-- One monomial: its push-back pairs with the old tangent as the cotangent times its
derivative. -/
theorem pair_pushTerm (n : Nat) (srcs : List Nat) (vs : List Fp61) (g : Fp61) (a t : Assign) (q : QTerm)
    (hq : q.idxLt srcs.length) (hs : ∀ w ∈ srcs, w < n) :
    pair n (pushTerm srcs vs g a q) t = Fp61.add (pair n a t) (Fp61.mul g (q.tan vs (srcs.map t))) := by
  have hmem : ∀ i, i < srcs.length → srcs.getD i 0 < n := fun i hi => by
    rw [getD_of_lt _ _ hi]; exact hs _ (List.getElem_mem hi)
  cases q with
  | const c => simp [pushTerm, QTerm.tan]
  | lin c i =>
    simp only [QTerm.idxLt] at hq
    simp only [pushTerm, QTerm.tan]
    rw [pair_addAt n a t (hmem i hq), getD_map_of_lt hq]
    simp only [fmul_left_comm, fmul_comm]
  | bil c i j =>
    simp only [QTerm.idxLt] at hq
    simp only [pushTerm, QTerm.tan]
    rw [pair_addAt n _ t (hmem j hq.2), pair_addAt n a t (hmem i hq.1), getD_map_of_lt hq.1,
      getD_map_of_lt hq.2, fadd_assoc, fmul_add, fmul_add]
    congr 1
    congr 1 <;> simp only [fmul_left_comm, fmul_comm]

theorem pair_pushTerms (n : Nat) (srcs : List Nat) (vs : List Fp61) (g : Nat → Fp61) (t : Assign)
    (hs : ∀ w ∈ srcs, w < n) :
    ∀ (a : Assign) (ts : List (Nat × QTerm)), (∀ pt ∈ ts, pt.2.idxLt srcs.length) →
    pair n (pushTerms srcs vs g a ts) t =
      Fp61.add (pair n a t) (lsum (ts.map fun pt => Fp61.mul (g pt.1) (pt.2.tan vs (srcs.map t))))
  | a, [], _ => by simp [pushTerms, lsum]
  | a, (k, q) :: ts, h => by
    simp only [pushTerms, List.map_cons, lsum, List.foldr_cons]
    rw [pair_pushTerms n srcs vs g t hs _ ts (fun pt hpt => h pt (List.mem_cons_of_mem _ hpt)),
      pair_pushTerm n srcs vs (g k) a t q (h (k, q) (List.mem_cons_self ..)) hs]
    simp only [lsum, fadd_assoc]

theorem rsum_portTan (m : Nat) (g : Nat → Fp61) (vs dts : List Fp61) :
    ∀ ts : List (Nat × QTerm), (∀ pt ∈ ts, pt.1 < m) →
    rsum m (fun k => Fp61.mul (g k) (portTan ts vs dts k)) =
      lsum (ts.map fun pt => Fp61.mul (g pt.1) (pt.2.tan vs dts))
  | [], _ => by simp [portTan, lsum]; exact rsum_eq_zero m _ (fun _ _ => rfl)
  | pt :: ts, h => by
    have hk := h pt (List.mem_cons_self ..)
    have : (fun k => Fp61.mul (g k) (portTan (pt :: ts) vs dts k)) =
        fun k => Fp61.add (Fp61.mul (g k) (portTan ts vs dts k))
          (if k = pt.1 then Fp61.mul (g pt.1) (pt.2.tan vs dts) else Fp61.zero) := by
      funext k
      simp only [portTan, List.foldr_cons]
      by_cases hkp : pt.1 = k
      · subst hkp; simp [fmul_add, fadd_comm]
      · simp [hkp, Ne.symm hkp]
    rw [this, rsum_ite m _ hk, rsum_portTan m g vs dts ts (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [List.map_cons, lsum, List.foldr_cons, fadd_comm]

theorem lsum_zipWith_range (ws : List Nat) (m : Nat) (hm : ws.length = m) (a : Assign) (h : Nat → Fp61) :
    lsum (List.zipWith (fun w x => Fp61.mul (a w) x) ws ((List.range m).map h)) =
      rsum m (fun k => Fp61.mul (a (ws.getD k 0)) (h k)) := by
  rw [rsum_eq_lsum]
  congr 1
  apply List.ext_getElem
  · simp [hm]
  · intro k h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [getD_of_lt _ _ (by simp at h1; omega)]

/-- **One edge.** The tangent step and the reverse step are adjoint. -/
theorem pair_tanEdge (n : Nat) (ed : Edge) (v a t : Assign) (hnd : ed.tgts.Nodup)
    (hs : ∀ w ∈ ed.srcs, w < n) (ht : ∀ w ∈ ed.tgts, w < n)
    (hshape : ed.op.lookupLen? = none → ed.srcs.length = ed.op.arity.1 ∧ ed.tgts.length = ed.op.arity.2) :
    pair n a (tanEdge ed v t) = pair n (revEdge ed v a) t := by
  unfold tanEdge revEdge
  cases hc : ed.op.lookupLen? with
  | some len =>
    simp only
    rw [pair_writeAll n a t ed.tgts _ hnd (by simp) ht]
    have : lsum (List.zipWith (fun w x => Fp61.mul (a w) x) ed.tgts (ed.tgts.map fun _ => Fp61.zero)) =
        Fp61.zero := by
      generalize ed.tgts = ws
      induction ws with
      | nil => rfl
      | cons w ws ih => simp only [List.map_cons, List.zipWith_cons_cons, lsum, List.foldr_cons] at ih ⊢; rw [ih]; simp
    rw [this, fadd_zero]
  | none =>
    simp only
    obtain ⟨hsl, htl⟩ := hshape hc
    have hb := terms_bounds ed.op ed.pl hc
    rw [pair_writeAll n a t ed.tgts _ hnd (by simp) ht,
      pair_pushTerms n ed.srcs _ _ t hs _ _ (fun pt hpt => hsl ▸ (hb pt hpt).2),
      lsum_zipWith_range ed.tgts _ rfl a,
      rsum_portTan _ _ _ _ _ (fun pt hpt => htl ▸ (hb pt hpt).1)]

/-! ## Edge lists, and the transposed Jacobian -/

/-- What the adjoint identity needs of each edge: distinct targets, wires below `n`, and the
arity of its operation. `Hg.wf` gives the bounds and arities, `Hg.ordered` the distinct targets. -/
def EdgeShaped (n : Nat) (ed : Edge) : Prop :=
  ed.tgts.Nodup ∧ (∀ w ∈ ed.srcs, w < n) ∧ (∀ w ∈ ed.tgts, w < n) ∧
  (ed.op.lookupLen? = none → ed.srcs.length = ed.op.arity.1 ∧ ed.tgts.length = ed.op.arity.2)

/-- **Reverse accumulation is the transpose of forward accumulation**, over any edge list. -/
theorem pair_jvp_eq_pair_rev (n : Nat) (v : Assign) :
    ∀ (es : List Edge) (a t : Assign), (∀ ed ∈ es, EdgeShaped n ed) →
    pair n a (jvpEdges es v t) = pair n (revEdges es v a) t
  | [], _, _, _ => rfl
  | ed :: es, a, t, h => by
    obtain ⟨hnd, hs, ht, hsh⟩ := h ed (List.mem_cons_self ..)
    simp only [jvpEdges, revEdges]
    rw [pair_jvp_eq_pair_rev n v es a _ (fun e he => h e (List.mem_cons_of_mem _ he)),
      pair_tanEdge n ed v _ t hnd hs ht hsh]

/-- `q` scattered onto the output wires (repeated outputs accumulate). -/
def scatter (outs : List Nat) (q : List Fp61) : Assign :=
  (outs.zip q).foldl (fun a wq => addAt a wq.1 wq.2) fun _ => Fp61.zero

theorem pair_scatter_aux (n : Nat) (t : Assign) :
    ∀ (wqs : List (Nat × Fp61)) (a : Assign), (∀ wq ∈ wqs, wq.1 < n) →
    pair n (wqs.foldl (fun a wq => addAt a wq.1 wq.2) a) t =
      Fp61.add (pair n a t) (lsum (wqs.map fun wq => Fp61.mul wq.2 (t wq.1)))
  | [], a, _ => by simp [lsum]
  | wq :: wqs, a, h => by
    simp only [List.foldl_cons, List.map_cons, lsum, List.foldr_cons]
    rw [pair_scatter_aux n t wqs _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      pair_addAt n a t (h wq (List.mem_cons_self ..))]
    simp only [lsum, fadd_assoc]

theorem pair_zero_left (n : Nat) (t : Assign) : pair n (fun _ => Fp61.zero) t = Fp61.zero :=
  rsum_eq_zero n _ (fun _ _ => by simp)

theorem pair_zero_right (n : Nat) (a : Assign) : pair n a (fun _ => Fp61.zero) = Fp61.zero :=
  rsum_eq_zero n _ (fun _ _ => by simp)

/-- `dx` with the entries of `Index` inputs (and of input ids past the sort list) set to `0`:
Rust `jvp` seeds a nonzero initial tangent only on `Field` inputs (`Lookup` targets also receive
zero tangent, while `GateIndex` propagates its `Field` gate's tangent onto its `Index` target
until cut by a `Lookup`). -/
def fieldMask (net : Net) (dx : List Fp61) : List Fp61 :=
  List.zipWith (fun w x => if net.wires.getD w .index = .field then x else Fp61.zero) net.inputs dx

/-- **The reverse pass computes `Jᵀ q`.** For a netlist whose edges are shaped (`EdgeShaped`)
and whose inputs are distinct wires `< nw`, at any primal assignment `v`, any output cotangent
`q` and any input direction `dx`: `Σ_k q_k (J dx)[out_k] = Σ_i (Jᵀ q)[in_i] dx_i`, where `J dx`
is the forward tangent from `dx` on the inputs and `Jᵀ q` the reverse cotangent from `q`
scattered on the outputs (the `zip` pairs `q` with the outputs entry by entry; a `q` of another
length pairs the common prefix). The identity
needs no order on the edges. That `J` is the Jacobian of the evaluated function, i.e. that
`jvpEdges` at an evaluation of an ordered netlist is its derivative, is not proved here. -/
theorem rev_is_transposed_jacobian (net : Net) (nw : Nat) (v : Assign) (q dx : List Fp61)
    (hdx : dx.length = net.inputs.length)
    (hin : net.inputs.Nodup) (hinlt : ∀ w ∈ net.inputs, w < nw) (houtlt : ∀ w ∈ net.outputs, w < nw)
    (hed : ∀ ed ∈ net.edges, EdgeShaped nw ed) :
    lsum ((net.outputs.zip q).map fun wq =>
        Fp61.mul wq.2 (jvpEdges net.edges v (writeAll (fun _ => Fp61.zero) net.inputs (fieldMask net dx)) wq.1)) =
      lsum (List.zipWith (fun w x => Fp61.mul (revEdges net.edges v (scatter net.outputs q) w) x)
        net.inputs (fieldMask net dx)) := by
  have hm : (fieldMask net dx).length = net.inputs.length := by simp [fieldMask, hdx]
  have h1 := pair_jvp_eq_pair_rev nw v net.edges (scatter net.outputs q)
    (writeAll (fun _ => Fp61.zero) net.inputs (fieldMask net dx)) hed
  have hzip : ∀ wq ∈ net.outputs.zip q, wq.1 < nw := fun wq hwq => houtlt _ (List.of_mem_zip hwq).1
  rw [pair_writeAll nw _ _ net.inputs _ hin hm hinlt, pair_zero_right, fzero_add] at h1
  rw [← h1, scatter, pair_scatter_aux nw _ _ _ hzip, pair_zero_left, fzero_add]

/-! ## `EdgeShaped` from `Hg.wf` + `Hg.ordered`, and duplicate-target counterexample -/

theorem mem_slice {α : Type} {xs : List α} {lo hi : Nat} {x : α} (h : x ∈ slice xs lo hi) :
    x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem sourceSortAt_withAt (o : Nat) (op : Op) (i : Nat) :
    (op.withAt o).sourceSortAt i = op.sourceSortAt i := by
  cases op <;> rfl

theorem targetSort_withAt (o : Nat) (op : Op) :
    (op.withAt o).targetSort = op.targetSort := by
  cases op <;> rfl

/-- Sort and arity invariants checked by `Hg.wf` on every non-`Lookup` edge. -/
def EdgeSortOk (wires : List WSort) (ed : Edge) : Prop :=
  ed.op.lookupLen? = none →
    ed.srcs.length = ed.op.arity.1 ∧
    ed.tgts.length = ed.op.arity.2 ∧
    (∀ i < ed.srcs.length, wires.getD (ed.srcs.getD i 0) .index = ed.op.sourceSortAt i) ∧
    (∀ w ∈ ed.tgts, wires.getD w .index = ed.op.targetSort)

/-- `Hg.wf` establishes wire bounds `< g.wires.length`, exact port arities, and port sorts on
every edge of `g`, as well as boundary bounds on `inputs` and `outputs`. -/
theorem wf_edge_bounds_and_arity {g : Hg} (hwf : g.wf = true) :
    (∀ w ∈ g.inputs, w < g.wires.length) ∧
    (∀ w ∈ g.outputs, w < g.wires.length) ∧
    ∀ ed ∈ g.edgeList,
      (∀ w ∈ ed.srcs, w < g.wires.length) ∧
      (∀ w ∈ ed.tgts, w < g.wires.length) ∧
      ed.srcs.length = ed.op.arity.1 ∧
      ed.tgts.length = ed.op.arity.2 ∧
      EdgeSortOk g.wires ed := by
  have hwfA : g.wfArr = true := by rwa [← Hg.wf_eq_arr]
  unfold Hg.wfArr at hwfA
  simp only [Bool.and_eq_true, and_assoc] at hwfA
  obtain ⟨_, _, hCsrS, hCsrT, _, _, _, hIO, hEdges⟩ := hwfA
  unfold Hg.csrOkArr at hCsrS hCsrT
  simp only [Bool.and_eq_true, and_assoc, List.all_eq_true, decide_eq_true_eq] at hCsrS hCsrT hIO
  obtain ⟨_, _, _, _, hSW⟩ := hCsrS
  obtain ⟨_, _, _, _, hTW⟩ := hCsrT
  refine ⟨fun w hw => hIO w (List.mem_append_left _ hw),
    fun w hw => hIO w (List.mem_append_right _ hw), ?_⟩
  intro ed hed
  obtain ⟨e, he, hedEq⟩ := List.mem_iff_getElem.mp hed
  have heLen : e < g.ops.length := by simpa [Hg.edgeList] using he
  have hedShape : ed = ⟨g.ops[e], g.payload g.ops[e], g.srcs e, g.tgts e⟩ := by
    rw [← hedEq]
    simp [Hg.edgeList]
  subst hedShape
  have hSrcLt : ∀ w ∈ g.srcs e, w < g.wires.length := fun w hw => hSW w (mem_slice hw)
  have hTgtLt : ∀ w ∈ g.tgts e, w < g.wires.length := fun w hw => hTW w (mem_slice hw)
  have hE := List.all_eq_true.mp hEdges e (List.mem_range.mpr heLen)
  simp only [Array.getD_eq_getD_getElem?, Array.toList_extract, List.extract_eq_take_drop,
    List.getElem?_toArray, List.getElem?_eq_getElem heLen, Option.getD_some,
    Bool.and_eq_true, and_assoc, beq_iff_eq, List.all_eq_true] at hE
  have hSS : List.take (g.sOffsets[e + 1]?.getD 0 - g.sOffsets[e]?.getD 0)
      (List.drop (g.sOffsets[e]?.getD 0) g.sWires) = g.srcs e := by
    simp [Hg.srcs, slice, List.getD_eq_getElem?_getD]
  have hTS : List.take (g.tOffsets[e + 1]?.getD 0 - g.tOffsets[e]?.getD 0)
      (List.drop (g.tOffsets[e]?.getD 0) g.tWires) = g.tgts e := by
    simp [Hg.tgts, slice, List.getD_eq_getElem?_getD]
  rw [hSS, hTS] at hE
  obtain ⟨_, hSL, hTL, _, hSSort, hTSort⟩ := hE
  refine ⟨hSrcLt, hTgtLt, hSL, hTL, fun _ => ⟨hSL, hTL, ?_, ?_⟩⟩
  · intro i hi
    have hwMem : (g.srcs e)[i] ∈ g.srcs e := List.getElem_mem hi
    have hwLt : (g.srcs e)[i] < g.wires.length := hSrcLt _ hwMem
    have hZipMem : ((g.srcs e)[i], i) ∈ (g.srcs e).zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi], by simp⟩
    have hS := hSSort _ hZipMem
    rw [getD_of_lt _ _ hi]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwLt] using hS
  · intro w hw
    have hwLt : w < g.wires.length := hTgtLt w hw
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwLt] using hTSort w hw

theorem orderedFrom_tgts_nodup : ∀ (es : List Edge) (d : List Nat),
    orderedFrom es d = true → ∀ ed ∈ es, ed.tgts.Nodup
  | [], _, _, _, h => by cases h
  | e :: es, d, ho, ed, hed => by
    simp only [orderedFrom, Bool.and_eq_true, decide_eq_true_eq] at ho
    rcases List.mem_cons.mp hed with rfl | hed
    · exact ho.1.2
    · exact orderedFrom_tgts_nodup es _ ho.2 ed hed

/-- `Hg.ordered` forces every edge's target port list to be duplicate-free. -/
theorem ordered_edge_tgts_nodup {g : Hg} (hord : g.ordered = true) :
    ∀ ed ∈ g.edgeList, ed.tgts.Nodup := by
  unfold Hg.ordered at hord
  simp only [Bool.and_eq_true] at hord
  exact orderedFrom_tgts_nodup g.edgeList g.inputs hord.1.2

/-- **`Hg.wf` + `Hg.ordered` implies `EdgeShaped`.** `Hg.wf` gives wire bounds and port arities;
`Hg.ordered` gives duplicate-free target ports. -/
theorem edgeShaped_of_wf_ordered {g : Hg} (hwf : g.wf = true) (hord : g.ordered = true) :
    ∀ ed ∈ g.edgeList, EdgeShaped g.wires.length ed := by
  obtain ⟨_, _, hBnd⟩ := wf_edge_bounds_and_arity hwf
  have hNd := ordered_edge_tgts_nodup hord
  intro ed hed
  obtain ⟨hs, ht, hsl, htl, _⟩ := hBnd ed hed
  exact ⟨hNd ed hed, hs, ht, fun _ => ⟨hsl, htl⟩⟩

theorem toHg_edge_correspondence {net : Net} {e : Nat} (he : e < net.edges.length) :
    net.toHg.srcs e = net.edges[e].srcs ∧ net.toHg.tgts e = net.edges[e].tgts := by
  have hle : e ≤ net.edges.length := Nat.le_of_lt he
  have hle1 : e + 1 ≤ net.edges.length := he
  simp only [Hg.srcs, Hg.tgts, Net.toHg]
  rw [prefixOffsets_getD (net.edges.map (fun x => x.srcs.length)) 0 e (by simpa using hle),
    prefixOffsets_getD (net.edges.map (fun x => x.srcs.length)) 0 (e + 1) (by simpa using hle1),
    prefixOffsets_getD (net.edges.map (fun x => x.tgts.length)) 0 e (by simpa using hle),
    prefixOffsets_getD (net.edges.map (fun x => x.tgts.length)) 0 (e + 1) (by simpa using hle1)]
  have hS := slice_flatten (net.edges.map (·.srcs)) e (by simpa using he)
  have hT := slice_flatten (net.edges.map (·.tgts)) e (by simpa using he)
  simp only [List.map_map, Function.comp_def, List.getElem_map] at hS hT
  simpa only [Nat.zero_add] using And.intro hS hT

/-- `Net` corollary: if `net.toHg.wf = true`, every edge in `net.edges` has in-range wires,
exact port arities, and valid port sorts. -/
theorem wf_net_edge_bounds_and_arity {net : Net} (hwf : net.toHg.wf = true) :
    (∀ w ∈ net.inputs, w < net.wires.length) ∧
    (∀ w ∈ net.outputs, w < net.wires.length) ∧
    ∀ ed ∈ net.edges,
      (∀ w ∈ ed.srcs, w < net.wires.length) ∧
      (∀ w ∈ ed.tgts, w < net.wires.length) ∧
      ed.srcs.length = ed.op.arity.1 ∧
      ed.tgts.length = ed.op.arity.2 ∧
      EdgeSortOk net.wires ed := by
  obtain ⟨hin, hout, hBnd⟩ := wf_edge_bounds_and_arity hwf
  refine ⟨hin, hout, ?_⟩
  intro ed hed
  obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hed
  have heOps : e < net.toHg.ops.length := by simp [Net.toHg, placeEdges_length, he]
  have heList : e < net.toHg.edgeList.length := by simp [Hg.edgeList, heOps]
  have hMem : net.toHg.edgeList[e] ∈ net.toHg.edgeList := List.getElem_mem heList
  have hEd : net.toHg.edgeList[e] =
      ⟨net.toHg.ops[e], net.toHg.payload net.toHg.ops[e], net.toHg.srcs e, net.toHg.tgts e⟩ := by
    simp [Hg.edgeList]
  have hOp : net.toHg.ops[e] =
      net.edges[e].op.withAt (((net.edges.map (fun x => x.pl.length)).take e).sum) := by
    simp only [Net.toHg, List.getElem_map, placeEdges_getElem net.edges 0 e he, Nat.zero_add]
  obtain ⟨hS, hT⟩ := toHg_edge_correspondence he
  have hB := hBnd _ hMem
  rw [hEd, hS, hT, hOp, Op.arity_withAt] at hB
  obtain ⟨hs, ht, hsl, htl, hsort⟩ := hB
  refine ⟨hs, ht, hsl, htl, fun hnl => ?_⟩
  have hnl' : (net.edges[e].op.withAt (((net.edges.map (fun x => x.pl.length)).take e).sum)).lookupLen? = none := by
    rwa [lookupLen_withAt]
  obtain ⟨_, _, hss, hts⟩ := hsort hnl'
  refine ⟨hsl, htl, fun i hi => ?_, fun w hw => ?_⟩
  · simpa [Net.toHg, sourceSortAt_withAt] using hss i hi
  · simpa [Net.toHg, targetSort_withAt] using hts w hw

/-- **`net.toHg.wf` + `net.ordered` implies `EdgeShaped` on `net.edges`.** -/
theorem edgeShaped_of_net_wf_ordered {net : Net} (hwf : net.toHg.wf = true)
    (hord : net.ordered = true) : ∀ ed ∈ net.edges, EdgeShaped net.wires.length ed := by
  obtain ⟨_, _, hBnd⟩ := wf_net_edge_bounds_and_arity hwf
  unfold Net.ordered at hord
  simp only [Bool.and_eq_true] at hord
  have hNd := orderedFrom_tgts_nodup net.edges net.inputs hord.1.2
  intro ed hed
  obtain ⟨hs, ht, hsl, htl, _⟩ := hBnd ed hed
  exact ⟨hNd ed hed, hs, ht, fun _ => ⟨hsl, htl⟩⟩

/-- An `Outer 1 2` hyperedge (`arity = (3, 2)`) whose two target ports alias wire `3`. -/
def dupTargetEdge : Edge := ⟨.outer 1 2, [], [0, 1, 2], [3, 3]⟩

/-- A structurally valid (`Hg.wf = true`, Rust `OpenHypergraph::validate` passes) hypergraph
containing `dupTargetEdge`. -/
def dupTargetHg : Hg where
  wires := [.field, .field, .field, .field]
  ops := [.outer 1 2]
  sOffsets := [0, 3]
  sWires := [0, 1, 2]
  tOffsets := [0, 2]
  tWires := [3, 3]
  inputs := [0, 1, 2]
  outputs := [3]
  params := []

/-- `Hg.wf` alone allows an edge to list the same target wire twice (`dupTargetHg.wf = true`),
violating `ed.tgts.Nodup`, `EdgeShaped`, and `Hg.ordered`. -/
theorem wf_alone_allows_duplicate_targets :
    dupTargetHg.wf = true ∧
    dupTargetHg.ordered = false ∧
    dupTargetEdge ∈ dupTargetHg.edgeList ∧
    ¬ dupTargetEdge.tgts.Nodup ∧
    ¬ EdgeShaped dupTargetHg.wires.length dupTargetEdge := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro h
  exact absurd h.1 (by decide)

/-- When an edge has duplicate target ports (`tgts = [3, 3]`), `tanEdge` overwrites wire `3` with
the last port's tangent while `revEdge` pushes `a 3` back through *both* ports, breaking
`pair_tanEdge` and `pair_jvp_eq_pair_rev`. -/
theorem duplicate_target_port_breaks_naive_rev :
    let v : Assign := fun _ => Fp61.one
    let t : Assign := fun w => if w = 0 then Fp61.one else Fp61.zero
    let a : Assign := fun w => if w = 3 then Fp61.one else Fp61.zero
    pair dupTargetHg.wires.length a (tanEdge dupTargetEdge v t) ≠
      pair dupTargetHg.wires.length (revEdge dupTargetEdge v a) t ∧
    pair dupTargetHg.wires.length a (jvpEdges dupTargetHg.edgeList v t) ≠
      pair dupTargetHg.wires.length (revEdges dupTargetHg.edgeList v a) t := by
  decide

/-! ## `Index` wires, `GateIndex`, and boundary cotangents -/

/-- Input cotangents matching `(toOptic net).rev`: `revEdges` on `Field` inputs and `0` on
`Index` inputs (or out-of-range wire ids). -/
def revInputCotangents (net : Net) (v : Assign) (q : List Fp61) : List Fp61 :=
  net.inputs.map fun w =>
    if net.wires.getD w .index = .field then revEdges net.edges v (scatter net.outputs q) w
    else Fp61.zero

@[simp] theorem revInputCotangents_length (net : Net) (v : Assign) (q : List Fp61) :
    (revInputCotangents net v q).length = net.inputs.length := by
  simp [revInputCotangents]

/-- Every input position whose wire has sort `.index` receives zero cotangent in
`revInputCotangents`. -/
theorem index_wire_cotangent_zero (net : Net) (v : Assign) (q : List Fp61) {i : Nat}
    (hi : i < net.inputs.length) (hidx : net.wires.getD net.inputs[i] .index = .index) :
    (revInputCotangents net v q)[i]'(by rw [revInputCotangents_length]; exact hi) = Fp61.zero := by
  simp only [revInputCotangents, List.getElem_map]
  rw [hidx]
  rfl

/-- **`revInputCotangents` computes `Jᵀ q` against unmasked `dx`.** Pairing `revInputCotangents`
directly with any `dx` equals `<q, jvpEdges(fieldMask net dx)>`, matching `OpticSound.toOptic_vjp`
without needing `fieldMask` on the right-hand side. -/
theorem revInputCotangents_is_transposed_jacobian (net : Net) (nw : Nat) (v : Assign)
    (q dx : List Fp61) (hdx : dx.length = net.inputs.length)
    (hin : net.inputs.Nodup) (hinlt : ∀ w ∈ net.inputs, w < nw) (houtlt : ∀ w ∈ net.outputs, w < nw)
    (hed : ∀ ed ∈ net.edges, EdgeShaped nw ed) :
    lsum ((net.outputs.zip q).map fun wq =>
        Fp61.mul wq.2 (jvpEdges net.edges v (writeAll (fun _ => Fp61.zero) net.inputs (fieldMask net dx)) wq.1)) =
      lsum (List.zipWith Fp61.mul (revInputCotangents net v q) dx) := by
  rw [rev_is_transposed_jacobian net nw v q dx hdx hin hinlt houtlt hed]
  unfold revInputCotangents fieldMask
  generalize revEdges net.edges v (scatter net.outputs q) = r
  clear hdx hin hinlt houtlt hed
  induction net.inputs generalizing dx with
  | nil => simp [lsum]
  | cons w ws ih =>
    cases dx with
    | nil => simp [lsum]
    | cons x xs =>
      simp only [List.map_cons, List.zipWith_cons_cons, lsum, List.foldr_cons]
      rw [← lsum, ← lsum, ih xs]
      split <;> simp

theorem addAt_zero (a : Assign) (w : Nat) : addAt a w Fp61.zero = a := by
  funext u
  by_cases h : u = w
  · subst h; simp [addAt, update]
  · simp [addAt, update, h]

theorem addAt_ne (a : Assign) {w u : Nat} (x : Fp61) (hne : u ≠ w) : addAt a w x u = a u := by
  simp [addAt, update, hne]

theorem pushTerm_zero (srcs : List Nat) (vs : List Fp61) (a : Assign) (q : QTerm) :
    pushTerm srcs vs Fp61.zero a q = a := by
  cases q with
  | const _ => rfl
  | lin c i => simp [pushTerm, addAt_zero]
  | bil c i j => simp [pushTerm, addAt_zero]

theorem pushTerm_keep_of_src_ne (srcs : List Nat) (vs : List Fp61) (g : Fp61) (a : Assign)
    (q : QTerm) (hq : q.idxLt srcs.length) {w : Nat}
    (hne : ∀ i < srcs.length, srcs.getD i 0 ≠ w) :
    pushTerm srcs vs g a q w = a w := by
  cases q with
  | const _ => rfl
  | lin c i =>
    simp only [QTerm.idxLt] at hq
    exact addAt_ne a _ (hne i hq).symm
  | bil c i j =>
    simp only [QTerm.idxLt] at hq
    simp only [pushTerm]
    rw [addAt_ne _ _ (hne j hq.2).symm, addAt_ne _ _ (hne i hq.1).symm]

theorem pushTerms_keep_of_src_ne (srcs : List Nat) (vs : List Fp61) (g : Nat → Fp61)
    {w : Nat} (hne : ∀ i < srcs.length, srcs.getD i 0 ≠ w) :
    ∀ (a : Assign) (ts : List (Nat × QTerm)), (∀ pt ∈ ts, pt.2.idxLt srcs.length) →
    pushTerms srcs vs g a ts w = a w
  | a, [], _ => rfl
  | a, pt :: ts, hb => by
    simp only [pushTerms]
    rw [pushTerms_keep_of_src_ne srcs vs g hne _ ts (fun q hq => hb q (List.mem_cons_of_mem _ hq)),
      pushTerm_keep_of_src_ne srcs vs (g pt.1) a pt.2 (hb pt (List.mem_cons_self ..)) hne]

theorem writeAll_zeros_eq_zero_of_eq_zero : ∀ (a : Assign) (ws : List Nat) (w : Nat),
    a w = Fp61.zero → writeAll a ws (ws.map fun _ => Fp61.zero) w = Fp61.zero
  | a, [], w, hw => hw
  | a, u :: ws, w, hw => by
    simp only [List.map_cons, writeAll]
    refine writeAll_zeros_eq_zero_of_eq_zero _ ws w ?_
    by_cases h : w = u
    · subst h; simp [update]
    · simp [update, h, hw]

theorem sourceSortAt_field_of_ne_gateIndex {op : Op} (hnl : op.lookupLen? = none)
    (hng : op ≠ .gateIndex) (i : Nat) : op.sourceSortAt i = .field := by
  cases op with
  | lookup _ _ => simp [Op.lookupLen?] at hnl
  | gateIndex => exact absurd rfl hng
  | _ => rfl

theorem revEdge_preserves_index_zero (wires : List WSort) (ed : Edge) (v a : Assign)
    (hsort : EdgeSortOk wires ed)
    (ha : ∀ u, wires.getD u .index = .index → a u = Fp61.zero) :
    ∀ w, wires.getD w .index = .index → revEdge ed v a w = Fp61.zero := by
  intro w hw
  unfold revEdge
  have ha0 : ∀ u, wires.getD u .index = .index →
      writeAll a ed.tgts (ed.tgts.map fun _ => Fp61.zero) u = Fp61.zero :=
    fun u hu => writeAll_zeros_eq_zero_of_eq_zero a ed.tgts u (ha u hu)
  cases hlk : ed.op.lookupLen? with
  | some _ => exact ha0 w hw
  | none =>
    simp only
    obtain ⟨hsl, htl, hss, hts⟩ := hsort hlk
    by_cases hg : ed.op = .gateIndex
    · have ht0Lt : 0 < ed.tgts.length := by rw [hg] at htl; simp [Op.arity] at htl; omega
      have ht0Mem : ed.tgts.getD 0 0 ∈ ed.tgts := by
        rw [getD_of_lt _ _ ht0Lt]; exact List.getElem_mem ht0Lt
      have ht0Idx : wires.getD (ed.tgts.getD 0 0) .index = .index := by
        have h := hts _ ht0Mem
        rwa [hg, Op.targetSort] at h
      have hg0 : a (ed.tgts.getD 0 0) = Fp61.zero := ha _ ht0Idx
      simp only [hg, Op.terms, pushTerms, hg0, pushTerm_zero]
      exact ha0 w hw
    · have hne : ∀ i < ed.srcs.length, ed.srcs.getD i 0 ≠ w := by
        intro i hi heq
        have h1 := hss i hi
        rw [heq, hw, sourceSortAt_field_of_ne_gateIndex hlk hg i] at h1
        cases h1
      rw [pushTerms_keep_of_src_ne ed.srcs (ed.srcs.map v) _ hne _ _
        (fun pt hpt => hsl ▸ (terms_bounds ed.op ed.pl hlk pt hpt).2)]
      exact ha0 w hw

theorem revEdges_preserves_index_zero (wires : List WSort) (v : Assign) :
    ∀ (es : List Edge) (a : Assign),
      (∀ ed ∈ es, EdgeSortOk wires ed) →
      (∀ u, wires.getD u .index = .index → a u = Fp61.zero) →
      ∀ w, wires.getD w .index = .index → revEdges es v a w = Fp61.zero
  | [], a, _, ha, w, hw => ha w hw
  | ed :: es, a, hsort, ha, w, hw => by
    simp only [revEdges]
    exact revEdge_preserves_index_zero wires ed v (revEdges es v a)
      (hsort ed (List.mem_cons_self ..))
      (revEdges_preserves_index_zero wires v es a
        (fun e he => hsort e (List.mem_cons_of_mem _ he)) ha)
      w hw

theorem scatter_eq_zero_of_not_mem (outs : List Nat) (q : List Fp61) {w : Nat}
    (hw : w ∉ outs) : scatter outs q w = Fp61.zero := by
  unfold scatter
  have haux : ∀ (wqs : List (Nat × Fp61)) (a : Assign),
      (∀ wq ∈ wqs, wq.1 ≠ w) →
      (wqs.foldl (fun a wq => addAt a wq.1 wq.2) a) w = a w := by
    intro wqs
    induction wqs with
    | nil => intros; rfl
    | cons wq rest ih =>
      intro a hne
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx)),
        addAt_ne a wq.2 (hne wq (List.mem_cons_self ..)).symm]
  exact haux (outs.zip q) (fun _ => Fp61.zero) fun wq hwq heq =>
    hw (heq ▸ (List.of_mem_zip hwq).1)

/-- **Unmasked `revEdges` is already `0` on `Index` wires when no `Index` wire is an output.**
In any well-sorted netlist (`EdgeSortOk`, implied by `net.toHg.wf = true`) whose outputs carry
non-`.index` sorts (so `Lookup` cuts every `Index` wire and any `GateIndex` feeds only `Lookup`s
or internal `GateIndex`es rather than `net.outputs`), raw `revEdges` itself assigns `0` to every
`Index` wire (including every `Index` input). -/
theorem revEdges_index_zero_without_gateIndex (net : Net) (v : Assign) (q : List Fp61)
    (hsort : ∀ ed ∈ net.edges, EdgeSortOk net.wires ed)
    (hout : ∀ u ∈ net.outputs, net.wires.getD u .index ≠ .index)
    {w : Nat} (hw : net.wires.getD w .index = .index) :
    revEdges net.edges v (scatter net.outputs q) w = Fp61.zero := by
  refine revEdges_preserves_index_zero net.wires v net.edges (scatter net.outputs q) hsort ?_ w hw
  intro u hu
  exact scatter_eq_zero_of_not_mem net.outputs q fun hmem => hout u hmem hu

/-- When a `GateIndex` edge's `Index` target IS exposed directly on `outputs`, `jvpEdges`
propagates `dx_act * v_idx` onto that `Index` output wire, and raw `revEdges` pushes a nonzero
cotangent `q * v_act` onto the `Index` source wire; `fieldMask` and `revInputCotangents` zero out
the `Index` boundary so `<q, jvpEdges(fieldMask dx)> = <revInputCotangents, dx>` still holds. -/
theorem gateIndex_propagates_tangent_and_cotangent :
    let net : Net := ⟨[.field, .index, .index], [⟨.gateIndex, [], [0, 1], [2]⟩], [0, 1], [2]⟩
    let v : Assign := fun w =>
      if w = 0 then Fp61.ofNat 2 else if w = 1 then Fp61.ofNat 5 else Fp61.ofNat 10
    let dx : List Fp61 := [Fp61.ofNat 3, Fp61.ofNat 7]
    let q : List Fp61 := [Fp61.ofNat 4]
    let jvpOut := jvpEdges net.edges v (writeAll (fun _ => Fp61.zero) net.inputs (fieldMask net dx)) 2
    let rawRev := revEdges net.edges v (scatter net.outputs q)
    net.toHg.wf = true ∧
    net.ordered = true ∧
    net.wires.getD 2 .field = .index ∧
    jvpOut = Fp61.ofNat 15 ∧ jvpOut ≠ Fp61.zero ∧
    rawRev 0 = Fp61.ofNat 20 ∧
    rawRev 1 = Fp61.ofNat 8 ∧ rawRev 1 ≠ Fp61.zero ∧
    revInputCotangents net v q = [Fp61.ofNat 20, Fp61.zero] := by
  decide

/-! ## Falsifiers -/

/-- `z = x y` at `x = 2, y = 3`: the cotangent of `z` sends `y` to `x` and `x` to `y`, and
clears `z`. A reverse step that sent each source its own value would give `(2, 3)`. -/
example :
    let ed : Edge := ⟨.mul, [], [0, 1], [2]⟩
    let v : Assign := fun w => if w = 0 then Fp61.ofNat 2 else if w = 1 then Fp61.ofNat 3 else Fp61.ofNat 6
    let r := revEdges [ed] v (scatter [2] [Fp61.one])
    r 0 = Fp61.ofNat 3 ∧ r 1 = Fp61.ofNat 2 ∧ r 2 = Fp61.zero := by decide

/-- The forward tangent of the same product along `dx = (1, 0)` is `y = 3`. -/
example :
    let ed : Edge := ⟨.mul, [], [0, 1], [2]⟩
    let v : Assign := fun w => if w = 0 then Fp61.ofNat 2 else if w = 1 then Fp61.ofNat 3 else Fp61.ofNat 6
    jvpEdges [ed] v (writeAll (fun _ => Fp61.zero) [0, 1] [Fp61.one, Fp61.zero]) 2 = Fp61.ofNat 3 := by decide

/-- An `Index` input that is also an output has no tangent: the masked direction is `0` (an
unmasked `J` would be the identity there, where Rust's is `0`). -/
example : fieldMask ⟨[.index, .field], [], [0, 1], [0, 1]⟩ [Fp61.one, Fp61.one] = [Fp61.zero, Fp61.one] := by
  decide

end Dsig.Hypergraph
