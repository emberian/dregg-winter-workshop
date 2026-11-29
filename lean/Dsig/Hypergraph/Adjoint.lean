import Dsig.Hypergraph.Net
import Dsig.Hypergraph.Terms

/-! # `Dsig.Hypergraph.Adjoint`: reverse accumulation over hypergraph terms is `Jᵀ`

The forward derivative of a hypergraph and the reverse pass, both read off the monomials of each
edge (`Op.terms`, Rust `for_each_term`), and the theorem that the reverse pass computes the
transposed Jacobian.

* `jvpEdges es v t`: tangents edge by edge at primal values `v`; a target port's tangent is the
  product-rule derivative of its monomials (`lin c a ↦ c ṫ_a`, `bil c a b ↦ c (ṫ_a v_b + v_a ṫ_b)`),
  a lookup target's tangent is `0` (Rust `jvp`: `Index` wires carry no tangent).
* `revEdges es v a`: cotangents, last edge first; an edge reads the cotangents of its targets,
  clears them, and adds `c g` (linear) or `c v_b g`, `c v_a g` (bilinear) to its sources.
* `pair_jvp_eq_pair_rev`: `⟨a, jvp t⟩ = ⟨rev a, t⟩` on every wire `< n`, for every edge list
  whose edges are `EdgeShaped` (distinct targets, wires `< n`, the arity of their op).
* `rev_is_transposed_jacobian`: for a netlist with shaped edges, scatter `q` on the outputs and
  read the reverse pass on the inputs; that is `Jᵀ q`: `Σ_k q_k (J dx)_k = Σ_i (Jᵀ q)_i dx_i`
  for every `dx`. As in Rust, an `Index` input carries no tangent (`jvp`) and contributes no
  cotangent (`to_optic` sends it the zero wire): `dx` passes through `fieldMask`.

This is the semantics `to_optic` (Rust `optic_adjoint.rs`) has to realise as a hypergraph. Not
here: the `rev` hypergraph itself and the proof that evaluating it gives `revEdges` (the rest of
move M8).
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
Rust `jvp` writes a direction only on `Field` inputs. No operation targets an `Index` wire, so
this is every wire without a tangent. -/
def fieldMask (net : Net) (dx : List Fp61) : List Fp61 :=
  List.zipWith (fun w x => if net.wires.getD w .index = .field then x else Fp61.zero) net.inputs dx

/-- **The reverse pass computes `Jᵀ q`.** For a netlist whose edges are shaped (`EdgeShaped`)
and whose inputs are distinct wires `< nw`, at any primal assignment `v`, any output cotangent
`q` and any input direction `dx`: `Σ_k q_k (J dx)[out_k] = Σ_i (Jᵀ q)[in_i] dx_i`, where `J dx`
is the forward tangent from `dx` on the inputs and `Jᵀ q` the reverse cotangent from `q`
scattered on the outputs (the `zip` pairs `q` with the outputs entry by entry; a `q` of another
length pairs the common prefix). The identity
needs no order on the edges; that `J` is the Jacobian of the evaluated function is where order
enters: on an ordered netlist (`Net.ordered`, which the loader enforces) `jvpEdges` runs the
product rule along the evaluation order. -/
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

/-! ## Teeth -/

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
