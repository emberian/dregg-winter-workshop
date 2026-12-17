import Dsig.Curves.Edwards

/-!
# `Dsig.Curves.Ladder` — the double-scalar ladder `[s] E1 + [k] E2` as a field program

`ladder E Q bits` is the joint double-and-add (Straus–Shamir) that, for each bit pair `(s_i, k_i)`
from the most significant down, doubles the accumulator and adds one of the four table points
`E0 = O, E1, E2, E3 = E1 + E2` chosen by the pair. `stepOps` is one iteration as a program
(a doubling block, twelve selections, an addition block); `ladderOps` is the whole ladder.

`ladderOps_eval`: the program leaves `ladder E Q bits` in the accumulator registers, where the bit
pairs are read from the trace words the selections name. With `FieldProg.compile_sound` the
emitted circuit computes the ladder.
-/

namespace Dsig.Curves.Ladder

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg Dsig.Curves.Edwards

set_option autoImplicit false

/-! ## Specification -/

def identity : Pt := ⟨0, 1, 1, 0⟩

/-- Table entry for bit pair `(sb, kb)`. -/
def pick (E0 E1 E2 E3 : Pt) (sb kb : Bool) : Pt :=
  if kb then (if sb then E3 else E2) else (if sb then E1 else E0)

def ladder (E0 E1 E2 E3 : Pt) : Pt → List (Bool × Bool) → Pt
  | Q, [] => Q
  | Q, (sb, kb) :: bs => ladder E0 E1 E2 E3 (edAdd (edDbl Q) (pick E0 E1 E2 E3 sb kb)) bs

/-! ## Register views -/

def ptAt (vs : List F) (r : List Nat) : Pt :=
  ⟨vs.getD (r.getD 0 0) 0, vs.getD (r.getD 1 0) 0, vs.getD (r.getD 2 0) 0, vs.getD (r.getD 3 0) 0⟩

theorem getD_append_lt {vs t : List F} {i : Nat} (h : i < vs.length) : (vs ++ t).getD i 0 = vs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_len (vs t : List F) (i : Nat) : (vs ++ t).getD (vs.length + i) 0 = t.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem ptAt_append {vs t : List F} {r : List Nat} (h : ∀ x ∈ r, x < vs.length) (hr : r.length = 4) :
    ptAt (vs ++ t) r = ptAt vs r := by
  match r, hr with
  | [a, b, c, d], _ =>
    simp only [ptAt, List.getD_cons_zero, List.getD_cons_succ]
    rw [getD_append_lt (h a (by simp)), getD_append_lt (h b (by simp)), getD_append_lt (h c (by simp)),
      getD_append_lt (h d (by simp))]

theorem evalProg_prefix (w : Nat → BitVec 64) : ∀ (ops : List FOp) (vs : List F),
    ∃ t, evalProg w vs ops = vs ++ t ∧ t.length = ops.length
  | [], vs => ⟨[], by simp [evalProg]⟩
  | op :: ops, vs => by
    obtain ⟨t, ht, hl⟩ := evalProg_prefix w ops (vs ++ [evalOp w vs op])
    exact ⟨evalOp w vs op :: t, by simp [evalProg, ht], by simp [hl]⟩

theorem evalOp_append {w : Nat → BitVec 64} {vs t : List F} {op : FOp} (h : op.WF vs.length) :
    evalOp w (vs ++ t) op = evalOp w vs op := by
  cases op with
  | add i j => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | sub i j => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | mul i j => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | const c => rfl
  | sel s k i j => simp only [evalOp, getD_append_lt h.2.1, getD_append_lt h.2.2]

/-- Instructions that only read registers below `vs.length` evaluate independently. -/
theorem evalProg_local (w : Nat → BitVec 64) (vs : List F) : ∀ ops : List FOp,
    (∀ op ∈ ops, op.WF vs.length) → evalProg w vs ops = vs ++ ops.map (evalOp w vs)
  | [], _ => by simp [evalProg]
  | op :: ops, h => by
    simp only [evalProg, List.map_cons]
    have ih : ∀ (t : List F) (ops : List FOp), (∀ op ∈ ops, op.WF vs.length) →
        evalProg w (vs ++ t) ops = vs ++ t ++ ops.map (evalOp w vs) := by
      intro t ops
      induction ops generalizing t with
      | nil => intro _; simp [evalProg]
      | cons o os ihs =>
        intro hos
        simp only [evalProg, List.map_cons]
        rw [evalOp_append (hos o (by simp)), List.append_assoc, ihs (t ++ [evalOp w vs o])
          (fun o' ho' => hos o' (by simp [ho']))]
        simp
    rw [ih [evalOp w vs op] ops (fun o ho => h o (by simp [ho]))]
    simp

/-- Four selections `bit ? x_c : y_c`. -/
def selBlock (s k : Nat) (x y : List Nat) : List FOp :=
  (List.range 4).map fun c => .sel s k (x.getD c 0) (y.getD c 0)

theorem selBlock_eval {w : Nat → BitVec 64} {vs : List F} {s k : Nat} {x y : List Nat}
    (hk : k < 64) (hx : ∀ r ∈ x, r < vs.length) (hy : ∀ r ∈ y, r < vs.length)
    (hxl : x.length = 4) (hyl : y.length = 4) :
    evalProg w vs (selBlock s k x y) =
      vs ++ (if bitOf (w s) k then (ptAt vs x).toList else (ptAt vs y).toList) := by
  match x, hxl, y, hyl with
  | [x0, x1, x2, x3], _, [y0, y1, y2, y3], _ =>
    rw [evalProg_local]
    · by_cases hb : bitOf (w s) k <;>
        simp [selBlock, evalOp, hb, ptAt, Pt.toList, List.range_succ]
    · intro op hop
      simp only [selBlock, List.mem_map, List.mem_range] at hop
      obtain ⟨c, hc, rfl⟩ := hop
      refine ⟨hk, ?_, ?_⟩
      · rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
          exact hx _ (by simp)
      · rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
          exact hy _ (by simp)

theorem map_getD_eq_toList (vs : List F) (a b c d : Nat) :
    [a, b, c, d].map (fun i => vs.getD i 0) = (ptAt vs [a, b, c, d]).toList := rfl

theorem getD_drop (L : List F) (k i : Nat) : (L.drop k).getD i 0 = L.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- A doubling block on registers `q`, placed after `vs`. -/
theorem dblBlock_eval (w : Nat → BitVec 64) {vs : List F} {q : List Nat}
    (hq : ∀ r ∈ q, r < vs.length) (hql : q.length = 4) :
    ∃ t, evalProg w vs (relocate q vs.length dblProg) = vs ++ t ∧ t.length = 14 ∧
      ptAt (vs ++ t) [vs.length + 10, vs.length + 11, vs.length + 13, vs.length + 12] =
        edDbl (ptAt vs q) := by
  match q, hql with
  | [a, b, c, d], _ =>
    have e := evalProg_relocate w (ins := [a, b, c, d]) (vs := vs) hq dblProg [] (by simpa using dblProg_wf)
    simp only [List.append_nil] at e
    refine ⟨_, e, ?_, ?_⟩
    · simp [evalProg_length, dblProg]
    · have hv := dblProg_eval w (ptAt vs [a, b, c, d])
      simp only [ptAt, List.getD_cons_zero, List.getD_cons_succ, getD_append_len, getD_drop,
        map_getD_eq_toList] at hv ⊢
      simp only [List.length_cons, List.length_nil] at *
      rw [← hv]

/-- An addition block on registers `p ++ q`, placed after `vs`. -/
theorem addBlock_eval (w : Nat → BitVec 64) {vs : List F} {pq : List Nat}
    (hq : ∀ r ∈ pq, r < vs.length) (hql : pq.length = 8) :
    ∃ t, evalProg w vs (relocate pq vs.length addProg) = vs ++ t ∧ t.length = 19 ∧
      ptAt (vs ++ t) [vs.length + 15, vs.length + 16, vs.length + 18, vs.length + 17] =
        edAdd (ptAt vs (pq.take 4)) (ptAt vs (pq.drop 4)) := by
  match pq, hql with
  | [a, b, c, d, a', b', c', d'], _ =>
    have e := evalProg_relocate w (ins := [a, b, c, d, a', b', c', d']) (vs := vs) hq addProg []
      (by simpa using addProg_wf)
    simp only [List.append_nil] at e
    refine ⟨_, e, ?_, ?_⟩
    · simp [evalProg_length, addProg]
    · have hv := addProg_eval w (ptAt vs [a, b, c, d]) (ptAt vs [a', b', c', d'])
      simp only [ptAt, List.getD_cons_zero, List.getD_cons_succ, getD_append_len, getD_drop,
        Pt.toList, List.take, List.drop, List.cons_append, List.nil_append] at hv ⊢
      simp only [List.length_cons, List.length_nil] at *
      rw [← hv]
      rfl

/-! ## One ladder step -/

def stepOps (e0 e1 e2 e3 q : List Nat) (sw kw b n : Nat) : List FOp :=
  relocate q n dblProg ++ selBlock sw b e1 e0 ++ selBlock sw b e3 e2 ++
    selBlock kw b [n + 18, n + 19, n + 20, n + 21] [n + 14, n + 15, n + 16, n + 17] ++
    relocate [n + 10, n + 11, n + 13, n + 12, n + 22, n + 23, n + 24, n + 25] (n + 26) addProg

def stepOut (n : Nat) : List Nat := [n + 41, n + 42, n + 44, n + 43]

theorem ptAt_toList_append (vs : List F) (P : Pt) (i : Nat) (h : vs.length = i) :
    ptAt (vs ++ P.toList) [i, i + 1, i + 2, i + 3] = P := by
  subst h
  have h0 : (vs ++ P.toList).getD vs.length 0 = P.toList.getD 0 0 := by
    simpa using getD_append_len vs P.toList 0
  simp only [ptAt, List.getD_cons_zero, List.getD_cons_succ, h0, getD_append_len]
  simp [Pt.toList]

theorem stepOps_eval (w : Nat → BitVec 64) {vs : List F} {e0 e1 e2 e3 q : List Nat} {sw kw b : Nat}
    (hb : b < 64) (he0 : ∀ r ∈ e0, r < vs.length) (he1 : ∀ r ∈ e1, r < vs.length)
    (he2 : ∀ r ∈ e2, r < vs.length) (he3 : ∀ r ∈ e3, r < vs.length) (hq : ∀ r ∈ q, r < vs.length)
    (l0 : e0.length = 4) (l1 : e1.length = 4) (l2 : e2.length = 4) (l3 : e3.length = 4)
    (lq : q.length = 4) :
    ∃ t, evalProg w vs (stepOps e0 e1 e2 e3 q sw kw b vs.length) = vs ++ t ∧ t.length = 45 ∧
      ptAt (vs ++ t) (stepOut vs.length) =
        edAdd (edDbl (ptAt vs q))
          (pick (ptAt vs e0) (ptAt vs e1) (ptAt vs e2) (ptAt vs e3) (bitOf (w sw) b) (bitOf (w kw) b)) := by
  obtain ⟨t1, h1, hl1, hp1⟩ := dblBlock_eval w hq lq
  have mono : ∀ {r : List Nat} {L : List F} (t : List F), (∀ x ∈ r, x < L.length) → ∀ x ∈ r, x < (L ++ t).length := by
    intro r L t hr x hx; simp; have := hr x hx; omega
  have pa : ∀ {r : List Nat} {L : List F} (t : List F), (∀ x ∈ r, x < L.length) → r.length = 4 →
      ptAt (L ++ t) r = ptAt L r := fun t hr hl => ptAt_append hr hl
  -- the table points and the accumulator read the same through every appended block
  generalize hE0 : ptAt vs e0 = E0
  generalize hE1 : ptAt vs e1 = E1
  generalize hE2 : ptAt vs e2 = E2
  generalize hE3 : ptAt vs e3 = E3
  generalize hbs : bitOf (w sw) b = bs
  generalize hbk : bitOf (w kw) b = bk
  have selE : ∀ {L : List F} {x y : List Nat} {s : Nat}, (∀ r ∈ x, r < L.length) → (∀ r ∈ y, r < L.length) →
      x.length = 4 → y.length = 4 →
      evalProg w L (selBlock s b x y) = L ++ (if bitOf (w s) b then ptAt L x else ptAt L y).toList := by
    intro L x y s hx hy lx ly
    rw [selBlock_eval hb hx hy lx ly]
    split <;> rfl
  let n := vs.length
  -- U, V, T
  have eU := selE (L := vs ++ t1) (s := sw) (mono t1 he1) (mono t1 he0) l1 l0
  rw [pa t1 he1 l1, pa t1 he0 l0, hbs, hE1, hE0] at eU
  generalize hU : (if bs then E1 else E0) = U at eU
  let L2 := vs ++ t1 ++ U.toList
  have eV := selE (L := L2) (s := sw) (mono _ (mono t1 he3)) (mono _ (mono t1 he2)) l3 l2
  rw [pa _ (mono t1 he3) l3, pa t1 he3 l3, pa _ (mono t1 he2) l2, pa t1 he2 l2, hbs, hE3, hE2] at eV
  generalize hV : (if bs then E3 else E2) = V at eV
  let L3 := L2 ++ V.toList
  have hL2 : L2.length = n + 18 := by simp [L2, hl1, Pt.toList, n]
  have hL3 : L3.length = n + 22 := by simp [L3, hL2, Pt.toList]
  have rV : ptAt L3 [n + 18, n + 19, n + 20, n + 21] = V := ptAt_toList_append L2 V _ hL2
  have rU : ptAt L3 [n + 14, n + 15, n + 16, n + 17] = U := by
    rw [pa _ (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [hL2] <;> omega) (by rfl)]
    exact ptAt_toList_append (vs ++ t1) U _ (by simp [hl1, n])
  have eT := selE (L := L3) (s := kw) (x := [n + 18, n + 19, n + 20, n + 21]) (y := [n + 14, n + 15, n + 16, n + 17])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega) rfl rfl
  rw [rV, rU, hbk] at eT
  generalize hT : (if bk then V else U) = T at eT
  let L4 := L3 ++ T.toList
  have hL4 : L4.length = n + 26 := by simp [L4, hL3, Pt.toList]
  have hdq : ∀ x ∈ [n + 10, n + 11, n + 13, n + 12], x < (vs ++ t1).length := by
    intro x hx; simp at hx; simp [hl1]; rcases hx with rfl | rfl | rfl | rfl <;> omega
  have rQ : ptAt L4 [n + 10, n + 11, n + 13, n + 12] = edDbl (ptAt vs q) := by
    simp only [L4, L3, L2]
    rw [pa _ (mono _ (mono _ hdq)) rfl, pa _ (mono _ hdq) rfl, pa _ hdq rfl]
    exact hp1
  have rT : ptAt L4 [n + 22, n + 23, n + 24, n + 25] = T := ptAt_toList_append L3 T _ hL3
  have hins : ∀ r ∈ [n + 10, n + 11, n + 13, n + 12, n + 22, n + 23, n + 24, n + 25], r < L4.length := by
    intro x hx; simp at hx; rw [hL4]; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨t5, h5, hl5, hp5⟩ := addBlock_eval w hins rfl
  rw [hL4] at h5 hp5
  simp only [List.take, List.drop] at hp5
  rw [rQ, rT] at hp5
  refine ⟨t1 ++ U.toList ++ V.toList ++ T.toList ++ t5, ?_, ?_, ?_⟩
  · rw [stepOps, evalProg_append, evalProg_append, evalProg_append, evalProg_append, h1, eU, eV, eT]
    simp only [L4, L3, L2, n] at h5 ⊢
    rw [h5]
    simp only [List.append_assoc]
  · simp [hl1, hl5, Pt.toList]
  · have : vs ++ (t1 ++ U.toList ++ V.toList ++ T.toList ++ t5) = L4 ++ t5 := by simp [L4, L3, L2]
    rw [this, stepOut]
    have hpick : pick E0 E1 E2 E3 bs bk = T := by
      rw [← hT, ← hV, ← hU]; simp only [pick]
    rw [hpick, ← hp5]

/-! ## The ladder -/

/-- The ladder program over bit positions `(sw, kw, b)`: bit `b` of words `sw` (for `s`) and `kw`
(for `k`), most significant first. Returns the instructions and the accumulator's registers. -/
def ladderOps (e0 e1 e2 e3 : List Nat) : List Nat → List (Nat × Nat × Nat) → Nat → List FOp × List Nat
  | q, [], _ => ([], q)
  | q, (sw, kw, b) :: rest, n =>
    let r := ladderOps e0 e1 e2 e3 (stepOut n) rest (n + 45)
    (stepOps e0 e1 e2 e3 q sw kw b n ++ r.1, r.2)

def bitPairs (w : Nat → BitVec 64) (bits : List (Nat × Nat × Nat)) : List (Bool × Bool) :=
  bits.map fun x => (bitOf (w x.1) x.2.2, bitOf (w x.2.1) x.2.2)

theorem stepOut_lt (n : Nat) : ∀ r ∈ stepOut n, r < n + 45 := by
  intro r hr; simp [stepOut] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega

/-- **The ladder program computes the ladder.** -/
theorem ladderOps_eval (w : Nat → BitVec 64) {e0 e1 e2 e3 : List Nat}
    (l0 : e0.length = 4) (l1 : e1.length = 4) (l2 : e2.length = 4) (l3 : e3.length = 4) :
    ∀ (bits : List (Nat × Nat × Nat)) (vs : List F) (q : List Nat),
      (∀ x ∈ bits, x.2.2 < 64) → (∀ r ∈ e0, r < vs.length) → (∀ r ∈ e1, r < vs.length) →
      (∀ r ∈ e2, r < vs.length) → (∀ r ∈ e3, r < vs.length) → (∀ r ∈ q, r < vs.length) →
      q.length = 4 →
      ptAt (evalProg w vs (ladderOps e0 e1 e2 e3 q bits vs.length).1)
          (ladderOps e0 e1 e2 e3 q bits vs.length).2 =
        ladder (ptAt vs e0) (ptAt vs e1) (ptAt vs e2) (ptAt vs e3) (ptAt vs q) (bitPairs w bits)
  | [], vs, q, _, _, _, _, _, _, _ => by simp [ladderOps, evalProg, ladder, bitPairs]
  | (sw, kw, b) :: rest, vs, q, hb, h0, h1, h2, h3, hq, lq => by
    obtain ⟨t, ht, hl, hp⟩ := stepOps_eval w (sw := sw) (kw := kw) (hb _ (List.mem_cons_self ..))
      h0 h1 h2 h3 hq l0 l1 l2 l3 lq
    have mono : ∀ {r : List Nat}, (∀ x ∈ r, x < vs.length) → ∀ x ∈ r, x < (vs ++ t).length := by
      intro r hr x hx; simp [hl]; have := hr x hx; omega
    have hlen : (vs ++ t).length = vs.length + 45 := by simp [hl]
    have ih := ladderOps_eval w l0 l1 l2 l3 rest (vs ++ t) (stepOut vs.length)
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (mono h0) (mono h1) (mono h2) (mono h3)
      (by rw [hlen]; exact stepOut_lt _) rfl
    rw [hlen] at ih
    simp only [ladderOps, evalProg_append, ht, ih, bitPairs, List.map_cons, ladder]
    rw [ptAt_append h0 l0, ptAt_append h1 l1, ptAt_append h2 l2, ptAt_append h3 l3, hp]

/-! ## Well-formedness -/

theorem selBlock_wf {n s k : Nat} {x y : List Nat} (hk : k < 64) (hx : ∀ r ∈ x, r < n)
    (hy : ∀ r ∈ y, r < n) (lx : x.length = 4) (ly : y.length = 4) : ProgWF n (selBlock s k x y) := by
  match x, lx, y, ly with
  | [x0, x1, x2, x3], _, [y0, y1, y2, y3], _ =>
    simp only [selBlock, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
    have a0 := hx x0 (by simp); have a1 := hx x1 (by simp); have a2 := hx x2 (by simp)
    have a3 := hx x3 (by simp); have b0 := hy y0 (by simp); have b1 := hy y1 (by simp)
    have b2 := hy y2 (by simp); have b3 := hy y3 (by simp)
    refine ⟨⟨hk, ?_, ?_⟩, ⟨hk, ?_, ?_⟩, ⟨hk, ?_, ?_⟩, ⟨hk, ?_, ?_⟩, trivial⟩ <;> omega

theorem stepOps_wf {e0 e1 e2 e3 q : List Nat} {sw kw b n : Nat} (hb : b < 64)
    (h0 : ∀ r ∈ e0, r < n) (h1 : ∀ r ∈ e1, r < n) (h2 : ∀ r ∈ e2, r < n) (h3 : ∀ r ∈ e3, r < n)
    (hq : ∀ r ∈ q, r < n) (l0 : e0.length = 4) (l1 : e1.length = 4) (l2 : e2.length = 4)
    (l3 : e3.length = 4) (lq : q.length = 4) : ProgWF n (stepOps e0 e1 e2 e3 q sw kw b n) := by
  have mono : ∀ {r : List Nat} {m : Nat}, (∀ x ∈ r, x < n) → ∀ x ∈ r, x < n + m := by
    intro r m hr x hx; have := hr x hx; omega
  have wd : ProgWF n (relocate q n dblProg) := by
    simpa using relocate_wf hq dblProg 0 (by rw [lq]; exact dblProg_wf)
  have ld : (relocate q n dblProg).length = 14 := by simp [relocate, dblProg]
  have lsel : ∀ s k x y, (selBlock s k x y).length = 4 := by intro s k x y; simp [selBlock]
  simp only [stepOps]
  refine ProgWF.append (ProgWF.append (ProgWF.append (ProgWF.append wd ?_) ?_) ?_) ?_
  · rw [ld]; exact selBlock_wf hb (mono h1) (mono h0) l1 l0
  · simp only [List.length_append, ld, lsel]; exact selBlock_wf hb (mono h3) (mono h2) l3 l2
  · simp only [List.length_append, ld, lsel]
    exact selBlock_wf hb (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega) rfl rfl
  · simp only [List.length_append, ld, lsel]
    have := relocate_wf (n := n + 26)
      (ins := [n + 10, n + 11, n + 13, n + 12, n + 22, n + 23, n + 24, n + 25])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      addProg 0 (by simpa using addProg_wf)
    simpa using this

theorem ladderOps_wf {e0 e1 e2 e3 : List Nat} (l0 : e0.length = 4) (l1 : e1.length = 4)
    (l2 : e2.length = 4) (l3 : e3.length = 4) :
    ∀ (bits : List (Nat × Nat × Nat)) (n : Nat) (q : List Nat),
      (∀ x ∈ bits, x.2.2 < 64) → (∀ r ∈ e0, r < n) → (∀ r ∈ e1, r < n) → (∀ r ∈ e2, r < n) →
      (∀ r ∈ e3, r < n) → (∀ r ∈ q, r < n) → q.length = 4 →
      ProgWF n (ladderOps e0 e1 e2 e3 q bits n).1
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | (sw, kw, b) :: rest, n, q, hb, h0, h1, h2, h3, hq, lq => by
    have hs := stepOps_wf (sw := sw) (kw := kw) (hb _ (List.mem_cons_self ..)) h0 h1 h2 h3 hq l0 l1 l2 l3 lq
    have hl : (stepOps e0 e1 e2 e3 q sw kw b n).length = 45 := by
      simp [stepOps, relocate, selBlock, dblProg, addProg]
    have mono : ∀ {r : List Nat}, (∀ x ∈ r, x < n) → ∀ x ∈ r, x < n + 45 := by
      intro r hr x hx; have := hr x hx; omega
    simp only [ladderOps]
    refine ProgWF.append hs ?_
    rw [hl]
    exact ladderOps_wf l0 l1 l2 l3 rest (n + 45) (stepOut n) (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (mono h0) (mono h1) (mono h2) (mono h3) (stepOut_lt n) rfl

end Dsig.Curves.Ladder
