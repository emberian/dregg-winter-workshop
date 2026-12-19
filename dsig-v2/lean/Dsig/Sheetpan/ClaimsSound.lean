import Dsig.Sheetpan.Claims
import Dsig.Sheetpan.ForestSound
import Dsig.Sheetpan.GatesSound
import Dsig.Verifier.UnifiedDyn

/-!
# `Dsig.Sheetpan.ClaimsSound`: what the claims finish states

For all parameter words `ps`, on every table satisfying the templates of
`Dsig.Sheetpan.Claims` (`X w i` is slot `i` of a segment, `GatesSound.X`;
`seg 0` is `main`, `seg 1` the claims segment, `seg s` the segment a prior
names):

* `head_spec`: `Dsig.Verifier.UnifiedDyn.outerExpected` of the regions'
  `outer_vars` and finals at `tau`, `r`, `alpha` and `f_outer` is zero
  (the outer terminal check of `UnifiedDyn.outer`), the target cell is
  cell 0 plus the prior part of `UnifiedDyn.hidden`
  (`Σ_j alpha_in^j v_j`), and the weight cell is cell 1 plus
  `UnifiedDyn.priorWeight` of the prior claims at `rho`;
* `finish_spec` (`head` and `tail`): the inner chain's first claim is cell 0
  plus that prior part, and its last claim `f` satisfies
  `f + table * (cell 1 + priorWeight) = 0`, `dyn`'s final equation with the
  static weight in cell 1.

The prior claims are `priorsOf`: prior `j`'s point has its coordinate
`i < low_j` at the slot of its segment the parameter words name and each
later coordinate the constant one or zero its bit names, and its value is
the slot of its segment its value word names.

Nothing assumes the named cells or slots are distinct. The readings are
`Decode.Lawful` with the constant one read as one.
-/

namespace Dsig.Sheetpan.ClaimsSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Claims
open Dsig.Sheetpan.ForestSound (sumTo prodTo sumTo_congr prodTo_congr prodTo_succ_left sumTo_mul_left
  horner_top mem_one mem_appL mem_appR mem_range tsum lin_eval gate_eq limbs_zero)
open Dsig.Verifier.UnifiedDyn (outerExpected sumIdx pow suffix priorWeight)

set_option autoImplicit false

/-! ## Algebra -/

section algebra
variable {F : Type} [CommRing F]

theorem pow_eq (a : F) : ∀ n, pow a n = a ^ n
  | 0 => by simp only [pow, Semiring.pow_zero]
  | n + 1 => by simp only [pow, Semiring.pow_succ, pow_eq a n]

theorem sumIdx_append {α : Type} (f : Nat → α → F) (x : α) : ∀ (i : Nat) (xs : List α),
    sumIdx f i (xs ++ [x]) = sumIdx f i xs + f (i + xs.length) x
  | i, [] => by simp only [List.nil_append, sumIdx, List.length_nil, Nat.add_zero]; grind
  | i, y :: ys => by
    simp only [List.cons_append, sumIdx, List.length_cons]
    rw [sumIdx_append f x (i + 1) ys, show i + 1 + ys.length = i + (ys.length + 1) by omega]; grind

theorem sumIdx_range {α : Type} (f : Nat → α → F) (φ : Nat → α) : ∀ n,
    sumIdx f 0 ((List.range n).map φ) = sumTo (fun m => f m (φ m)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, sumIdx_append, sumIdx_range f φ n]
    simp only [List.length_map, List.length_range, Nat.zero_add]
    rfl

theorem eqEval_range (h2 : ∀ x : F, x + x = 0) : ∀ (n : Nat) (a b : Nat → F),
    Dsig.Spine.Sumcheck.eqEval ((List.range n).map a) ((List.range n).map b) =
      prodTo (fun i => 1 + a i + b i) n
  | 0, _, _ => by simp [Dsig.Spine.Sumcheck.eqEval, prodTo]
  | n + 1, a, b => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, Dsig.Spine.Sumcheck.eqEval, List.map_map,
      List.map_map, eqEval_range h2 n, prodTo_succ_left]
    have := h2 (a 0); have := h2 (b 0); have := h2 (a 0 * b 0)
    congr 1
    grind

/-- `suffix r n` on a list of `m` values: one past its end, one step down below it. -/
theorem suffix_ge (R : Nat → F) {m n : Nat} (h : m ≤ n) : suffix ((List.range m).map R) n = 1 := by
  rw [suffix, List.drop_eq_nil_of_le (by simp only [List.length_map, List.length_range]; omega)]
  rfl

theorem suffix_lt (h2 : ∀ x : F, x + x = 0) (R : Nat → F) {m n : Nat} (h : n < m) :
    suffix ((List.range m).map R) n = (1 + R n) * suffix ((List.range m).map R) (n + 1) := by
  simp only [suffix]
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp only [List.map_cons, List.foldr_cons, List.getElem_map, List.getElem_range]
  have := h2 (R n)
  congr 1
  grind

/-- A product chain started at `o`. -/
theorem chain_prod (E f : Nat → F) (o : F) (n : Nat)
    (hs : ∀ i, i < n → E i = (if i = 0 then o else E (i - 1)) * f i) : ∀ i, i < n → E i = o * prodTo f (i + 1) := by
  intro i
  induction i with
  | zero => intro h0; rw [hs 0 h0]; simp only [ite_true, prodTo]; grind
  | succ i ih =>
    intro hi
    rw [hs (i + 1) hi]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [ih (by omega)]
    show o * prodTo f (i + 1) * f (i + 1) = o * (prodTo f (i + 1) * f (i + 1))
    grind

end algebra

/-! ## Positions -/

section positions
variable (ps : List Nat)

/-- Parameter word `i`. -/
def g (i : Nat) : Nat := ps.getD i 0
def dn : Nat := g ps 1
def mn : Nat := g ps 2
def kn : Nat := g ps 3
def npn : Nat := g ps 6
def nPr : Nat := g ps 7
def nSl : Nat := 4 + dn ps + 2 * mn ps + 3 * kn ps
/-- The first cell of the prior reads. -/
def pB : Nat := 2 + nSl ps
/-- The cell holding one. -/
def kN : Nat := pB ps + nPr ps
def h0N : Nat := kN ps + 1 + npn ps * dn ps + 2 * mn ps
/-- The first cell of the region rows. -/
def r0N : Nat := h0N ps + 2 * npn ps
/-- Parameter word `t` of prior `j`. -/
def pwN (j t : Nat) : Nat := g ps (8 + nSl ps + kn ps + 6 * j + t)
/-- The cell of prior `j`'s coordinate `i < low_j`. -/
def ptN (j i : Nat) : Nat := pB ps + pwN ps j 5 + i
/-- The cell of prior `j`'s value. -/
def pvN (j : Nat) : Nat := pB ps + pwN ps j 5 + pwN ps j 1
/-- The cell of `eq(p_j, rho)`. -/
def evN (j : Nat) : Nat := kN ps + 1 + j * dn ps + (dn ps - 1)
/-- `sCell n`. -/
def sufN (n : Nat) : Nat := cond (mn ps - n == 0) (kN ps) (kN ps + 1 + npn ps * dn ps + mn ps + (mn ps - 1 - n))
/-- Region `m`'s `outer_vars`. -/
def nv (m : Nat) : Nat := g ps (8 + nSl ps + m)

theorem nat_min (a b : Nat) : Nat.min a b = min a b := rfl

/-- `Ex.ite` as `cond`, whose test `simp` can rewrite (an `if` carries a
    `Decidable` instance of the unrewritten test). -/
theorem ev_ite (ps env : List Nat) (c a b : Ex) :
    (Ex.ite c a b).eval ps env = cond (c.eval ps env == 0) (b.eval ps env) (a.eval ps env) := by
  simp only [Ex.eval]; split <;> simp_all

theorem ev_bit (ps env : List Nat) (a b : Ex) :
    (Ex.bit a b).eval ps env = cond ((a.eval ps env).testBit (b.eval ps env)) 1 0 := by
  simp only [Ex.eval]; split <;> simp_all

theorem cond_eq_split {b : Bool} {x y z : Nat} :
    (cond b x y = z) = ((b = true → x = z) ∧ (b = false → y = z)) := by
  cases b <;> simp

theorem eq_cond_split {b : Bool} {x y z : Nat} :
    (z = cond b x y) = ((b = true → z = x) ∧ (b = false → z = y)) := by
  cases b <;> simp

theorem eq_ite_split {c : Prop} [Decidable c] {x y z : Nat} :
    (z = if c then x else y) = ((c → z = x) ∧ (¬ c → z = y)) := by
  by_cases h : c <;> simp [h]

theorem ev_pw (e : Ex) (t : Nat) (env : List Nat) : (Claims.pw e t).eval ps env = pwN ps (e.eval ps env) t := by
  simp only [Claims.pw, Claims.nSlots, Claims.dim, Claims.mx, Claims.kk, Claims.slots, Forest.P, Ex.eval, pwN, nSl, dn, mn, kn, g]

theorem ev_pSeg (e : Ex) (env : List Nat) : (pSeg e).eval ps env = pwN ps (e.eval ps env) 0 := ev_pw ps e 0 env
theorem ev_low (e : Ex) (env : List Nat) : (low e).eval ps env = pwN ps (e.eval ps env) 1 := ev_pw ps e 1 env
theorem ev_bits (e : Ex) (env : List Nat) : (bits e).eval ps env = pwN ps (e.eval ps env) 2 := ev_pw ps e 2 env
theorem ev_valSlot (e : Ex) (env : List Nat) : (valSlot e).eval ps env = pwN ps (e.eval ps env) 3 :=
  ev_pw ps e 3 env
theorem ev_cbase (e : Ex) (env : List Nat) : (cbase e).eval ps env = pwN ps (e.eval ps env) 5 := ev_pw ps e 5 env
theorem ev_srcSlot (e i : Ex) (env : List Nat) :
    (srcSlot e i).eval ps env = g ps (pwN ps (e.eval ps env) 4 + i.eval ps env) := by
  simp only [srcSlot, Ex.eval, ev_pw, g]

end positions

/-- Evaluate the expressions of `Claims` to natural numbers; a prior's
    parameter words stay `pwN`. -/
macro "cev" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [ev_ite, ev_bit, ev_pSeg, ev_low,
      ev_bits, ev_valSlot, ev_cbase, ev_srcSlot, Ex.eval.eq_1, Ex.eval.eq_2, Ex.eval.eq_3, Ex.eval.eq_4,
      Ex.eval.eq_5, Ex.eval.eq_6, Ex.eval.eq_7, Ex.eval.eq_8, Ex.eval.eq_9, Ex.eval.eq_10, Ex.eval.eq_13,
      Claims.dim, Claims.mx, Claims.kk, Claims.np, Claims.nPrior, Claims.nSlots, Claims.outerVars, Claims.rd,
      Claims.aIn, Claims.table, Claims.alpha, Claims.fOuter, Claims.rho, Claims.tau, Claims.rr, Claims.tri,
      Claims.PB, Claims.priorPt, Claims.priorVal, Claims.K, Claims.eqE, Claims.eqT, Claims.suf, Claims.sCell,
      Claims.H0, Claims.hT, Claims.tgt, Claims.hW, Claims.wgt, Claims.R0, Claims.prodC, Claims.termC,
      Claims.hO, Claims.total, Claims.tailBase, Claims.after, Claims.last, Claims.isLow, Claims.bitE,
      Claims.prevE, Claims.initSlot, Claims.finalSlot, Claims.slots, Forest.P, Forest.v,
      eval_add, eval_sub, eval_mul, eval_div, eval_mod, eval_ofNat, List.getD_cons_zero,
      List.getD_cons_succ, nat_min, g, dn, mn, kn, npn, nPr, nSl, pB, kN, h0N, r0N, ptN, pvN, evN, sufN,
      nv] $(loc)?)

/-! ## Cells -/

section cells
variable {F : Type} [CommRing F] {d : Decode F}

/-- Cell `i` of a segment, eight words a cell. -/
def M (d : Decode F) (w : Seg) (i : Nat) : F := cell d 0 w i 0

omit [CommRing F] in
theorem cell_idx (sv l s i : Nat) (w : Seg) (h : l * 2 ^ sv + s = i) : cell d sv w l s = M d w i := by
  subst h; simp [M, cell]

omit [CommRing F] in
theorem X_eq (w : Seg) (i : Nat) : GatesSound.X d w i = M d w i :=
  cell_idx 9 _ _ i w (by omega)

omit [CommRing F] in
/-- Equal words make equal cells. -/
theorem M_link {w w' : Seg} {a b : Nat} (h : ∀ t, t < 5 → w (8 * a + t) = w' (8 * b + t)) :
    M d w a = M d w' b := by
  have e := fun t (ht : t < 5) => h t ht
  simp only [M, cell, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  rw [show a * 8 = 8 * a by omega, show b * 8 = 8 * b by omega]
  rw [show 8 * a = 8 * a + 0 by rfl, show 8 * b = 8 * b + 0 by rfl, e 0 (by omega), e 1 (by omega),
    e 2 (by omega), e 3 (by omega), e 4 (by omega)]

omit [CommRing F] in
/-- A satisfied link whose pairs hold the five words of cell `a` against those of cell `b`. -/
theorem link_M {seg : Nat → Seg} {l : Link} (h : l.Holds seg) (h0 : 0 < l.count) (hs : l.srcBase = 0)
    (hd : l.dstBase = 0) {s s' a b : Nat} (hss : l.srcSeg = s) (hds : l.dstSeg = s')
    (hp : ∀ t, t < 5 → (8 * a + t, 8 * b + t) ∈ l.pairs) : M d (seg s) a = M d (seg s') b := by
  subst hss hds
  exact M_link fun t ht => by have := h 0 h0 _ (hp t ht); simpa [hs, hd] using this

theorem mem_pair {ps env : List Nat} {e1 e2 : Ex} {x y : Nat} (h1 : e1.eval ps env = x) (h2 : e2.eval ps env = y) :
    (x, y) ∈ (Many.one (e1, e2)).eval pairInst ps env := by
  simp [Many.eval, pairInst, h1, h2]

theorem c_eval (hd : d.Lawful) (w : Seg) (ps env : List Nat) (e : Ex) :
    Term.eval d 10 w 0 ((Claims.c e).inst ps env) = M d w (e.eval ps env) := by
  have hc := cell_idx (d := d) 10 (e.eval ps env / 1024) (e.eval ps env % 1024) (e.eval ps env) w (by omega)
  simp only [Claims.c, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, Option.map,
    Nat.pow_zero, Ex.eval, eval_ofNat, eval_div, eval_mod]
  rw [hc, Semiring.pow_one]

theorem tsum_c (hd : d.Lawful) (w : Seg) (ps env : List Nat) (es : List Ex) :
    tsum d 10 w 0 ps env (es.map Claims.c) = es.foldr (fun e acc => M d w (e.eval ps env) + acc) 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [tsum, List.map_cons, List.foldr_cons] at ih ⊢; rw [c_eval hd, ih]

theorem lin_c (hd : d.Lawful) (w : Seg) (ps env : List Nat) (es : List Ex) (k : Limbs) :
    Lin.eval d 10 w 0 ((Forest.lin (es.map Claims.c) k).inst ps env) =
      es.foldr (fun e acc => M d w (e.eval ps env) + acc) 0 + Limbs.eval d k := by
  rw [lin_eval hd, tsum_c hd]

/-- `Σ_e M e` over a list of cells. -/
def msum (d : Decode F) (w : Seg) (ps env : List Nat) (es : List Ex) : F :=
  es.foldr (fun e acc => M d w (e.eval ps env) + acc) 0

/-- A satisfied `crow` defines its destination. -/
theorem crow_eq (hd : d.Lawful) {w : Seg} {ps env : List Nat} {as bs cs : List Ex} {dst : Ex} {ka kb k : Limbs}
    (h : ((crow as bs cs dst ka kb k).inst ps env).Holds d 10 w) :
    M d w (dst.eval ps env) =
      (msum d w ps env as + Limbs.eval d ka) * (msum d w ps env bs + Limbs.eval d kb) +
        msum d w ps env cs + Limbs.eval d k := by
  have r := gate_eq hd h (l := 0) (by simp [Ex.eval])
  rw [c_eval hd, lin_c hd, lin_c hd, tsum_c hd] at r
  exact r

/-- A satisfied `ccheck`. -/
theorem ccheck_eq (hd : d.Lawful) {w : Seg} {ps env : List Nat} {as bs cs : List Ex}
    (h : ((ccheck as bs cs).inst ps env).Holds d 10 w) :
    msum d w ps env as * msum d w ps env bs + msum d w ps env cs = 0 := by
  have r := h 0 (Nat.le_refl 0) (by simp [ccheck, TRow.inst])
  simp only [ccheck, TRow.inst] at r
  rw [lin_c hd, lin_c hd, lin_c hd, limbs_zero hd] at r
  simp only [msum]; grind

theorem mem_when {α β : Type} {inst : List Nat → List Nat → α → β} {ps env : List Nat} {c : Ex} {body : Many α}
    {y : β} (hc : c.eval ps env ≠ 0) (h : y ∈ body.eval inst ps env) : y ∈ (Many.when c body).eval inst ps env := by
  simp only [Many.eval, hc, ite_false]; exact h

end cells

/-- `omega` with the positions unfolded everywhere. -/
macro "om" : tactic => `(tactic| ((try simp only [dn, mn, kn, npn, nPr, nSl, pB, kN, h0N, r0N, ptN, pvN, evN,
  nv, g] at *) <;> omega))

/-- Close the index side conditions of `crow_at`. -/
macro "idx" : tactic => `(tactic| ((try simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]) <;> cev <;> first | om | (refine ⟨?_, ?_⟩ <;> om) | (simp only [cond_eq_split, eq_cond_split, eq_ite_split, beq_iff_eq, beq_eq_false_iff_ne] <;> (repeat' (first | intro _ | apply And.intro)) <;> (try trivial) <;> om)))

/-! ## `head`: reads -/

section head
variable {F : Type} [CommRing F] {d : Decode F} {ps : List Nat}

theorem head_region (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) :
    ∀ r ∈ headRows.eval TRow.inst ps [], r.Holds d 10 (seg 1) := by
  have hreg : headRegion.inst ps [] ∈ (head.piece ps).regions := by
    simp only [Piece.regions, Tmpl.piece, head]
    exact List.mem_filterMap.2 ⟨.region (headRegion.inst ps []), mem_appR (mem_appR (mem_appL (mem_one _))), rfl⟩
  have := (h.1 _ hreg).1
  simpa [headRegion, TRegion.inst, Ex.eval] using this

/-- Read `r` is the `main` slot its parameter word names. -/
theorem read_at (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (r : Nat) (hr : r < nSl ps) :
    M d (seg 1) (2 + r) = GatesSound.X d (seg 0) (g ps (8 + r)) := by
  have hl : readLink.inst ps [r / 51] ∈ (head.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, head]
    refine List.mem_filterMap.2 ⟨.link (readLink.inst ps [r / 51]),
      mem_appR (mem_appL (mem_range (j := r / 51) ?_ (mem_one _))), rfl⟩
    cev; om
  rw [X_eq]
  refine (link_M (h.2 _ hl) (by simp [readLink, TLink.inst]) (by simp [readLink, TLink.inst])
    (by simp [readLink, TLink.inst]) (by simp [readLink, TLink.inst])
    (by simp [readLink, TLink.inst]) fun t ht => ?_).symm
  simp only [readLink, TLink.inst]
  refine mem_range (j := r % 51) (by cev; om) (mem_range (j := t) (by cev; om) (mem_pair ?_ ?_)) <;>
    cev <;> rw [Nat.div_add_mod]

/-- `read_at` at the cells and words the caller names. -/
theorem read_at' (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (k a b : Nat) (hk : k < nSl ps)
    (ha : a = 2 + k) (hb : b = 8 + k) : M d (seg 1) a = GatesSound.X d (seg 0) (g ps b) := by
  subst ha hb; exact read_at seg h k hk

/-- Prior `j`'s read coordinates and its value are the slots of its segment
    its parameter words name. -/
theorem prior_link (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (j : Nat) (hj : j < npn ps) :
    (∀ i, i < pwN ps j 1 →
      M d (seg 1) (ptN ps j i) = GatesSound.X d (seg (pwN ps j 0)) (g ps (pwN ps j 4 + i))) ∧
    M d (seg 1) (pvN ps j) = GatesSound.X d (seg (pwN ps j 0)) (pwN ps j 3) := by
  have hl : priorLink.inst ps [j] ∈ (head.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, head]
    exact List.mem_filterMap.2 ⟨.link (priorLink.inst ps [j]),
      mem_appL (mem_range (j := j) (by cev; om) (mem_one _)), rfl⟩
  have L := fun {a b : Nat} (hp : ∀ t, t < 5 → (8 * a + t, 8 * b + t) ∈ (priorLink.inst ps [j]).pairs) =>
    link_M (d := d) (h.2 _ hl) (by simp [priorLink, TLink.inst]) (by simp [priorLink, TLink.inst])
      (by simp [priorLink, TLink.inst]) (s := pwN ps j 0) (s' := 1)
      (by simp only [priorLink, TLink.inst]; cev) (by simp [priorLink, TLink.inst]) hp
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [X_eq]
    refine (L fun t ht => ?_).symm
    simp only [priorLink, TLink.inst]
    exact mem_appL (mem_range (j := i) (by cev; om) (mem_range (j := t) (by cev; om)
      (mem_pair (by cev) (by cev))))
  · rw [X_eq]
    refine (L fun t ht => ?_).symm
    simp only [priorLink, TLink.inst]
    exact mem_appR (mem_range (j := t) (by cev; om) (mem_pair (by cev) (by cev)))

end head

/-! ## `head`: rows -/

section rows
variable {F : Type} [CommRing F] {d : Decode F} {ps : List Nat} {w : Seg}

/-- `Σ_i M i` over a list of cells. -/
def mv (d : Decode F) (w : Seg) (is : List Nat) : F := is.foldr (fun i acc => M d w i + acc) 0

theorem msum_eq {env : List Nat} {es : List Ex} {is : List Nat} (h : es.map (·.eval ps env) = is) :
    msum d w ps env es = mv d w is := by
  subst h; induction es with
  | nil => rfl
  | cons e es ih => simp only [msum, mv, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]

/-- A satisfied `crow`, at the cells its expressions evaluate to. -/
theorem crow_at (hd : d.Lawful) {env : List Nat} {as bs cs : List Ex} {dst : Ex} {ka kb k : Limbs}
    (h : ((crow as bs cs dst ka kb k).inst ps env).Holds d 10 w) {A B Cs : List Nat} {D : Nat}
    (hA : as.map (·.eval ps env) = A) (hB : bs.map (·.eval ps env) = B) (hC : cs.map (·.eval ps env) = Cs)
    (hD : dst.eval ps env = D) :
    M d w D = (mv d w A + Limbs.eval d ka) * (mv d w B + Limbs.eval d kb) + mv d w Cs + Limbs.eval d k := by
  rw [← hD, crow_eq hd h, msum_eq hA, msum_eq hB, msum_eq hC]

/-- A satisfied `ccheck`, at the cells its expressions evaluate to. -/
theorem ccheck_at (hd : d.Lawful) {env : List Nat} {as bs cs : List Ex}
    (h : ((ccheck as bs cs).inst ps env).Holds d 10 w) {A B Cs : List Nat}
    (hA : as.map (·.eval ps env) = A) (hB : bs.map (·.eval ps env) = B) (hC : cs.map (·.eval ps env) = Cs) :
    mv d w A * mv d w B + mv d w Cs = 0 := by
  rw [← msum_eq hA, ← msum_eq hB, ← msum_eq hC]; exact ccheck_eq hd h

theorem mv_nil : mv d w [] = 0 := rfl
theorem mv_cons (i : Nat) (is : List Nat) : mv d w (i :: is) = M d w i + mv d w is := rfl

local macro "rv" r:term : tactic => `(tactic| (simp only [mv_cons, mv_nil, limbs_zero $r] at *))

variable (hall : ∀ r ∈ headRows.eval TRow.inst ps [], r.Holds d 10 w)
include hall

theorem one_cell (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) : M d w (kN ps) = 1 := by
  have r := crow_at (A := []) (B := []) (Cs := []) (D := kN ps) hd (hall _ (mem_appL (mem_one oneRow)))
    rfl rfl rfl (by cev)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; grind

/-- `E_(j,i)`: a read coordinate from its cell, a later one the constant its bit names. -/
theorem eq_cells (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (j i : Nat) (hj : j < npn ps) (hi : i < dn ps) :
    M d w (kN ps + 1 + j * dn ps + i) =
      (if i = 0 then M d w (kN ps) else M d w (kN ps + 1 + j * dn ps + (i - 1))) *
        ((if i < pwN ps j 1 then M d w (ptN ps j i)
          else if (pwN ps j 2).testBit (i - pwN ps j 1) then 1 else 0) + M d w (6 + i) + 1) := by
  have h2 := hd.char2
  have e : Limbs.eval d Forest.one = 1 := hone
  have mem := fun {x : Row} (hx : x ∈ (Many.app (.when isLow (.one eqLow)) (.app (.when (.ite isLow 0 bitE)
      (.one eqSet)) (.when (.ite isLow 0 (.ite bitE 0 1)) (.one eqClear)))).eval TRow.inst ps [i, j]) =>
    hall x (mem_appR (mem_appL (mem_range (j := j) (by cev; om) (mem_range (j := i) (by cev; om) hx))))
  by_cases hl : i < pwN ps j 1
  · have r := crow_at (A := [if i = 0 then kN ps else kN ps + 1 + j * dn ps + (i - 1)])
      (B := [ptN ps j i, 6 + i]) (Cs := []) (D := kN ps + 1 + j * dn ps + i) hd
      (mem (mem_appL (mem_when (by cev; simp [hl]) (mem_one eqLow)))) (by idx) (by idx) rfl (by idx)
    rv hd
    simp only [hl, ite_true]
    rw [r, e]; by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false] <;> grind
  · by_cases hb : (pwN ps j 2).testBit (i - pwN ps j 1)
    · have r := crow_at (A := [if i = 0 then kN ps else kN ps + 1 + j * dn ps + (i - 1)])
        (B := [6 + i]) (Cs := []) (D := kN ps + 1 + j * dn ps + i) hd
        (mem (mem_appR (mem_appL (mem_when (by cev; simp [hl, hb]) (mem_one eqSet))))) (by idx) (by idx) rfl (by idx)
      rv hd
      simp only [hl, hb, ite_true, ite_false]
      have := h2 1
      rw [r]; by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false] <;> grind
    · have r := crow_at (A := [if i = 0 then kN ps else kN ps + 1 + j * dn ps + (i - 1)])
        (B := [6 + i]) (Cs := []) (D := kN ps + 1 + j * dn ps + i) hd
        (mem (mem_appR (mem_appR (mem_when (by cev; simp [hl, hb]) (mem_one eqClear))))) (by idx) (by idx) rfl
        (by idx)
      rv hd
      simp only [hl, hb, ite_false, Bool.false_eq_true]
      rw [r, e]; by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem eqT_cells (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (i : Nat) (hi : i < mn ps) :
    M d w (kN ps + 1 + npn ps * dn ps + i) =
      (if i = 0 then M d w (kN ps) else M d w (kN ps + 1 + npn ps * dn ps + (i - 1))) *
        (M d w (6 + dn ps + i) + M d w (6 + dn ps + mn ps + i) + 1) := by
  have r := crow_at (A := [if i = 0 then kN ps else kN ps + 1 + npn ps * dn ps + (i - 1)])
    (B := [6 + dn ps + i, 6 + dn ps + mn ps + i]) (Cs := []) (D := kN ps + 1 + npn ps * dn ps + i) hd
    (hall _ (mem_appR (mem_appR (mem_appL (mem_range (j := i) (by cev; om) (mem_one eqTRow))))))
    (by idx) (by idx) rfl (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem suf_cells (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (u : Nat) (hu : u < mn ps) :
    M d w (kN ps + 1 + npn ps * dn ps + mn ps + u) =
      (if u = 0 then M d w (kN ps) else M d w (kN ps + 1 + npn ps * dn ps + mn ps + (u - 1))) *
        (M d w (6 + dn ps + mn ps + (mn ps - 1 - u)) + 1) := by
  have r := crow_at (A := [if u = 0 then kN ps else kN ps + 1 + npn ps * dn ps + mn ps + (u - 1)])
    (B := [6 + dn ps + mn ps + (mn ps - 1 - u)]) (Cs := []) (D := kN ps + 1 + npn ps * dn ps + mn ps + u) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appL (mem_range (j := u) (by cev; om) (mem_one sufRow)))))))
    (by idx) (by idx) rfl (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; by_cases h0 : u = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem target_step (hd : d.Lawful) (t : Nat) (ht : t + 1 < npn ps) :
    M d w (h0N ps + t) = M d w 2 *
      (if t = 0 then M d w (pvN ps (npn ps - 1)) else M d w (h0N ps + (t - 1))) + M d w (pvN ps (npn ps - 2 - t)) := by
  have r := crow_at (A := [2]) (B := [if t = 0 then pvN ps (npn ps - 1) else h0N ps + (t - 1)])
    (Cs := [pvN ps (npn ps - 2 - t)]) (D := h0N ps + t) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL (mem_range (j := t) (by cev; om)
      (mem_one targetStep))))))))
    (by idx) (by idx) (by idx) (by idx)
  rv hd
  rw [r]; by_cases h0 : t = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem target_last (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) :
    M d w (h0N ps + npn ps - 1) =
      cond (npn ps - 1 == 0) (M d w (pvN ps 0)) (M d w (h0N ps + (npn ps - 2))) + M d w 0 := by
  have r := crow_at (A := []) (B := [cond (npn ps - 1 == 0) (pvN ps 0) (h0N ps + (npn ps - 2))])
    (Cs := [0]) (D := h0N ps + npn ps - 1) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL (mem_one targetLast))))))))
    rfl (by idx) (by idx) (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; cases (npn ps - 1 == 0) <;> simp only [Bool.cond_true, Bool.cond_false] <;> grind

theorem weight_step (hd : d.Lawful) (t : Nat) (ht : t + 1 < npn ps) :
    M d w (h0N ps + npn ps + t) = M d w 2 *
      (if t = 0 then M d w (evN ps (npn ps - 1)) else M d w (h0N ps + npn ps + (t - 1))) +
        M d w (evN ps (npn ps - 2 - t)) := by
  have r := crow_at (A := [2]) (B := [if t = 0 then evN ps (npn ps - 1) else h0N ps + npn ps + (t - 1)])
    (Cs := [evN ps (npn ps - 2 - t)]) (D := h0N ps + npn ps + t) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL (mem_range (j := t)
      (by cev; om) (mem_one weightStep))))))))))
    (by idx) (by idx) (by idx) (by idx)
  rv hd
  rw [r]; by_cases h0 : t = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem weight_last (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) :
    M d w (h0N ps + 2 * npn ps - 1) =
      cond (npn ps - 1 == 0) (M d w (evN ps 0)) (M d w (h0N ps + npn ps + (npn ps - 2))) + M d w 1 := by
  have r := crow_at (A := []) (B := [cond (npn ps - 1 == 0) (evN ps 0) (h0N ps + npn ps + (npn ps - 2))])
    (Cs := [1]) (D := h0N ps + 2 * npn ps - 1) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL
      (mem_one weightLast))))))))))
    rfl (by idx) (by idx) (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; cases (npn ps - 1 == 0) <;> simp only [Bool.cond_true, Bool.cond_false] <;> grind

/-- `tc m t` is the cell of component `t` of region `m`'s finals. -/
def tc (ps : List Nat) (m t : Nat) : Nat := 6 + dn ps + 2 * mn ps + 3 * m + t

theorem region_cells (hd : d.Lawful) (m : Nat) (hm : m < kn ps) :
    M d w (r0N ps + 2 * m) = M d w (tc ps m 0) * M d w (tc ps m 1) ∧
    M d w (r0N ps + 1 + 2 * m) = (M d w (r0N ps + 2 * m) + M d w (tc ps m 2)) * M d w (sufN ps (nv ps m)) := by
  have mr := fun {x : TRow} (hx : x.inst ps [m] ∈ (Many.app (.one prodRow) (.one termRow)).eval TRow.inst ps [m]) =>
    hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL
      (mem_range (j := m) (by cev; om) hx))))))))))
  have r0 := crow_at (A := [tc ps m 0]) (B := [tc ps m 1]) (Cs := []) (D := r0N ps + 2 * m) hd
    (mr (mem_appL (mem_one prodRow)))
    (by simp only [tc, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> om)
    (by simp only [tc, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> om) rfl (by idx)
  have r1 := crow_at (A := [r0N ps + 2 * m, tc ps m 2]) (B := [sufN ps (nv ps m)]) (Cs := [])
    (D := r0N ps + 1 + 2 * m) hd (mr (mem_appR (mem_one termRow)))
    (by simp only [tc, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om)
    (by simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev)
    rfl (by idx)
  rv hd
  exact ⟨by rw [r0]; grind, by rw [r1]; grind⟩

theorem outer_cells (hd : d.Lawful) (t : Nat) (ht : t + 1 < kn ps) :
    M d w (r0N ps + 2 * kn ps + t) = M d w 4 *
      (if t = 0 then M d w (r0N ps + 1 + 2 * (kn ps - 1)) else M d w (r0N ps + 2 * kn ps + (t - 1))) +
      M d w (r0N ps + 1 + 2 * (kn ps - 2 - t)) := by
  have r := crow_at (A := [4])
    (B := [if t = 0 then r0N ps + 1 + 2 * (kn ps - 1) else r0N ps + 2 * kn ps + (t - 1)])
    (Cs := [r0N ps + 1 + 2 * (kn ps - 2 - t)]) (D := r0N ps + 2 * kn ps + t) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR
      (mem_appL (mem_range (j := t) (by cev; om) (mem_one outerRow)))))))))))))
    (by idx) (by idx) (by idx) (by idx)
  rv hd
  rw [r]; by_cases h0 : t = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem outer_check (hd : d.Lawful) :
    M d w (kN ps + 1 + npn ps * dn ps + (mn ps - 1)) *
      M d w (cond (kn ps - 1 == 0) (r0N ps + 1) (r0N ps + 2 * kn ps + (kn ps - 2))) + M d w 5 = 0 := by
  have r := ccheck_at (A := [kN ps + 1 + npn ps * dn ps + (mn ps - 1)])
    (B := [cond (kn ps - 1 == 0) (r0N ps + 1) (r0N ps + 2 * kn ps + (kn ps - 2))]) (Cs := [5]) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR
      (mem_appR (mem_one outerCheck))))))))))))
    (by idx) (by idx) (by idx)
  simp only [mv_cons, mv_nil] at r
  grind

end rows

/-! ## Algebra of the Horner rows -/

section horner
variable {F : Type} [CommRing F]

/-- Horner's rule over `N ≥ 1` terms, last first, plus `c`. -/
theorem horner_np (gam c T : F) (s Y : Nat → F) (N : Nat) (hN : 1 ≤ N)
    (h0 : 2 ≤ N → Y 0 = gam * s (N - 1) + s (N - 2))
    (hs : ∀ m, m + 2 < N → Y (m + 1) = gam * Y m + s (N - 3 - m))
    (hT : T = cond (N - 1 == 0) (s 0) (Y (N - 2)) + c) :
    T = c + sumTo (fun i => gam ^ i * s i) N := by
  by_cases h1 : N = 1
  · subst h1
    simp only [Nat.sub_self, BEq.rfl, Bool.cond_true] at hT
    rw [hT]; simp only [sumTo, Semiring.pow_zero]; grind
  · have hb : (N - 1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [hT, hb, Bool.cond_false, horner_top gam s Y N (by omega) (h0 (by omega)) hs]; grind

end horner

/-! ## `head`: what it states -/

section spec
variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (seg : Nat → Seg) (ps : List Nat)

/-- The `main` slot parameter word `i` names. -/
def V (i : Nat) : F := GatesSound.X d w (g ps i)

/-- Coordinate `i` of prior `j`: below `low_j` the slot of its segment its
    parameter words name, past it the constant one or zero its bit names. -/
def coordOf (j i : Nat) : F :=
  if i < pwN ps j 1 then GatesSound.X d (seg (pwN ps j 0)) (g ps (pwN ps j 4 + i))
  else if (pwN ps j 2).testBit (i - pwN ps j 1) then 1 else 0

/-- The prior claims: point and value of each, from the segments that hold them. -/
def priorsOf : List (List F × F) :=
  (List.range (npn ps)).map fun j =>
    ((List.range (dn ps)).map (coordOf d seg ps j), GatesSound.X d (seg (pwN ps j 0)) (pwN ps j 3))

def rhoOf : List F := (List.range (dn ps)).map fun i => V d w ps (12 + i)
def tauOf : List F := (List.range (mn ps)).map fun i => V d w ps (12 + dn ps + i)
def rOf : List F := (List.range (mn ps)).map fun i => V d w ps (12 + dn ps + mn ps + i)
/-- The regions' `outer_vars`, word regions first. -/
def nsOf : List Nat := (List.range (kn ps)).map (nv ps)
/-- The regions' finals `(va, vb, vc)`. -/
def finalsOf : List (F × F × F) :=
  (List.range (kn ps)).map fun m =>
    (V d w ps (12 + dn ps + 2 * mn ps + 3 * m), V d w ps (12 + dn ps + 2 * mn ps + 3 * m + 1),
      V d w ps (12 + dn ps + 2 * mn ps + 3 * m + 2))

variable {d w seg ps}

/-- What `head` states, at the slots it reads. -/
theorem head_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
    (h : (head.piece ps).Holds d seg) (hdim : 0 < dn ps) (hmx : 0 < mn ps) (hk : 0 < kn ps) (hnp : 0 < npn ps) :
    outerExpected (nsOf ps) (finalsOf d (seg 0) ps) (tauOf d (seg 0) ps) (rOf d (seg 0) ps) (V d (seg 0) ps 10)
        (V d (seg 0) ps 11) = 0 ∧
    M d (seg 1) (h0N ps + npn ps - 1) =
      M d (seg 1) 0 + sumIdx (fun i (z : List F × F) => pow (V d (seg 0) ps 8) i * z.2) 0 (priorsOf d seg ps) ∧
    M d (seg 1) (h0N ps + 2 * npn ps - 1) =
      M d (seg 1) 1 + priorWeight (priorsOf d seg ps) (V d (seg 0) ps 8) (rhoOf d (seg 0) ps) := by
  have hall := head_region seg h
  have h2 := hd.char2
  have one := one_cell hall hd hone
  have rd := fun k a b hk ha hb => read_at' (d := d) (ps := ps) seg h k a b hk ha hb
  have hsl : ∀ k, k < 4 + dn ps + 2 * mn ps + 3 * kn ps → k < nSl ps := fun k hk => by simp only [nSl]; omega
  have ha : M d (seg 1) 2 = V d (seg 0) ps 8 := rd 0 2 8 (hsl _ (by omega)) rfl rfl
  -- eq(p_j, rho)
  have hE : ∀ j, j < npn ps → M d (seg 1) (evN ps j) =
      Dsig.Spine.Sumcheck.eqEval ((List.range (dn ps)).map (coordOf d seg ps j)) (rhoOf d (seg 0) ps) := by
    intro j hj
    rw [rhoOf, eqEval_range h2]
    have c := chain_prod (fun i => M d (seg 1) (kN ps + 1 + j * dn ps + i))
      (fun i => (if i < pwN ps j 1 then M d (seg 1) (ptN ps j i)
          else if (pwN ps j 2).testBit (i - pwN ps j 1) then 1 else 0) + M d (seg 1) (6 + i) + 1) 1 (dn ps)
      (fun i hi => by
        rw [eq_cells hall hd hone j i hj hi]
        by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false, one]) (dn ps - 1) (by omega)
    simp only [evN]
    rw [c, show dn ps - 1 + 1 = dn ps by omega]
    have : ∀ t, t < dn ps → (if t < pwN ps j 1 then M d (seg 1) (ptN ps j t)
          else if (pwN ps j 2).testBit (t - pwN ps j 1) then 1 else 0) + M d (seg 1) (6 + t) + 1 =
        1 + coordOf d seg ps j t + V d (seg 0) ps (12 + t) := by
      intro t ht
      rw [rd (4 + t) (6 + t) (12 + t) (hsl _ (by omega)) (by omega) (by omega)]
      by_cases hl : t < pwN ps j 1
      · simp only [coordOf, hl, ite_true]
        rw [(prior_link seg h j hj).1 t hl]
        simp only [V]; grind
      · simp only [coordOf, hl, ite_false]; simp only [V]; grind
    rw [prodTo_congr this]; grind
  -- eq(tau, r)
  have hQ : M d (seg 1) (kN ps + 1 + npn ps * dn ps + (mn ps - 1)) =
      Dsig.Spine.Sumcheck.eqEval (tauOf d (seg 0) ps) (rOf d (seg 0) ps) := by
    rw [tauOf, rOf, eqEval_range h2]
    have c := chain_prod (fun i => M d (seg 1) (kN ps + 1 + npn ps * dn ps + i))
      (fun i => M d (seg 1) (6 + dn ps + i) + M d (seg 1) (6 + dn ps + mn ps + i) + 1) 1 (mn ps)
      (fun i hi => by
        rw [eqT_cells hall hd hone i hi]
        by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false, one]) (mn ps - 1) (by omega)
    rw [c, show mn ps - 1 + 1 = mn ps by omega]
    have : ∀ t, t < mn ps → M d (seg 1) (6 + dn ps + t) + M d (seg 1) (6 + dn ps + mn ps + t) + 1 =
        1 + V d (seg 0) ps (12 + dn ps + t) + V d (seg 0) ps (12 + dn ps + mn ps + t) := by
      intro t ht
      rw [rd (4 + dn ps + t) (6 + dn ps + t) (12 + dn ps + t) (hsl _ (by omega)) (by omega) (by omega),
        rd (4 + dn ps + mn ps + t) (6 + dn ps + mn ps + t) (12 + dn ps + mn ps + t) (hsl _ (by omega)) (by omega)
          (by omega)]
      simp only [V]; grind
    rw [prodTo_congr this]; grind
  -- suffix r n
  have hR : ∀ t, t < mn ps → M d (seg 1) (6 + dn ps + mn ps + t) = V d (seg 0) ps (12 + dn ps + mn ps + t) :=
    fun t ht => rd (4 + dn ps + mn ps + t) (6 + dn ps + mn ps + t) (12 + dn ps + mn ps + t) (hsl _ (by omega))
      (by omega) (by omega)
  have hS : ∀ u, u < mn ps → M d (seg 1) (kN ps + 1 + npn ps * dn ps + mn ps + u) =
      suffix (rOf d (seg 0) ps) (mn ps - 1 - u) := by
    intro u
    induction u with
    | zero =>
      intro hu
      rw [suf_cells hall hd hone 0 hu]
      simp only [ite_true, one, rOf]
      rw [suffix_lt h2 _ (by omega), show mn ps - 1 - 0 + 1 = mn ps by omega, suffix_ge _ (Nat.le_refl _),
        hR _ (by omega), show mn ps - 1 - 0 = mn ps - 1 by omega]
      grind
    | succ u ih =>
      intro hu
      rw [suf_cells hall hd hone (u + 1) hu]
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih (by omega), hR _ (by omega), rOf, suffix_lt h2 _ (by omega : mn ps - 1 - (u + 1) < mn ps),
        show mn ps - 1 - (u + 1) + 1 = mn ps - 1 - u by omega]
      grind
  have hSn : ∀ n, M d (seg 1) (sufN ps n) = suffix (rOf d (seg 0) ps) n := by
    intro n
    by_cases hn : mn ps ≤ n
    · have : (mn ps - n == 0) = true := by simp only [beq_iff_eq]; omega
      simp only [sufN, this, Bool.cond_true, one, rOf]
      exact (suffix_ge _ hn).symm
    · have : (mn ps - n == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [sufN, this, Bool.cond_false]
      rw [hS _ (by omega), show mn ps - 1 - (mn ps - 1 - n) = n by omega]
  -- the region terms
  have hT : ∀ m, m < kn ps → M d (seg 1) (r0N ps + 1 + 2 * m) =
      (V d (seg 0) ps (12 + dn ps + 2 * mn ps + 3 * m) * V d (seg 0) ps (12 + dn ps + 2 * mn ps + 3 * m + 1) +
        V d (seg 0) ps (12 + dn ps + 2 * mn ps + 3 * m + 2)) * suffix (rOf d (seg 0) ps) (nv ps m) := by
    intro m hm
    obtain ⟨r0, r1⟩ := region_cells hall hd m hm
    have t0 := rd (4 + dn ps + 2 * mn ps + 3 * m) (tc ps m 0) (12 + dn ps + 2 * mn ps + 3 * m) (hsl _ (by omega))
      (by simp only [tc]; omega) (by omega)
    have t1 := rd (4 + dn ps + 2 * mn ps + 3 * m + 1) (tc ps m 1) (12 + dn ps + 2 * mn ps + 3 * m + 1)
      (hsl _ (by omega)) (by simp only [tc]; omega) (by omega)
    have t2 := rd (4 + dn ps + 2 * mn ps + 3 * m + 2) (tc ps m 2) (12 + dn ps + 2 * mn ps + 3 * m + 2)
      (hsl _ (by omega)) (by simp only [tc]; omega) (by omega)
    rw [r1, r0, t0, t1, t2, hSn]
    rfl
  -- Horner's rule over the terms
  have alpha := rd 2 4 10 (hsl _ (by omega)) rfl rfl
  have hTot : M d (seg 1) (cond (kn ps - 1 == 0) (r0N ps + 1) (r0N ps + 2 * kn ps + (kn ps - 2))) =
      sumTo (fun i => V d (seg 0) ps 10 ^ i * M d (seg 1) (r0N ps + 1 + 2 * i)) (kn ps) := by
    by_cases h1 : kn ps = 1
    · have : (kn ps - 1 == 0) = true := by simp only [beq_iff_eq]; omega
      simp only [h1, sumTo, Semiring.pow_zero]
      grind
    · have : (kn ps - 1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [this, Bool.cond_false]
      have ht := horner_top (V d (seg 0) ps 10) (fun i => M d (seg 1) (r0N ps + 1 + 2 * i))
        (fun t => M d (seg 1) (r0N ps + 2 * kn ps + t)) (kn ps) (by omega)
        (by
          have := outer_cells hall hd 0 (by omega)
          simp only [ite_true] at this
          rw [this, alpha, show kn ps - 2 - 0 = kn ps - 2 by omega]; rfl)
        (fun t ht => by
          have := outer_cells hall hd (t + 1) (by omega)
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
          rw [this, alpha, show kn ps - 2 - (t + 1) = kn ps - 3 - t by omega]; rfl)
      exact ht
  have chk := outer_check hall hd
  rw [hQ, hTot, rd 3 5 11 (hsl _ (by omega)) rfl rfl] at chk
  refine ⟨?_, ?_, ?_⟩
  · simp only [outerExpected, nsOf, finalsOf, List.zip_map', sumIdx_range]
    have e : sumTo (fun m => (V d (seg 0) ps (12 + dn ps + 2 * mn ps + 3 * m) *
          V d (seg 0) ps (12 + dn ps + 2 * mn ps + 3 * m + 1) + V d (seg 0) ps (12 + dn ps + 2 * mn ps + 3 * m + 2)) *
        (pow (V d (seg 0) ps 10) m * Dsig.Spine.Sumcheck.eqEval (tauOf d (seg 0) ps) (rOf d (seg 0) ps) *
          suffix (rOf d (seg 0) ps) (nv ps m))) (kn ps) =
        Dsig.Spine.Sumcheck.eqEval (tauOf d (seg 0) ps) (rOf d (seg 0) ps) *
          sumTo (fun i => V d (seg 0) ps 10 ^ i * M d (seg 1) (r0N ps + 1 + 2 * i)) (kn ps) := by
      rw [sumTo_mul_left]
      exact sumTo_congr fun m hm => by rw [hT m hm, pow_eq]; grind
    rw [e]; simp only [V] at chk ⊢; grind
  · have t := horner_np (M d (seg 1) 2) (M d (seg 1) 0) (M d (seg 1) (h0N ps + npn ps - 1))
      (fun m => M d (seg 1) (pvN ps m)) (fun t => M d (seg 1) (h0N ps + t)) (npn ps) hnp
      (fun _ => by have := target_step hall hd 0 (by omega); simpa using this)
      (fun m hm => by
        have := target_step hall hd (m + 1) (by omega)
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
        rw [this, show npn ps - 2 - (m + 1) = npn ps - 3 - m by omega])
      (target_last hall hd hone)
    rw [t]
    simp only [priorsOf, sumIdx_range]
    congr 1
    exact sumTo_congr fun m hm => by rw [pow_eq, ha, (prior_link seg h m hm).2]
  · have t := horner_np (M d (seg 1) 2) (M d (seg 1) 1) (M d (seg 1) (h0N ps + 2 * npn ps - 1))
      (fun m => M d (seg 1) (evN ps m)) (fun t => M d (seg 1) (h0N ps + npn ps + t)) (npn ps) hnp
      (fun _ => by have := weight_step hall hd 0 (by omega); simpa using this)
      (fun m hm => by
        have := weight_step hall hd (m + 1) (by omega)
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
        rw [this, show npn ps - 2 - (m + 1) = npn ps - 3 - m by omega])
      (weight_last hall hd hone)
    rw [t]
    simp only [priorWeight, priorsOf, sumIdx_range]
    congr 1
    exact sumTo_congr fun m hm => by rw [pow_eq, ha, hE m hm]

/-! ## `tail` and the whole finish -/

/-- `head`'s target is the inner chain's first claim. -/
theorem target_link (h : (head.piece ps).Holds d seg) :
    GatesSound.X d (seg 0) (g ps 4) = M d (seg 1) (h0N ps + npn ps - 1) := by
  have hl : targetLink.inst ps [] ∈ (head.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, head]
    exact List.mem_filterMap.2 ⟨.link (targetLink.inst ps []), mem_appR (mem_appR (mem_appR (mem_one _))), rfl⟩
  rw [X_eq]
  refine (link_M (h.2 _ hl) (by simp [targetLink, TLink.inst]) (by simp [targetLink, TLink.inst])
    (by simp [targetLink, TLink.inst]) (by simp [targetLink, TLink.inst])
    (by simp [targetLink, TLink.inst]) fun t ht => ?_).symm
  simp only [targetLink, TLink.inst]
  exact mem_range (j := t) (by cev; om) (mem_pair (by cev) (by cev))

theorem tail_spec (hd : d.Lawful) (h : (tail.piece ps).Holds d seg) :
    GatesSound.X d (seg 0) (g ps 5) = M d (seg 1) (h0N ps + 2 * npn ps - 1) * M d (seg 1) 3 := by
  have hreg : tailRegion.inst ps [] ∈ (tail.piece ps).regions := by
    simp only [Piece.regions, Tmpl.piece, tail]
    exact List.mem_filterMap.2 ⟨.region (tailRegion.inst ps []), mem_appR (mem_one _), rfl⟩
  have hrow := (h.1 _ hreg).1 ((ccheck [wgt] [table] [tailBase]).inst ps []) (by simp [tailRegion, TRegion.inst, Many.eval])
  have hl : tailLink.inst ps [] ∈ (tail.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, tail]
    exact List.mem_filterMap.2 ⟨.link (tailLink.inst ps []), mem_appL (mem_one _), rfl⟩
  have l1 : M d (seg 0) (g ps 5) = M d (seg 1) (r0N ps + 3 * kn ps - 1) :=
    link_M (h.2 _ hl) (by simp [tailLink, TLink.inst]) (by simp [tailLink, TLink.inst])
      (by simp [tailLink, TLink.inst]) (by simp [tailLink, TLink.inst])
      (by simp [tailLink, TLink.inst]) fun t ht => by
        simp only [tailLink, TLink.inst]
        exact mem_range (j := t) (by cev; om) (mem_pair (by cev) (by cev))
  have c := ccheck_at (w := seg 1) (A := [h0N ps + 2 * npn ps - 1]) (B := [3]) (Cs := [r0N ps + 3 * kn ps - 1]) hd
    (by simpa [tailRegion, TRegion.inst, Ex.eval] using hrow) (by idx) (by idx) (by idx)
  simp only [mv_cons, mv_nil] at c
  rw [X_eq, l1]
  have b := hd.char2 (M d (seg 1) (h0N ps + 2 * npn ps - 1) * M d (seg 1) 3)
  grind

/-- **The claims finish.** On every table satisfying `head` and `tail` at the
    same parameter words, with at least one inner round, one outer round,
    one region and one prior claim:

    * the outer terminal check: `outerExpected` of the regions' `outer_vars`
      and finals at `tau`, `r`, `alpha` and `f_outer` is zero;
    * the inner target: the inner chain's first claim is cell 0 plus
      `Σ_j alpha_in^j v_j` over the prior claims `priorsOf` (`hidden`'s
      prior part);
    * the final equation: the chain's last claim `f` and `table_val` satisfy
      `f + table_val (cell 1 + priorWeight priors alpha_in rho) = 0`.

    These are the premises of `Dsig.Verifier.UnifiedDyn.dyn_of`'s terminal
    check (`outer`) and final equation at `w` = cell 1, with the inner
    sum-check's claim `hidden + c` when cell 0 is `hidden + c` less the prior
    part, for the prior claims `priorsOf`: prior `j`'s point is its `low_j`
    cells of its segment followed by the constant bits of its lift, its value
    a cell of its segment. Who discharges the hypotheses: `hd`, `hone` the
    reading of `BinExt320` words; `hdim`, `hmx`, `hk`, `hnp` the parameter
    words `standard_claims.rs` passes (it refuses a child without inner
    rounds, outer rounds or word regions, and passes its five priors). Cells
    0 and 1 are the target piece's total and the cycle fold's weight
    (`Dsig.Sheetpan.TargetSound.total_eq`, `cycle.rs`). -/
theorem finish_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
    (hh : (head.piece ps).Holds d seg) (ht : (tail.piece ps).Holds d seg)
    (hdim : 0 < dn ps) (hmx : 0 < mn ps) (hk : 0 < kn ps) (hnp : 0 < npn ps) :
    outerExpected (nsOf ps) (finalsOf d (seg 0) ps) (tauOf d (seg 0) ps) (rOf d (seg 0) ps) (V d (seg 0) ps 10)
        (V d (seg 0) ps 11) = 0 ∧
    V d (seg 0) ps 4 =
      M d (seg 1) 0 + sumIdx (fun i (z : List F × F) => pow (V d (seg 0) ps 8) i * z.2) 0 (priorsOf d seg ps) ∧
    V d (seg 0) ps 5 + V d (seg 0) ps 9 *
      (M d (seg 1) 1 + priorWeight (priorsOf d seg ps) (V d (seg 0) ps 8) (rhoOf d (seg 0) ps)) = 0 := by
  obtain ⟨o, t, w⟩ := head_spec hd hone hh hdim hmx hk hnp
  have i := target_link hh
  have f := tail_spec hd ht
  have tab := read_at' seg hh 1 3 9 (by simp only [nSl]; omega) rfl rfl
  refine ⟨o, ?_, ?_⟩
  · rw [show V d (seg 0) ps 4 = GatesSound.X d (seg 0) (g ps 4) from rfl, i, t]
  · rw [show V d (seg 0) ps 5 = GatesSound.X d (seg 0) (g ps 5) from rfl, f, w,
      show V d (seg 0) ps 9 = GatesSound.X d (seg 0) (g ps 9) from rfl, ← tab]
    have := hd.char2 ((M d (seg 1) 1 + priorWeight (priorsOf d seg ps) (V d (seg 0) ps 8) (rhoOf d (seg 0) ps)) *
      M d (seg 1) 3)
    grind

end spec

#assert_std_axioms head_spec target_link tail_spec finish_spec

end Dsig.Sheetpan.ClaimsSound
