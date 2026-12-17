import Dsig.Sheetpan.Claims
import Dsig.Sheetpan.ForestSound
import Dsig.Sheetpan.GatesSound
import Dsig.Verifier.UnifiedDyn

/-!
# `Dsig.Sheetpan.ClaimsSound`: what the claims finish states

For all parameter words `ps`, on every table satisfying the templates of
`Dsig.Sheetpan.Claims` (`X w i` is slot `i` of `main`, `GatesSound.X`):

* `lift_spec`: claim `j`'s first `low` coordinates and its value are the
  source slots, and each later coordinate is the constant its bit names;
* `head_spec`: `Dsig.Verifier.UnifiedDyn.outerExpected` of the regions'
  `outer_vars` and finals at `tau`, `r`, `alpha` and `f_outer` is zero
  (the outer terminal check of `UnifiedDyn.outer`), the target cell is
  cell 0 plus the prior part of `UnifiedDyn.hidden`
  (`Σ_i alpha_in^i v_i`), and the weight cell is cell 1 plus
  `UnifiedDyn.priorWeight` of the prior claims at `rho`;
* `finish_spec` (`head` and `tail`): the inner chain's first claim is cell 0
  plus that prior part, and its last claim `f` satisfies
  `f + table * (cell 1 + priorWeight) = 0`, `dyn`'s final equation with the
  static weight in cell 1.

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

theorem msum_nil {w : Seg} {ps env : List Nat} : msum d w ps env [] = 0 := rfl
theorem msum_cons {w : Seg} {ps env : List Nat} (e : Ex) (es : List Ex) :
    msum d w ps env (e :: es) = M d w (e.eval ps env) + msum d w ps env es := rfl

end cells

/-! ## Positions -/

section positions
variable (ps : List Nat)

/-- Parameter word `i`. -/
def g (i : Nat) : Nat := ps.getD i 0
def dn : Nat := g ps 1
def mn : Nat := g ps 2
def kn : Nat := g ps 3
def nPr : Nat := 4 * (dn ps + 1)
def nSl : Nat := 4 + dn ps + 2 * mn ps + 3 * kn ps
def nRd : Nat := nPr ps + nSl ps
/-- The cell of `alpha_in`; the listed slots follow. -/
def bN : Nat := 2 + nPr ps
def kN : Nat := 2 + nRd ps
def h0N : Nat := kN ps + 1 + 4 * dn ps + 2 * mn ps
/-- The `main` slot of read `r`. -/
def srcN (r : Nat) : Nat :=
  if r < nPr ps then 32 * (r / (dn ps + 1)) + r % (dn ps + 1) else g ps (6 + (r - nPr ps))
/-- `sCell n`. -/
def sufN (n : Nat) : Nat := cond (mn ps - n == 0) (kN ps) (kN ps + 1 + 4 * dn ps + mn ps + (mn ps - 1 - n))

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

/-- Evaluate the expressions of `Claims` to natural numbers. -/
macro "cev" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [ev_ite, ev_bit, Ex.eval.eq_1, Ex.eval.eq_2, Ex.eval.eq_3, Ex.eval.eq_4,
      Ex.eval.eq_5, Ex.eval.eq_6, Ex.eval.eq_7, Ex.eval.eq_8, Ex.eval.eq_9, Ex.eval.eq_10, Ex.eval.eq_13, Claims.dim, Claims.mx, Claims.kk, Claims.nSlots,
      Claims.outerVars, Claims.nPrior, Claims.nReads, Claims.src, Claims.rd, Claims.priorPt, Claims.priorVal,
      Claims.B, Claims.aIn, Claims.table, Claims.alpha, Claims.fOuter, Claims.rho, Claims.tau, Claims.rr,
      Claims.tri, Claims.K, Claims.eqE, Claims.eqT, Claims.suf, Claims.sCell, Claims.H0, Claims.hT,
      Claims.hW, Claims.prodC, Claims.termC, Claims.hO, Claims.total, Claims.tailBase, Claims.after,
      Claims.last, Claims.stride, Claims.initSlot, Claims.finalSlot, Claims.slots, Forest.P, Forest.v,
      eval_add, eval_sub, eval_mul, eval_div, eval_mod, eval_ofNat, List.getD_cons_zero,
      List.getD_cons_succ, nat_min, g, dn, mn, kn, nPr, nSl, nRd, bN, kN, h0N, srcN, sufN] $(loc)?)

end positions

/-! ## `head`: reads -/

section head
variable {F : Type} [CommRing F] {d : Decode F} {ps : List Nat}

theorem head_region (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) :
    ∀ r ∈ headRows.eval TRow.inst ps [], r.Holds d 10 (seg 1) := by
  have hreg : headRegion.inst ps [] ∈ (head.piece ps).regions := by
    simp only [Piece.regions, Tmpl.piece, head]
    exact List.mem_filterMap.2 ⟨.region (headRegion.inst ps []), mem_appR (mem_appL (mem_one _)), rfl⟩
  have := (h.1 _ hreg).1
  simpa [headRegion, TRegion.inst, Ex.eval] using this

/-- Read `r` is a copy of its `main` slot. -/
theorem read_link (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (r : Nat) (hr : r < nRd ps) :
    M d (seg 0) (srcN ps r) = M d (seg 1) (2 + r) := by
  have hr' := hr
  simp only [nRd, nPr, nSl, dn, mn, kn, g] at hr'
  have hl : readLink.inst ps [r / 51] ∈ (head.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, head]
    refine List.mem_filterMap.2 ⟨.link (readLink.inst ps [r / 51]), mem_appL (mem_range (j := r / 51) ?_ (mem_one _)), rfl⟩
    cev; omega
  have hp := h.2 _ hl 0 (by simp [readLink, TLink.inst])
  apply M_link
  intro t ht
  have := hp _ (mem_range (j := r % 51) (by cev; omega) (mem_range (j := t) (by cev; omega) (mem_one _)))
  simp only [readLink, TLink.inst, pairInst] at this
  cev at this
  have e : 51 * (r / 51) + r % 51 = r := by omega
  simp only [e, Nat.zero_mul, Nat.zero_add] at this
  unfold srcN nPr dn g
  by_cases hc : r < 4 * (ps.getD 1 0 + 1)
  · have hb : (4 * (ps.getD 1 0 + 1) - r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [hc, ↓reduceIte]; rw [hb] at this; exact this
  · have hb : (4 * (ps.getD 1 0 + 1) - r == 0) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]; rw [hb] at this; exact this

/-- Read `r` past the prior claims is the `main` slot its parameter word names. -/
theorem read_slot (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (r : Nat) (h1 : nPr ps ≤ r)
    (h2 : r < nRd ps) : M d (seg 1) (2 + r) = GatesSound.X d (seg 0) (g ps (6 + (r - nPr ps))) := by
  rw [← read_link seg h r h2, X_eq]
  simp only [srcN, show ¬ r < nPr ps by omega, ite_false]

theorem div_mod_pt (n j i : Nat) (hi : i ≤ n) :
    (j * (n + 1) + i) / (n + 1) = j ∧ (j * (n + 1) + i) % (n + 1) = i := by
  rw [show j * (n + 1) + i = i + (n + 1) * j by rw [Nat.mul_comm]; omega]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Coordinate `i ≤ dim` of prior claim `j < 4` (the value at `i = dim`) is `main` slot `32 j + i`. -/
theorem read_prior (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (j i : Nat) (hj : j < 4)
    (hi : i ≤ dn ps) : M d (seg 1) (2 + (j * (dn ps + 1) + i)) = GatesSound.X d (seg 0) (32 * j + i) := by
  have hb : j * (dn ps + 1) + i < nPr ps := by
    have : j * (dn ps + 1) ≤ 3 * (dn ps + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [nPr]; omega
  rw [← read_link seg h _ (by simp only [nRd]; omega), X_eq]
  obtain ⟨e1, e2⟩ := div_mod_pt (dn ps) j i hi
  simp only [srcN, hb, ite_true, e1, e2]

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

theorem mv_nil : mv d w [] = 0 := rfl
theorem mv_cons (i : Nat) (is : List Nat) : mv d w (i :: is) = M d w i + mv d w is := rfl

/-- `omega` with the positions unfolded everywhere. -/
macro "om" : tactic => `(tactic| ((try simp only [dn, mn, kn, nSl, nPr, nRd, bN, kN, h0N, g] at *) <;> omega))

/-- Close the index side conditions of `crow_at`. -/
macro "idx" : tactic => `(tactic| ((try simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]) <;> cev <;> first | om | (refine ⟨?_, ?_⟩ <;> om) | (simp only [cond_eq_split, eq_cond_split, eq_ite_split, beq_iff_eq, beq_eq_false_iff_ne] <;> (repeat' (first | intro _ | apply And.intro)) <;> (try trivial) <;> om)))

local macro "rv" r:term : tactic => `(tactic| (simp only [mv_cons, mv_nil, limbs_zero $r] at *))

variable (hall : ∀ r ∈ headRows.eval TRow.inst ps [], r.Holds d 10 w)
include hall

omit hall in
/-- A satisfied `ccheck`, at the cells its expressions evaluate to. -/
theorem ccheck_at (hd : d.Lawful) {env : List Nat} {as bs cs : List Ex}
    (h : ((ccheck as bs cs).inst ps env).Holds d 10 w) {A B Cs : List Nat}
    (hA : as.map (·.eval ps env) = A) (hB : bs.map (·.eval ps env) = B) (hC : cs.map (·.eval ps env) = Cs) :
    mv d w A * mv d w B + mv d w Cs = 0 := by
  rw [← msum_eq hA, ← msum_eq hB, ← msum_eq hC]; exact ccheck_eq hd h

omit hall in
theorem tw_mem {r : TRow} (hr : r ∈ targetRows ++ weightRows) : r.inst ps [] ∈ headRows.eval TRow.inst ps [] := by
  refine mem_appR (mem_appR (mem_appR (mem_appR (mem_appL ?_))))
  rw [GatesSound.ofList_eval]
  exact List.mem_map.2 ⟨r, hr, rfl⟩

theorem one_cell (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) : M d w (kN ps) = 1 := by
  have r := crow_at (A := []) (B := []) (Cs := []) (D := kN ps) hd (hall _ (mem_appL (mem_one oneRow)))
    rfl rfl rfl (by cev)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; grind

theorem eq_cells (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (j i : Nat) (hj : j < 4) (hi : i < dn ps) :
    M d w (kN ps + 1 + j * dn ps + i) =
      (if i = 0 then M d w (kN ps) else M d w (kN ps + 1 + j * dn ps + (i - 1))) *
        (M d w (2 + (j * (dn ps + 1) + i)) + M d w (bN ps + 4 + i) + 1) := by
  have r := crow_at (A := [if i = 0 then kN ps else kN ps + 1 + j * dn ps + (i - 1)])
    (B := [2 + (j * (dn ps + 1) + i), bN ps + 4 + i]) (Cs := []) (D := kN ps + 1 + j * dn ps + i) hd
    (hall _ (mem_appR (mem_appL (mem_range (j := j) (by cev; om)
      (mem_range (j := i) (by cev; om) (mem_one eqRow)))))) (by idx) (by idx) rfl (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem eqT_cells (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (i : Nat) (hi : i < mn ps) :
    M d w (kN ps + 1 + 4 * dn ps + i) =
      (if i = 0 then M d w (kN ps) else M d w (kN ps + 1 + 4 * dn ps + (i - 1))) *
        (M d w (bN ps + 4 + dn ps + i) + M d w (bN ps + 4 + dn ps + mn ps + i) + 1) := by
  have r := crow_at (A := [if i = 0 then kN ps else kN ps + 1 + 4 * dn ps + (i - 1)])
    (B := [bN ps + 4 + dn ps + i, bN ps + 4 + dn ps + mn ps + i]) (Cs := []) (D := kN ps + 1 + 4 * dn ps + i) hd
    (hall _ (mem_appR (mem_appR (mem_appL (mem_range (j := i) (by cev; om) (mem_one eqTRow))))))
    (by idx) (by idx) rfl (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem suf_cells (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (u : Nat) (hu : u < mn ps) :
    M d w (kN ps + 1 + 4 * dn ps + mn ps + u) =
      (if u = 0 then M d w (kN ps) else M d w (kN ps + 1 + 4 * dn ps + mn ps + (u - 1))) *
        (M d w (bN ps + 4 + dn ps + mn ps + (mn ps - 1 - u)) + 1) := by
  have r := crow_at (A := [if u = 0 then kN ps else kN ps + 1 + 4 * dn ps + mn ps + (u - 1)])
    (B := [bN ps + 4 + dn ps + mn ps + (mn ps - 1 - u)]) (Cs := []) (D := kN ps + 1 + 4 * dn ps + mn ps + u) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appL (mem_range (j := u) (by cev; om) (mem_one sufRow)))))))
    (by idx) (by idx) rfl (by idx)
  rv hd
  have e : Limbs.eval d Forest.one = 1 := hone
  rw [r, e]; by_cases h0 : u = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

/-- `pv j` is the cell of prior claim `j`'s value. -/
def pv (ps : List Nat) (j : Nat) : Nat := 2 + (j * (dn ps + 1) + dn ps)
/-- `ev j` is the cell of `eq(p_j, rho)`. -/
def ev (ps : List Nat) (j : Nat) : Nat := kN ps + 1 + j * dn ps + (dn ps - 1)

theorem target_cells (hd : d.Lawful) :
    M d w (h0N ps) = M d w (bN ps) * M d w (pv ps 3) + M d w (pv ps 2) ∧
    M d w (h0N ps + 1) = M d w (bN ps) * M d w (h0N ps) + M d w (pv ps 1) ∧
    M d w (h0N ps + 2) = M d w (bN ps) * M d w (h0N ps + 1) + (M d w (pv ps 0) + M d w 0) := by
  have r0 := crow_at (A := [bN ps]) (B := [pv ps 3]) (Cs := [pv ps 2]) (D := h0N ps) hd
    (hall _ (tw_mem (r := hornerRow (priorVal 3) [priorVal 2] (hT 0)) (by simp [targetRows]))) (by idx) (by simp only [pv, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by simp only [pv, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by idx)
  have r1 := crow_at (A := [bN ps]) (B := [h0N ps]) (Cs := [pv ps 1]) (D := h0N ps + 1) hd
    (hall _ (tw_mem (r := hornerRow (hT 0) [priorVal 1] (hT 1)) (by simp [targetRows]))) (by idx) (by idx) (by simp only [pv, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by idx)
  have r2 := crow_at (A := [bN ps]) (B := [h0N ps + 1]) (Cs := [pv ps 0, 0]) (D := h0N ps + 2) hd
    (hall _ (tw_mem (r := hornerRow (hT 1) [priorVal 0, 0] (hT 2)) (by simp [targetRows]))) (by idx) (by idx) (by simp only [pv, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by idx)
  rv hd
  exact ⟨by rw [r0]; grind, by rw [r1]; grind, by rw [r2]; grind⟩

theorem weight_cells (hd : d.Lawful) :
    M d w (h0N ps + 3) = M d w (bN ps) * M d w (ev ps 3) + M d w (ev ps 2) ∧
    M d w (h0N ps + 4) = M d w (bN ps) * M d w (h0N ps + 3) + M d w (ev ps 1) ∧
    M d w (h0N ps + 5) = M d w (bN ps) * M d w (h0N ps + 4) + (M d w (ev ps 0) + M d w 1) := by
  have r0 := crow_at (A := [bN ps]) (B := [ev ps 3]) (Cs := [ev ps 2]) (D := h0N ps + 3) hd
    (hall _ (tw_mem (r := hornerRow (last 3) [last 2] (hW 0)) (by simp [weightRows]))) (by idx) (by simp only [ev, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by simp only [ev, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om)
    (by idx)
  have r1 := crow_at (A := [bN ps]) (B := [h0N ps + 3]) (Cs := [ev ps 1]) (D := h0N ps + 4) hd
    (hall _ (tw_mem (r := hornerRow (hW 0) [last 1] (hW 1)) (by simp [weightRows]))) (by idx) (by idx) (by simp only [ev, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by idx)
  have r2 := crow_at (A := [bN ps]) (B := [h0N ps + 4]) (Cs := [ev ps 0, 1]) (D := h0N ps + 5) hd
    (hall _ (tw_mem (r := hornerRow (hW 1) [last 0, 1] (hW 2)) (by simp [weightRows]))) (by idx) (by idx) (by simp only [ev, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by idx)
  rv hd
  exact ⟨by rw [r0]; grind, by rw [r1]; grind, by rw [r2]; grind⟩

/-- `tc m t` is the cell of component `t` of region `m`'s finals. -/
def tc (ps : List Nat) (m t : Nat) : Nat := bN ps + 4 + dn ps + 2 * mn ps + 3 * m + t
/-- `nv m` is region `m`'s `outer_vars`. -/
def nv (ps : List Nat) (m : Nat) : Nat := g ps (6 + nSl ps + m)

theorem region_cells (hd : d.Lawful) (m : Nat) (hm : m < kn ps) :
    M d w (h0N ps + 6 + 2 * m) = M d w (tc ps m 0) * M d w (tc ps m 1) ∧
    M d w (h0N ps + 7 + 2 * m) = (M d w (h0N ps + 6 + 2 * m) + M d w (tc ps m 2)) * M d w (sufN ps (nv ps m)) := by
  have mr := fun {x : TRow} (hx : x.inst ps [m] ∈ (Many.app (.one prodRow) (.one termRow)).eval TRow.inst ps [m]) =>
    hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL (mem_range (j := m) (by cev; om) hx)))))))
  have r0 := crow_at (A := [tc ps m 0]) (B := [tc ps m 1]) (Cs := []) (D := h0N ps + 6 + 2 * m) hd
    (mr (mem_appL (mem_one prodRow))) (by simp only [tc, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) (by simp only [tc, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om) rfl (by idx)
  have r1 := crow_at (A := [h0N ps + 6 + 2 * m, tc ps m 2]) (B := [sufN ps (nv ps m)]) (Cs := [])
    (D := h0N ps + 7 + 2 * m) hd (mr (mem_appR (mem_one termRow))) (by simp only [tc, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;> cev <;> (try refine ⟨?_, ?_⟩) <;> om)
    (by simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, nv] <;> cev <;> rfl)
    rfl (by idx)
  rv hd
  exact ⟨by rw [r0]; grind, by rw [r1]; grind⟩

theorem outer_cells (hd : d.Lawful) (t : Nat) (ht : t + 1 < kn ps) :
    M d w (h0N ps + 6 + 2 * kn ps + t) = M d w (bN ps + 2) *
      (if t = 0 then M d w (h0N ps + 7 + 2 * (kn ps - 1)) else M d w (h0N ps + 6 + 2 * kn ps + (t - 1))) +
      M d w (h0N ps + 7 + 2 * (kn ps - 2 - t)) := by
  have r := crow_at (A := [bN ps + 2])
    (B := [if t = 0 then h0N ps + 7 + 2 * (kn ps - 1) else h0N ps + 6 + 2 * kn ps + (t - 1)])
    (Cs := [h0N ps + 7 + 2 * (kn ps - 2 - t)]) (D := h0N ps + 6 + 2 * kn ps + t) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL
      (mem_range (j := t) (by cev; om) (mem_one outerRow))))))))))
    (by idx) (by idx) (by idx) (by idx)
  rv hd
  rw [r]; by_cases h0 : t = 0 <;> simp only [h0, ite_true, ite_false] <;> grind

theorem outer_check (hd : d.Lawful) :
    M d w (kN ps + 1 + 4 * dn ps + (mn ps - 1)) *
      M d w (cond (kn ps - 1 == 0) (h0N ps + 7) (h0N ps + 6 + 2 * kn ps + (kn ps - 2))) + M d w (bN ps + 3) = 0 := by
  have r := ccheck_at (A := [kN ps + 1 + 4 * dn ps + (mn ps - 1)])
    (B := [cond (kn ps - 1 == 0) (h0N ps + 7) (h0N ps + 6 + 2 * kn ps + (kn ps - 2))]) (Cs := [bN ps + 3]) hd
    (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_one outerCheck)))))))))
    (by idx) (by idx) (by idx)
  simp only [mv_cons, mv_nil] at r
  grind

end rows

/-! ## `head`: what it states -/

section spec
variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (ps : List Nat)

/-- The `main` slot parameter word `i` names. -/
def V (i : Nat) : F := GatesSound.X d w (g ps i)

/-- The four prior claims, as `main` holds them: claim `j`'s point at `32 j + i`, its value at `32 j + dim`. -/
def priorsOf : List (List F × F) :=
  (List.range 4).map fun j =>
    ((List.range (dn ps)).map fun i => GatesSound.X d w (32 * j + i), GatesSound.X d w (32 * j + dn ps))

def rhoOf : List F := (List.range (dn ps)).map fun i => V d w ps (10 + i)
def tauOf : List F := (List.range (mn ps)).map fun i => V d w ps (10 + dn ps + i)
def rOf : List F := (List.range (mn ps)).map fun i => V d w ps (10 + dn ps + mn ps + i)
/-- The regions' `outer_vars`, word regions first. -/
def nsOf : List Nat := (List.range (kn ps)).map (nv ps)
/-- The regions' finals `(va, vb, vc)`. -/
def finalsOf : List (F × F × F) :=
  (List.range (kn ps)).map fun m =>
    (V d w ps (10 + dn ps + 2 * mn ps + 3 * m), V d w ps (10 + dn ps + 2 * mn ps + 3 * m + 1),
      V d w ps (10 + dn ps + 2 * mn ps + 3 * m + 2))

variable {d w ps}

theorem read_at (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (k : Nat) (hk : k < nSl ps) :
    M d (seg 1) (bN ps + k) = V d (seg 0) ps (6 + k) := by
  have := read_slot seg h (nPr ps + k) (by omega) (by simp only [nRd]; omega)
  simp only [bN, V] at this ⊢
  rw [show 2 + nPr ps + k = 2 + (nPr ps + k) by omega, this, show nPr ps + k - nPr ps = k by omega]

theorem read_at' (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) (k a b : Nat) (hk : k < nSl ps)
    (ha : a = bN ps + k) (hb : b = 6 + k) : M d (seg 1) a = V d (seg 0) ps b := by
  subst ha hb; exact read_at seg h k hk

/-- What `head` states, at the slots of `main` it reads. -/
theorem head_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (seg : Nat → Seg)
    (h : (head.piece ps).Holds d seg) (hdim : 0 < dn ps) (hmx : 0 < mn ps) (hk : 0 < kn ps) :
    outerExpected (nsOf ps) (finalsOf d (seg 0) ps) (tauOf d (seg 0) ps) (rOf d (seg 0) ps) (V d (seg 0) ps 8)
        (V d (seg 0) ps 9) = 0 ∧
    M d (seg 1) (h0N ps + 2) =
      M d (seg 1) 0 + sumIdx (fun i (z : List F × F) => pow (V d (seg 0) ps 6) i * z.2) 0 (priorsOf d (seg 0) ps) ∧
    M d (seg 1) (h0N ps + 5) =
      M d (seg 1) 1 + priorWeight (priorsOf d (seg 0) ps) (V d (seg 0) ps 6) (rhoOf d (seg 0) ps) := by
  have hall := head_region seg h
  have h2 := hd.char2
  have one := one_cell hall hd hone
  have rd := fun k a b hk ha hb => read_at' (d := d) (ps := ps) seg h k a b hk ha hb
  have hsl : ∀ k, k < 4 + dn ps + 2 * mn ps + 3 * kn ps → k < nSl ps := fun k hk => by simp only [nSl]; omega
  -- eq(p_j, rho)
  have hE : ∀ j, j < 4 → M d (seg 1) (ev ps j) =
      Dsig.Spine.Sumcheck.eqEval ((List.range (dn ps)).map fun i => GatesSound.X d (seg 0) (32 * j + i))
        (rhoOf d (seg 0) ps) := by
    intro j hj
    rw [rhoOf, eqEval_range h2]
    have c := chain_prod (fun i => M d (seg 1) (kN ps + 1 + j * dn ps + i))
      (fun i => M d (seg 1) (2 + (j * (dn ps + 1) + i)) + M d (seg 1) (bN ps + 4 + i) + 1) 1 (dn ps)
      (fun i hi => by
        rw [eq_cells hall hd hone j i hj hi]
        by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false, one]) (dn ps - 1) (by omega)
    simp only [ev]
    rw [c, show dn ps - 1 + 1 = dn ps by omega]
    have : ∀ t, t < dn ps → M d (seg 1) (2 + (j * (dn ps + 1) + t)) + M d (seg 1) (bN ps + 4 + t) + 1 =
        1 + GatesSound.X d (seg 0) (32 * j + t) + V d (seg 0) ps (10 + t) := by
      intro t ht
      rw [read_prior seg h j t hj (by omega), rd (4 + t) (bN ps + 4 + t) (10 + t) (hsl _ (by omega)) (by omega) (by omega)]
      grind
    rw [prodTo_congr this]; grind
  -- eq(tau, r)
  have hQ : M d (seg 1) (kN ps + 1 + 4 * dn ps + (mn ps - 1)) =
      Dsig.Spine.Sumcheck.eqEval (tauOf d (seg 0) ps) (rOf d (seg 0) ps) := by
    rw [tauOf, rOf, eqEval_range h2]
    have c := chain_prod (fun i => M d (seg 1) (kN ps + 1 + 4 * dn ps + i))
      (fun i => M d (seg 1) (bN ps + 4 + dn ps + i) + M d (seg 1) (bN ps + 4 + dn ps + mn ps + i) + 1) 1 (mn ps)
      (fun i hi => by
        rw [eqT_cells hall hd hone i hi]
        by_cases h0 : i = 0 <;> simp only [h0, ite_true, ite_false, one]) (mn ps - 1) (by omega)
    rw [c, show mn ps - 1 + 1 = mn ps by omega]
    have : ∀ t, t < mn ps → M d (seg 1) (bN ps + 4 + dn ps + t) + M d (seg 1) (bN ps + 4 + dn ps + mn ps + t) + 1 =
        1 + V d (seg 0) ps (10 + dn ps + t) + V d (seg 0) ps (10 + dn ps + mn ps + t) := by
      intro t ht
      rw [rd (4 + dn ps + t) (bN ps + 4 + dn ps + t) (10 + dn ps + t) (hsl _ (by omega)) (by omega) (by omega),
        rd (4 + dn ps + mn ps + t) (bN ps + 4 + dn ps + mn ps + t) (10 + dn ps + mn ps + t) (hsl _ (by omega)) (by omega) (by omega)]
      grind
    rw [prodTo_congr this]; grind
  -- suffix r n
  have hR : ∀ t, t < mn ps → M d (seg 1) (bN ps + 4 + dn ps + mn ps + t) = V d (seg 0) ps (10 + dn ps + mn ps + t) :=
    fun t ht => rd (4 + dn ps + mn ps + t) (bN ps + 4 + dn ps + mn ps + t) (10 + dn ps + mn ps + t) (hsl _ (by omega)) (by omega) (by omega)
  have hS : ∀ u, u < mn ps → M d (seg 1) (kN ps + 1 + 4 * dn ps + mn ps + u) =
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
  have hT : ∀ m, m < kn ps → M d (seg 1) (h0N ps + 7 + 2 * m) =
      (V d (seg 0) ps (10 + dn ps + 2 * mn ps + 3 * m) * V d (seg 0) ps (10 + dn ps + 2 * mn ps + 3 * m + 1) +
        V d (seg 0) ps (10 + dn ps + 2 * mn ps + 3 * m + 2)) * suffix (rOf d (seg 0) ps) (nv ps m) := by
    intro m hm
    obtain ⟨r0, r1⟩ := region_cells hall hd m hm
    have t0 := rd (4 + dn ps + 2 * mn ps + 3 * m) (tc ps m 0) _ (hsl _ (by omega)) (by simp only [tc]; omega) rfl
    have t1 := rd (4 + dn ps + 2 * mn ps + 3 * m + 1) (tc ps m 1) _ (hsl _ (by omega)) (by simp only [tc]; omega) rfl
    have t2 := rd (4 + dn ps + 2 * mn ps + 3 * m + 2) (tc ps m 2) _ (hsl _ (by omega)) (by simp only [tc]; omega) rfl
    rw [r1, r0, t0, t1, t2, hSn]
    simp only [show 6 + (4 + dn ps + 2 * mn ps + 3 * m) = 10 + dn ps + 2 * mn ps + 3 * m by omega,
      show 6 + (4 + dn ps + 2 * mn ps + 3 * m + 1) = 10 + dn ps + 2 * mn ps + 3 * m + 1 by omega,
      show 6 + (4 + dn ps + 2 * mn ps + 3 * m + 2) = 10 + dn ps + 2 * mn ps + 3 * m + 2 by omega]
  -- Horner's rule over the terms
  have alpha := rd 2 (bN ps + 2) 8 (hsl _ (by omega)) rfl rfl
  have hTot : M d (seg 1) (cond (kn ps - 1 == 0) (h0N ps + 7) (h0N ps + 6 + 2 * kn ps + (kn ps - 2))) =
      sumTo (fun i => V d (seg 0) ps 8 ^ i * M d (seg 1) (h0N ps + 7 + 2 * i)) (kn ps) := by
    by_cases h1 : kn ps = 1
    · have : (kn ps - 1 == 0) = true := by simp only [beq_iff_eq]; omega
      simp only [h1, sumTo, Semiring.pow_zero]
      grind
    · have : (kn ps - 1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [this, Bool.cond_false]
      have ht := horner_top (V d (seg 0) ps 8) (fun i => M d (seg 1) (h0N ps + 7 + 2 * i))
        (fun t => M d (seg 1) (h0N ps + 6 + 2 * kn ps + t)) (kn ps) (by omega)
        (by
          have := outer_cells hall hd 0 (by omega)
          simp only [ite_true] at this
          rw [this, alpha, show kn ps - 2 - 0 = kn ps - 2 by omega])
        (fun t ht => by
          have := outer_cells hall hd (t + 1) (by omega)
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
          rw [this, alpha, show kn ps - 2 - (t + 1) = kn ps - 3 - t by omega])
      exact ht
  have chk := outer_check hall hd
  rw [hQ, hTot, rd 3 (bN ps + 3) 9 (hsl _ (by omega)) rfl rfl] at chk
  refine ⟨?_, ?_, ?_⟩
  · simp only [outerExpected, nsOf, finalsOf, List.zip_map', sumIdx_range]
    have e : sumTo (fun m => (V d (seg 0) ps (10 + dn ps + 2 * mn ps + 3 * m) *
          V d (seg 0) ps (10 + dn ps + 2 * mn ps + 3 * m + 1) + V d (seg 0) ps (10 + dn ps + 2 * mn ps + 3 * m + 2)) *
        (pow (V d (seg 0) ps 8) m * Dsig.Spine.Sumcheck.eqEval (tauOf d (seg 0) ps) (rOf d (seg 0) ps) *
          suffix (rOf d (seg 0) ps) (nv ps m))) (kn ps) =
        Dsig.Spine.Sumcheck.eqEval (tauOf d (seg 0) ps) (rOf d (seg 0) ps) *
          sumTo (fun i => V d (seg 0) ps 8 ^ i * M d (seg 1) (h0N ps + 7 + 2 * i)) (kn ps) := by
      rw [sumTo_mul_left]
      exact sumTo_congr fun m hm => by rw [hT m hm, pow_eq]; grind
    rw [e]; grind
  · have t := target_cells hall hd
    simp only [priorsOf, sumIdx_range, sumTo, pow, pv] at t ⊢
    rw [t.2.2, t.2.1, t.1, rd 0 (bN ps) 6 (hsl _ (by omega)) (by omega) rfl]
    rw [read_prior seg h 0 (dn ps) (by omega) (Nat.le_refl _), read_prior seg h 1 (dn ps) (by omega) (Nat.le_refl _),
      read_prior seg h 2 (dn ps) (by omega) (Nat.le_refl _), read_prior seg h 3 (dn ps) (by omega) (Nat.le_refl _)]
    grind
  · have t := weight_cells hall hd
    simp only [priorWeight, priorsOf, sumIdx_range, sumTo, pow] at t ⊢
    rw [t.2.2, t.2.1, t.1, rd 0 (bN ps) 6 (hsl _ (by omega)) (by omega) rfl, hE 0 (by omega), hE 1 (by omega),
      hE 2 (by omega), hE 3 (by omega)]
    grind

/-! ## `tail` and the whole finish -/

/-- `head`'s target is the inner chain's first claim. -/
theorem target_link (seg : Nat → Seg) (h : (head.piece ps).Holds d seg) :
    GatesSound.X d (seg 0) (g ps 4) = M d (seg 1) (h0N ps + 2) := by
  have hl : targetLink.inst ps [] ∈ (head.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, head]
    exact List.mem_filterMap.2 ⟨.link (targetLink.inst ps []), mem_appR (mem_appR (mem_one _)), rfl⟩
  have hp := h.2 _ hl 0 (by simp [targetLink, TLink.inst])
  rw [X_eq]
  refine (M_link fun t ht => ?_).symm
  have := hp _ (mem_range (j := t) (by simp [Ex.eval]; omega) (mem_one _))
  have e1 : (8 * hT 2 + Forest.v 0).eval ps [t] = 8 * (h0N ps + 2) + t := by cev <;> om
  have e2 : (8 * initSlot + Forest.v 0).eval ps [t] = 8 * g ps 4 + t := by cev
  simp only [targetLink, TLink.inst, pairInst, e1, e2] at this
  simp only [Ex.eval, Nat.zero_mul, Nat.zero_add] at this
  exact this

theorem tail_spec (hd : d.Lawful) (seg : Nat → Seg) (h : (tail.piece ps).Holds d seg) :
    GatesSound.X d (seg 0) (g ps 5) = M d (seg 1) (h0N ps + 5) * M d (seg 1) (bN ps + 1) := by
  have hreg : tailRegion.inst ps [] ∈ (tail.piece ps).regions := by
    simp only [Piece.regions, Tmpl.piece, tail]
    exact List.mem_filterMap.2 ⟨.region (tailRegion.inst ps []), mem_appR (mem_one _), rfl⟩
  have hrow := (h.1 _ hreg).1 ((ccheck [hW 2] [table] [tailBase]).inst ps []) (by simp [tailRegion, TRegion.inst, Many.eval])
  have hl : tailLink.inst ps [] ∈ (tail.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, tail]
    exact List.mem_filterMap.2 ⟨.link (tailLink.inst ps []), mem_appL (mem_one _), rfl⟩
  have hp := h.2 _ hl 0 (by simp [tailLink, TLink.inst])
  have l1 : M d (seg 0) (g ps 5) = M d (seg 1) (h0N ps + 6 + 3 * kn ps - 1) := M_link fun t ht => by
    have := hp _ (mem_range (j := t) (by simp [Ex.eval]; omega) (mem_one _))
    have e1 : (8 * finalSlot + Forest.v 0).eval ps [t] = 8 * g ps 5 + t := by cev
    have e2 : (8 * tailBase + Forest.v 0).eval ps [t] = 8 * (h0N ps + 6 + 3 * kn ps - 1) + t := by cev <;> om
    simp only [tailLink, TLink.inst, pairInst, e1, e2] at this
    simp only [Ex.eval, Nat.zero_mul, Nat.zero_add] at this
    exact this
  have c := ccheck_at (w := seg 1) (A := [h0N ps + 5]) (B := [bN ps + 1]) (Cs := [h0N ps + 6 + 3 * kn ps - 1]) hd
    (by simpa [tailRegion, TRegion.inst, Ex.eval] using hrow) (by idx) (by idx) (by idx)
  simp only [mv_cons, mv_nil] at c
  rw [X_eq, l1]
  have b := hd.char2 (M d (seg 1) (h0N ps + 5) * M d (seg 1) (bN ps + 1))
  grind

/-- **The claims finish.** On every table satisfying `head` and `tail` at the
    same parameter words, with at least one inner round, one outer round and
    one region:

    * the outer terminal check: `outerExpected` of the regions' `outer_vars`
      and finals at `tau`, `r`, `alpha` and `f_outer` is zero;
    * the inner target: the inner chain's first claim is cell 0 plus
      `Σ_i alpha_in^i v_i` over the prior claims (`hidden`'s prior part);
    * the final equation: the chain's last claim `f` and `table_val` satisfy
      `f + table_val (cell 1 + priorWeight priors alpha_in rho) = 0`.

    These are the premises of `Dsig.Verifier.UnifiedDyn.dyn_of`'s terminal
    check (`outer`) and final equation at `w` = cell 1, with the inner
    sum-check's claim `hidden + c` when cell 0 is `hidden + c` less the prior
    part. Who discharges the hypotheses: `hd`, `hone` the reading of
    `BinExt320` words; `hdim`, `hmx`, `hk` the parameter words
    `standard_claims.rs` passes (it refuses a child without inner rounds, outer
    rounds or word regions). Cells 0 and 1 are the target piece's total and
    the cycle fold's weight (`Dsig.Sheetpan.TargetSound.total_eq`, `cycle.rs`). -/
theorem finish_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (seg : Nat → Seg)
    (hh : (head.piece ps).Holds d seg) (ht : (tail.piece ps).Holds d seg)
    (hdim : 0 < dn ps) (hmx : 0 < mn ps) (hk : 0 < kn ps) :
    outerExpected (nsOf ps) (finalsOf d (seg 0) ps) (tauOf d (seg 0) ps) (rOf d (seg 0) ps) (V d (seg 0) ps 8)
        (V d (seg 0) ps 9) = 0 ∧
    V d (seg 0) ps 4 =
      M d (seg 1) 0 + sumIdx (fun i (z : List F × F) => pow (V d (seg 0) ps 6) i * z.2) 0 (priorsOf d (seg 0) ps) ∧
    V d (seg 0) ps 5 + V d (seg 0) ps 7 *
      (M d (seg 1) 1 + priorWeight (priorsOf d (seg 0) ps) (V d (seg 0) ps 6) (rhoOf d (seg 0) ps)) = 0 := by
  obtain ⟨o, t, w⟩ := head_spec hd hone seg hh hdim hmx hk
  have i := target_link seg hh
  have f := tail_spec hd seg ht
  have tab := read_at' seg hh 1 (bN ps + 1) 7 (by simp only [nSl]; omega) rfl rfl
  refine ⟨o, ?_, ?_⟩
  · rw [show V d (seg 0) ps 4 = GatesSound.X d (seg 0) (g ps 4) from rfl, i, t]
  · rw [show V d (seg 0) ps 5 = GatesSound.X d (seg 0) (g ps 5) from rfl, f, w, tab]
    have := hd.char2 ((M d (seg 1) 1 + priorWeight (priorsOf d (seg 0) ps) (V d (seg 0) ps 6) (rhoOf d (seg 0) ps)) *
      V d (seg 0) ps 7)
    grind

end spec

/-! ## `lift` -/

section lift
variable {F : Type} [CommRing F] {d : Decode F} {ps : List Nat}

/-- Parameter word `t` of prior claim `j`. -/
def lw (ps : List Nat) (j t : Nat) : Nat := g ps (2 + 5 * j + t)

macro "lev" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [ev_ite, ev_bit, Ex.eval.eq_1,
  Ex.eval.eq_2, Ex.eval.eq_3, Ex.eval.eq_4, Ex.eval.eq_5, Ex.eval.eq_6, Ex.eval.eq_7, Ex.eval.eq_8, Ex.eval.eq_9,
  Ex.eval.eq_10, Ex.eval.eq_13, Lift.dim, Lift.cw, Lift.srcSeg, Lift.low, Lift.bits, Lift.valSlot, Lift.srcSlot,
  Lift.pt, Lift.later, Lift.bitE, Claims.stride, Forest.P, Forest.v, eval_add, eval_sub, eval_mul, eval_ofNat,
  List.getD_cons_zero, List.getD_cons_succ, lw, g] $(loc)?)

theorem mem_when {α β : Type} {inst : List Nat → List Nat → α → β} {env : List Nat} {c : Ex} {body : Many α}
    {y : β} (hc : c.eval ps env ≠ 0) (h : y ∈ body.eval inst ps env) : y ∈ (Many.when c body).eval inst ps env := by
  simp only [Many.eval, hc, ite_false]; exact h

/-- What `lift` states: prior claim `j`'s first `low` coordinates and its value
    are the source segment's slots, and each later coordinate below `dim` is
    one or zero as its bit says. Who discharges `hd`, `hone`: the reading of
    `BinExt320` words. -/
theorem lift_spec (hd : d.Lawful) (seg : Nat → Seg) (h : (Lift.template.piece ps).Holds d seg) (j : Nat)
    (hj : j < 4) :
    (∀ i, i < lw ps j 1 →
      GatesSound.X d (seg 0) (32 * j + i) = GatesSound.X d (seg (lw ps j 0)) (g ps (lw ps j 4 + i))) ∧
    (∀ i, lw ps j 1 ≤ i → i < g ps 1 →
      GatesSound.X d (seg 0) (32 * j + i) =
        if (lw ps j 2).testBit (i - lw ps j 1) then d.ext 1 0 0 0 0 else 0) ∧
    GatesSound.X d (seg 0) (32 * j + g ps 1) = GatesSound.X d (seg (lw ps j 0)) (lw ps j 3) := by
  have hl : Lift.link.inst ps [j] ∈ (Lift.template.piece ps).links := by
    simp only [Piece.links, Tmpl.piece, Lift.template]
    exact List.mem_filterMap.2 ⟨.link (Lift.link.inst ps [j]),
      mem_appL (mem_range (j := j) (by simp [Ex.eval]; omega) (mem_one _)), rfl⟩
  have hp := h.2 _ hl 0 (by simp [Lift.link, TLink.inst])
  have hseg : (Lift.link.inst ps [j]).srcSeg = lw ps j 0 := by simp only [Lift.link, TLink.inst]; lev
  have hreg : Lift.region.inst ps [] ∈ (Lift.template.piece ps).regions := by
    simp only [Piece.regions, Tmpl.piece, Lift.template]
    exact List.mem_filterMap.2 ⟨.region (Lift.region.inst ps []), mem_appR (mem_one _), rfl⟩
  have hall : ∀ r ∈ Lift.rows.eval TRow.inst ps [], r.Holds d 7 (seg 0) := by
    have := (h.1 _ hreg).1
    simpa [Lift.region, TRegion.inst, Ex.eval] using this
  refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, ?_⟩
  · rw [X_eq, X_eq]
    refine (M_link fun t ht => ?_).symm
    have := hp _ (mem_appL (mem_range (j := i) (by lev; simp only [lw, g] at hi; omega) (mem_range (j := t) (by simp [Ex.eval]; omega)
      (mem_one _))))
    have e1 : (8 * Lift.srcSlot (Forest.v 2) (Forest.v 1) + Forest.v 0).eval ps [t, i, j] =
        8 * g ps (lw ps j 4 + i) + t := by lev
    have e2 : (8 * Lift.pt (Forest.v 2) (Forest.v 1) + Forest.v 0).eval ps [t, i, j] = 8 * (32 * j + i) + t := by
      lev
    rw [hseg] at this
    simp only [Lift.link, TLink.inst, pairInst, e1, e2] at this
    simp only [Ex.eval, Nat.zero_mul, Nat.zero_add] at this
    exact this
  · rw [X_eq]
    have hw : Lift.later.eval ps [i, j] ≠ 0 := by
      lev; have : (g ps (2 + 5 * j + 1) - i == 0) = true := by simp only [beq_iff_eq, lw] at h1 ⊢; omega
      simp only [g] at this; rw [this]; decide
    have dst : ∀ b : Bool, (Lift.fixRow b).inst ps [i, j] ∈ Lift.rows.eval TRow.inst ps [] →
        M d (seg 0) (32 * j + i) = Limbs.eval d (if b then Forest.one else {}) := by
      intro b hb
      have r := gate_eq hd (hall _ hb) (l := 0) (by simp [Ex.eval])
      rw [lin_eval hd] at r
      simp only [tsum, List.foldr_nil] at r
      rw [limbs_zero hd] at r
      have te : Term.eval d 7 (seg 0) 0 ((Lift.s (Lift.pt (Forest.v 1) (Forest.v 0))).inst ps [i, j]) =
          M d (seg 0) (32 * j + i) := by
        simp only [Lift.s, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, Option.map]
        lev
        rw [hd.frob, cell_idx (d := d) 7 0 (32 * j + i) (32 * j + i) (seg 0) (by omega), Nat.pow_zero,
          Semiring.pow_one]
      rw [← te, r]; grind
    have mem := fun (b : Bool) (hb : (Lift.fixRow b).inst ps [i, j] ∈
        (Many.app (.when Lift.bitE (.one (Lift.fixRow true)))
          (.when (.ite Lift.bitE 0 1) (.one (Lift.fixRow false)))).eval TRow.inst ps [i, j]) =>
      dst b (mem_range (j := j) (by simp [Ex.eval]; omega) (mem_range (j := i) (by lev; simp only [g] at h2; omega) (mem_when hw hb)))
    by_cases hb : (lw ps j 2).testBit (i - lw ps j 1)
    · rw [mem true (mem_appL (mem_when (by lev; simp only [lw, g] at hb; rw [hb]; decide) (mem_one _)))]
      simp only [hb, ite_true]; rfl
    · rw [mem false (mem_appR (mem_when (by lev; simp only [lw, g] at hb; simp only [hb]; decide) (mem_one _)))]
      simp only [hb, Bool.false_eq_true, ite_false, limbs_zero hd]
  · rw [X_eq, X_eq]
    refine (M_link fun t ht => ?_).symm
    have := hp _ (mem_appR (mem_range (j := t) (by simp [Ex.eval]; omega) (mem_one _)))
    have e1 : (8 * Lift.valSlot (Forest.v 1) + Forest.v 0).eval ps [t, j] = 8 * lw ps j 3 + t := by lev
    have e2 : (8 * Lift.pt (Forest.v 1) Lift.dim + Forest.v 0).eval ps [t, j] = 8 * (32 * j + g ps 1) + t := by
      lev
    rw [hseg] at this
    simp only [Lift.link, TLink.inst, pairInst, e1, e2] at this
    simp only [Ex.eval, Nat.zero_mul, Nat.zero_add] at this
    exact this

end lift

#assert_std_axioms head_spec target_link tail_spec finish_spec lift_spec

end Dsig.Sheetpan.ClaimsSound
