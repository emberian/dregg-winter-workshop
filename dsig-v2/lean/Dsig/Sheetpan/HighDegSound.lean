import Dsig.Sheetpan.HighDeg
import Dsig.Sheetpan.ChainSound

/-!
# `Dsig.Sheetpan.HighDegSound`: what the degree-8 rounds compute

`deg8_chain`: wherever the rows of `HighDeg.deg8` at parameter words
`[lv, base, count]` hold over a region with eight slots to a lane,
`dsig_field::sumcheck`'s degree-8 rounds (`Sumcheck.rounds`: `reduce_round`
with `poly::interpolate_at` and its batch inversion) accept the lanes'
`[p0, p2, …, p8]` messages from the claim at lane `base`, each at the
challenge in its slot 1, and reduce it to the claim at lane `base + count`.

`interp_eq` is the step that is not a rewrite: `interpolate_at`'s batch
inverse times the other denominators is the barycentric weight.
-/

namespace Dsig.Sheetpan.HighDegSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.HighDeg

set_option autoImplicit false

variable {F : Type} [CommRing F]

/-! ## Barycentric form of `interpolate_at` -/

section bary
variable (f : Nat → F)

theorem foldl_mul_assoc (a : F) : ∀ l : List Nat,
    l.foldl (fun acc j => acc * f j) a = a * l.foldl (fun acc j => acc * f j) 1
  | [] => by simp; grind
  | x :: xs => by
    simp only [List.foldl_cons]
    rw [foldl_mul_assoc (a * f x) xs, foldl_mul_assoc (1 * f x) xs]; grind

/-- The product over `range n` is factor `i` times the product of the others. -/
theorem range_prod_split : ∀ n i, i < n →
    (List.range n).foldl (fun acc j => acc * f j) 1 = f i * Spine.Sumcheck.prodExcept n i f
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [Spine.Sumcheck.prodExcept, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.filter_append]
    by_cases hi : i = n
    · subst hi
      have : (List.range i).filter (· ≠ i) = List.range i :=
        List.filter_eq_self.2 fun j hj => by simp at hj; simp; omega
      simp [this]; grind
    · have ih := range_prod_split n i (by omega)
      simp only [Spine.Sumcheck.prodExcept] at ih
      simp [hi, ih]; grind

end bary

/-- **`interpolate_at` is the barycentric sum.** With weights `wt i`
    inverting the denominators `Π_{j ≠ i} (node i - node j)` and `inv`
    inverting their product, the batch-inverted interpolation of `evals`
    (length `n ≥ 2`) at `r` is `Σ_i evals[i] · wt i · Π_{j ≠ i} (r - node j)`. -/
theorem interp_eq (node : Nat → F) (inv : F → F) (wt : Nat → F) (evals : List F) (r : F)
    (hn : 2 ≤ evals.length)
    (hw : ∀ i, i < evals.length → wt i * Spine.Sumcheck.prodExcept evals.length i (fun j => node i - node j) = 1)
    (hinv : inv ((List.range evals.length).foldl (fun acc i => acc *
        Spine.Sumcheck.prodExcept evals.length i (fun j => node i - node j)) 1) *
      (List.range evals.length).foldl (fun acc i => acc *
        Spine.Sumcheck.prodExcept evals.length i (fun j => node i - node j)) 1 = 1) :
    Spine.Sumcheck.interpolateAt node inv evals r =
      (List.range evals.length).foldl (fun acc i =>
        acc + evals.getD i 0 * wt i * Spine.Sumcheck.prodExcept evals.length i fun j => r - node j) 0 := by
  match evals, hn with
  | a :: b :: rest, _ =>
    simp only [Spine.Sumcheck.interpolateAt]
    generalize (a :: b :: rest) = ev at hw hinv ⊢
    obtain ⟨D, hD⟩ : ∃ D, (List.range ev.length).foldl (fun acc i => acc *
        Spine.Sumcheck.prodExcept ev.length i (fun j => node i - node j)) 1 = D := ⟨_, rfl⟩
    rw [hD] at hinv
    have key : ∀ i, i < ev.length →
        inv D * Spine.Sumcheck.prodExcept ev.length i (fun i => Spine.Sumcheck.prodExcept ev.length i
          fun j => node i - node j) = wt i := by
      intro i hi
      have hs := range_prod_split (fun i => Spine.Sumcheck.prodExcept ev.length i fun j => node i - node j)
        ev.length i hi
      rw [hD] at hs
      have := hw i hi
      generalize Spine.Sumcheck.prodExcept ev.length i (fun i => Spine.Sumcheck.prodExcept ev.length i
        fun j => node i - node j) = pe at hs ⊢
      generalize Spine.Sumcheck.prodExcept ev.length i (fun j => node i - node j) = di at hs this
      calc inv D * pe = inv D * pe * (wt i * di) := by rw [this]; grind
        _ = wt i * (inv D * D) := by rw [hs]; grind
        _ = wt i := by rw [hinv]; grind
    have hfold : ∀ (l : List Nat) (acc : F), (∀ i ∈ l, i < ev.length) →
        l.foldl (fun acc i => acc + ev.getD i 0 * (inv D * Spine.Sumcheck.prodExcept ev.length i (fun i =>
          Spine.Sumcheck.prodExcept ev.length i fun j => node i - node j)) *
          Spine.Sumcheck.prodExcept ev.length i fun j => r - node j) acc =
        l.foldl (fun acc i => acc + ev.getD i 0 * wt i * Spine.Sumcheck.prodExcept ev.length i fun j => r - node j)
          acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x xs ih =>
        intro acc hl
        simp only [List.foldl_cons]
        rw [key x (hl x (by simp))]
        exact ih _ fun i hi => hl i (by simp [hi])
    rw [hD]
    exact hfold _ 0 fun i hi => by simpa using hi

/-! ## The rows of one round -/

variable {d : Decode F} {w : Seg}

variable (d w) in
/-- Cell `t` of round `k` of the layout from `base`. -/
def bt (base k : Nat) (t : BT) : F := d.frob t.frob (ChainSound.C d w (base + stride * t.blk + t.off + k) t.slot)

variable (d w) in
/-- Form `f` at round `k` of the layout from `base`. -/
def bf (base k : Nat) (f : BF) : F := f.1.foldr (fun t acc => bt d w base k t + acc) (Limbs.eval d f.2)

omit [CommRing F] in
theorem term_bt (base at' k : Nat) (ps : List Nat) (hb : ps.getD 1 0 = base) (t : BT) :
    Term.eval d 3 w (base + stride * at' + k) ((BT.term at' t).inst ps []) = bt d w base k t := by
  simp only [BT.term, bt, ChainSound.C]
  split
  · next he =>
    simp only [TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, Ex.eval, Option.map_none]
    congr 2; omega
  · simp only [TTerm.inst, TLane.inst, off, Term.eval, LaneRef.resolve, Ex.eval, Option.map_none]
    congr 2
    omega

theorem lin_bf (hd : d.Lawful) (base at' k : Nat) (ps : List Nat) (hb : ps.getD 1 0 = base) (f : BF) :
    ((BF.lin at' f).inst ps []).eval d 3 w (base + stride * at' + k) = bf d w base k f := by
  simp only [BF.lin, TLin.inst, ite_true, Lin.eval_canon d hd]
  simp only [Lin.eval, List.foldr_map, bf]
  congr 1
  funext t acc
  rw [term_bt base at' k ps hb]

/-- A row `mulRow at a b c` at round `k < count`: `a * b + c = 0`. -/
theorem mulRow_holds (hd : d.Lawful) (ps : List Nat) (at' : Nat) (a b c : BF)
    (h : ((mulRow at' a b c).inst ps []).Holds d 3 w) (k : Nat) (hk : k < ps.getD 2 0) :
    bf d w (ps.getD 1 0) k a * bf d w (ps.getD 1 0) k b + bf d w (ps.getD 1 0) k c = 0 := by
  have := h (ps.getD 1 0 + stride * at' + k) (by simp [mulRow, TRow.inst, Ex.eval, P])
    (by simp only [List.getD_eq_getElem?_getD] at hk; simp [mulRow, TRow.inst, Ex.eval, P]; omega)
  simp only [mulRow, TRow.inst] at this
  rwa [lin_bf hd _ _ _ ps rfl, lin_bf hd _ _ _ ps rfl, lin_bf hd _ _ _ ps rfl] at this

/-! ## Degree 8 -/

/-- `rowsOf 8`, written out: the product cells from slot 0 of block 2. -/
def rows8 : List TRow :=
  let w8 := fun j => cst (weight 8 j)
  [mulRow 2 (qPair 0) (qPair 1) (bc 2 0),
   mulRow 2 (qPair 2) (qPair 3) (bc 2 1),
   mulRow 2 (bc 2 0) (bc 2 1) (bc 2 2),
   mulRow 2 (bc 2 1) (rPlus (node 8)) (bc 2 3),
   mulRow 2 (bc 2 0) (rPlus (node 8)) (bc 2 4),
   mulRow 2 (qPair 1) (bc 2 3) (bc 2 5),
   mulRow 2 (qPair 0) (bc 2 3) (bc 2 6),
   mulRow 2 (qPair 3) (bc 2 4) (bc 2 7),
   mulRow 3 (qPair 2) (bc 2 4) (bc 3 0),
   mulRow 3 (y 0) (w8 0) (bc 3 1),
   mulRow 3 (y 1) (w8 1) (bc 3 2),
   mulRow 3 ((bc 3 1).add (bc 3 2)) (rPlus (node 0)) (bc 3 3),
   mulRow 3 ((bc 3 1).add (bc 3 3)) (bc 2 5) (bc 3 4),
   mulRow 3 (y 2) (w8 2) (bc 3 5),
   mulRow 3 (y 3) (w8 3) (bc 3 6),
   mulRow 3 ((bc 3 5).add (bc 3 6)) (rPlus (node 2)) (bc 3 7),
   mulRow 4 ((bc 3 5).add (bc 3 7)) (bc 2 6) (bc 4 0),
   mulRow 4 (y 4) (w8 4) (bc 4 1),
   mulRow 4 (y 5) (w8 5) (bc 4 2),
   mulRow 4 ((bc 4 1).add (bc 4 2)) (rPlus (node 4)) (bc 4 3),
   mulRow 4 ((bc 4 1).add (bc 4 3)) (bc 2 7) (bc 4 4),
   mulRow 4 (y 6) (w8 6) (bc 4 5),
   mulRow 4 (y 7) (w8 7) (bc 4 6),
   mulRow 4 ((bc 4 5).add (bc 4 6)) (rPlus (node 6)) (bc 4 7),
   mulRow 5 ((bc 4 5).add (bc 4 7)) (bc 3 0) (bc 5 0),
   mulRow 5 (y 8) (w8 8) (bc 5 1),
   mulRow 5 (bc 5 1) (bc 2 2)
     ((((nextClaim.add (bc 3 4)).add (bc 4 0)).add (bc 4 4)).add (bc 5 0))]

theorem rows8_eq : rowsOf 8 = rows8 := by rfl

theorem rows8_holds (ps : List Nat) (h : ∀ r ∈ ((region 8).inst ps []).rows, r.Holds d 3 w) :
    ∀ r ∈ rows8, (r.inst ps []).Holds d 3 w := by
  rw [← rows8_eq]
  refine ChainSound.rows_of_region (rowsOf 8) ?_ (P 0) ps h
  intro r hr; rw [rows8_eq] at hr
  simp only [rows8, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h <;> subst h <;> rfl

variable (F) in
/-- The pair products `(r - x_{2m}) (r - x_{2m+1})`. -/
def G (E : Nat → F) (m : Nat) : F := E (2 * m) * E (2 * m + 1)

/-- The products of the other factors of pair `m` (`4`: of all but `x_8`),
    parenthesized as the rows build them. -/
def Q (E : Nat → F) : Nat → F
  | 0 => G F E 1 * ((G F E 2 * G F E 3) * E 8)
  | 1 => G F E 0 * ((G F E 2 * G F E 3) * E 8)
  | 2 => G F E 3 * ((G F E 0 * G F E 1) * E 8)
  | 3 => G F E 2 * ((G F E 0 * G F E 1) * E 8)
  | _ => (G F E 0 * G F E 1) * (G F E 2 * G F E 3)

theorem prods (E : Nat → F) :
    Spine.Sumcheck.prodExcept 9 0 E = E 1 * Q E 0 ∧ Spine.Sumcheck.prodExcept 9 1 E = E 0 * Q E 0 ∧
    Spine.Sumcheck.prodExcept 9 2 E = E 3 * Q E 1 ∧ Spine.Sumcheck.prodExcept 9 3 E = E 2 * Q E 1 ∧
    Spine.Sumcheck.prodExcept 9 4 E = E 5 * Q E 2 ∧ Spine.Sumcheck.prodExcept 9 5 E = E 4 * Q E 2 ∧
    Spine.Sumcheck.prodExcept 9 6 E = E 7 * Q E 3 ∧ Spine.Sumcheck.prodExcept 9 7 E = E 6 * Q E 3 ∧
    Spine.Sumcheck.prodExcept 9 8 E = Q E 4 := by
  simp only [Spine.Sumcheck.prodExcept, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, Q, G]
  simp only [List.filter, List.foldl_cons, List.foldl_nil, decide_eq_true_eq, ne_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- The product of `interpolate_at`'s nine denominators. -/
def D9 (nd : Nat → F) : F :=
  (List.range 9).foldl (fun acc i => acc * Spine.Sumcheck.prodExcept 9 i (fun j => nd i - nd j)) 1

variable (d w) in
/-- The message `[p0, p2, …, p8]` of round `k`. -/
def msg8 (base k : Nat) : List F :=
  [ChainSound.C d w (base + k) 2, ChainSound.C d w (base + k) 3, ChainSound.C d w (base + k) 4,
   ChainSound.C d w (base + k) 5, ChainSound.C d w (base + k) 6, ChainSound.C d w (base + k) 7,
   ChainSound.C d w (base + 32 + k) 0, ChainSound.C d w (base + 32 + k) 1]

omit [CommRing F] in
theorem eq_of_add' {F : Type} [CommRing F] {d : Decode F} (hd : d.Lawful) {m n : F} (h : m + n = 0) : n = m :=
  ChainSound.eq_of_add hd h

omit [CommRing F] in
theorem close_eq {F : Type} [CommRing F] {d : Decode F} (hd : d.Lawful) {a nx rest : F}
    (h : a + (nx + rest) = 0) : nx = a + rest := by
  have h1 := ChainSound.eq_of_add hd h
  have h2 := hd.char2 rest
  grind

/-- One degree-8 round: `reduce_round` accepts the lane's message from its
    claim at its challenge (slot 1) and returns the next lane's claim. The
    hypotheses are `deg8_chain`'s. -/
theorem deg8_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ rows8, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) (nd : Nat → F) (inv : F → F)
    (hX : ∀ m, m < 5 → Limbs.eval d (gfL (node (2 * m))) = nd (2 * m))
    (hP : ∀ m, m < 4 → nd (2 * m + 1) = nd (2 * m) + 1)
    (hC : ∀ m, m < 4 → Limbs.eval d (gfL (gadd (gmul (node (2 * m)) (node (2 * m))) (node (2 * m)))) =
      nd (2 * m) * nd (2 * m) + nd (2 * m))
    (hW : ∀ j, j < 9 → Limbs.eval d (gfL (weight 8 j)) * Spine.Sumcheck.prodExcept 9 j (fun i => nd j - nd i) = 1)
    (hinv : inv (D9 nd) * D9 nd = 1) :
    Spine.Sumcheck.reduceRound nd inv (ChainSound.C d w (ps.getD 1 0 + k) 0) (msg8 d w (ps.getD 1 0) k) 8
      (ChainSound.C d w (ps.getD 1 0 + k) 1) = some (ChainSound.C d w (ps.getD 1 0 + k + 1) 0) := by
  have on : ∀ at' a b c, mulRow at' a b c ∈ rows8 →
      bf d w (ps.getD 1 0) k a * bf d w (ps.getD 1 0) k b + bf d w (ps.getD 1 0) k c = 0 :=
    fun at' a b c hm => mulRow_holds hd ps at' a b c (h _ hm) k hk
  have e20 := on 2 (qPair 0) (qPair 1) (bc 2 0) (by simp [rows8])
  have e21 := on 2 (qPair 2) (qPair 3) (bc 2 1) (by simp [rows8])
  have e22 := on 2 (bc 2 0) (bc 2 1) (bc 2 2) (by simp [rows8])
  have e23 := on 2 (bc 2 1) (rPlus (node 8)) (bc 2 3) (by simp [rows8])
  have e24 := on 2 (bc 2 0) (rPlus (node 8)) (bc 2 4) (by simp [rows8])
  have e25 := on 2 (qPair 1) (bc 2 3) (bc 2 5) (by simp [rows8])
  have e26 := on 2 (qPair 0) (bc 2 3) (bc 2 6) (by simp [rows8])
  have e27 := on 2 (qPair 3) (bc 2 4) (bc 2 7) (by simp [rows8])
  have e30 := on 3 (qPair 2) (bc 2 4) (bc 3 0) (by simp [rows8])
  have e31 := on 3 (y 0) (HighDeg.cst (weight 8 0)) (bc 3 1) (by simp [rows8])
  have e32 := on 3 (y 1) (HighDeg.cst (weight 8 1)) (bc 3 2) (by simp [rows8])
  have e33 := on 3 ((bc 3 1).add (bc 3 2)) (rPlus (node 0)) (bc 3 3) (by simp [rows8])
  have e34 := on 3 ((bc 3 1).add (bc 3 3)) (bc 2 5) (bc 3 4) (by simp [rows8])
  have e35 := on 3 (y 2) (HighDeg.cst (weight 8 2)) (bc 3 5) (by simp [rows8])
  have e36 := on 3 (y 3) (HighDeg.cst (weight 8 3)) (bc 3 6) (by simp [rows8])
  have e37 := on 3 ((bc 3 5).add (bc 3 6)) (rPlus (node 2)) (bc 3 7) (by simp [rows8])
  have e40 := on 4 ((bc 3 5).add (bc 3 7)) (bc 2 6) (bc 4 0) (by simp [rows8])
  have e41 := on 4 (y 4) (HighDeg.cst (weight 8 4)) (bc 4 1) (by simp [rows8])
  have e42 := on 4 (y 5) (HighDeg.cst (weight 8 5)) (bc 4 2) (by simp [rows8])
  have e43 := on 4 ((bc 4 1).add (bc 4 2)) (rPlus (node 4)) (bc 4 3) (by simp [rows8])
  have e44 := on 4 ((bc 4 1).add (bc 4 3)) (bc 2 7) (bc 4 4) (by simp [rows8])
  have e45 := on 4 (y 6) (HighDeg.cst (weight 8 6)) (bc 4 5) (by simp [rows8])
  have e46 := on 4 (y 7) (HighDeg.cst (weight 8 7)) (bc 4 6) (by simp [rows8])
  have e47 := on 4 ((bc 4 5).add (bc 4 6)) (rPlus (node 6)) (bc 4 7) (by simp [rows8])
  have e50 := on 5 ((bc 4 5).add (bc 4 7)) (bc 3 0) (bc 5 0) (by simp [rows8])
  have e51 := on 5 (y 8) (HighDeg.cst (weight 8 8)) (bc 5 1) (by simp [rows8])
  have ecl := on 5 (bc 5 1) (bc 2 2)
    ((((nextClaim.add (bc 3 4)).add (bc 4 0)).add (bc 4 4)).add (bc 5 0)) (by simp [rows8])
  clear on h
  have f0 : ∀ x, d.frob 0 x = x := fun x => by rw [hd.frob]; grind
  have f1 : ∀ x, d.frob 1 x = x * x := fun x => by rw [hd.frob]; grind
  have z : Limbs.eval d ({} : Limbs) = 0 := hd.zero
  have zx : Limbs.xor ({} : Limbs) {} = {} := rfl
  have az : ∀ x : F, x + 0 = x := fun x => by grind
  simp (config := { decide := true }) only [bf, bt, qPair, bc, y, rPlus, HighDeg.cst, BF.add, nextClaim,
    List.foldr, f0, f1, stride, z, zx, az, List.cons_append, List.nil_append, Nat.reduceMul, Nat.add_zero,
    Nat.mul_zero, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.zero_add] at e20 e21 e22 e23 e24 e25 e26 e27 e30 e31 e32 e33 e34 e35 e36 e37 e40 e41 e42 e43 e44 e45 e46 e47 e50 e51 ecl
  rw [show ps.getD 1 0 + k + 1 = ps.getD 1 0 + 1 + k by omega]
  simp only [msg8]
  generalize ps.getD 1 0 = b at *
  generalize ChainSound.C d w (b + k) 0 = cl at *
  generalize ChainSound.C d w (b + k) 1 = r at *
  generalize ChainSound.C d w (b + k) 2 = p0 at *
  generalize ChainSound.C d w (b + k) 3 = p2 at *
  generalize ChainSound.C d w (b + k) 4 = p3 at *
  generalize ChainSound.C d w (b + k) 5 = p4 at *
  generalize ChainSound.C d w (b + k) 6 = p5 at *
  generalize ChainSound.C d w (b + k) 7 = p6 at *
  generalize ChainSound.C d w (b + 32 + k) 0 = p7 at *
  generalize ChainSound.C d w (b + 32 + k) 1 = p8 at *
  generalize ChainSound.C d w (b + 1 + k) 0 = nx at *
  generalize ChainSound.C d w (b + 64 + k) 0 = v20 at *
  generalize ChainSound.C d w (b + 64 + k) 1 = v21 at *
  generalize ChainSound.C d w (b + 64 + k) 2 = v22 at *
  generalize ChainSound.C d w (b + 64 + k) 3 = v23 at *
  generalize ChainSound.C d w (b + 64 + k) 4 = v24 at *
  generalize ChainSound.C d w (b + 64 + k) 5 = v25 at *
  generalize ChainSound.C d w (b + 64 + k) 6 = v26 at *
  generalize ChainSound.C d w (b + 64 + k) 7 = v27 at *
  generalize ChainSound.C d w (b + 96 + k) 0 = v30 at *
  generalize ChainSound.C d w (b + 96 + k) 1 = v31 at *
  generalize ChainSound.C d w (b + 96 + k) 2 = v32 at *
  generalize ChainSound.C d w (b + 96 + k) 3 = v33 at *
  generalize ChainSound.C d w (b + 96 + k) 4 = v34 at *
  generalize ChainSound.C d w (b + 96 + k) 5 = v35 at *
  generalize ChainSound.C d w (b + 96 + k) 6 = v36 at *
  generalize ChainSound.C d w (b + 96 + k) 7 = v37 at *
  generalize ChainSound.C d w (b + 128 + k) 0 = v40 at *
  generalize ChainSound.C d w (b + 128 + k) 1 = v41 at *
  generalize ChainSound.C d w (b + 128 + k) 2 = v42 at *
  generalize ChainSound.C d w (b + 128 + k) 3 = v43 at *
  generalize ChainSound.C d w (b + 128 + k) 4 = v44 at *
  generalize ChainSound.C d w (b + 128 + k) 5 = v45 at *
  generalize ChainSound.C d w (b + 128 + k) 6 = v46 at *
  generalize ChainSound.C d w (b + 128 + k) 7 = v47 at *
  generalize ChainSound.C d w (b + 160 + k) 0 = v50 at *
  generalize ChainSound.C d w (b + 160 + k) 1 = v51 at *
  have two : (2 : F) = 0 := by have := hd.char2 1; grind
  obtain ⟨E, hE⟩ : ∃ E : Nat → F, E = fun j => r - nd j := ⟨_, rfl⟩
  have hq : ∀ m, m < 4 →
      r + (r * r + Limbs.eval d (gfL (gadd (gmul (node (2 * m)) (node (2 * m))) (node (2 * m))))) = G F E m := by
    intro m hm
    rw [hC m hm, G, hE]; simp only; rw [hP m hm]; grind
  have hr : ∀ m, m < 5 → r + Limbs.eval d (gfL (node (2 * m))) = E (2 * m) := by
    intro m hm
    rw [hX m hm, hE]; grind
  have hodd : ∀ m, m < 4 → E (2 * m + 1) = E (2 * m) + 1 := by
    intro m hm
    rw [hE]; simp only; rw [hP m hm]; grind
  have q0 := hq 0 (by omega)
  have q1 := hq 1 (by omega)
  have q2 := hq 2 (by omega)
  have q3 := hq 3 (by omega)
  have r0 := hr 0 (by omega)
  have r1 := hr 1 (by omega)
  have r2 := hr 2 (by omega)
  have r3 := hr 3 (by omega)
  have r4 := hr 4 (by omega)
  have o0 := hodd 0 (by omega)
  have o1 := hodd 1 (by omega)
  have o2 := hodd 2 (by omega)
  have o3 := hodd 3 (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at q0 q1 q2 q3 r0 r1 r2 r3 r4 o0 o1 o2 o3
  rw [q0, q1] at e20
  rw [q1] at e25
  rw [q0] at e26
  rw [q2, q3] at e21
  rw [q3] at e27
  rw [q2] at e30
  rw [r4] at e23 e24
  rw [r0] at e33
  rw [r1] at e37
  rw [r2] at e43
  rw [r3] at e47
  have s20 := eq_of_add' hd e20
  have s21 := eq_of_add' hd e21
  have s22 := eq_of_add' hd e22
  have s23 := eq_of_add' hd e23
  have s24 := eq_of_add' hd e24
  have s25 := eq_of_add' hd e25
  have s26 := eq_of_add' hd e26
  have s27 := eq_of_add' hd e27
  have s30 := eq_of_add' hd e30
  have s31 := eq_of_add' hd e31
  have s32 := eq_of_add' hd e32
  have s33 := eq_of_add' hd e33
  have s34 := eq_of_add' hd e34
  have s35 := eq_of_add' hd e35
  have s36 := eq_of_add' hd e36
  have s37 := eq_of_add' hd e37
  have s40 := eq_of_add' hd e40
  have s41 := eq_of_add' hd e41
  have s42 := eq_of_add' hd e42
  have s43 := eq_of_add' hd e43
  have s44 := eq_of_add' hd e44
  have s45 := eq_of_add' hd e45
  have s46 := eq_of_add' hd e46
  have s47 := eq_of_add' hd e47
  have s50 := eq_of_add' hd e50
  have s51 := eq_of_add' hd e51
  have snx := close_eq hd ecl
  clear e20 e21 e22 e23 e24 e25 e26 e27 e30 e31 e32 e33 e34 e35 e36 e37 e40 e41 e42 e43 e44 e45 e46 e47 e50 e51 ecl
  have hQ0 : v25 = Q E 0 := by rw [s25, s23, s21]; rfl
  have hQ1 : v26 = Q E 1 := by rw [s26, s23, s21]; rfl
  have hQ2 : v27 = Q E 2 := by rw [s27, s24, s20]; rfl
  have hQ3 : v30 = Q E 3 := by rw [s30, s24, s20]; rfl
  have hQ4 : v22 = Q E 4 := by rw [s22, s20, s21]; rfl
  -- the interpolation
  have hlen : [p0, cl - p0, p2, p3, p4, p5, p6, p7, p8].length = 9 := rfl
  simp (config := { decide := true }) only [Spine.Sumcheck.reduceRound, Spine.Sumcheck.decodeRoundEvals,
    List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceIte, List.headD_cons, List.tail_cons,
    Option.map_some, Option.some.injEq]
  rw [interp_eq nd inv (fun j => Limbs.eval d (gfL (weight 8 j))) [p0, cl - p0, p2, p3, p4, p5, p6, p7, p8] r
    (by simp) (fun i hi => hW i hi) hinv]
  simp only [hlen, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, List.foldl_cons, List.foldl_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [← hE]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := prods E
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]
  rw [snx, ← hQ0, ← hQ1, ← hQ2, ← hQ3, ← hQ4, s50, s47, s46, s45, s44, s43, s42, s41, s40, s37, s36, s35, s34,
    s33, s32, s31, s51]
  generalize E 0 = x0 at *
  generalize E 2 = x2 at *
  generalize E 4 = x4 at *
  generalize E 6 = x6 at *
  rw [o0, o1, o2, o3]
  clear s20 s21 s22 s23 s24 s25 s26 s27 s30 s31 s32 s33 s34 s35 s36 s37 s40 s41 s42 s43 s44 s45 s46 s47 s50 s51
    snx hQ0 hQ1 hQ2 hQ3 hQ4 hq hr hodd q0 q1 q2 q3 r0 r1 r2 r3 r4 hX hP hC hW hinv hE c0 c1 c2 c3 c4 c5 c6 c7 c8
  have := hd.char2 p0
  grind


variable (d w) in
/-- The messages of rounds `j .. j + n` of the layout from `base`. -/
def msgs8 (base j n : Nat) : List (List F) := (List.range n).map fun i => msg8 d w base (j + i)

/-- **The degree-8 chain.** Wherever the rows of `HighDeg.deg8` at
    parameter words `ps = [lv, base, count]` hold over eight slots to a lane,
    `dsig_field::sumcheck`'s degree-8 rounds (`Sumcheck.rounds`: `reduce_round`
    with `interpolate_at` and its batch inversion) accept the messages
    `[p0, p2, …, p8]` of rounds `0 .. count` (`msg8`: slots 2–7 of lane
    `base + k`, slots 0–1 of lane `base + 32 + k`) from the claim at lane
    `base`, round `k` at the challenge in slot 1 of lane `base + k`, and
    reduce it to the claim at lane `base + count`.

    Who discharges the hypotheses: `hd` per reading
    (`CyclePieces.reading_lawful`); `hX`, `hP`, `hC`, `hW`, `hinv` are facts
    about the constants and the field: the nodes `nd` are `domain_node`'s
    and the template's constants read as `x_{2m}`, `x_{2m}^2 + x_{2m}` and the
    barycentric weights (`HighDeg.weight`, `GF2_64.inv` of the denominators),
    and `inv` inverts the product of `interpolate_at`'s denominators;
    over `BinExt320` they are finite computations on `GF(2^64)` words. -/
theorem deg8_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ ((region 8).inst ps []).rows, r.Holds d 3 w)
    (nd : Nat → F) (inv : F → F)
    (hX : ∀ m, m < 5 → Limbs.eval d (gfL (node (2 * m))) = nd (2 * m))
    (hP : ∀ m, m < 4 → nd (2 * m + 1) = nd (2 * m) + 1)
    (hC : ∀ m, m < 4 → Limbs.eval d (gfL (gadd (gmul (node (2 * m)) (node (2 * m))) (node (2 * m)))) =
      nd (2 * m) * nd (2 * m) + nd (2 * m))
    (hW : ∀ j, j < 9 → Limbs.eval d (gfL (weight 8 j)) * Spine.Sumcheck.prodExcept 9 j (fun i => nd j - nd i) = 1)
    (hinv : inv (D9 nd) * D9 nd = 1) :
    Spine.Sumcheck.rounds nd inv 8 (fun l => ChainSound.C d w l 1) (ps.getD 1 0)
        (ChainSound.C d w (ps.getD 1 0) 0) (msgs8 d w (ps.getD 1 0) 0 (ps.getD 2 0)) =
      some (ChainSound.C d w (ps.getD 1 0 + ps.getD 2 0) 0) := by
  have rows := rows8_holds ps h
  suffices ∀ n j, j + n = ps.getD 2 0 →
      Spine.Sumcheck.rounds nd inv 8 (fun l => ChainSound.C d w l 1) (ps.getD 1 0 + j)
          (ChainSound.C d w (ps.getD 1 0 + j) 0) (msgs8 d w (ps.getD 1 0) j n) =
        some (ChainSound.C d w (ps.getD 1 0 + j + n) 0) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [msgs8, Spine.Sumcheck.rounds]
  | succ n ih =>
    intro j hj
    have red := deg8_step hd ps rows j (by omega) nd inv hX hP hC hW hinv
    have := ih (j + 1) (by omega)
    simp only [msgs8, List.range_succ_eq_map, List.map_cons, List.map_map, Spine.Sumcheck.rounds,
      Nat.add_zero, Function.comp_def]
    rw [red]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, ← this]
    simp only [msgs8, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1, Option.bind_eq_bind,
      Option.bind_some]

end Dsig.Sheetpan.HighDegSound
