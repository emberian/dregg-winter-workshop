import Dsig.Emit.P256.Limbs

/-! # Limb-polynomial gadgets for descriptors

`PX` is a small language of limb polynomials over table columns (`num`: the limb columns of a
committed number; `const`; `add`; `mul`: convolution; `scale`: multiple by a scalar `SX`). A `PX`
has a list of coefficient expressions `toPoly`, an integer semantics `ev` on a row, and a uniform
coefficient bound `bd` that holds whenever every column is within the bound written at its leaf
(`Ok`).

A `Slot` asserts `lval B lhs = lval B rhs` over `ℤ` for two `PX`. Its gates regroup the
coefficients `g` limbs at a time and chain signed carries `tₖ = [carry bits] - 2^(cb-1)`:

  `Lₖ + tₖ₋₁ - (Rₖ + B^g · tₖ) = 0`,  `t₋₁ = t_last = 0`.

`slot_sound`: when `slotFits` (every such left side is smaller than `p61` in absolute value, a
closed numeric check), the field equations are integer equations and telescope to the identity.

`packEqs` ties the limb columns of a number to its bit columns.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-! ## Expressions -/

theorem evalZAdd_append (ν : String → Int) : ∀ xs ys : List EmitExpr,
    evalZAdd ν (xs ++ ys) = evalZAdd ν xs + evalZAdd ν ys
  | [], ys => by simp [evalZAdd]
  | x :: xs, ys => by simp [evalZAdd, evalZAdd_append ν xs ys, Int.add_assoc]

/-- A flat sum. -/
def sumE : List EmitExpr → EmitExpr
  | [] => .const 0
  | [t] => t
  | t :: t' :: ts => .add (t :: t' :: ts)

theorem evalZ_sumE (ν : String → Int) : ∀ ts : List EmitExpr, evalZ ν (sumE ts) = evalZAdd ν ts
  | [] => by simp [sumE, evalZ, evalZAdd]
  | [t] => by simp [sumE, evalZAdd]
  | t :: t' :: ts => by simp [sumE, evalZ]

/-- The terms `w·e₀, w·B·e₁, w·B²·e₂, …`. -/
def elvalTerms (B : Nat) : Nat → List EmitExpr → List EmitExpr
  | _, [] => []
  | w, e :: es => (if w = 1 then e else .mul [.const w, e]) :: elvalTerms B (w * B) es

theorem evalZAdd_elvalTerms (ν : String → Int) (B : Nat) : ∀ (es : List EmitExpr) (w : Nat),
    evalZAdd ν (elvalTerms B w es) = w * lval B (es.map (evalZ ν))
  | [], w => by simp [elvalTerms, evalZAdd, lval]
  | e :: es, w => by
    have ih := evalZAdd_elvalTerms ν B es (w * B)
    have hh : evalZ ν (if w = 1 then e else .mul [.const w, e]) = w * evalZ ν e := by
      split
      · rename_i h; simp [h]
      · simp [evalZ, evalZMul]
    simp only [elvalTerms, evalZAdd, ih, hh, List.map_cons, lval, Int.natCast_mul]
    grind

/-- `e₀ + B·e₁ + B²·e₂ + …`, as one flat sum. -/
def elval (B : Nat) (es : List EmitExpr) : EmitExpr := sumE (elvalTerms B 1 es)

theorem evalZ_elval (ν : String → Int) (B : Nat) (es : List EmitExpr) :
    evalZ ν (elval B es) = lval B (es.map (evalZ ν)) := by
  simp [elval, evalZ_sumE, evalZAdd_elvalTerms]

/-- `x + y`, flattened into one sum. -/
def mkAdd : EmitExpr → EmitExpr → EmitExpr
  | .const 0, y => y
  | x, .const 0 => x
  | .add xs, .add ys => .add (xs ++ ys)
  | .add xs, y => .add (xs ++ [y])
  | x, .add ys => .add (x :: ys)
  | x, y => .add [x, y]

theorem evalZ_mkAdd (ν : String → Int) (x y : EmitExpr) :
    evalZ ν (mkAdd x y) = evalZ ν x + evalZ ν y := by
  unfold mkAdd
  split <;> simp [evalZ, evalZAdd, evalZAdd_append]

def eadd : List EmitExpr → List EmitExpr → List EmitExpr
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => mkAdd a b :: eadd as bs

def emul : List EmitExpr → List EmitExpr → List EmitExpr
  | [], _ => []
  | a :: as, bs => eadd (bs.map fun b => .mul [a, b]) (.const 0 :: emul as bs)

theorem map_eadd (ν : String → Int) : ∀ as bs : List EmitExpr,
    (eadd as bs).map (evalZ ν) = ladd (as.map (evalZ ν)) (bs.map (evalZ ν))
  | [], bs => by simp [eadd, ladd]
  | a :: as, [] => by simp [eadd, ladd]
  | a :: as, b :: bs => by simp [eadd, ladd, evalZ_mkAdd, map_eadd ν as bs]

theorem map_emul (ν : String → Int) : ∀ as bs : List EmitExpr,
    (emul as bs).map (evalZ ν) = lmul (as.map (evalZ ν)) (bs.map (evalZ ν))
  | [], _ => by simp [emul, lmul]
  | a :: as, bs => by
    simp only [emul, map_eadd, List.map_cons, lmul, map_emul ν as bs, lscale, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    simp [evalZ, evalZMul]

/-! ## Fixed linear maps of coefficient lists

A matrix is stored by columns: `cols[k]` is the image of coefficient `k`. `foldL cols xs` is
`Σₖ xₖ · cols[k]` (coefficientwise), so its value is `Σₖ xₖ · lval B cols[k]`. -/

def foldL : List (List Int) → List Int → List Int
  | c :: cs, x :: xs => ladd (lscale x c) (foldL cs xs)
  | _, _ => []

/-- `m · e`, with `0 · e` and `1 · e` written without a product. -/
def escale (m : Nat) (e : EmitExpr) : EmitExpr :=
  if m = 0 then .const 0 else if m = 1 then e else .mul [.const m, e]

def efold : List (List Nat) → List EmitExpr → List EmitExpr
  | c :: cs, e :: es => eadd (c.map fun m => escale m e) (efold cs es)
  | _, _ => []

/-- The row sums of a matrix stored by columns. -/
def colSum : List (List Int) → List Int
  | [] => []
  | c :: cs => ladd c (colSum cs)

def natCols (cols : List (List Nat)) : List (List Int) := cols.map (·.map Int.ofNat)

theorem evalZ_escale (ν : String → Int) (m : Nat) (e : EmitExpr) : evalZ ν (escale m e) = m * evalZ ν e := by
  unfold escale
  split
  · rename_i h; simp [h, evalZ]
  · split
    · rename_i h; simp [h]
    · simp [evalZ, evalZMul]

theorem map_efold (ν : String → Int) : ∀ (cols : List (List Nat)) (es : List EmitExpr),
    (efold cols es).map (evalZ ν) = foldL (natCols cols) (es.map (evalZ ν))
  | [], _ => by simp [efold, foldL, natCols]
  | _ :: _, [] => by simp [efold, foldL, natCols]
  | c :: cs, e :: es => by
    have ih := map_efold ν cs es
    simp only [natCols] at ih
    simp only [efold, foldL, natCols, map_eadd, List.map_cons, ih, List.map_map, lscale]
    congr 1
    apply List.map_congr_left
    intro m _
    simp [evalZ_escale, Int.mul_comm]

theorem lval_foldL (B : Int) : ∀ (cols : List (List Int)) (xs : List Int),
    lval B (foldL cols xs) = ((cols.zip xs).map fun (c, x) => x * lval B c).sum
  | [], _ => by simp [foldL, lval]
  | _ :: _, [] => by simp [foldL, lval]
  | c :: cs, x :: xs => by
    simp [foldL, lval_ladd, lval_lscale, lval_foldL B cs xs]

theorem length_foldL : ∀ (cols : List (List Int)) (xs : List Int),
    (foldL cols xs).length ≤ cols.foldr (fun c m => max c.length m) 0
  | [], _ => by simp [foldL]
  | _ :: _, [] => by simp [foldL]
  | c :: cs, x :: xs => by
    have := length_foldL cs xs
    simp only [foldL, length_ladd, lscale, List.length_map, List.foldr_cons]
    omega

theorem getD_ladd : ∀ (as bs : List Int) (i : Nat), (ladd as bs).getD i 0 = as.getD i 0 + bs.getD i 0
  | [], bs, i => by simp [ladd]
  | a :: as, [], i => by simp [ladd]
  | a :: as, b :: bs, 0 => by simp [ladd]
  | a :: as, b :: bs, i + 1 => by
    simp only [ladd, List.getD_cons_succ]; exact getD_ladd as bs i

theorem getD_of_lt {xs : List Int} {i : Nat} (hi : i < xs.length) : xs.getD i 0 = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_lscale (s : Int) (xs : List Int) (i : Nat) : (lscale s xs).getD i 0 = s * xs.getD i 0 := by
  simp only [lscale, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> simp

theorem getD_nonneg {xs : List Int} (h : ∀ x ∈ xs, 0 ≤ x) (i : Nat) : 0 ≤ xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  cases hx : xs[i]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? hx)

theorem colSum_nonneg : ∀ cols : List (List Int), (∀ c ∈ cols, ∀ m ∈ c, 0 ≤ m) → ∀ x ∈ colSum cols, 0 ≤ x
  | [], _ => by simp [colSum]
  | c :: cs, h => by
    have ih := colSum_nonneg cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have hc := h c List.mem_cons_self
    simp only [colSum]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have e := getD_ladd c (colSum cs) i
    rw [getD_of_lt hi] at e
    rw [e]
    have := getD_nonneg hc i
    have := getD_nonneg ih i
    omega

/-- Coefficient `i` of `Σₖ xₖ cols[k]` is at most `c` times row sum `i`. -/
theorem foldL_getD_bd {c : Int} (hc : 0 ≤ c) : ∀ (cols : List (List Int)) (xs : List Int),
    (∀ col ∈ cols, ∀ m ∈ col, 0 ≤ m) → (∀ x ∈ xs, 0 ≤ x ∧ x ≤ c) →
    ∀ i, 0 ≤ (foldL cols xs).getD i 0 ∧ (foldL cols xs).getD i 0 ≤ c * (colSum cols).getD i 0
  | [], _, _, _, i => by simp [foldL, colSum]
  | col :: cs, [], hm, _, i => by
    have := getD_nonneg (colSum_nonneg (col :: cs) hm) i
    simp only [foldL, List.getD_nil]
    exact ⟨Int.le_refl 0, Int.mul_nonneg hc this⟩
  | col :: cs, x :: xs, hm, hx, i => by
    have ih := foldL_getD_bd hc cs xs (fun c' hc' => hm c' (List.mem_cons_of_mem _ hc'))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) i
    have hx0 := hx x List.mem_cons_self
    have hci := getD_nonneg (hm col List.mem_cons_self) i
    simp only [foldL, colSum, getD_ladd, getD_lscale]
    have h1 : x * col.getD i 0 ≤ c * col.getD i 0 := Int.mul_le_mul_of_nonneg_right hx0.2 hci
    have h2 : 0 ≤ x * col.getD i 0 := Int.mul_nonneg hx0.1 hci
    rw [Int.mul_add]
    omega

theorem getD_le_foldr_max {xs : List Int} (i : Nat) : xs.getD i 0 ≤ xs.foldr max 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero, List.foldr_cons]; omega
    | succ i => simp only [List.getD_cons_succ, List.foldr_cons]; have := ih i; omega

theorem foldr_max_nonneg (xs : List Int) : 0 ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.foldr_cons]; omega

theorem natCols_nonneg (cols : List (List Nat)) : ∀ col ∈ natCols cols, ∀ m ∈ col, 0 ≤ m := by
  intro col hcol m hm
  simp only [natCols, List.mem_map] at hcol
  obtain ⟨c, _, rfl⟩ := hcol
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  exact Int.natCast_nonneg k

/-- Every coefficient of `Σₖ xₖ cols[k]` is in `[0, c · max row sum]`. -/
theorem foldL_bd {c : Int} (hc : 0 ≤ c) (cols : List (List Nat)) {xs : List Int} (h : Bd c xs) :
    Bd ((colSum (natCols cols)).foldr max 0 * c) (foldL (natCols cols) xs) := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hb := foldL_getD_bd hc (natCols cols) xs (natCols_nonneg cols) h i
  rw [getD_of_lt hi] at hb
  have hm := getD_le_foldr_max (xs := colSum (natCols cols)) i
  refine ⟨hb.1, Int.le_trans hb.2 ?_⟩
  rw [Int.mul_comm _ c]
  exact Int.mul_le_mul_of_nonneg_left hm hc

/-! ## Scalars and limb polynomials -/

inductive SX where
  | c (n : Nat)
  | v (col : String) (bound : Nat)
  | add (a b : SX)

namespace SX

def toE : SX → EmitExpr
  | .c n => .const n
  | .v col _ => .col col
  | .add a b => .add [a.toE, b.toE]

def ev (ν : String → Int) : SX → Int
  | .c n => n
  | .v col _ => ν col
  | .add a b => a.ev ν + b.ev ν

def bd : SX → Int
  | .c n => n
  | .v _ b => b
  | .add a b => a.bd + b.bd

def Ok (ν : String → Int) : SX → Prop
  | .c _ => True
  | .v col b => 0 ≤ ν col ∧ ν col ≤ b
  | .add a b => a.Ok ν ∧ b.Ok ν

theorem evalZ_toE (ν : String → Int) : ∀ s : SX, evalZ ν s.toE = s.ev ν
  | .c n => rfl
  | .v col _ => rfl
  | .add a b => by simp [toE, ev, evalZ, evalZAdd, evalZ_toE ν a, evalZ_toE ν b]

theorem ev_bd (ν : String → Int) : ∀ s : SX, s.Ok ν → 0 ≤ s.ev ν ∧ s.ev ν ≤ s.bd
  | .c n, _ => ⟨Int.natCast_nonneg n, Int.le_refl _⟩
  | .v _ _, h => h
  | .add a b, h => by
    have ha := ev_bd ν a h.1
    have hb := ev_bd ν b h.2
    simp only [ev, bd]; omega

end SX

inductive PX where
  | num (cols : List String) (bound : Nat)
  | const (xs : List Nat)
  | add (a b : PX)
  | mul (a b : PX)
  | scale (s : SX) (a : PX)
  /-- A fixed nonnegative linear map of the coefficients, stored by columns (`foldL`). -/
  | fold (cols : List (List Nat)) (a : PX)

namespace PX

def toPoly : PX → List EmitExpr
  | .num cols _ => cols.map .col
  | .const xs => xs.map .const
  | .add a b => eadd a.toPoly b.toPoly
  | .mul a b => emul a.toPoly b.toPoly
  | .scale s a => a.toPoly.map fun e => .mul [s.toE, e]
  | .fold cols a => efold cols a.toPoly

def ev (ν : String → Int) : PX → List Int
  | .num cols _ => cols.map ν
  | .const xs => xs.map Int.ofNat
  | .add a b => ladd (a.ev ν) (b.ev ν)
  | .mul a b => lmul (a.ev ν) (b.ev ν)
  | .scale s a => lscale (s.ev ν) (a.ev ν)
  | .fold cols a => foldL (natCols cols) (a.ev ν)

def len : PX → Nat
  | .num cols _ => cols.length
  | .const xs => xs.length
  | .add a b => max a.len b.len
  | .mul a b => a.len + b.len
  | .scale _ a => a.len
  | .fold cols _ => (natCols cols).foldr (fun c m => max c.length m) 0

def bd : PX → Int
  | .num _ b => b
  | .const xs => ((xs.foldr max 0 : Nat) : Int)
  | .add a b => a.bd + b.bd
  | .mul a b => a.len * (a.bd * b.bd)
  | .scale s a => s.bd * a.bd
  | .fold cols a => (colSum (natCols cols)).foldr max 0 * a.bd

def Ok (ν : String → Int) : PX → Prop
  | .num cols b => ∀ c ∈ cols, 0 ≤ ν c ∧ ν c ≤ b
  | .const _ => True
  | .add a b => a.Ok ν ∧ b.Ok ν
  | .mul a b => a.Ok ν ∧ b.Ok ν
  | .scale s a => s.Ok ν ∧ a.Ok ν
  | .fold _ a => a.Ok ν

theorem toPoly_ev (ν : String → Int) : ∀ p : PX, p.toPoly.map (evalZ ν) = p.ev ν
  | .num cols _ => by simp [toPoly, ev, evalZ]
  | .const xs => by simp [toPoly, ev, evalZ]
  | .add a b => by simp [toPoly, ev, map_eadd, toPoly_ev ν a, toPoly_ev ν b]
  | .mul a b => by simp [toPoly, ev, map_emul, toPoly_ev ν a, toPoly_ev ν b]
  | .scale s a => by
    simp only [toPoly, ev, List.map_map, lscale, ← toPoly_ev ν a]
    apply List.map_congr_left
    intro e _
    simp [evalZ, evalZMul, SX.evalZ_toE]
  | .fold cols a => by simp only [toPoly, ev, map_efold, toPoly_ev ν a]

theorem ev_len (ν : String → Int) : ∀ p : PX, (p.ev ν).length ≤ p.len
  | .num cols _ => by simp [ev, len]
  | .const xs => by simp [ev, len]
  | .add a b => by
    have := ev_len ν a; have := ev_len ν b
    simp only [ev, len, length_ladd]; omega
  | .mul a b => by
    have := ev_len ν a; have := ev_len ν b
    have := length_lmul_le (a.ev ν) (b.ev ν)
    simp only [ev, len]; omega
  | .scale s a => by simpa [ev, len, lscale] using ev_len ν a
  | .fold cols a => by simp only [ev, len]; exact length_foldL _ _

theorem foldr_max_bd : ∀ xs : List Nat, Bd ((xs.foldr max 0 : Nat) : Int) (xs.map Int.ofNat)
  | [] => by simp [Bd]
  | x :: xs => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_max_left _ _)⟩
    · have := foldr_max_bd xs y hy
      exact ⟨this.1, Int.le_trans this.2 (Int.ofNat_le.mpr (Nat.le_max_right _ _))⟩

theorem ev_bd (ν : String → Int) : ∀ p : PX, p.Ok ν → 0 ≤ p.bd ∧ Bd p.bd (p.ev ν)
  | .num cols b, h => ⟨Int.natCast_nonneg _, fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact h c hc⟩
  | .const xs, _ => ⟨Int.natCast_nonneg _, foldr_max_bd xs⟩
  | .add a b, h => by
    have ha := ev_bd ν a h.1
    have hb := ev_bd ν b h.2
    exact ⟨by simp only [bd]; omega, ladd_bd ha.1 hb.1 ha.2 hb.2⟩
  | .mul a b, h => by
    have ha := ev_bd ν a h.1
    have hb := ev_bd ν b h.2
    have hab : 0 ≤ a.bd * b.bd := Int.mul_nonneg ha.1 hb.1
    have hlen : ((a.ev ν).length : Int) ≤ (a.len : Int) := Int.ofNat_le.mpr (ev_len ν a)
    exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) hab,
      (lmul_bd ha.1 hb.1 ha.2 hb.2).mono (Int.mul_le_mul_of_nonneg_right hlen hab)⟩
  | .scale s a, h => by
    have hs := SX.ev_bd ν s h.1
    have ha := ev_bd ν a h.2
    exact ⟨Int.mul_nonneg (by omega) ha.1, lscale_bd hs.1 hs.2 ha.2⟩
  | .fold cols a, h => by
    have ha := ev_bd ν a h
    exact ⟨Int.mul_nonneg (foldr_max_nonneg _) ha.1, foldL_bd ha.1 cols ha.2⟩

end PX

/-! ## Slots -/

structure LimbCfg where
  /-- Bits per limb. -/
  W : Nat
  /-- Limbs per carry group. -/
  g : Nat

def LimbCfg.B (cfg : LimbCfg) : Nat := 2 ^ cfg.W

structure Slot where
  name : String
  lhs : PX
  rhs : PX
  /-- Bits per carry. -/
  cb : Nat
  /-- Bits per committed carry digit: carry `k` is `cb / cdig` digit columns of base `2^cdig`,
  each range-checked to `[0, 2^cdig)`. `1` is bit columns with booleanity gates; a lookup-checked
  descriptor commits limb digits instead. -/
  cdig : Nat := 1

namespace Slot

def len (S : Slot) : Nat := max S.lhs.toPoly.length S.rhs.toPoly.length

/-- The offset of the carries: the carry is `[bits] - off`, in `[-off, off)`. -/
def off (S : Slot) : Nat := 2 ^ (S.cb - 1)

def cbitCol (S : Slot) (k j : Nat) : String := s!"{S.name}_c{k}_{j}"

/-- Digit columns per carry. -/
def ndig (S : Slot) : Nat := S.cb / S.cdig

def carryE (S : Slot) (k : Nat) : EmitExpr :=
  .sub (elval (2 ^ S.cdig) ((List.range S.ndig).map fun j => .col (S.cbitCol k j))) (.const S.off)

end Slot

def groupsE (cfg : LimbCfg) (n : Nat) (p : List EmitExpr) : List EmitExpr :=
  (chunks cfg.g n (lpad (.const 0) n p)).map (elval cfg.B)

/-- The chained equations `l + t_in - (r + B3 · t_out)`. -/
def chainEqs (B3 : Nat) (t : Nat → EmitExpr) : Nat → EmitExpr → List EmitExpr → List EmitExpr → List EmitExpr
  | _, _, [], _ => []
  | _, _, _ :: _, [] => []
  | k, tin, l :: ls, r :: rs =>
    let tout := if ls.isEmpty then .const 0 else t k
    .sub (.add [l, tin]) (.add [r, .mul [.const B3, tout]]) :: chainEqs B3 t (k + 1) tout ls rs

def slotExprs (cfg : LimbCfg) (S : Slot) : List EmitExpr :=
  chainEqs (cfg.B ^ cfg.g) S.carryE 0 (.const 0)
    (groupsE cfg S.len S.lhs.toPoly) (groupsE cfg S.len S.rhs.toPoly)

def slotGates (cfg : LimbCfg) (tbl : String) (S : Slot) : List EmitPolyGate :=
  (slotExprs cfg S).zipIdx.map fun (e, k) => { name := s!"{S.name}_g{k}", table := tbl, expr := e }

/-- Number of carry groups. -/
def slotGroups (cfg : LimbCfg) (S : Slot) : Nat := (groupsE cfg S.len S.lhs.toPoly).length

/-- The carry digit columns (committed; bits with booleanity gates when `cdig = 1`). -/
def slotCarryCols (cfg : LimbCfg) (S : Slot) : List String :=
  (List.range (slotGroups cfg S - 1)).flatMap fun k => (List.range S.ndig).map (S.cbitCol k)

/-- Every chained equation is below `p61` in absolute value, and the carry digits make up
exactly `cb` bits. -/
def slotFits (cfg : LimbCfg) (S : Slot) : Bool :=
  decide (0 < cfg.g ∧ 1 ≤ S.cb ∧ 0 < S.cdig ∧ S.cb % S.cdig = 0 ∧
    max S.lhs.bd S.rhs.bd * rep cfg.B cfg.g + S.off + (cfg.B ^ cfg.g : Nat) * S.off < 2287828610704211969)

theorem chainEqs_sound (ν : String → Int) (B3 : Nat) (t : Nat → EmitExpr) (k0 n : Nat) (M T : Int)
    (hfit : M + T + B3 * T < 2287828610704211969)
    (ht : ∀ j, j + 1 < k0 + n → -T ≤ evalZ ν (t j) ∧ evalZ ν (t j) ≤ T) :
    ∀ (ls rs : List EmitExpr) (k : Nat) (tin : EmitExpr), k + ls.length = k0 + n →
      ls.length = rs.length →
      (∀ e ∈ chainEqs B3 t k tin ls rs, evalZ ν e % (p61 : Int) = 0) →
      (∀ l ∈ ls, 0 ≤ evalZ ν l ∧ evalZ ν l ≤ M) → (∀ r ∈ rs, 0 ≤ evalZ ν r ∧ evalZ ν r ≤ M) →
      (-T ≤ evalZ ν tin ∧ evalZ ν tin ≤ T) → (ls = [] → evalZ ν tin = 0) →
      lval B3 (ls.map (evalZ ν)) + evalZ ν tin = lval B3 (rs.map (evalZ ν))
  | [], [], _, _, _, _, _, _, _, _, h0 => by simp [lval, h0 rfl]
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | l :: ls, r :: rs, k, tin, hk, hlen, heq, hl, hr, htin, _ => by
    have hT : 0 ≤ T := by omega
    have hB : (0 : Int) ≤ (B3 : Int) := Int.natCast_nonneg _
    obtain ⟨tout, hdef⟩ : ∃ x : EmitExpr, x = if ls.isEmpty then .const 0 else t k := ⟨_, rfl⟩
    have hce : chainEqs B3 t k tin (l :: ls) (r :: rs) =
        .sub (.add [l, tin]) (.add [r, .mul [.const B3, tout]]) :: chainEqs B3 t (k + 1) tout ls rs := by
      rw [hdef]; rfl
    have htout : -T ≤ evalZ ν tout ∧ evalZ ν tout ≤ T := by
      rw [hdef]
      split
      · simp only [evalZ]; omega
      · rename_i hne
        have : 0 < ls.length := List.length_pos_iff.mpr fun e => hne (List.isEmpty_iff.mpr e)
        exact ht k (by simp only [List.length_cons] at hk; omega)
    have h0 : ls = [] → evalZ ν tout = 0 := by
      intro e
      rw [hdef]
      simp [e, evalZ]
    have hhead := heq _ (by rw [hce]; exact List.mem_cons_self)
    have htail : ∀ e ∈ chainEqs B3 t (k + 1) tout ls rs, evalZ ν e % (p61 : Int) = 0 :=
      fun e he => heq e (by rw [hce]; exact List.mem_cons_of_mem _ he)
    have ih := chainEqs_sound ν B3 t k0 n M T hfit ht ls rs (k + 1) tout
      (by simp only [List.length_cons] at hk; omega) (by simpa using hlen) htail
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      htout h0
    have hl0 := hl l List.mem_cons_self
    have hr0 := hr r List.mem_cons_self
    have hm1 : (B3 : Int) * evalZ ν tout ≤ B3 * T := Int.mul_le_mul_of_nonneg_left htout.2 hB
    have hm2 : (B3 : Int) * (-T) ≤ B3 * evalZ ν tout := Int.mul_le_mul_of_nonneg_left htout.1 hB
    have hneg : (B3 : Int) * (-T) = -(B3 * T) := by grind
    have hz : evalZ ν l + evalZ ν tin - (evalZ ν r + B3 * evalZ ν tout) = 0 := by
      apply eq_zero_of_emod_eq_zero
      · simpa [evalZ, evalZAdd, evalZMul] using hhead
      · omega
      · omega
    simp only [List.map_cons, lval]
    have e : (B3 : Int) * lval B3 (rs.map (evalZ ν)) =
        B3 * lval B3 (ls.map (evalZ ν)) + B3 * evalZ ν tout := by rw [← ih]; grind
    omega

theorem map_groupsE (ν : String → Int) (cfg : LimbCfg) (n : Nat) (p : List EmitExpr) :
    (groupsE cfg n p).map (evalZ ν) =
      (chunks cfg.g n (lpad 0 n (p.map (evalZ ν)))).map (lval cfg.B) := by
  have hp : lpad 0 n (p.map (evalZ ν)) = (lpad (.const 0) n p).map (evalZ ν) := by
    simp [lpad, evalZ]
  rw [hp, chunks_map, groupsE, List.map_map, List.map_map]
  apply List.map_congr_left
  intro ch _
  exact evalZ_elval ν cfg.B ch

theorem mem_zipIdx_map {α β : Type} (f : α × Nat → β) : ∀ (l : List α) (k : Nat) (x : α), x ∈ l →
    ∃ j, f (x, j) ∈ (l.zipIdx k).map f
  | [], _, _, h => by simp at h
  | a :: l, k, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, by simp [List.zipIdx_cons]⟩
    · obtain ⟨j, hj⟩ := mem_zipIdx_map f l (k + 1) x h
      exact ⟨j, by rw [List.zipIdx_cons, List.map_cons]; exact List.mem_cons_of_mem _ hj⟩

theorem bits_bd (ν : String → Int) (cols : List String) (h : ∀ c ∈ cols, ν c = 0 ∨ ν c = 1) :
    0 ≤ lval 2 (cols.map ν) ∧ lval 2 (cols.map ν) < 2 ^ cols.length := by
  have := lval_lt_pow (B := 2) (by decide) (cols.map ν) (by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rcases h c hc with e | e <;> omega)
  simpa using this

theorem evalZ_bits (ν : String → Int) (cols : List String) :
    evalZ ν (elval 2 (cols.map .col)) = lval 2 (cols.map ν) := by
  rw [evalZ_elval, List.map_map]
  rfl

/-- Digits of base `2^d` read as a number of `d · length` bits. -/
theorem carryDigits_bd (ν : String → Int) (d : Nat) (cols : List String)
    (h : ∀ c ∈ cols, 0 ≤ ν c ∧ ν c < 2 ^ d) :
    0 ≤ lval ((2 : Int) ^ d) (cols.map ν) ∧ lval ((2 : Int) ^ d) (cols.map ν) < 2 ^ (d * cols.length) := by
  have := lval_lt_pow (B := (2 : Int) ^ d) (Int.pow_nonneg (by decide)) (cols.map ν) (by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c hc)
  rw [List.length_map, ← Int.pow_mul] at this
  exact this

/-- A bit is a digit of base `2^1`. -/
theorem bit_digit {x : Int} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x < 2 ^ 1 := by omega

/-- A satisfied slot is the integer identity `lval B lhs = lval B rhs`. -/
theorem slot_sound (cfg : LimbCfg) (S : Slot) (tbl : String) (ν : String → Int)
    (hfit : slotFits cfg S = true) (hl : S.lhs.Ok ν) (hr : S.rhs.Ok ν)
    (hc : ∀ c ∈ slotCarryCols cfg S, 0 ≤ ν c ∧ ν c < 2 ^ S.cdig)
    (hg : ∀ g ∈ slotGates cfg tbl S, evalZ ν g.expr % (p61 : Int) = 0) :
    lval cfg.B (S.lhs.ev ν) = lval cfg.B (S.rhs.ev ν) := by
  obtain ⟨hg0, hcb, hd0, hdvd, hfit⟩ := of_decide_eq_true hfit
  have hB : (0 : Int) ≤ (cfg.B : Int) := Int.natCast_nonneg _
  have hlb := S.lhs.ev_bd ν hl
  have hrb := S.rhs.ev_bd ν hr
  have hc0 : 0 ≤ max S.lhs.bd S.rhs.bd := by omega
  have hexprs : ∀ e ∈ slotExprs cfg S, evalZ ν e % (p61 : Int) = 0 := by
    intro e he
    obtain ⟨j, hj⟩ := mem_zipIdx_map
      (fun (q : EmitExpr × Nat) => ({ name := s!"{S.name}_g{q.2}", table := tbl, expr := q.1 } : EmitPolyGate))
      (slotExprs cfg S) 0 e he
    exact hg _ hj
  have hoff : (2 : Int) ^ S.cb = 2 * (S.off : Int) := by
    have : S.cb = (S.cb - 1) + 1 := by omega
    rw [Slot.off, this, Int.pow_succ, Nat.add_sub_cancel, Int.natCast_pow]
    grind
  have hcarry : ∀ j, j + 1 < 0 + slotGroups cfg S →
      -(S.off : Int) ≤ evalZ ν (S.carryE j) ∧ evalZ ν (S.carryE j) ≤ S.off := by
    intro j hj
    have hb := carryDigits_bd ν S.cdig ((List.range S.ndig).map (S.cbitCol j)) (by
      intro c hc'
      apply hc
      simp only [slotCarryCols, List.mem_flatMap, List.mem_range]
      exact ⟨j, by omega, hc'⟩)
    have he : evalZ ν (S.carryE j) =
        lval ((2 : Int) ^ S.cdig) (((List.range S.ndig).map (S.cbitCol j)).map ν) - S.off := by
      simp only [Slot.carryE, evalZ, evalZ_elval, List.map_map, Int.natCast_pow]
      rfl
    have hw : S.cdig * S.ndig = S.cb := by
      simp only [Slot.ndig]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
    rw [he]
    simp only [List.length_map, List.length_range, hw] at hb
    omega
  have hpadL : (lpad (0 : Int) S.len (S.lhs.ev ν)).length ≤ S.len := by
    rw [length_lpad, ← S.lhs.toPoly_ev ν, List.length_map]
    simp only [Slot.len]; omega
  have hpadR : (lpad (0 : Int) S.len (S.rhs.ev ν)).length ≤ S.len := by
    rw [length_lpad, ← S.rhs.toPoly_ev ν, List.length_map]
    simp only [Slot.len]; omega
  have hbdpad : ∀ {c : Int} {xs : List Int}, 0 ≤ c → Bd c xs → Bd c (lpad 0 S.len xs) := by
    intro c xs h0 h x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · rw [List.eq_of_mem_replicate hx]; exact ⟨Int.le_refl _, h0⟩
  have hgl := chunks_bd (g := cfg.g) (f := S.len) hB hc0
    (hbdpad hc0 (hlb.2.mono (Int.le_max_left _ _)))
  have hgr := chunks_bd (g := cfg.g) (f := S.len) hB hc0
    (hbdpad hc0 (hrb.2.mono (Int.le_max_right _ _)))
  have hlenEq : (groupsE cfg S.len S.lhs.toPoly).length = (groupsE cfg S.len S.rhs.toPoly).length := by
    simp only [groupsE, List.length_map]
    apply chunks_length_congr
    rw [length_lpad, length_lpad]
    simp only [Slot.len]; omega
  have key := chainEqs_sound ν (cfg.B ^ cfg.g) S.carryE 0 (slotGroups cfg S)
    (max S.lhs.bd S.rhs.bd * rep cfg.B cfg.g) S.off hfit hcarry
    (groupsE cfg S.len S.lhs.toPoly) (groupsE cfg S.len S.rhs.toPoly) 0 (.const 0)
    (by simp [slotGroups]) hlenEq hexprs
    (fun l hl' => by
      have : evalZ ν l ∈ (groupsE cfg S.len S.lhs.toPoly).map (evalZ ν) := List.mem_map_of_mem hl'
      rw [map_groupsE, S.lhs.toPoly_ev] at this
      exact hgl _ this)
    (fun r hr' => by
      have : evalZ ν r ∈ (groupsE cfg S.len S.rhs.toPoly).map (evalZ ν) := List.mem_map_of_mem hr'
      rw [map_groupsE, S.rhs.toPoly_ev] at this
      exact hgr _ this)
    (by simp only [evalZ]; omega) (fun _ => rfl)
  rw [map_groupsE, map_groupsE, S.lhs.toPoly_ev, S.rhs.toPoly_ev, Int.natCast_pow,
    lval_chunks _ _ hg0 _ _ hpadL, lval_chunks _ _ hg0 _ _ hpadR, lval_lpad, lval_lpad] at key
  simpa [evalZ] using key

/-! ## Numbers: limb columns packed from bit columns -/

/-- `limb - [next W bits] = 0` for each limb column in turn. -/
def packEqs (W : Nat) : List String → List String → List EmitExpr
  | [], _ => []
  | l :: ls, bits => .sub (.col l) (elval 2 ((bits.take W).map .col)) :: packEqs W ls (bits.drop W)

theorem packEqs_sound (ν : String → Int) (W : Nat) (hW : (2 : Int) ^ W < 2287828610704211969)
    (hν : ∀ c, 0 ≤ ν c ∧ ν c < 2287828610704211969) :
    ∀ (ls bits : List String), (∀ c ∈ bits, ν c = 0 ∨ ν c = 1) →
      (∀ e ∈ packEqs W ls bits, evalZ ν e % (p61 : Int) = 0) →
      (∀ l ∈ ls, 0 ≤ ν l ∧ ν l < 2 ^ W) ∧
      (bits.length ≤ W * ls.length → lval ((2 : Int) ^ W) (ls.map ν) = lval 2 (bits.map ν))
  | [], bits, _, _ => ⟨by simp, fun h => by
      have : bits = [] := List.length_eq_zero_iff.mp (by simpa using h)
      subst this; rfl⟩
  | l :: ls, bits, hb, hg => by
    have ih := packEqs_sound ν W hW hν ls (bits.drop W)
      (fun c hc => hb c (List.mem_of_mem_drop hc))
      (fun e he => hg e (by simp only [packEqs]; exact List.mem_cons_of_mem _ he))
    have hhead := hg _ (by simp only [packEqs]; exact List.mem_cons_self)
    have htk := bits_bd ν (bits.take W) fun c hc => hb c (List.mem_of_mem_take hc)
    have hpow : (2 : Int) ^ (bits.take W).length ≤ 2 ^ W := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (List.length_take_le W bits)
      exact_mod_cast this
    have hl := hν l
    have hlv : ν l = lval 2 ((bits.take W).map ν) := by
      have h0 : ν l - lval 2 ((bits.take W).map ν) = 0 := by
        apply eq_zero_of_emod_eq_zero
        · have h := hhead
          simp only [evalZ] at h
          rw [evalZ_bits] at h
          exact h
        · omega
        · omega
      omega
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact ih.1 x hx
    · intro hlen
      have := ih.2 (by
        simp only [List.length_drop, List.length_cons, Nat.mul_add, Nat.mul_one] at hlen ⊢
        omega)
      simp only [List.map_cons, lval]
      rw [this, hlv, lval_take_drop 2 W (bits.map ν), List.map_take, List.map_drop]

end Dsig.Emit.P256
