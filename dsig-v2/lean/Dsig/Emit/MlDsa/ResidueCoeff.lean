import Dsig.Emit.MlDsa65ResidueDescriptor
import Dsig.Emit.MlDsa.Residue
import Dsig.Emit.MlDsa.Tables

/-! # The residue identity's coefficients, read off the rows

`evalCheckSat mlDsa65ResidueDescriptor pub wit residueCheck` says every coefficient of one
polynomial in `Fp61[X]` is zero. This file computes the coefficients `resBase r + j` and
`resBase r + 256 + j` from the rows of the tables, as residues of integers:

* `evalPolyCoeff_pre`: when a polynomial's weight and exponent columns are preprocessed, its
  coefficient `e` is the sum of the values of the rows of weight `1` and exponent `e`; for each
  table of the identity at most one row qualifies (`sumF_single`).
* `conv_block`: the coefficient `2304 r + m` of `F · V`, with `F` in blocks of `256` coefficients
  `2304` apart and `V` of degree below `256`, is coefficient `m` of block `r` times `V` over `ℤ`
  (`mulZ`). Other blocks are at least `2304 - 255` away and contribute nothing.
* `residue_lo`, `residue_hi`: the coefficients `resBase r + j` and `resBase r + 256 + j` are the
  congruences `hlo` and `hhi` of `residue_lift` for row `r`, in the integers the tables hold.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-! ## Sums -/

theorem sumF_congr {n : Nat} {f g : Nat → Fp61} (h : ∀ i, i < n → f i = g i) : sumF n f = sumF n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumF]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumF_ofInt (g : Nat → Int) : ∀ n, sumF n (fun i => ofInt (g i)) = ofInt (sumZ n g)
  | 0 => zero_eq_ofInt
  | n + 1 => by simp only [sumF, sumZ]; rw [sumF_ofInt g n, add_ofInt]

/-- A sum with one nonzero term is that term. -/
theorem sumF_single {f : Nat → Fp61} (r0 : Nat) : ∀ n, r0 < n →
    (∀ i, i < n → i ≠ r0 → f i = CommRingOps.zero) → sumF n f = f r0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hr, h => by
    simp only [sumF]
    by_cases hn : r0 = n
    · subst hn
      rw [sumF_zero r0 f (fun i hi => h i (by omega) (by omega)), LawfulCommRing.zero_add]
    · rw [sumF_single r0 n (by omega) (fun i hi hne => h i (by omega) hne),
        h n (by omega) (fun e => hn e.symm), LawfulCommRing.add_zero]

theorem sumZ_zeros (f : Nat → Int) : ∀ n, (∀ i, i < n → f i = 0) → sumZ n f = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumZ]; rw [sumZ_zeros f n (fun i hi => h i (by omega)), h n (by omega)]; rfl

/-- A sum whose terms from `k` on are zero stops at `k`. -/
theorem sumZ_trunc (g : Nat → Int) (k n : Nat) (hk : k ≤ n) (h : ∀ i, k ≤ i → i < n → g i = 0) :
    sumZ n g = sumZ k g := by
  rw [sumZ_split n k hk, sumZ_zeros _ _ (fun i hi => h (k + i) (by omega) (by omega)), Int.add_zero]

theorem sumZ_five (f : Nat → Int) : sumZ lCols f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [sumZ, lCols]

/-! ## Coefficients of a polynomial over a table -/

theorem b2n_eq_one (b : Bool) : b2n b = 1 ↔ b = true := by cases b <;> simp [b2n]
theorem b2n_01 (b : Bool) : b2n b = 0 ∨ b2n b = 1 := by cases b <;> simp [b2n]

/-- **Coefficient `e` of a polynomial whose weight and exponent columns are preprocessed**: the
    sum, over the rows of weight `1` and exponent `e`, of the value. -/
theorem evalPolyCoeff_pre {d : CanonicalDescriptor} {pub w : TableAssignment} (p : EmitEvalPoly)
    {t : EmitTable} (ht : d.tables.find? (fun x => x.name == p.table) = some t)
    {T : Nat} (hT : 1 <<< t.logRows = T) {fw fx : Nat → Nat}
    (hw : t.columns.find? (fun x => x.name == p.weight) =
      some (.preprocessedValues p.weight ((List.range T).map fw)))
    (hx : t.columns.find? (fun x => x.name == p.exponent) =
      some (.preprocessedValues p.exponent ((List.range T).map fx)))
    (hfw : ∀ r, r < T → fw r = 0 ∨ fw r = 1) (hfx : ∀ r, r < T → fx r < p61) (e : Nat) :
    evalPolyCoeff d pub w p e = sumF T fun r =>
      if fw r = 1 ∧ fx r = e then ofInt (IntReflect.evalZ (rowZ (d := d) pub w t r) p.value)
      else CommRingOps.zero := by
  unfold evalPolyCoeff findTable
  rw [ht]
  dsimp only
  rw [hT]
  apply sumF_congr
  intro r hr
  have hxr : evalRowExp (d := d) pub w t p r = fx r := by
    simp only [evalRowExp, evalEmitColAt, hx, getD_map_range_list T fx r hr, Fp61.ofNat,
      Nat.mod_eq_of_lt (hfx r hr)]
  have hwr : evalEmitColAt (d := d) pub w t r p.weight = Fp61.ofNat (fw r) := by
    simp only [evalEmitColAt, hw, getD_map_range_list T fw r hr]
  unfold evalRowVal
  rw [hxr, hwr, evalEmitExpr_row, ofNat_eq_ofInt, mul_ofInt]
  by_cases hxe : fx r = e
  · rcases hfw r hr with h0 | h1
    · simp [h0, hxe, zero_eq_ofInt]
    · simp [h1, hxe]
  · simp [hxe]

/-! ## Coefficients of a term -/

theorem evalTermCoeff_prod {d : CanonicalDescriptor} {pub w : TableAssignment} (tm : EmitEvalTerm)
    (f : EmitEvalPoly) (hf : tm.factor = some f) (n : Nat) (hn : tm.shift ≤ n) :
    evalTermCoeff d pub w tm n = CommRingOps.mul (Fp61.ofNat tm.coeff)
      (sumF (n - tm.shift + 1) fun e =>
        CommRingOps.mul (evalPolyCoeff d pub w f e) (evalPolyCoeff d pub w tm.poly (n - tm.shift - e))) := by
  unfold evalTermCoeff
  rw [if_neg (by omega), hf]
  rfl

theorem evalTermCoeff_single {d : CanonicalDescriptor} {pub w : TableAssignment} (tm : EmitEvalTerm)
    (hf : tm.factor = none) (n : Nat) (hn : tm.shift ≤ n) :
    evalTermCoeff d pub w tm n =
      CommRingOps.mul (Fp61.ofNat tm.coeff) (evalPolyCoeff d pub w tm.poly (n - tm.shift)) := by
  unfold evalTermCoeff
  rw [if_neg (by omega), hf]
  congr 1
  rw [sumF_single 0 _ (by omega) (fun i _ hi => by
    simp only [evalFactorCoeff, if_neg hi]; exact LawfulCommRing.zero_mul _)]
  simp only [evalFactorCoeff, if_pos rfl, Nat.sub_zero]
  exact LawfulCommRing.one_mul _

theorem ofNat_negP (v : Nat) : Fp61.ofNat (negP v) = ofInt (-(v : Int)) := by
  rw [ofNat_eq_ofInt, ofInt_eq_iff]
  unfold negP p61
  omega

/-! ## The product over `ℤ` in one block -/

/-- **One block of a product.** `F` has its coefficients in blocks of `256`, `2304` apart, and
    `V` below `256`; coefficient `2304 r + m` (`m < 511`) of `F · V` is coefficient `m` of the
    product of block `r` of `F` with `V`. -/
theorem conv_block (F V a v : Nat → Int) (r m : Nat) (hm : m < 511)
    (hF0 : ∀ e, 256 ≤ e % 2304 → F e = 0) (hFa : ∀ i, i < 256 → F (2304 * r + i) = a i)
    (hV0 : ∀ x, 256 ≤ x → V x = 0) (hVv : ∀ x, x < 256 → V x = v x) :
    sumZ (2304 * r + m + 1) (fun e => F e * V (2304 * r + m - e)) = mulZ a v m := by
  rw [show 2304 * r + m + 1 = 2304 * r + (m + 1) by omega, sumZ_append]
  have h1 : sumZ (2304 * r) (fun e => F e * V (2304 * r + m - e)) = 0 :=
    sumZ_zeros _ _ fun e he => by
      by_cases h : 256 ≤ e % 2304
      · rw [hF0 e h, Int.zero_mul]
      · rw [hV0 _ (by omega), Int.mul_zero]
  rw [h1, Int.zero_add, mulZ_single]
  let g : Nat → Int := fun i => if i ≤ m ∧ m - i < 256 ∧ i < 256 then a i * v (m - i) else 0
  have e1 : sumZ (m + 1) (fun i => F (2304 * r + i) * V (2304 * r + m - (2304 * r + i))) =
      sumZ (m + 1) g := by
    apply sumZ_ext
    intro i hi
    rw [show 2304 * r + m - (2304 * r + i) = m - i by omega]
    by_cases hi256 : i < 256
    · rw [hFa i hi256]
      by_cases hmi : m - i < 256
      · rw [hVv _ hmi]; simp only [g]; rw [if_pos ⟨by omega, hmi, hi256⟩]
      · rw [hV0 _ (by omega), Int.mul_zero]; simp only [g]; rw [if_neg (by omega)]
    · rw [hF0 _ (by omega), Int.zero_mul]; simp only [g]; rw [if_neg (by omega)]
  have e2 : sumZ 256 (fun i => if i ≤ m ∧ m - i < 256 then a i * v (m - i) else 0) = sumZ 256 g := by
    apply sumZ_ext
    intro i hi
    simp only [g]
    by_cases hc : i ≤ m ∧ m - i < 256
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2, hi⟩]
    · rw [if_neg hc, if_neg (by omega)]
  have hg : ∀ i, min (m + 1) 256 ≤ i → g i = 0 := fun i hi => by
    simp only [g]; rw [if_neg (by omega)]
  rw [e1, e2, sumZ_trunc g (min (m + 1) 256) (m + 1) (by omega) (fun i hi _ => hg i hi),
    sumZ_trunc g (min (m + 1) 256) 256 (by omega) (fun i hi _ => hg i hi)]

/-! ## The integers in the tables -/

section
variable (pub wit : TableAssignment)

abbrev DR : CanonicalDescriptor := mlDsa65ResidueDescriptor

/-- `z_s[j]`: the stored `zs` of row `256 s + j` of `z`, minus `gamma1 − beta − 1`. -/
def zResOf (s j : Nat) : Int :=
  IntReflect.evalZ (rowZ (d := DR) pub wit zResTable (256 * s + j)) (packL zbBits) - (zOff : Int)

/-- `A_rs[i]`: `pa.a` on row `256 (5 r + s) + i`. -/
def paA (r s i : Nat) : Int := rowZ (d := DR) pub wit paTable (256 * (5 * r + s) + i) "a"

/-- `t1_r[i]`: `pt.t` on row `256 r + i`. -/
def ptT (r i : Nat) : Int := rowZ (d := DR) pub wit ptTable (256 * r + i) "t"

/-- `c[x]`: `pl − mi` on row `256 · 48 + x` of `sb`, the last SampleInBall block. -/
def cRes (x : Nat) : Int :=
  rowZ (d := DR) pub wit sbTable (256 * 48 + x) "pl" - rowZ (d := DR) pub wit sbTable (256 * 48 + x) "mi"

/-- `w'` on row `t` of `h`. -/
def wRow (t : Nat) : Int := IntReflect.evalZ (rowZ (d := DR) pub wit hTable t) (packL wbBits)

/-- `k` on row `t` of `hr`. -/
def kRow (t : Nat) : Int := IntReflect.evalZ (rowZ (d := DR) pub wit hrTable t) (packL kResBits) - (kOff : Int)

/-- `hq` on row `t` of `hr`. -/
def hqRow (t : Nat) : Int := rowZ (d := DR) pub wit hrTable t "hq"

/-- Row `r` of the identity before reduction: `Σ_s A_rs z_s − 2^13 t1_r c` over `ℤ`. -/
def resP (r : Nat) : Nat → Int := residueP (paA pub wit r) (zResOf pub wit) (ptT pub wit r) (cRes pub wit)

/-- The coefficients of `F_s = Σ_r X^{2304 r} A_rs`. -/
def paF (s e : Nat) : Int :=
  if e % 2304 < 256 ∧ e / 2304 < 6 then rowZ (d := DR) pub wit paTable (256 * (5 * (e / 2304) + s) + e % 2304) "a"
  else 0

/-- The coefficients of `T = Σ_r X^{2304 r} t1_r`. -/
def ptF (e : Nat) : Int :=
  if e % 2304 < 256 ∧ e / 2304 < 6 then rowZ (d := DR) pub wit ptTable (256 * (e / 2304) + e % 2304) "t" else 0

/-- The coefficients of `Z_s`. -/
def zV (s x : Nat) : Int := if x < 256 then zResOf pub wit s x else 0

/-- The coefficients of `C`. -/
def cV (x : Nat) : Int := if x < 256 then cRes pub wit x else 0

/-- Exponent `n` is coefficient `(n − 44032) mod 2304` of row `(n − 44032) / 2304` of the
    identity, and that coefficient has a row in `h` / `hr`. -/
abbrev resHit (n : Nat) : Prop := 44032 ≤ n ∧ (n - 44032) % 2304 < 256 ∧ (n - 44032) / 2304 < 6

/-- The row of `h` / `hr` that exponent `n` names. -/
def resRow (n : Nat) : Nat := 256 * ((n - 44032) / 2304) + (n - 44032) % 2304

end

/-! ## The tables of the residue descriptor -/

def paPoly (s : Nat) : EmitEvalPoly := { table := "pa", weight := s!"w{s}", exponent := "ex", value := c "a" }
def ptPoly : EmitEvalPoly := { table := "pt", weight := "live", exponent := "ex", value := c "t" }

theorem five_cases (s : Nat) (hs : s < 5) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega

theorem zRes_w (s : Nat) (hs : s < 5) : zResTable.columns.find? (fun x => x.name == s!"w{s}") =
    some (.preprocessedValues s!"w{s}" ((List.range 2048).map fun t => b2n (t < zResLive && t / 256 == s))) := by
  rcases five_cases s hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zRes_ex : zResTable.columns.find? (fun x => x.name == "ex") =
    some (.preprocessedValues "ex" ((List.range 2048).map fun t => if t < zResLive then t % 256 else 0)) := rfl

theorem pa_w (s : Nat) (hs : s < 5) : paTable.columns.find? (fun x => x.name == s!"w{s}") =
    some (.preprocessedValues s!"w{s}" ((List.range 8192).map fun t =>
      b2n (t < paLive && t / 256 % lCols == s))) := by
  rcases five_cases s hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pa_ex : paTable.columns.find? (fun x => x.name == "ex") =
    some (.preprocessedValues "ex" ((List.range 8192).map fun t =>
      if t < paLive then 2304 * (t / 256 / lCols) + t % 256 else 0)) := rfl

theorem pt_live : ptTable.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range 2048).map fun t => b2n (t < hLive))) := rfl

theorem pt_ex : ptTable.columns.find? (fun x => x.name == "ex") =
    some (.preprocessedValues "ex" ((List.range 2048).map fun t =>
      if t < hLive then 2304 * (t / 256) + t % 256 else 0)) := rfl

theorem sb_lastb : sbTable.columns.find? (fun x => x.name == "lastb") =
    some (.preprocessedValues "lastb" ((List.range sbRowsN).map fun r =>
      b2n (sbLive - 256 ≤ r && r < sbLive))) := rfl

theorem sb_xc : sbTable.columns.find? (fun x => x.name == "xc") =
    some (.preprocessedValues "xc" ((List.range sbRowsN).map fun r => r % 256)) := rfl

theorem h_live : hTable.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range 2048).map fun t => b2n (t < hLive))) := rfl

theorem h_wa : hTable.columns.find? (fun x => x.name == "wa") =
    some (.preprocessedValues "wa" ((List.range 2048).map fun t =>
      if t < hLive then nttAddr (12 + t / 256) 0 (t % 256) else 0)) := rfl

theorem hr_live : hrTable.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range 2048).map fun t => b2n (t < hLive))) := rfl

theorem hr_hl : hrTable.columns.find? (fun x => x.name == "hl") =
    some (.preprocessedValues "hl" ((List.range 2048).map fun t => b2n (t < hLive && t % 256 < 255))) := rfl

theorem hr_ex : hrTable.columns.find? (fun x => x.name == "ex") =
    some (.preprocessedValues "ex" ((List.range 2048).map fun t =>
      if t < hLive then resBase (t / 256) + t % 256 else 0)) := rfl

/-! ### Which rows a coefficient reads -/

theorem z_sel (s r x : Nat) :
    (b2n (r < zResLive && r / 256 == s) = 1 ∧ (if r < zResLive then r % 256 else 0) = x) ↔
      (r < 1280 ∧ r / 256 = s ∧ r % 256 = x) := by
  rw [show zResLive = 1280 from rfl, b2n_eq_one]
  by_cases h : r < 1280
  · simp only [h, ite_true, decide_true, Bool.true_and, beq_iff_eq, true_and]
  · simp only [h, ite_false, decide_false, Bool.false_and, Bool.false_eq_true, false_and]

theorem pa_sel (s r e : Nat) :
    (b2n (r < paLive && r / 256 % lCols == s) = 1 ∧
      (if r < paLive then 2304 * (r / 256 / lCols) + r % 256 else 0) = e) ↔
      (r < 7680 ∧ r / 256 % 5 = s ∧ 2304 * (r / 256 / 5) + r % 256 = e) := by
  rw [show paLive = 7680 from rfl, show lCols = 5 from rfl, b2n_eq_one]
  by_cases h : r < 7680
  · simp only [h, ite_true, decide_true, Bool.true_and, beq_iff_eq, true_and]
  · simp only [h, ite_false, decide_false, Bool.false_and, Bool.false_eq_true, false_and]

theorem pt_sel (r e : Nat) :
    (b2n (r < hLive) = 1 ∧ (if r < hLive then 2304 * (r / 256) + r % 256 else 0) = e) ↔
      (r < 1536 ∧ 2304 * (r / 256) + r % 256 = e) := by
  rw [show hLive = 1536 from rfl, b2n_eq_one]
  by_cases h : r < 1536
  · simp only [h, ite_true, decide_true, true_and]
  · simp only [h, ite_false, decide_false, Bool.false_eq_true, false_and]

theorem sb_sel (r x : Nat) :
    (b2n (sbLive - 256 ≤ r && r < sbLive) = 1 ∧ r % 256 = x) ↔ (12288 ≤ r ∧ r < 12544 ∧ r % 256 = x) := by
  rw [show sbLive = 12544 from rfl, b2n_eq_one, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem h_sel (r n : Nat) :
    (b2n (r < hLive) = 1 ∧ (if r < hLive then nttAddr (12 + r / 256) 0 (r % 256) else 0) = n) ↔
      (r < 1536 ∧ 44032 + 2304 * (r / 256) + r % 256 = n) := by
  rw [show hLive = 1536 from rfl, b2n_eq_one]
  by_cases h : r < 1536
  · simp only [h, ite_true, decide_true, true_and]; unfold nttAddr; omega
  · simp only [h, ite_false, decide_false, Bool.false_eq_true, false_and]

theorem hr_sel (r n : Nat) :
    (b2n (r < hLive) = 1 ∧ (if r < hLive then resBase (r / 256) + r % 256 else 0) = n) ↔
      (r < 1536 ∧ 44032 + 2304 * (r / 256) + r % 256 = n) := by
  rw [show hLive = 1536 from rfl, b2n_eq_one]
  by_cases h : r < 1536
  · simp only [h, ite_true, decide_true, true_and]; unfold resBase nttAddr; omega
  · simp only [h, ite_false, decide_false, Bool.false_eq_true, false_and]

theorem hl_sel (r n : Nat) :
    (b2n (r < hLive && r % 256 < 255) = 1 ∧ (if r < hLive then resBase (r / 256) + r % 256 else 0) = n) ↔
      (r < 1536 ∧ r % 256 < 255 ∧ 44032 + 2304 * (r / 256) + r % 256 = n) := by
  rw [show hLive = 1536 from rfl, b2n_eq_one]
  by_cases h : r < 1536
  · simp only [h, ite_true, decide_true, Bool.true_and, decide_eq_true_iff, true_and]
    unfold resBase nttAddr; omega
  · simp only [h, ite_false, decide_false, Bool.false_and, Bool.false_eq_true, false_and]

section
variable {pub wit : TableAssignment}

theorem lt_p61_of_lt {a : Nat} (h : a < 2 ^ 20) : a < p61 := by unfold p61; omega

/-- Coefficient `x` of `Z_s`. -/
theorem zPoly_coeff (s : Nat) (hs : s < 5) (x : Nat) :
    evalPolyCoeff DR pub wit (zTerm s).poly x = ofInt (zV pub wit s x) := by
  rw [evalPolyCoeff_pre (zTerm s).poly (t := zResTable) (T := 2048) rfl rfl (zRes_w s hs) zRes_ex
    (fun _ _ => b2n_01 _) (fun r _ => lt_p61_of_lt (by split <;> omega)) x]
  simp only [z_sel]
  unfold zV
  by_cases hx : x < 256
  · rw [if_pos hx, sumF_single (256 * s + x) 2048 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    simp [zTerm, IntReflect.evalZ, zResOf, k]
  · rw [if_neg hx, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-- Coefficient `e` of `F_s`. -/
theorem paPoly_coeff (s : Nat) (hs : s < 5) (e : Nat) :
    evalPolyCoeff DR pub wit (paPoly s) e = ofInt (paF pub wit s e) := by
  rw [evalPolyCoeff_pre (paPoly s) (t := paTable) (T := 8192) rfl rfl (pa_w s hs) pa_ex
    (fun _ _ => b2n_01 _) (fun r hr => lt_p61_of_lt (by unfold paLive kRows lCols; split <;> omega)) e]
  simp only [pa_sel]
  unfold paF
  by_cases he : e % 2304 < 256 ∧ e / 2304 < 6
  · rw [if_pos he, sumF_single (256 * (5 * (e / 2304) + s) + e % 2304) 8192 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    simp [paPoly, IntReflect.evalZ, c]
  · rw [if_neg he, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-- Coefficient `e` of `T`. -/
theorem ptPoly_coeff (e : Nat) : evalPolyCoeff DR pub wit ptPoly e = ofInt (ptF pub wit e) := by
  rw [evalPolyCoeff_pre ptPoly (t := ptTable) (T := 2048) rfl rfl pt_live pt_ex
    (fun _ _ => b2n_01 _) (fun r hr => lt_p61_of_lt (by unfold hLive; split <;> omega)) e]
  simp only [pt_sel]
  unfold ptF
  by_cases he : e % 2304 < 256 ∧ e / 2304 < 6
  · rw [if_pos he, sumF_single (256 * (e / 2304) + e % 2304) 2048 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    simp [ptPoly, IntReflect.evalZ, c]
  · rw [if_neg he, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-- Coefficient `x` of `C`. -/
theorem cPoly_coeff (x : Nat) : evalPolyCoeff DR pub wit cTerm.poly x = ofInt (cV pub wit x) := by
  rw [evalPolyCoeff_pre cTerm.poly (t := sbTable) (T := 16384) rfl rfl sb_lastb sb_xc
    (fun _ _ => b2n_01 _) (fun r _ => lt_p61_of_lt (by omega)) x]
  simp only [sb_sel]
  unfold cV
  by_cases hx : x < 256
  · rw [if_pos hx, sumF_single (256 * 48 + x) 16384 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    simp [cTerm, IntReflect.evalZ, cRes, c]
  · rw [if_neg hx, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-- Coefficient `n` of `Σ_t w'(t) X^{wa(t)}`. -/
theorem wPoly_coeff (n : Nat) :
    evalPolyCoeff DR pub wit wTerm.poly n = ofInt (if resHit n then wRow pub wit (resRow n) else 0) := by
  rw [evalPolyCoeff_pre wTerm.poly (t := hTable) (T := 2048) rfl rfl h_live h_wa
    (fun _ _ => b2n_01 _) (fun r hr => lt_p61_of_lt (by unfold hLive nttAddr; split <;> omega)) n]
  simp only [h_sel]
  unfold resHit resRow
  by_cases hn : 44032 ≤ n ∧ (n - 44032) % 2304 < 256 ∧ (n - 44032) / 2304 < 6
  · rw [if_pos hn, sumF_single (256 * ((n - 44032) / 2304) + (n - 44032) % 2304) 2048 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    rfl
  · rw [if_neg hn, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-- Coefficient `n` of `Σ_t k(t) X^{ex(t)}`. -/
theorem kPoly_coeff (n : Nat) :
    evalPolyCoeff DR pub wit kTerm.poly n = ofInt (if resHit n then kRow pub wit (resRow n) else 0) := by
  rw [evalPolyCoeff_pre kTerm.poly (t := hrTable) (T := 2048) rfl rfl hr_live hr_ex
    (fun _ _ => b2n_01 _) (fun r hr => lt_p61_of_lt (by unfold hLive resBase nttAddr; split <;> omega)) n]
  simp only [hr_sel]
  unfold resHit resRow
  by_cases hn : 44032 ≤ n ∧ (n - 44032) % 2304 < 256 ∧ (n - 44032) / 2304 < 6
  · rw [if_pos hn, sumF_single (256 * ((n - 44032) / 2304) + (n - 44032) % 2304) 2048 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    simp [kTerm, IntReflect.evalZ, kRow, k]
  · rw [if_neg hn, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-- Coefficient `n` of `Σ_t hq(t) X^{ex(t)}` over the rows with `j < 255`. -/
theorem hqPoly_coeff (sh n : Nat) :
    evalPolyCoeff DR pub wit (hqTerm sh).poly n =
      ofInt (if resHit n ∧ (n - 44032) % 2304 < 255 then hqRow pub wit (resRow n) else 0) := by
  rw [evalPolyCoeff_pre (hqTerm sh).poly (t := hrTable) (T := 2048) rfl rfl hr_hl hr_ex
    (fun _ _ => b2n_01 _) (fun r hr => lt_p61_of_lt (by unfold hLive resBase nttAddr; split <;> omega)) n]
  simp only [hl_sel]
  unfold resHit resRow
  by_cases hn : (44032 ≤ n ∧ (n - 44032) % 2304 < 256 ∧ (n - 44032) / 2304 < 6) ∧ (n - 44032) % 2304 < 255
  · rw [if_pos hn, sumF_single (256 * ((n - 44032) / 2304) + (n - 44032) % 2304) 2048 (by omega)
      (fun r _ hne => if_neg (by omega)), if_pos (by omega)]
    simp [hqTerm, IntReflect.evalZ, hqRow, c]
  · rw [if_neg hn, sumF_zero _ _ (fun r _ => if_neg (by omega)), zero_eq_ofInt]

/-! ## The terms at the coefficients of row `r` -/

theorem zTerm_coeff (s r m : Nat) (hs : s < 5) (hr : r < 6) (hm : m < 511) :
    evalTermCoeff DR pub wit (zTerm s) (44032 + 2304 * r + m) =
      ofInt (mulZ (paA pub wit r s) (zResOf pub wit s) m) := by
  rw [evalTermCoeff_prod (zTerm s) (paPoly s) rfl _ (by show resShift ≤ _; unfold resShift; omega)]
  rw [show 44032 + 2304 * r + m - (zTerm s).shift = 2304 * r + m by
    show _ - resShift = _; unfold resShift; omega]
  rw [sumF_congr (g := fun e => ofInt (paF pub wit s e * zV pub wit s (2304 * r + m - e)))
    (fun e _ => by rw [paPoly_coeff s hs, zPoly_coeff s hs, mul_ofInt]), sumF_ofInt,
    show (zTerm s).coeff = 1 from rfl, ofNat_eq_ofInt, mul_ofInt]
  refine congrArg ofInt ?_
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]
  refine conv_block _ _ _ _ r m hm (fun e he => ?_) (fun i hi => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · unfold paF; rw [if_neg (by omega)]
  · unfold paF paA
    rw [if_pos (by omega), show (2304 * r + i) / 2304 = r by omega, show (2304 * r + i) % 2304 = i by omega]
  · unfold zV; rw [if_neg (by omega)]
  · unfold zV; rw [if_pos hx]

theorem cTerm_coeff (r m : Nat) (hr : r < 6) (hm : m < 511) :
    evalTermCoeff DR pub wit cTerm (44032 + 2304 * r + m) =
      ofInt (-8192 * mulZ (ptT pub wit r) (cRes pub wit) m) := by
  rw [evalTermCoeff_prod cTerm ptPoly rfl _ (by show resShift ≤ _; unfold resShift; omega)]
  rw [show 44032 + 2304 * r + m - cTerm.shift = 2304 * r + m by
    show _ - resShift = _; unfold resShift; omega]
  rw [sumF_congr (g := fun e => ofInt (ptF pub wit e * cV pub wit (2304 * r + m - e)))
    (fun e _ => by rw [ptPoly_coeff, cPoly_coeff, mul_ofInt]), sumF_ofInt,
    show cTerm.coeff = negP (2 ^ dBits) from rfl, ofNat_negP, mul_ofInt]
  refine congrArg ofInt ?_
  rw [show ((2 ^ dBits : Nat) : Int) = 8192 by decide]
  refine congrArg (fun x => -8192 * x) ?_
  refine conv_block _ _ _ _ r m hm (fun e he => ?_) (fun i hi => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · unfold ptF; rw [if_neg (by omega)]
  · unfold ptF ptT
    rw [if_pos (by omega), show (2304 * r + i) / 2304 = r by omega, show (2304 * r + i) % 2304 = i by omega]
  · unfold cV; rw [if_neg (by omega)]
  · unfold cV; rw [if_pos hx]

theorem wTerm_coeff (n : Nat) :
    evalTermCoeff DR pub wit wTerm n = ofInt (-(if resHit n then wRow pub wit (resRow n) else 0)) := by
  rw [evalTermCoeff_single wTerm rfl n (Nat.zero_le _), show wTerm.shift = 0 from rfl, Nat.sub_zero,
    wPoly_coeff, show wTerm.coeff = negP 1 from rfl, ofNat_negP, mul_ofInt]
  refine congrArg ofInt ?_; omega

theorem kTerm_coeff (n : Nat) :
    evalTermCoeff DR pub wit kTerm n =
      ofInt (-((q : Int) * if resHit n then kRow pub wit (resRow n) else 0)) := by
  rw [evalTermCoeff_single kTerm rfl n (Nat.zero_le _), show kTerm.shift = 0 from rfl, Nat.sub_zero,
    kPoly_coeff, show kTerm.coeff = negP q from rfl, ofNat_negP, mul_ofInt]
  rw [Int.neg_mul]

theorem hqTerm_coeff (sh n : Nat) (hn : sh ≤ n) :
    evalTermCoeff DR pub wit (hqTerm sh) n =
      ofInt (-(if resHit (n - sh) ∧ (n - sh - 44032) % 2304 < 255 then hqRow pub wit (resRow (n - sh)) else 0)) := by
  rw [evalTermCoeff_single (hqTerm sh) rfl n hn, show (hqTerm sh).shift = sh from rfl,
    hqPoly_coeff, show (hqTerm sh).coeff = negP 1 from rfl, ofNat_negP, mul_ofInt]
  refine congrArg ofInt ?_; omega

/-! ## The terms at block `r` -/

theorem wTerm_blk (r m : Nat) (hr : r < 6) (hm : m < 511) :
    evalTermCoeff DR pub wit wTerm (44032 + 2304 * r + m) =
      ofInt (-(if m < 256 then wRow pub wit (256 * r + m) else 0)) := by
  rw [wTerm_coeff]
  refine congrArg (fun x => ofInt (-x)) ?_
  unfold resHit resRow
  by_cases h : m < 256
  · rw [if_pos (by omega), if_pos h, show 256 * ((44032 + 2304 * r + m - 44032) / 2304) +
      (44032 + 2304 * r + m - 44032) % 2304 = 256 * r + m by omega]
  · rw [if_neg (by omega), if_neg h]

theorem kTerm_blk (r m : Nat) (hr : r < 6) (hm : m < 511) :
    evalTermCoeff DR pub wit kTerm (44032 + 2304 * r + m) =
      ofInt (-((q : Int) * if m < 256 then kRow pub wit (256 * r + m) else 0)) := by
  rw [kTerm_coeff]
  refine congrArg (fun x => ofInt (-((q : Int) * x))) ?_
  unfold resHit resRow
  by_cases h : m < 256
  · rw [if_pos (by omega), if_pos h, show 256 * ((44032 + 2304 * r + m - 44032) / 2304) +
      (44032 + 2304 * r + m - 44032) % 2304 = 256 * r + m by omega]
  · rw [if_neg (by omega), if_neg h]

theorem hq0_blk (r m : Nat) (hr : r < 6) (hm : m < 511) :
    evalTermCoeff DR pub wit (hqTerm 0) (44032 + 2304 * r + m) =
      ofInt (-(if m < 255 then hqRow pub wit (256 * r + m) else 0)) := by
  rw [hqTerm_coeff 0 _ (Nat.zero_le _)]
  refine congrArg (fun x => ofInt (-x)) ?_
  unfold resHit resRow
  simp only [Nat.sub_zero]
  by_cases h : m < 255
  · rw [if_pos (by omega), if_pos h, show 256 * ((44032 + 2304 * r + m - 44032) / 2304) +
      (44032 + 2304 * r + m - 44032) % 2304 = 256 * r + m by omega]
  · rw [if_neg (by omega), if_neg h]

theorem hq256_blk (r m : Nat) (hr : r < 6) (hm : m < 511) :
    evalTermCoeff DR pub wit (hqTerm 256) (44032 + 2304 * r + m) =
      ofInt (-(if 256 ≤ m ∧ m - 256 < 255 then hqRow pub wit (256 * r + (m - 256)) else 0)) := by
  rw [hqTerm_coeff 256 _ (by omega)]
  refine congrArg (fun x => ofInt (-x)) ?_
  unfold resHit resRow
  by_cases h : 256 ≤ m ∧ m - 256 < 255
  · rw [if_pos (by omega), if_pos h, show 256 * ((44032 + 2304 * r + m - 256 - 44032) / 2304) +
      (44032 + 2304 * r + m - 256 - 44032) % 2304 = 256 * r + (m - 256) by omega]
  · rw [if_neg (by omega), if_neg h]

/-! ## The coefficients of row `r` -/

theorem residueCheck_terms :
    residueCheck.terms = [zTerm 0, zTerm 1, zTerm 2, zTerm 3, zTerm 4, cTerm, wTerm, kTerm, hqTerm 0,
      hqTerm 256] := rfl

theorem dvd_of_ofInt_zero {a : Int} (h : ofInt a = CommRingOps.zero) : (p61 : Int) ∣ a := by
  rw [zero_eq_ofInt, ofInt_eq_iff] at h
  exact Int.dvd_of_emod_eq_zero (by simpa using h)

/-- **Coefficient `44032 + 2304 r + m` of the identity** (`m < 511`) is, mod `p61`, row `r`'s
    `P_m − w'_m − q k_m − h_m − h_{m − 256}`, each of the last three where its row exists. -/
theorem residue_coeff (hev : evalCheckSat DR pub wit residueCheck) (r m : Nat) (hr : r < 6)
    (hm : m < 511) :
    (p61 : Int) ∣ resP pub wit r m + (-(if m < 256 then wRow pub wit (256 * r + m) else 0) +
      (-((q : Int) * if m < 256 then kRow pub wit (256 * r + m) else 0) +
      (-(if m < 255 then hqRow pub wit (256 * r + m) else 0) +
      (-(if 256 ≤ m ∧ m - 256 < 255 then hqRow pub wit (256 * r + (m - 256)) else 0) + 0)))) := by
  have h := hev (44032 + 2304 * r + m)
  unfold evalCheckCoeff at h
  rw [residueCheck_terms] at h
  simp only [List.foldr_cons, List.foldr_nil] at h
  rw [zTerm_coeff 0 r m (by decide) hr hm, zTerm_coeff 1 r m (by decide) hr hm,
    zTerm_coeff 2 r m (by decide) hr hm, zTerm_coeff 3 r m (by decide) hr hm,
    zTerm_coeff 4 r m (by decide) hr hm, cTerm_coeff r m hr hm, wTerm_blk r m hr hm,
    kTerm_blk r m hr hm, hq0_blk r m hr hm, hq256_blk r m hr hm, zero_eq_ofInt] at h
  simp only [add_ofInt] at h
  apply dvd_of_ofInt_zero
  rw [zero_eq_ofInt, ← h]
  refine congrArg ofInt ?_
  unfold resP residueP
  rw [sumZ_five, show (2 : Int) ^ dBits = 8192 by decide]
  omega

/-- **The low coefficients of row `r`**: `P_j − w'_j − q k_j − h_j ≡ 0 (mod p61)`, `h_255 = 0`. -/
theorem residue_lo (hev : evalCheckSat DR pub wit residueCheck) (r j : Nat) (hr : r < 6) (hj : j < 256) :
    (p61 : Int) ∣ resP pub wit r j - wRow pub wit (256 * r + j) - q * kRow pub wit (256 * r + j) -
      (if j < 255 then hqRow pub wit (256 * r + j) else 0) := by
  have h := residue_coeff hev r j hr (by omega)
  rw [if_pos hj, if_pos hj, if_neg (show ¬ (256 ≤ j ∧ j - 256 < 255) by omega)] at h
  rwa [show resP pub wit r j - wRow pub wit (256 * r + j) - q * kRow pub wit (256 * r + j) -
      (if j < 255 then hqRow pub wit (256 * r + j) else 0) =
    resP pub wit r j + (-wRow pub wit (256 * r + j) + (-((q : Int) * kRow pub wit (256 * r + j)) +
      (-(if j < 255 then hqRow pub wit (256 * r + j) else 0) + (-0 + 0)))) by omega]

/-- **The high coefficients of row `r`**: `P_{256 + j} − h_j ≡ 0 (mod p61)` for `j < 255`. -/
theorem residue_hi (hev : evalCheckSat DR pub wit residueCheck) (r j : Nat) (hr : r < 6) (hj : j < 255) :
    (p61 : Int) ∣ resP pub wit r (j + 256) - hqRow pub wit (256 * r + j) := by
  have h := residue_coeff hev r (j + 256) hr (by omega)
  rw [if_neg (show ¬ j + 256 < 256 by omega), if_neg (show ¬ j + 256 < 256 by omega),
    if_neg (show ¬ j + 256 < 255 by omega), if_pos (show 256 ≤ j + 256 ∧ j + 256 - 256 < 255 by omega),
    show j + 256 - 256 = j by omega] at h
  rwa [show resP pub wit r (j + 256) - hqRow pub wit (256 * r + j) =
    resP pub wit r (j + 256) + (-0 + (-((q : Int) * 0) + (-0 + (-hqRow pub wit (256 * r + j) + 0)))) by omega]

end

end Dsig.Emit.MlDsa
