import Dsig.Verifier.WordRowsCEvalW
import Dsig.Verifier.WordRowsCIndex

/-! # The compiled constant offset is the specification's

`Dsig.Verifier.WordRowsC.constAt` at the model instance (`WordRowsCSound.instModel`), over the
words `w` of a statement: what it pushes is `WordRowsSpec.WordSys.constSum` of the word system
`decode w`, and so the multilinear extension of that system's constant column.

* `constAt_eq`: at the point `r_j ++ r_i ++ sides` (`PointC`), `constAt` pushes
  `(decode w).constSum sides (r_j ++ r_i)`, in characteristic two.
* `constAt_mle`: that value is `mle (column (decode w).consts sides) (r_j ++ r_i)`.

The route: `profiles` pushes every listed shift's bit profile (`profiles_eq`); `rowConstAt_eq`
reads a row's constants as `WordRowsBlocks.rowConst`; `flatConst` is `flatConstAt`;
`blockConst` is `Block.constAt`: the template's constants against `eqPrefixSum`
(`WordRowsCSound.eqPrefix_eq`), the `.index` codes' bit weights (`indexWAt_eq`, `Block.indexW`)
through the index automaton (`WordRowsCIndex.indexAuto_eq`); `walkAll_eq` and
`WordSys.constSum_eq_items` assemble them over `WordSys.placed`. Scratch lengths are bounded at
the end of a run as in `Dsig.Verifier.WordRowsCEvalW`. -/

namespace Dsig.Verifier.WordRowsCEvalC

open Dsig.Verifier.WordRowsC hiding zero one
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr vec_length)
open Dsig.Verifier.WordRowsCSound
open Dsig.Verifier.WordRowsCWords
open Dsig.Verifier.WordRowsCEval
open Dsig.Verifier.WordRowsCEvalW
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2 sumList)
open Dsig.Compiler.UniformRowBlockSound (eqVec eqPrefixSum evalIndexBitSumWeighted
  evalIndexBitSumWeighted_sound weightedBits)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.WiringCWords (ite_eq_left_of ite_eq_right_of_not)

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F] {env : Env F}

/-! ## The point -/

/-- The constant offset's point: `r_j`, `r_i` (the decoded system's `rowVars` coordinates), the
three side weights. -/
def PointC (rJ rI sides : List F) : Prop :=
  env.x = rJ ++ rI ++ sides ∧ rJ.length = 6 ∧ rI.length = (decode env.w).rowVars ∧ sides.length = 3

section point

variable {rJ rI sides : List F} (hp : PointC (env := env) rJ rI sides) (hR56 : (decode env.w).rowVars ≤ 56)
include hp hR56

theorem PointC.len : env.x.length < 2 ^ 63 := by
  obtain ⟨hx, h1, h2, h3⟩ := hp; rw [hx]; simp only [List.length_append]; omega

theorem PointC.sliceJ : vec env.x 0 6 = rJ := by
  have hl := hp.len hR56
  obtain ⟨hx, h1, h2, h3⟩ := hp
  rw [vec_mid env.x [] rJ (rI ++ sides) (by rw [hx]; simp [List.append_assoc]) 0 6 0 6 rfl rfl (by omega) hl]
  simp [List.take_of_length_le, h1]

theorem PointC.sliceI (b n : UInt64) (bn nn : Nat) (hb : b.toNat = 6 + bn) (hn : n.toNat = nn)
    (h : bn + nn ≤ (decode env.w).rowVars) : vec env.x b n = (rI.drop bn).take nn := by
  have hl := hp.len hR56
  obtain ⟨hx, h1, h2, h3⟩ := hp
  exact vec_mid env.x rJ rI sides (by rw [hx]) b n bn nn (by rw [hb, h1]) hn (by omega) hl

theorem PointC.sidesAt (sb : Nat) (hsb : sb = 6 + (decode env.w).rowVars) : SidesAt (env := env) sb sides := by
  obtain ⟨hx, h1, h2, h3⟩ := hp
  refine ⟨by omega, fun s hs => ?_⟩
  have : sb + s = (rJ ++ rI).length + s := by simp; omega
  rw [this, hx, WiringCSound.getD_append_right]

end point

/-! ## Profiles and constants -/

section words

variable (hw : WordsOk env.w)
include hw

/-- The bit profiles of the listed shifts sit at `pb ..` of the scratch list, 64 per shift. -/
def ProfAt (t : List F) (pb : Nat) (rJ : List F) : Prop :=
  pb + 64 * wd env.w 1 ≤ t.length ∧
    ∀ o < wd env.w 1, ∀ src < 64, t.getD (pb + 64 * o + src) zero = srcW (wd env.w (wd env.w 4 + o)) src rJ

omit hw in
theorem ProfAt.append {t : List F} {pb : Nat} {rJ : List F} (h : ProfAt (env := env) t pb rJ) (tl : List F) :
    ProfAt (env := env) (t ++ tl) pb rJ := by
  refine ⟨by simp; have := h.1; omega, fun o ho src hs => ?_⟩
  have : 64 * o + src < 64 * wd env.w 1 := by omega
  rw [WiringCSound.getD_append_left _ _ _ (by have := h.1; omega), h.2 o ho src hs]

/-- **`profiles` pushes every listed shift's bit profile** at `r_j`. -/
theorem profiles_eq (t : List F) (rJ : List F) (hJ : vec env.x 0 6 = rJ) :
    ∃ P : List F, profiles (H := Model env) t = t ++ P ∧ P.length = 64 * wd env.w 1 ∧
      ProfAt (env := env) (t ++ P) t.length rJ := by
  have h1 := rd_toNat (env := env) 1 1 rfl
  have hb1 := hw.1
  have h64 : (64 * rd (Model env) 1).toNat = 64 * wd env.w 1 := by
    rw [WiringCSound.u_mul (by simp only [UInt64.reduceToNat]; rw [h1]; omega), h1]; rfl
  unfold profiles
  rw [loopPush_eq]
  refine ⟨_, rfl, by simp [h64], by simp [h64], fun o ho src hs => ?_⟩
  rw [Nat.add_assoc, WiringCSound.getD_append_right, WiringCSound.getD_range_map _ _ _ (by rw [h64]; omega)]
  have xk : (UInt64.ofNat (64 * o + src)).toNat = 64 * o + src := u_ofNat (by omega)
  have hdiv : (UInt64.ofNat (64 * o + src) / 64).toNat = o := by
    rw [UInt64.toNat_div, xk]; simp only [UInt64.reduceToNat]; omega
  have hmod : (UInt64.ofNat (64 * o + src) % 64).toNat = src := by
    rw [UInt64.toNat_mod, xk]; simp only [UInt64.reduceToNat]; omega
  have h4 := rd_toNat (env := env) 4 4 rfl
  rw [srcWAt_eq _ _ (by rw [hmod]; exact hs), hmod, hJ,
    rd_toNat _ (wd env.w 4 + o) (by rw [u_add (by rw [h4, hdiv]; have := hw.2.2.1; omega), h4, hdiv])]

omit hw in
/-- **A row's compiled constants are `WordRowsBlocks.rowConst`** of the decoded row. -/
theorem rowConstAt_eq (sides rJ : List F) (hJ : vec env.x 0 6 = rJ) (sb : UInt64)
    (hS : SidesAt (env := env) sb.toNat sides) (a i : UInt64) (an n : Nat) (ha : a.toNat = an)
    (hT : an < 2 ^ 40 ∧ n < 2 ^ 40 ∧ wd env.w (an + 1) < 2 ^ 40) (hi : i.toNat < n) :
    (rowConstAt (H := Model env) sb a i : F) = rowConst sides (rowAt env.w an i.toNat) rJ := by
  have han : an < 2 ^ 40 := hT.1
  have hn : n < 2 ^ 40 := hT.2.1
  have b1 := hT.2.2
  unfold rowConstAt
  rw [sum_eq, show (3 : UInt64).toNat = 3 from rfl]
  unfold rowConst
  apply sumTo_congr
  intro s hs3
  have xs : (UInt64.ofNat s).toNat = s := u_ofNat (by omega)
  simp only [mulz_def, coord_def]
  rw [u_add (by rw [xs]; have := hS.1; omega), xs, hS.2 s hs3, bitsOf_eq, hJ]
  unfold sideW
  have hside : (rowAt env.w an i.toNat).side s = sideAt env.w an i.toNat s := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hside]
  have e1 : (a + 1).toNat = an + 1 := by rw [u_add (by simp; omega), ha]; rfl
  have h1 := rd_toNat (env := env) _ _ e1
  simp only [sideAt]
  rw [rd_toNat _ (wd env.w (an + 1) + 3 * i.toNat + s) (by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h1, xs]; omega)]

omit hw in
/-- A template's row has the constants of the flat-table reading of its header. -/
theorem rowConst_templ (sides rJ : List F) (a N i : Nat) :
    rowConst sides (templRowAt env.w a N i) rJ = rowConst sides (rowAt env.w a i) rJ := by
  unfold rowConst
  exact sumTo_congr 3 fun s hs => by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl

end words

/-! ## Sums of zeros -/

theorem rowSum_zero (sides : List F) (R : Row) : rowSum sides R (fun _ => zero) = zero := by
  unfold rowSum
  exact sumTo_eq_zero _ fun s _ => by rw [sumList_zeros, mul_zero]

/-- With no `.index` code the automaton's weights vanish, and so does its sum. -/
theorem evalIndex_zero (z : List F) (base count : Nat) (w : Nat → F) (hw : ∀ k, w k = zero)
    (hc : count ≤ 2 ^ z.length) (h64 : z.length ≤ 64) : evalIndexBitSumWeighted z base count w = zero := by
  rw [evalIndexBitSumWeighted_sound z base count w hc h64]
  refine sumTo_eq_zero _ fun r _ => ?_
  have : weightedBits w (base + r) 64 = zero :=
    sumTo_eq_zero _ fun j _ => by split <;> first | exact hw j | rfl
  rw [this, mul_zero]

/-! ## The items -/

section items

variable (hw : WordsOk env.w) (hrv : (rowVarsOf (Model env)).toNat < 64)
include hw hrv

/-- **The flat rows' compiled constant offset is `flatConstAt`** of the flat rows placed at `c`. -/
theorem flatConst_eq (rJ rI sides : List F) (hp : PointC (env := env) rJ rI sides) (c : UInt64) (it : Item)
    (hit : itemAt (decode env.w) 0 = some it) :
    (flatConst (H := Model env) (rowVarsOf (Model env)) (6 + rowVarsOf (Model env)) c : F) =
      flatConstAt (decode env.w) ⟨it.kind, it.tv, it.iv, c.toNat⟩ sides rJ rI := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hvr := vars_le_rowVars (env := env) 0 it (by omega) hit
  unfold itemAt at hit
  simp only [↓reduceIte] at hit
  split at hit
  · exact absurd hit (by simp)
  cases hit
  simp only [Item.vars, Nat.add_zero] at hvr
  have h2 := rd_toNat (env := env) 2 2 rfl
  have htv : (clog (rd (Model env) 2)).toNat = ceilLog2 (decode env.w).flat.length := by
    rw [clog_toNat, h2, decode_flat_length]
  generalize hT : ceilLog2 (decode env.w).flat.length = tv at htv hvr
  have hT0 := hw.2.2.2.2.1
  have h6 : (6 + rowVarsOf (Model env)).toNat = 6 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  have h6tv : (6 + clog (rd (Model env) 2)).toNat = 6 + tv := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), htv]; rfl
  unfold flatConst flatConstAt
  dsimp only
  rw [mulz_def, eq_def, sumEq_eq]
  congr 1
  · rw [hp.sliceI hR56 _ _ tv ((decode env.w).rowVars - tv) h6tv
      (by rw [u_sub (by omega), hR, htv]) (by omega), u_shr _ _ (by omega), htv]
    simp only [Placed.hi, Placed.vars, Nat.add_zero]
    rw [List.take_of_length_le (by simp; have := hp.2.2.1; omega)]
  · rw [h2, ← decode_flat_length (w := env.w)]
    apply sumTo_congr
    intro k hk
    have hk2 : k < wd env.w 2 := by rw [← decode_flat_length (w := env.w)]; exact hk
    have xk : (UInt64.ofNat k).toNat = k := u_ofNat (by have := hT0.2.1; omega)
    rw [mul_comm, xk, hp.sliceI hR56 _ _ 0 tv (by rfl) htv (by omega)]
    simp only [Placed.rT, List.drop_zero]
    congr 1
    have hrow : (decode env.w).flat.getD k {} = rowAt env.w (wd env.w 5) k := by
      simp [decode, tableAt, hk2]
    rw [hrow]
    exact Eq.trans (rowConstAt_eq sides rJ (hp.sliceJ hR56) _ (hp.sidesAt hR56 _ h6) (rd (Model env) 5)
      (UInt64.ofNat k) (wd env.w 5) (wd env.w 2) (rd_toNat 5 5 rfl) ⟨hT0.1, hT0.2.1, hT0.2.2.1⟩
      (by rw [xk]; exact hk2)) (by rw [xk])

/-- **A block's compiled `.index` bit weight is `Block.indexW`** at bit `src`, read with the
profiles at `pb ..` of the scratch list. -/
theorem indexWAt_eq (rJ rI sides : List F) (hp : PointC (env := env) rJ rI sides) (t : List F)
    (ht : t.length < 2 ^ 62) (pb : UInt64) (hP : ProfAt (env := env) t pb.toNat rJ) (b : Nat) (hb : b < wd env.w 3)
    (r a tv : UInt64) (hr : r.toNat = wd env.w 6 + 5 * b) (ha : a.toNat = wd env.w (wd env.w 6 + 5 * b + 4))
    (htv : tv.toNat = ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * b + 4))))
    (hvr : tv.toNat ≤ (decode env.w).rowVars) (src : UInt64) (hs : src.toNat < 64) :
    (indexWAt (H := Model env) t pb (6 + rowVarsOf (Model env)) a tv (rd (Model env) (r + 2))
        (rd (Model env) (r + 3)) src : F) =
      (blockAt env.w b).indexW sides rJ (rI.take tv.toNat) src.toNat := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hB := hw.2.2.2.2.2 b hb
  have hT0 := hB.2.2.2.2.1
  have h6 : (6 + rowVarsOf (Model env)).toNat = 6 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  have hrN : ∀ m : UInt64, m.toNat < 5 → (r + m).toNat = wd env.w 6 + 5 * b + m.toNat := fun m hm => by
    have := hw.2.1; have := hw.2.2.2.1; rw [u_add (by omega), hr]
  have hnR := rd_toNat (env := env) _ _ (hrN 2 (by decide))
  have hoR := rd_toNat (env := env) _ _ (hrN 3 (by decide))
  simp only [UInt64.reduceToNat] at hnR hoR
  have hS := hp.sidesAt hR56 _ h6
  have hP1 := hP.1
  generalize hA : wd env.w (wd env.w 6 + 5 * b + 4) = A at ha hT0
  unfold Block.indexW
  simp only [blockAt, hA]
  rw [templAt_length, templ_rows_sum env.w _ _ _ (fun c hc => templOk_entries hT0 c hc)]
  unfold indexWAt
  have ekind : ∀ k : UInt64, k.toNat < wd env.w (wd env.w 6 + 5 * b + 2) →
      (rd (Model env) (rd (Model env) (r + 3) + 3 * k)).toNat = wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * k.toNat) :=
    fun k hk => rd_toNat _ _ (by
      have := hB.2.2.1; have := hB.2.1
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hoR]; omega)
  rw [loopWhile_eq _ _ _ _ _ fun j k hjk hk hpk => ?_]
  rotate_left
  · have hk' : k.toNat < wd env.w (wd env.w 6 + 5 * b + 2) := by rw [← hnR]; exact UInt64.lt_iff_toNat_lt.1 hk
    have hj' := UInt64.le_iff_toNat_le.1 hjk
    have hle := WordsOk.kind_le hw hb hj' hk'
    have h1 := (hB.2.2.2.2.2 j.toNat (by omega)).1
    rw [beq_iff_eq] at hpk ⊢
    have ek := ekind k hk'
    rw [hpk] at ek
    exact UInt64.toNat_inj.mp (by rw [ekind j (by omega)]; simp only [UInt64.reduceToNat] at ek ⊢; omega)
  rw [loop_eq, hnR]
  suffices h : ∀ m, m ≤ wd env.w (wd env.w 6 + 5 * b + 2) →
      (List.range m).foldl (fun acc k =>
        if rd (Model env) (rd (Model env) (r + 3) + 3 * UInt64.ofNat k) == 1 then
          groupFold (H := Model env) a (UInt64.ofNat k) (fun acc e => entryAdd (6 + rowVarsOf (Model env)) tv e acc
            (Ops.get t (pb + 64 * rd (Model env) (e + 2) + src))) acc
        else acc) (WordRowsC.zero : Model env) =
      sumTo (fun c => sumList ((groupAt env.w A c).map fun e =>
        mul (eqVec (rI.take tv.toNat) e.1) (mul (sideW sides e.2.1)
          (match ((List.range (wd env.w (wd env.w 6 + 5 * b + 2))).map
              (refAt env.w (wd env.w (wd env.w 6 + 5 * b + 3))))[(c, e.2.2).1]? with
            | some .index => srcW (c, e.2.2).2 src.toNat rJ
            | _ => zero)))) m from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    show _ = add _ _
    have xm : (UInt64.ofNat m).toNat = m := u_ofNat (by have := hB.2.1; omega)
    have ek : (rd (Model env) (r + 3) + 3 * UInt64.ofNat m).toNat = wd env.w (wd env.w 6 + 5 * b + 3) + 3 * m := by
      have := hB.2.2.1
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hoR, xm]; omega
    have hkind := rd_toNat (env := env) _ _ ek
    have href : ((List.range (wd env.w (wd env.w 6 + 5 * b + 2))).map
        (refAt env.w (wd env.w (wd env.w 6 + 5 * b + 3))))[m]? =
        some (refAt env.w (wd env.w (wd env.w 6 + 5 * b + 3)) m) := by
      simp [show m < wd env.w (wd env.w 6 + 5 * b + 2) by omega]
    simp only [href]
    have hk1 := (hB.2.2.2.2.2 m (by omega)).1
    by_cases h1 : wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * m) = 1
    · have hcond : (rd (Model env) (rd (Model env) (r + 3) + 3 * UInt64.ofNat m) == 1) = true := by
        rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [hkind, h1]; rfl)
      rw [ite_eq_left_of hcond]
      simp only [refAt, h1, Nat.one_ne_zero, ↓reduceIte]
      rw [groupFold_eq a (UInt64.ofNat m) A ha hT0 (by rw [xm]; omega) hB.2.1 _ (fun k =>
          mul (eqVec (rI.take tv.toNat) (wd env.w (entryAt env.w A m k)))
            (mul (sideW sides (wd env.w (entryAt env.w A m k + 1)))
              (srcW (wd env.w (wd env.w 4 + wd env.w (entryAt env.w A m k + 2))) src.toNat rJ))) ?_]
      · rw [xm]
        congr 1
        unfold groupAt
        rw [List.map_map, sumList_range]
        rfl
      · intro acc e k hk he
        rw [xm] at hk he
        obtain ⟨hrow, hside, hop⟩ := (hT0.2.2.2.2.2 m (by omega)).2.2 k hk
        have hE := hT0.2.2.2.2.1
        have er : (rd (Model env) e).toNat = wd env.w (entryAt env.w A m k) := rd_toNat _ _ he
        have e1 : (e + 1).toNat = entryAt env.w A m k + 1 := by
          rw [UInt64.toNat_add, he]; unfold entryAt at he ⊢; simp only [UInt64.reduceToNat]
          have := hT0.2.2.2.2.2 m (by omega); omega
        have e2 : (e + 2).toNat = entryAt env.w A m k + 2 := by
          rw [UInt64.toNat_add, he]; unfold entryAt at he ⊢; simp only [UInt64.reduceToNat]
          have := hT0.2.2.2.2.2 m (by omega); omega
        have es := rd_toNat (env := env) _ _ e1
        have eop := rd_toNat (env := env) _ _ e2
        unfold entryAdd
        simp only [addEqMul_def, mul_def, coord_def, get_def]
        rw [u_add (by rw [es]; have := hS.1; omega), es, hS.2 _ hside,
          show (pb + 64 * rd (Model env) (e + 2) + src).toNat = pb.toNat + 64 * wd env.w (entryAt env.w A m k + 2) + src.toNat by
            simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, eop]; omega,
          hP.2 _ hop src.toNat hs, er, hp.sliceI hR56 _ _ 0 tv.toNat (by rfl) rfl (by omega)]
        simp only [List.drop_zero, sideW]
        rw [mul_comm]
    · have h0 : wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * m) = 0 := by omega
      have hcond : ¬ (rd (Model env) (rd (Model env) (r + 3) + 3 * UInt64.ofNat m) == 1) = true := by
        rw [beq_iff_eq]; intro e; apply h1; rw [← hkind, e]; rfl
      rw [ite_eq_right_of_not hcond]
      simp only [refAt, h0, ↓reduceIte, mul_zero]
      rw [sumList_zeros, add_zero]

omit hw hrv in
/-- What `hasIndex` answering `false` says: no code from `c` on is an `.index` one. -/
theorem hasIndex_false (oRefs nRefs : UInt64) : ∀ n (c : UInt64), nRefs.toNat - c.toNat = n →
    hasIndex (Model env) oRefs nRefs c = false → ∀ c' : UInt64, c.toNat ≤ c'.toNat → c' < nRefs →
      rd (Model env) (oRefs + 3 * c') ≠ 1 := by
  intro n
  induction n with
  | zero => intro c hn _ c' h1 h2; have := UInt64.lt_iff_toNat_lt.1 h2; omega
  | succ n ih =>
    intro c hn h c' h1 h2
    have hc : c < nRefs := UInt64.lt_iff_toNat_lt.2 (by omega)
    rw [hasIndex, dite_eq_left hc] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    by_cases e : c' = c
    · subst e; exact h.1
    · have hc1 : (c + 1).toNat = c.toNat + 1 := by
        rw [u_add (by have := UInt64.lt_iff_toNat_lt.1 hc; have := nRefs.toNat_lt; simp; omega)]; rfl
      have hne : c'.toNat ≠ c.toNat := fun x => e (UInt64.toNat_inj.mp x)
      exact ih (c + 1) (by omega) h.2 c' (by omega) h2

/-- **A block's compiled constant offset is `Block.constAt`** of the block placed at `c`: it
appends a tail, and when the list it leaves is below `2 ^ 62` entries its last entry is the
closed form. -/
theorem blockConst_eq (rJ rI sides : List F) (hp : PointC (env := env) rJ rI sides) (pb bU : UInt64) (b : Nat)
    (hbU : bU.toNat = b) (hb : b < wd env.w 3) (it : Item) (hit : itemAt (decode env.w) (b + 1) = some it)
    (c : UInt64) (t : List F) :
    ∃ tl, blockConst (H := Model env) t pb (rowVarsOf (Model env)) (6 + rowVarsOf (Model env)) bU c = t ++ tl ∧
      tl.length ≤ 65 ∧
      (ProfAt (env := env) t pb.toNat rJ → (t ++ tl).length < 2 ^ 62 →
        (top (H := Model env) (t ++ tl) : F) =
          (decode env.w).itemConstAt sides rJ rI ⟨it.kind, it.tv, it.iv, c.toNat⟩) := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  have hvr := vars_le_rowVars (env := env) (b + 1) it (by omega) hit
  have hB := hw.2.2.2.2.2 b hb
  have hT0 := hB.2.2.2.2.1
  unfold itemAt at hit
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hit
  rw [decode_block b hb] at hit
  dsimp only at hit
  split at hit
  · exact absurd hit (by simp)
  cases hit
  simp only [Item.vars, blockAt, templAt, List.length_map, List.length_range] at hvr ⊢
  have hgb : (decode env.w).blocks.getD b default = blockAt env.w b := by
    rw [List.getD_eq_getElem?_getD, decode_block b hb]; rfl
  simp only [WordSys.itemConstAt, hgb]
  have hr := recAt hw b hb bU hbU
  have hrN : ∀ m : UInt64, m.toNat < 5 → (rd (Model env) 6 + 5 * bU + m).toNat = wd env.w 6 + 5 * b + m.toNat :=
    fun m hm => by have := hw.2.1; have := hw.2.2.2.1; rw [u_add (by omega), hr]
  have hr4 := hrN 4 (by decide)
  simp only [UInt64.reduceToNat] at hr4
  have ha := rd_toNat (env := env) _ _ hr4
  have hn := rd_toNat (env := env) _ _ ha
  have hcnt := rd_toNat (env := env) _ _ hr
  have hidx := rd_toNat (env := env) _ _ (hrN 1 (by decide))
  simp only [UInt64.reduceToNat] at hidx
  have htv : (clog (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4)))).toNat =
      ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * b + 4))) := by rw [clog_toNat, hn]
  have hiv : (clog (rd (Model env) (rd (Model env) 6 + 5 * bU))).toNat = ceilLog2 (wd env.w (wd env.w 6 + 5 * b)) := by
    rw [clog_toNat, hcnt]
  have htl := ceilLog2_lt40 _ hT0.2.1
  have hil := ceilLog2_lt40 _ hB.1
  have h6 : (6 + rowVarsOf (Model env)).toNat = 6 + (decode env.w).rowVars := by
    rw [u_add (by simp only [UInt64.reduceToNat]; omega), hR]; rfl
  have hcle : wd env.w (wd env.w 6 + 5 * b) ≤ 2 ^ ceilLog2 (wd env.w (wd env.w 6 + 5 * b)) := le_pow_ceilLog2 _
  unfold blockConst
  dsimp only
  generalize hTV : clog (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4))) = tv at htv ⊢
  generalize hIV : clog (rd (Model env) (rd (Model env) 6 + 5 * bU)) = iv at hiv ⊢
  have hvv : (tv + iv).toNat = tv.toNat + iv.toNat := by rw [u_add (by omega)]
  have h6tv : (6 + tv).toNat = 6 + tv.toNat := by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have h6v : (6 + tv + iv).toNat = 6 + (tv.toNat + iv.toNat) := by
    rw [u_add (by rw [h6tv]; omega), h6tv]; omega
  have hhi : (Ops.eq (6 + tv + iv) (rowVarsOf (Model env) - (tv + iv)) (c >>> (tv + iv)) : Model env) =
      Placed.hi ⟨.block b, tv.toNat, iv.toNat, c.toNat⟩ rI := by
    rw [eq_def, hp.sliceI hR56 _ _ (tv.toNat + iv.toNat) ((decode env.w).rowVars - (tv.toNat + iv.toNat)) h6v
      (by rw [u_sub (by rw [hvv]; omega), hR, hvv]) (by omega), u_shr _ _ (by rw [hvv]; omega), hvv]
    simp only [Placed.hi, Placed.vars]
    rw [List.take_of_length_le (by simp; have := hp.2.2.1; omega)]
  have hK : vec env.x (6 + tv) iv = (rI.drop tv.toNat).take iv.toNat :=
    hp.sliceI hR56 _ _ tv.toNat iv.toNat h6tv rfl (by omega)
  have hbase : (sumEq (H := Model env) (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4))) 6 tv
      (fun tr => rowConstAt (H := Model env) (6 + rowVarsOf (Model env)) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4)) tr) : F) =
      (blockAt env.w b).constBase sides rJ (rI.take tv.toNat) := by
    unfold Block.constBase
    rw [sumEq_eq, hn]
    simp only [blockAt, templAt, List.length_map, List.length_range]
    apply sumTo_congr
    intro k hk
    have xk : (UInt64.ofNat k).toNat = k := u_ofNat (by have := hT0.2.1; omega)
    rw [mul_comm, xk, hp.sliceI hR56 _ _ 0 tv.toNat (by rfl) rfl (by omega)]
    simp only [List.drop_zero]
    congr 1
    have hrow : ((List.range (wd env.w (wd env.w (wd env.w 6 + 5 * b + 4)))).map
        (templRowAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) (wd env.w (wd env.w 6 + 5 * b + 2)))).getD k {} =
        templRowAt env.w (wd env.w (wd env.w 6 + 5 * b + 4)) (wd env.w (wd env.w 6 + 5 * b + 2)) k := by simp [hk]
    rw [hrow, rowConst_templ]
    exact Eq.trans (rowConstAt_eq sides rJ (hp.sliceJ hR56) _ (hp.sidesAt hR56 _ h6) _ (UInt64.ofNat k)
      _ _ ha ⟨hT0.1, hT0.2.1, hT0.2.2.1⟩ (by rw [xk]; exact hk)) (by rw [xk])
  have hown : (mulz (H := Model env) (sumEq (H := Model env) (rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4))) 6 tv
      (fun tr => rowConstAt (H := Model env) (6 + rowVarsOf (Model env)) (rd (Model env) (rd (Model env) 6 + 5 * bU + 4)) tr))
      (eqPrefix (H := Model env) (6 + tv) iv (rd (Model env) (rd (Model env) 6 + 5 * bU))) : F) =
      mul ((blockAt env.w b).constBase sides rJ (rI.take tv.toNat))
        (eqPrefixSum ((rI.drop tv.toNat).take iv.toNat) (blockAt env.w b).count) := by
    rw [mulz_def, hbase, eqPrefix_eq _ _ _ (by omega), hK, hcnt]; rfl
  by_cases hz : Ops.isZero (Ops.eq (6 + tv + iv) (rowVarsOf (Model env) - (tv + iv)) (c >>> (tv + iv)) : Model env) = true
  · rw [ite_eq_left_of hz, push_def]
    refine ⟨[_], rfl, by simp, fun _ hl => ?_⟩
    rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl; omega)]
    have h0 := env.isZ_ok _ hz
    rw [hhi] at h0
    unfold Block.constAt
    rw [← htv, ← hiv, h0, zero_mul]; rfl
  rw [ite_eq_right_of_not hz]
  rw [← htv, ← hiv]
  unfold Block.constAt
  simp only [Placed.rT, Placed.rK]
  by_cases hI : hasIndex (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 3))
      (rd (Model env) (rd (Model env) 6 + 5 * bU + 2)) 0 = true
  · rw [ite_eq_left_of hI]
    rw [loopPush_eq, push_def, show (64 : UInt64).toNat = 64 from rfl]
    refine ⟨_, List.append_assoc _ _ _, by simp, fun hP hl => ?_⟩
    rw [← List.append_assoc] at hl ⊢
    have hl0 : t.length + 64 < 2 ^ 62 := by
      simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hl; omega
    rw [top_append _ _ (by simp only [List.length_append, List.length_map, List.length_range]; omega),
      mul_def, add_def, hhi, hown]
    have hwb : (Ops.len (H := Model env) t).toNat = t.length := by rw [len_def, u_ofNat (by omega)]
    rw [WordRowsCIndex.indexAuto_eq (env := env) _ (6 + tv) iv _ _ _ (by omega) (by rw [hcnt, hiv]; exact hcle)
      (fun k => (blockAt env.w b).indexW sides rJ (rI.take tv.toNat) k) (fun k hk => by
        rw [hwb, WiringCSound.getD_append_right, WiringCSound.getD_range_map _ _ _ hk]
        have xk : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
        rw [indexWAt_eq hw hrv rJ rI sides hp t (by omega) pb hP b hb _ _ tv hr ha htv (by omega) _
          (by rw [xk]; exact hk), xk]) (by rw [hwb]; omega), hK, hidx, hcnt]
    rfl
  · rw [ite_eq_right_of_not hI, push_def]
    refine ⟨[_], rfl, by simp, fun _ hl => ?_⟩
    rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl; omega), mul_def, hhi, hown]
    have hI' : hasIndex (Model env) (rd (Model env) (rd (Model env) 6 + 5 * bU + 3))
        (rd (Model env) (rd (Model env) 6 + 5 * bU + 2)) 0 = false := by simpa using hI
    have hnR := rd_toNat (env := env) _ _ (hrN 2 (by decide))
    have hoR := rd_toNat (env := env) _ _ (hrN 3 (by decide))
    simp only [UInt64.reduceToNat] at hnR hoR
    have hzero : ∀ k, (blockAt env.w b).indexW sides rJ (rI.take tv.toNat) k = zero := by
      intro k
      unfold Block.indexW
      refine sumTo_eq_zero _ fun tr _ => ?_
      rw [rowSum_congr _ _ _ (fun _ => zero) (fun u => ?_), rowSum_zero, mul_zero]
      simp only [blockAt]
      by_cases hu : u.1 < wd env.w (wd env.w 6 + 5 * b + 2)
      · have href : ((List.range (wd env.w (wd env.w 6 + 5 * b + 2))).map
            (refAt env.w (wd env.w (wd env.w 6 + 5 * b + 3))))[u.1]? =
            some (refAt env.w (wd env.w (wd env.w 6 + 5 * b + 3)) u.1) := by simp [hu]
        rw [href]
        have xu : (UInt64.ofNat u.1).toNat = u.1 := u_ofNat (by have := hB.2.1; omega)
        have hne := hasIndex_false (env := env) _ _ _ 0 rfl hI' (UInt64.ofNat u.1) (by simp)
          (UInt64.lt_iff_toNat_lt.2 (by rw [xu, hnR]; exact hu))
        have ek : (rd (Model env) (rd (Model env) 6 + 5 * bU + 3) + 3 * UInt64.ofNat u.1).toNat =
            wd env.w (wd env.w 6 + 5 * b + 3) + 3 * u.1 := by
          have := hB.2.2.1
          simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hoR, xu]; omega
        have hk1 := (hB.2.2.2.2.2 u.1 hu).1
        have h0 : wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * u.1) = 0 := by
          have : wd env.w (wd env.w (wd env.w 6 + 5 * b + 3) + 3 * u.1) ≠ 1 := fun e1 =>
            hne (UInt64.toNat_inj.mp (by rw [rd_toNat _ _ ek, e1]; rfl))
          omega
        simp only [refAt, h0, ↓reduceIte]
      · rw [List.getElem?_eq_none (by simp; omega)]
    have hKl : ((rI.drop tv.toNat).take iv.toNat).length = iv.toNat := by
      simp only [List.length_take, List.length_drop, hp.2.2.1]; omega
    rw [evalIndex_zero _ _ _ _ hzero (by rw [hKl, hiv]; exact hcle) (by rw [hKl]; omega), add_zero]

/-! ## The constant offset -/

/-- **The compiled constant offset is `WordSys.constSum`**: at the point `r_j ++ r_i ++ sides`
(`PointC`), `constAt` extends the scratch list, and when the list it leaves has fewer than
`2 ^ 62` entries its last entry is `(decode w).constSum sides (r_j ++ r_i)`. Who discharges the
hypotheses: `h2` the field (`GF(2^k)`; the instance prefix sum `eqPrefixSum` and the index
automaton are the entries' sums in characteristic two); `hw` the compiled `wordsOk`
(`wordsOk_sound`); `hrv` `WordRowsEval::new`; `hp` `WordRowsEval::const_sum` (it refuses slices of
other lengths); `ht` the list the evaluation starts from (empty in the Rust); the bound on the
list it leaves the arena (a `Vec<u64>`, read only at its length by `Arena::result`). -/
theorem constAt_eq (h2 : Char2 F) (rJ rI sides : List F) (hp : PointC (env := env) rJ rI sides)
    (t : List F) (ht : t.length < 2 ^ 62) :
    ∃ tl, constAt (H := Model env) t (rowVarsOf (Model env)) = t ++ tl ∧ tl.length ≤ 2 ^ 48 ∧
      ((t ++ tl).length < 2 ^ 62 →
        (top (H := Model env) (t ++ tl) : F) = (decode env.w).constSum sides (rJ ++ rI)) := by
  obtain ⟨hR, hR56⟩ := rv_facts hw hrv
  unfold constAt
  dsimp only
  have hkb : (Ops.len (H := Model env) t).toNat = t.length := by rw [len_def, u_ofNat (by omega)]
  obtain ⟨P, eP, hPl, hP⟩ := profiles_eq hw t rJ (hp.sliceJ hR56)
  rw [eP]
  rw [← hkb] at hP
  obtain ⟨tl, e1, l1, e2⟩ := walkAll_eq hw hrv (t ++ P)
    (fun t' j c => if j == 0 then Ops.push t' (flatConst (H := Model env) (rowVarsOf (Model env))
        (6 + rowVarsOf (Model env)) c : Model env)
      else blockConst (H := Model env) t' (Ops.len (H := Model env) t) (rowVarsOf (Model env))
        (6 + rowVarsOf (Model env)) (j - 1) c)
    ((decode env.w).itemConstAt sides rJ rI) 65 (2 ^ 62) (by decide) (fun pre j c it hj hit => by
      by_cases h0 : j = 0
      · subst h0
        rw [ite_eq_left_of (by rfl)]
        have hk := itemAt_kind _ _ _ hit
        refine ⟨[(flatConst (H := Model env) (rowVarsOf (Model env)) (6 + rowVarsOf (Model env)) c : F)], rfl,
          by simp, fun hl => ?_⟩
        rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hl ⊢; omega),
          flatConst_eq hw hrv rJ rI sides hp c it hit]
        cases hki : it.kind with
        | flat => rfl
        | block i => rw [hki] at hk; simp [kindIdx] at hk
      · rw [ite_eq_right_of_not (by simpa using h0)]
        have hj0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
        have hjb : (j - 1).toNat = j.toNat - 1 := by rw [u_sub (by simp; omega)]; rfl
        obtain ⟨tl, e, l, v⟩ := blockConst_eq hw hrv rJ rI sides hp _ (j - 1) (j.toNat - 1) hjb
          (by omega) it (by rw [show j.toNat - 1 + 1 = j.toNat by omega]; exact hit) c (t ++ P ++ pre)
        exact ⟨tl, e, l, fun hl => v (hP.append pre) hl⟩)
  refine ⟨P ++ tl, by rw [e1]; simp, by have := hw.1; have := hw.2.1; simp only [List.length_append]; omega,
    fun hl => ?_⟩
  rw [show t ++ (P ++ tl) = t ++ P ++ tl by simp] at hl ⊢
  rw [e2 hl, WordSys.constSum_eq_items h2 _ _ _ (by simp [hp.2.1, hp.2.2.1]) (by omega)]
  have h1 := hp.2.1
  simp [h1]

/-- **What the running constant offset pushes is the multilinear extension of the decoded
system's constant column**: `constAt`'s last entry is `mle (column (decode w).consts sides)
(r_j ++ r_i)` (`WordSys.constSum_eq_mle`). Hypotheses as in `constAt_eq`. -/
theorem constAt_mle (h2 : Char2 F) (rJ rI sides : List F) (hp : PointC (env := env) rJ rI sides)
    (t : List F) (ht : t.length < 2 ^ 62) :
    ∃ tl, constAt (H := Model env) t (rowVarsOf (Model env)) = t ++ tl ∧
      ((t ++ tl).length < 2 ^ 62 →
        (top (H := Model env) (t ++ tl) : F) = mle (column (decode env.w).consts sides) (rJ ++ rI)) := by
  obtain ⟨tl, e1, -, e2⟩ := constAt_eq hw hrv h2 rJ rI sides hp t ht
  refine ⟨tl, e1, fun hl => ?_⟩
  rw [e2 hl, WordSys.constSum_eq_mle h2 _ _ _ (by simp [hp.2.1, hp.2.2.1])]

end items

end Dsig.Verifier.WordRowsCEvalC
