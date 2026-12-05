/-
# `Dsig.Piop.PiopZkEvalChecks` — validation and algebraic soundness of `evalChecks` in hiding mode

Bridges `Dsig.Ir.EvalCheck` (`evalCheckSat`, `SatEval`, `validateEvalChecks`) to the hiding-mode
channel check (`Dsig.Piop.ZkVerifier.chanEvalTable`, `channelZ`):

1. `EvalAdmissible` / `evalAdmissible_of_validate`: extracts table existence, preprocessed
   weight/exponent columns, affine value expressions, factor publicity, and degree bounds
   (`≤ evalDegreeMax`) from `validateEvalChecks d = .ok ()`.
2. Polynomial evaluation bridge (`psum_evalPolyCoeff_eq`, `factorOpt_eq_psum`,
   `psum_evalTermCoeff_eq`, `psum_evalCheckCoeff_eq`): proves that the table-grouped row sums of
   `evalWeight · value` equal `Σ_{ci < E} cw[ci] · E_{ci}(rho)` where `E_{ci}(rho)` is the
   univariate evaluation at `rho` of check `ci`'s `Fp61[X]` coefficient sequence (`evalCheckCoeff`).
3. Decidable `SatEval` check (`checkSatEvalBool`, `checkSatEvalBool_iff`) and two-phase statement
   `SatEvalAt`, eliminating the `d.evalChecks = []` restriction for descriptors with polynomial
   evaluation identities (such as `p256_ecdsa_a_linked`, `p256_link_r3`, and `mldsa65_residue`).
-/
import Dsig.Piop.PiopZkSound
import Dsig.Piop.PiopSoundSat
import Dsig.Piop.PiopSoundEval
import Dsig.Ir.EvalCheck
import Dsig.Ir.SecondPhase
import Dsig.Tactics.FieldAlg

namespace Dsig.Piop.ZkEvalChecks

open Dsig.Ir Dsig.Piop.Twist Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.ZkSound
  CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Extracting `EvalAdmissible` from `validateEvalChecks` -/

section ValidateEval

/-- Per-polynomial invariants enforced by `validateEvalPoly`. -/
def EvalPolyAdmissible (d : CanonicalDescriptor) (p : EmitEvalPoly) (isFactor : Bool) : Prop :=
  ∃ t, findTable d p.table = some t ∧
    (preprocessedMax t p.weight).isSome ∧
    (preprocessedMax t p.exponent).isSome ∧
    affineValidOn t p.value = true ∧
    (isFactor = true → exprPublicOn t p.value = true)

/-- The invariants `validateEvalChecks d = .ok ()` establishes for every eval check and term. -/
structure EvalAdmissible (d : CanonicalDescriptor) : Prop where
  nonempty : ∀ e ∈ d.evalChecks, 1 ≤ e.terms.length
  terms : ∀ e ∈ d.evalChecks, ∀ tm ∈ e.terms,
    tm.coeff < p61 ∧
    EvalPolyAdmissible d tm.poly false ∧
    (∀ f, tm.factor = some f → EvalPolyAdmissible d f true) ∧
    evalTermDegree d tm ≤ evalDegreeMax

private theorem validateEvalPoly_ok {d : CanonicalDescriptor} {ctx : String} {p : EmitEvalPoly}
    {isFactor : Bool} {m : Nat} (h : validateEvalPoly d ctx p isFactor = .ok m) :
    EvalPolyAdmissible d p isFactor ∧ evalPolyDegree d p = m := by
  unfold validateEvalPoly at h
  cases ht : findTable d p.table with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; dsimp only at h
    cases hw : preprocessedMax t p.weight with
    | none => rw [hw] at h; cases h
    | some _ =>
      rw [hw] at h; dsimp only at h
      cases he : preprocessedMax t p.exponent with
      | none => rw [he] at h; cases h
      | some m' =>
        rw [he] at h; dsimp only at h
        obtain ⟨haff, h⟩ := ite_jp h
        have hpub : isFactor = true → exprPublicOn t p.value = true := by
          intro his
          subst his
          cases hp : exprPublicOn t p.value with
          | true => rfl
          | false => simp [hp, throw, bind, Except.bind] at h
        have hm : m' = m := by
          cases his : isFactor with
          | false => simp [his, pure, Except.pure] at h; exact h
          | true =>
            have hp := hpub his
            simp [his, hp, pure, Except.pure] at h; exact h
        subst hm
        refine ⟨⟨t, ht, by simp [hw], by simp [he], haff, hpub⟩, ?_⟩
        unfold evalPolyDegree
        rw [ht]; dsimp only
        rw [he]; rfl

/-- **`validateEvalChecks` implies `EvalAdmissible`.** -/
theorem evalAdmissible_of_validate (d : CanonicalDescriptor) (h : validateEvalChecks d = .ok ()) :
    EvalAdmissible d := by
  unfold validateEvalChecks at h
  obtain ⟨_, hchecks, _⟩ := bind_ok h
  have hall : ∀ e ∈ d.evalChecks, 1 ≤ e.terms.length ∧
      ∀ tm ∈ e.terms, tm.coeff < p61 ∧ EvalPolyAdmissible d tm.poly false ∧
        (∀ f, tm.factor = some f → EvalPolyAdmissible d f true) ∧
        evalTermDegree d tm ≤ evalDegreeMax := by
    exact forIn_ok_all _ _ (fun e s hs => by
      obtain ⟨_, hs⟩ := ite_jp hs
      obtain ⟨hlen, hs⟩ := ite_jp hs
      obtain ⟨_, htms, hs⟩ := bind_ok hs
      cases hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      refine ⟨⟨hlen.1, ?_⟩, rfl⟩
      exact forIn_ok_all _ _ (fun tm s' hs' => by
        obtain ⟨hcoeff, hs'⟩ := ite_jp hs'
        obtain ⟨dv, hdv, hs'⟩ := bind_ok hs'
        obtain ⟨hpv, hdegv⟩ := validateEvalPoly_ok hdv
        cases hf : tm.factor with
        | none =>
          rw [hf] at hs'; dsimp only [pure, Except.pure, bind, Except.bind] at hs'
          obtain ⟨hdle, hs''⟩ := ite_last hs'
          refine ⟨⟨hcoeff, hpv, (fun _ h => by cases h), ?_⟩, hs''⟩
          unfold evalTermDegree evalFactorDegree
          rw [hf, hdegv]; dsimp only
          omega
        | some f =>
          rw [hf] at hs'; dsimp only at hs'
          obtain ⟨df, hdf, hs'⟩ := bind_ok hs'
          obtain ⟨hpf, hdegf⟩ := validateEvalPoly_ok hdf
          obtain ⟨hdle, hs''⟩ := ite_last hs'
          refine ⟨⟨hcoeff, hpv, (fun f' h => by cases h; exact hpf), ?_⟩, hs''⟩
          unfold evalTermDegree evalFactorDegree
          rw [hf]; dsimp only
          rw [hdegf, hdegv]
          omega) _ _ htms) _ _ hchecks
  exact ⟨fun e he => (hall e he).1, fun e he => (hall e he).2⟩

theorem EvalPolyAdmissible.wf {d : CanonicalDescriptor} {p : EmitEvalPoly} {isF : Bool}
    (h : EvalPolyAdmissible d p isF) : EvalPolyWf d p := by
  obtain ⟨t, ht, _, hexp, _, _⟩ := h
  intro t' ht'
  rw [ht] at ht'
  cases ht'
  exact hexp

theorem EvalAdmissible.termWf {d : CanonicalDescriptor} (ha : EvalAdmissible d) {e : EmitEvalCheck}
    (he : e ∈ d.evalChecks) {tm : EmitEvalTerm} (htm : tm ∈ e.terms) : EvalTermWf d tm :=
  ⟨(ha.terms e he tm htm).2.1.wf, fun f hf => ((ha.terms e he tm htm).2.2.1 f hf).wf⟩

theorem EvalAdmissible.checkDegree_le {d : CanonicalDescriptor} (ha : EvalAdmissible d)
    {e : EmitEvalCheck} (he : e ∈ d.evalChecks) : evalCheckDegree d e ≤ evalDegreeMax := by
  unfold evalCheckDegree
  exact foldr_max_le (evalTermDegree d) evalDegreeMax e.terms
    (fun tm htm => (ha.terms e he tm htm).2.2.2)

theorem EvalAdmissible.polyTableLt {d : CanonicalDescriptor} (ha : EvalAdmissible d)
    {e : EmitEvalCheck} (he : e ∈ d.evalChecks) {tm : EmitEvalTerm} (htm : tm ∈ e.terms) :
    tableIdx d tm.poly.table < d.tables.length := by
  obtain ⟨t, ht, _⟩ := (ha.terms e he tm htm).2.1
  exact tableIdx_lt_of_findTable ht

theorem EvalAdmissible.evalTables_nonempty {d : CanonicalDescriptor} (ha : EvalAdmissible d)
    {e : EmitEvalCheck} (he : e ∈ d.evalChecks) : (evalTables d).isEmpty = false := by
  obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp he
  have hne := ha.nonempty d.evalChecks[ci] (List.getElem_mem hci)
  cases hts : d.evalChecks[ci].terms with
  | nil => rw [hts] at hne; simp at hne
  | cons tm rest =>
    have htm : tm ∈ d.evalChecks[ci].terms := by rw [hts]; exact List.mem_cons_self
    have hlt := ha.polyTableLt (List.getElem_mem hci) htm
    have hmem_all : (ci, tm) ∈ evalTermsAll d := by
      unfold evalTermsAll
      refine List.mem_flatMap.mpr ⟨(d.evalChecks[ci], ci),
        List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hci),
        List.mem_map.mpr ⟨tm, htm, rfl⟩⟩
    have hmem_of : (ci, tm) ∈ evalTermsOf d (tableIdx d tm.poly.table) :=
      List.mem_filter.mpr ⟨hmem_all, beq_self_eq_true _⟩
    have hmem_et : tableIdx d tm.poly.table ∈ evalTables d := by
      simp only [evalTables, List.mem_filter, List.mem_range, hlt, true_and, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem hmem_of
    cases het : evalTables d with
    | nil => rw [het] at hmem_et; cases hmem_et
    | cons _ _ => rfl

theorem evalTermsAll_mem_iff {d : CanonicalDescriptor} {ci : Nat} {tm : EmitEvalTerm} :
    (ci, tm) ∈ evalTermsAll d ↔
      ∃ hci : ci < d.evalChecks.length, tm ∈ d.evalChecks[ci].terms := by
  unfold evalTermsAll
  constructor
  · intro h
    obtain ⟨⟨e, ci'⟩, hzi, htm⟩ := List.mem_flatMap.mp h
    obtain ⟨tm', htm', heq⟩ := List.mem_map.mp htm
    injection heq with hci_eq htm_eq
    subst hci_eq htm_eq
    have hge := List.mk_mem_zipIdx_iff_getElem?.mp hzi
    have hlt : ci' < d.evalChecks.length := by
      refine Nat.lt_of_not_le (fun hle => ?_); rw [List.getElem?_eq_none hle] at hge; cases hge
    rw [List.getElem?_eq_getElem hlt] at hge
    cases hge
    exact ⟨hlt, htm'⟩
  · rintro ⟨hci, htm⟩
    exact List.mem_flatMap.mpr ⟨(d.evalChecks[ci], ci),
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hci),
      List.mem_map.mpr ⟨tm, htm, rfl⟩⟩

theorem EvalAdmissible.evalTerm_affine {d : CanonicalDescriptor} (ha : EvalAdmissible d)
    {ti : Nat} {ct : Nat × EmitEvalTerm} (hct : ct ∈ evalTermsOf d ti) :
    exprDegree ct.2.poly.value ≤ 1 := by
  have hall := (List.mem_filter.mp hct).1
  obtain ⟨hci, htm⟩ := evalTermsAll_mem_iff.mp hall
  obtain ⟨t, _, _, _, haff, _⟩ := (ha.terms _ (List.getElem_mem hci) ct.2 htm).2.1
  exact affine_deg haff

theorem evalTerm_table_eq {d : CanonicalDescriptor}
    {ti : Nat} {ct : Nat × EmitEvalTerm} (hct : ct ∈ evalTermsOf d ti) :
    tableIdx d ct.2.poly.table = ti ∧ evalTable d ct.2.poly = d.tables.getD ti ⟨"", 0, []⟩ := by
  have hbeq := (List.mem_filter.mp hct).2
  have heq : tableIdx d ct.2.poly.table = ti := beq_iff_eq.mp hbeq
  exact ⟨heq, by unfold evalTable; rw [heq]⟩

end ValidateEval

/-! ## 2. Decidable `SatEval` and two-phase `SatEvalAt` -/

section SatEvalBool

/-- Decidable check for `SatEval d pub w`: `Sat` plus `checkEvalBool` on every eval check. -/
def checkSatEvalBool (d : CanonicalDescriptor) (pub w : TableAssignment) : Bool :=
  decide (Sat d pub w) && d.evalChecks.all (checkEvalBool d pub w)

/-- Under `validateEvalChecks d = .ok ()`, `checkSatEvalBool` decides `SatEval` exactly. -/
theorem checkSatEvalBool_iff {d : CanonicalDescriptor} (hvalEv : validateEvalChecks d = .ok ())
    (pub w : TableAssignment) :
    checkSatEvalBool d pub w = true ↔ SatEval d pub w := by
  have ha := evalAdmissible_of_validate d hvalEv
  unfold checkSatEvalBool SatEval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hs, hev⟩
    exact ⟨hs, fun c hc => (checkEvalBool_iff d pub w c (fun tm htm => ha.termWf hc htm)).mp (hev c hc)⟩
  · rintro ⟨hs, hev⟩
    exact ⟨hs, fun c hc => (checkEvalBool_iff d pub w c (fun tm htm => ha.termWf hc htm)).mpr (hev c hc)⟩

/-- **The two-phase `SatEval` statement at challenge `c`.** Both `Sat` and every eval check hold
on the merged first-phase and second-phase columns at challenge `c`. -/
def SatEvalAt {Ch : Type} (d : CanonicalDescriptor) (pub : PublicAssign d) (pub2 : Ch → TableAssignment)
    (w1 : WitnessAssign d) (w2 : Ch → TableAssignment) (c : Ch) : Prop :=
  SatEval d (phaseMerge d pub (pub2 c)) (phaseMerge d w1 (w2 c))

theorem checkSatEvalBool_phase2_iff {Ch : Type} {d : CanonicalDescriptor}
    (hvalEv : validateEvalChecks d = .ok ()) (pub w1 : TableAssignment)
    (pub2 w2 : Ch → TableAssignment) (c : Ch) :
    checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d w1 (w2 c)) = true ↔
      SatEvalAt d pub pub2 w1 w2 c :=
  checkSatEvalBool_iff hvalEv _ _

end SatEvalBool

/-! ## 3. Polynomial evaluation bridge (`evalCheckCoeff` ↔ `evalWeight`) -/

section EvalBridge

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

theorem colOf_eq_of_findColumn {t : EmitTable} {nm : String} {col : EmitColumn}
    (h : findColumn t nm = some col) : colOf t nm = col := by
  unfold findColumn at h
  rw [List.find?_eq_getElem?_findIdx] at h
  unfold colOf colIdx
  rw [List.getD_eq_getElem?_getD, h]
  rfl

mutual
private theorem exprNames_eq_exprCols : ∀ e : EmitExpr, exprNames e = exprCols e
  | .col _ => rfl
  | .const _ => rfl
  | .add xs => exprListNames_eq_exprListCols xs
  | .mul xs => exprListNames_eq_exprListCols xs
  | .sub a b => by simp only [exprNames, exprCols, exprNames_eq_exprCols a, exprNames_eq_exprCols b]
  | .neg a => exprNames_eq_exprCols a
  | .pow a _ => exprNames_eq_exprCols a

private theorem exprListNames_eq_exprListCols : ∀ xs : List EmitExpr, exprListNames xs = exprListCols xs
  | [] => rfl
  | e :: es => by simp only [exprListNames, exprListCols, exprNames_eq_exprCols e, exprListNames_eq_exprListCols es]
end

theorem fixedTable_eq_evalEmitColAt_of_not_committed (d : CanonicalDescriptor)
    (pub C : TableAssignment) (t : EmitTable) (nm : String) (col : EmitColumn)
    (hc : findColumn t nm = some col) (hnc : ∀ n, col ≠ .committed n) (x : Nat) :
    fixedTable ι pub t (colOf t nm) x = ι (evalEmitColAt (d := d) pub C t x nm) := by
  rw [colOf_eq_of_findColumn hc]
  unfold evalEmitColAt
  unfold findColumn at hc
  rw [hc]
  cases col with
  | committed n => exact absurd rfl (hnc n)
  | pubCol n => rfl
  | preprocessedIndex _ => rfl
  | preprocessedValues _ vs =>
    simp only [fixedTable, List.getD_eq_getElem?_getD]

theorem fixedNat_eq_evalRowExp_of_preprocessed (d : CanonicalDescriptor) (pub C : TableAssignment)
    (t : EmitTable) (p : EmitEvalPoly) (m : Nat) (hm : preprocessedMax t p.exponent = some m)
    (x : Nat) :
    fixedNat (colOf t p.exponent) x = evalRowExp (d := d) pub C t p x := by
  unfold preprocessedMax at hm
  cases hc : findColumn t p.exponent with
  | none => rw [hc] at hm; cases hm
  | some col =>
    rw [colOf_eq_of_findColumn hc]
    unfold evalRowExp evalEmitColAt
    unfold findColumn at hc
    rw [hc]
    cases col with
    | preprocessedIndex _ => rfl
    | preprocessedValues _ vs => simp only [fixedNat, List.getD_eq_getElem?_getD]
    | committed _ => rw [show findColumn t p.exponent = some _ from hc] at hm; cases hm
    | pubCol _ => rw [show findColumn t p.exponent = some _ from hc] at hm; cases hm

theorem evalF_fixedTable_of_exprPublicOn (hι : FpHom ι) (d : CanonicalDescriptor)
    (pub C : TableAssignment) (t : EmitTable) (x : Nat) :
    ∀ (e : EmitExpr), exprPublicOn t e = true →
      evalF ι (fun n => fixedTable ι pub t (colOf t n) x) e =
        ι (evalEmitExpr (evalEmitColAt (d := d) pub C t x) e) := by
  have hcol : ∀ nm, (match findColumn t nm with
        | some (.pubCol _) | some (.preprocessedIndex _) | some (.preprocessedValues _ _) => true
        | _ => false) = true →
      fixedTable ι pub t (colOf t nm) x = ι (evalEmitColAt (d := d) pub C t x nm) := by
    intro nm h
    cases hc : findColumn t nm with
    | none => rw [hc] at h; cases h
    | some col =>
      rw [hc] at h
      cases col with
      | committed _ => cases h
      | pubCol _ => exact fixedTable_eq_evalEmitColAt_of_not_committed ι d pub C t nm _ hc (fun _ h' => by cases h') x
      | preprocessedIndex _ => exact fixedTable_eq_evalEmitColAt_of_not_committed ι d pub C t nm _ hc (fun _ h' => by cases h') x
      | preprocessedValues _ _ => exact fixedTable_eq_evalEmitColAt_of_not_committed ι d pub C t nm _ hc (fun _ h' => by cases h') x
  intro e he
  rw [evalEmitExpr_hom ι hι]
  apply evalF_congr
  intro nm hnm
  rw [exprNames_eq_exprCols e] at hnm
  exact hcol nm (List.all_eq_true.mp he nm hnm)

theorem sumF_hom (hι : FpHom ι) (f : Nat → Fp61) : ∀ n,
    ι (Dsig.Ir.sumF n f) = sumTo (fun r => ι (f r)) n
  | 0 => hι.map_zero
  | n + 1 => by
    show ι (CommRingOps.add (Dsig.Ir.sumF n f) (f n)) = add (sumTo (fun r => ι (f r)) n) (ι (f n))
    rw [hι.map_add, sumF_hom hι f n]

theorem sumTo_ite_eq_single (M k : Nat) (hk : k < M) (v : F) :
    sumTo (fun e => if k = e then v else zero) M = v := by
  induction M with
  | zero => omega
  | succ M ih =>
    show add (sumTo (fun e => if k = e then v else zero) M) (if k = M then v else zero) = v
    by_cases h : k = M
    · subst h
      rw [ite_eq_left rfl, sumTo_eq_zero k (fun e he => ite_eq_right (by omega)), zero_add]
    · rw [ite_eq_right h, add_zero]
      exact ih (by omega)

/-- **Evaluating an `EmitEvalPoly` coefficient polynomial `psum` at `rho` equals its row sum.** -/
theorem psum_evalPolyCoeff_eq (hι : FpHom ι) (d : CanonicalDescriptor) (pub Chat : TableAssignment)
    (p : EmitEvalPoly) (t : EmitTable) (ht : findTable d p.table = some t)
    (hw : (preprocessedMax t p.weight).isSome) (he : (preprocessedMax t p.exponent).isSome)
    (rho : F) :
    psum (fun e => ι (evalPolyCoeff d pub Chat p e)) rho (evalPolyDegree d p + 1) =
      sumTo (fun x =>
        mul (mul (fixedTable ι pub t (colOf t p.weight) x)
            (evalF ι (rowEnv ι d pub Chat [] (tableIdx d p.table) x) p.value))
          (ringPow rho (fixedNat (colOf t p.exponent) x))) (2 ^ t.logRows) := by
  obtain ⟨mw, hmw⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨me, hme⟩ := Option.isSome_iff_exists.mp he
  have hdeg : evalPolyDegree d p = me := by unfold evalPolyDegree; rw [ht]; dsimp only; rw [hme]; rfl
  have hpow : 1 <<< t.logRows = 2 ^ t.logRows := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hweight : ∀ x, fixedTable ι pub t (colOf t p.weight) x =
      ι (evalEmitColAt (d := d) pub Chat t x p.weight) := by
    intro x
    unfold preprocessedMax at hmw
    cases hcw : findColumn t p.weight with
    | none => rw [hcw] at hmw; cases hmw
    | some col =>
      cases col with
      | committed _ => rw [hcw] at hmw; cases hmw
      | pubCol _ => rw [hcw] at hmw; cases hmw
      | preprocessedIndex _ =>
        exact fixedTable_eq_evalEmitColAt_of_not_committed ι d pub Chat t p.weight _ hcw (fun _ h => by cases h) x
      | preprocessedValues _ _ =>
        exact fixedTable_eq_evalEmitColAt_of_not_committed ι d pub Chat t p.weight _ hcw (fun _ h => by cases h) x
  unfold psum
  have hι0 : ι (CommRingOps.zero : Fp61) = zero := hι.map_zero
  have hcoeff : ∀ e, ι (evalPolyCoeff d pub Chat p e) =
      sumTo (fun x => if evalRowExp (d := d) pub Chat t p x = e
        then ι (evalRowVal (d := d) pub Chat t p x) else zero) (2 ^ t.logRows) := by
    intro e
    unfold evalPolyCoeff
    rw [ht]; dsimp only
    rw [hpow, sumF_hom ι hι]
    apply sumTo_congr
    intro x _
    by_cases h : evalRowExp (d := d) pub Chat t p x = e
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, hι0]
  have h1 : sumTo (fun e => mul (ι (evalPolyCoeff d pub Chat p e)) (ringPow rho e)) (evalPolyDegree d p + 1)
      = sumTo (fun e => sumTo (fun x =>
          mul (if evalRowExp (d := d) pub Chat t p x = e
            then ι (evalRowVal (d := d) pub Chat t p x) else zero) (ringPow rho e)) (2 ^ t.logRows))
          (evalPolyDegree d p + 1) := by
    apply sumTo_congr; intro e _
    rw [hcoeff e, ← sumTo_mul_right]
  rw [h1, sumTo_comm]
  apply sumTo_congr
  intro x hx
  have hle : evalRowExp (d := d) pub Chat t p x < evalPolyDegree d p + 1 := by
    rw [hdeg]
    have := evalRowExp_le (d := d) pub Chat t p me hme x (by rw [hpow]; exact hx)
    omega
  have hinner : sumTo (fun e => mul (if evalRowExp (d := d) pub Chat t p x = e
        then ι (evalRowVal (d := d) pub Chat t p x) else zero) (ringPow rho e)) (evalPolyDegree d p + 1)
      = sumTo (fun e => if evalRowExp (d := d) pub Chat t p x = e
        then mul (ι (evalRowVal (d := d) pub Chat t p x)) (ringPow rho (evalRowExp (d := d) pub Chat t p x))
        else zero) (evalPolyDegree d p + 1) := by
    apply sumTo_congr; intro e _
    by_cases h : evalRowExp (d := d) pub Chat t p x = e
    · rw [ite_eq_left h, ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [hinner, sumTo_ite_eq_single _ _ hle]
  rw [fixedNat_eq_evalRowExp_of_preprocessed d pub Chat t p me hme x,
    hweight x, evalF_rowEnv ι d pub Chat hι, getD_tableIdx d ht]
  unfold evalRowVal
  rw [hι.map_mul]

/-- **A factor's `factorOpt` equals its coefficient polynomial evaluated at `rho`.** -/
theorem factorOpt_eq_psum (hι : FpHom ι) (d : CanonicalDescriptor) (pub Chat : TableAssignment)
    (f : Option EmitEvalPoly) (hf : ∀ p, f = some p → EvalPolyAdmissible d p true) (rho : F) :
    factorOpt ι pub d f rho =
      psum (fun e => ι (evalFactorCoeff d pub Chat f e)) rho (evalFactorDegree d f + 1) := by
  cases f with
  | none =>
    unfold factorOpt evalFactorDegree psum evalFactorCoeff
    have hι1 : ι (CommRingOps.one : Fp61) = one := hι.map_one
    show one = add zero (mul (ι (CommRingOps.one : Fp61)) one)
    rw [zero_add, mul_one, hι1]
  | some p =>
    obtain ⟨t, ht, hw, he, _, hpub⟩ := hf p rfl
    have hpub' := hpub rfl
    have hps := psum_evalPolyCoeff_eq ι hι d pub Chat p t ht hw he rho
    show factorAt ι pub d p rho = psum (fun e => ι (evalPolyCoeff d pub Chat p e)) rho (evalPolyDegree d p + 1)
    rw [hps]
    unfold factorAt evalTable
    rw [getD_tableIdx d ht]
    apply sumTo_congr; intro x _
    congr 2
    rw [evalF_fixedTable_of_exprPublicOn ι hι d pub Chat t x p.value hpub',
      evalF_rowEnv ι d pub Chat hι, getD_tableIdx d ht]

/-- **A single eval term's coefficient polynomial evaluated at `rho` equals its row sum with `evalWeight` (unscaled by `cw`).** -/
theorem psum_evalTermCoeff_eq (hι : FpHom ι) (d : CanonicalDescriptor) (pub Chat : TableAssignment)
    (tm : EmitEvalTerm) (hp : EvalPolyAdmissible d tm.poly false)
    (hf : ∀ f, tm.factor = some f → EvalPolyAdmissible d f true) (rho : F) :
    psum (fun n => ι (evalTermCoeff d pub Chat tm n)) rho (evalTermDegree d tm + 1) =
      let t := evalTable d tm.poly
      sumTo (fun x =>
        mul (mul (mul (factorOpt ι pub d tm.factor rho) (mul (ringPow rho tm.shift) (ι (Fp61.ofNat tm.coeff))))
            (mul (ringPow rho (fixedNat (colOf t tm.poly.exponent) x))
              (fixedTable ι pub t (colOf t tm.poly.weight) x)))
          (evalF ι (rowEnv ι d pub Chat [] (tableIdx d tm.poly.table) x) tm.poly.value))
        (2 ^ t.logRows) := by
  have hι0 : ι (CommRingOps.zero : Fp61) = zero := hι.map_zero
  have hwf_p : EvalPolyWf d tm.poly := hp.wf
  obtain ⟨t, ht, hw, he, _, _⟩ := hp
  have htab : evalTable d tm.poly = t := by unfold evalTable; exact getD_tableIdx d ht
  let A := evalFactorDegree d tm.factor
  let B := evalPolyDegree d tm.poly
  let fa : Nat → F := fun e => ι (evalFactorCoeff d pub Chat tm.factor e)
  let fb : Nat → F := fun e => ι (evalPolyCoeff d pub Chat tm.poly e)
  have hfa : ∀ e, A < e → fa e = zero := fun e he' => by
    show ι (evalFactorCoeff d pub Chat tm.factor e) = zero
    rw [evalFactorCoeff_above d pub Chat tm.factor (fun p hp' => (hf p hp').wf) e he', hι0]
  have hfb : ∀ j, B < j → fb j = zero := fun j hj' => by
    show ι (evalPolyCoeff d pub Chat tm.poly j) = zero
    rw [evalPolyCoeff_above d pub Chat tm.poly hwf_p j hj', hι0]
  have hsplit : evalTermDegree d tm + 1 = tm.shift + (A + B + 1) := by
    unfold evalTermDegree; omega
  unfold psum
  rw [hsplit, sumTo_add_len]
  have hlo : sumTo (fun n => mul (ι (evalTermCoeff d pub Chat tm n)) (ringPow rho n)) tm.shift = zero := by
    apply sumTo_eq_zero; intro n hn
    unfold evalTermCoeff
    rw [ite_eq_left hn, hι0, zero_mul]
  rw [hlo, zero_add]
  have hhi : sumTo (fun m => mul (ι (evalTermCoeff d pub Chat tm (tm.shift + m)))
        (ringPow rho (tm.shift + m))) (A + B + 1)
      = mul (mul (ι (Fp61.ofNat tm.coeff)) (ringPow rho tm.shift))
          (sumTo (fun m => mul (sumTo (fun e => mul (fa e) (fb (m - e))) (m + 1)) (ringPow rho m)) (A + B + 1)) := by
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro m _
    unfold evalTermCoeff
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hι.map_mul, sumF_hom ι hι, ringPow_add_exp]
    have hsum : sumTo (fun e => ι (CommRingOps.mul (evalFactorCoeff d pub Chat tm.factor e)
          (evalPolyCoeff d pub Chat tm.poly (m - e)))) (m + 1)
        = sumTo (fun e => mul (fa e) (fb (m - e))) (m + 1) :=
      sumTo_congr (m + 1) (fun e _ => hι.map_mul _ _)
    rw [hsum]
    field_alg
  rw [hhi, conv_psum fa fb rho A B (A + B + 1) hfa hfb (by omega)]
  rw [← factorOpt_eq_psum ι hι d pub Chat tm.factor hf rho,
    psum_evalPolyCoeff_eq ι hι d pub Chat tm.poly t ht hw he rho]
  dsimp only
  rw [htab, ← sumTo_mul_left, ← sumTo_mul_left]
  apply sumTo_congr; intro x _
  field_alg

/-- Evaluation at `rho` of eval check `c`'s coefficient polynomial in `F`. -/
def evalCheckAt (d : CanonicalDescriptor) (pub Chat : TableAssignment) (c : EmitEvalCheck) (rho : F) : F :=
  psum (fun n => ι (evalCheckCoeff d pub Chat c n)) rho (evalCheckDegree d c + 1)

theorem psum_evalCheckCoeff_eq (hι : FpHom ι) (d : CanonicalDescriptor) (pub Chat : TableAssignment)
    (ha : EvalAdmissible d) {c : EmitEvalCheck} (hc : c ∈ d.evalChecks) (rho : F) :
    evalCheckAt ι d pub Chat c rho =
      Dsig.Piop.Verifier.sumF (c.terms.map (fun tm =>
        let t := evalTable d tm.poly
        sumTo (fun x =>
          mul (mul (mul (factorOpt ι pub d tm.factor rho) (mul (ringPow rho tm.shift) (ι (Fp61.ofNat tm.coeff))))
              (mul (ringPow rho (fixedNat (colOf t tm.poly.exponent) x))
                (fixedTable ι pub t (colOf t tm.poly.weight) x)))
            (evalF ι (rowEnv ι d pub Chat [] (tableIdx d tm.poly.table) x) tm.poly.value))
          (2 ^ t.logRows))) := by
  let M := evalCheckDegree d c + 1
  have hstep : ∀ (ts : List EmitEvalTerm),
      (∀ tm ∈ ts, EvalPolyAdmissible d tm.poly false ∧
        (∀ f, tm.factor = some f → EvalPolyAdmissible d f true) ∧
        evalTermDegree d tm < M) →
      psum (fun n => ι (ts.foldr (fun tm acc => CommRingOps.add (evalTermCoeff d pub Chat tm n) acc) CommRingOps.zero)) rho M =
        Dsig.Piop.Verifier.sumF (ts.map (fun tm =>
          let t := evalTable d tm.poly
          sumTo (fun x =>
            mul (mul (mul (factorOpt ι pub d tm.factor rho) (mul (ringPow rho tm.shift) (ι (Fp61.ofNat tm.coeff))))
                (mul (ringPow rho (fixedNat (colOf t tm.poly.exponent) x))
                  (fixedTable ι pub t (colOf t tm.poly.weight) x)))
              (evalF ι (rowEnv ι d pub Chat [] (tableIdx d tm.poly.table) x) tm.poly.value))
            (2 ^ t.logRows))) := by
    intro ts
    induction ts with
    | nil =>
      intro _
      have hι0 : ι (CommRingOps.zero : Fp61) = zero := hι.map_zero
      unfold psum
      exact sumTo_eq_zero M (fun _ _ => by dsimp only [List.foldr_nil]; rw [hι0, zero_mul])
    | cons tm ts ih =>
      intro hts
      obtain ⟨hp, hf, hdeg⟩ := hts tm List.mem_cons_self
      have hι0 : ι (CommRingOps.zero : Fp61) = zero := hι.map_zero
      have hadd : psum (fun n => ι (CommRingOps.add (evalTermCoeff d pub Chat tm n)
            (ts.foldr (fun tm acc => CommRingOps.add (evalTermCoeff d pub Chat tm n) acc) CommRingOps.zero))) rho M
          = add (psum (fun n => ι (evalTermCoeff d pub Chat tm n)) rho M)
              (psum (fun n => ι (ts.foldr (fun tm acc => CommRingOps.add (evalTermCoeff d pub Chat tm n) acc) CommRingOps.zero)) rho M) := by
        unfold psum
        rw [← sumTo_add]
        apply sumTo_congr; intro n _
        dsimp only
        rw [hι.map_add, right_distrib]
      show psum (fun n => ι (CommRingOps.add (evalTermCoeff d pub Chat tm n)
            (ts.foldr (fun tm acc => CommRingOps.add (evalTermCoeff d pub Chat tm n) acc) CommRingOps.zero))) rho M = add _ _
      rw [hadd, ih (fun tm' h' => hts tm' (List.mem_cons_of_mem _ h'))]
      congr 1
      have hext : psum (fun n => ι (evalTermCoeff d pub Chat tm n)) rho M =
          psum (fun n => ι (evalTermCoeff d pub Chat tm n)) rho (evalTermDegree d tm + 1) := by
        apply psum_extend _ _ _ _ _ (by omega)
        intro e he'
        rw [evalTermCoeff_above d pub Chat tm ⟨hp.wf, fun f h => (hf f h).wf⟩ e (by omega), hι0]
      rw [hext, psum_evalTermCoeff_eq ι hι d pub Chat tm hp hf rho]
  exact hstep c.terms (fun tm htm =>
    ⟨(ha.terms c hc tm htm).2.1, (ha.terms c hc tm htm).2.2.1,
     by have := foldr_max_ge (evalTermDegree d) htm; unfold M evalCheckDegree; omega⟩)

/-- **Table-grouped eval sum equals the weighted sum of `evalCheckAt`.** -/
theorem sum_evalTables_eq_checkSum (hι : FpHom ι) (d : CanonicalDescriptor)
    (pub Chat : TableAssignment) (ha : EvalAdmissible d) (rho : F) (cw : List F) :
    Dsig.Piop.Verifier.sumF ((evalTables d).map (fun ti =>
      Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map (fun ct =>
        sumTo (fun x =>
          mul (evalWeight ι pub d rho cw ct x)
            (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value))
          (2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows)))))
      = sumTo (fun ci =>
          mul (cw.getD ci zero) (evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho))
          d.evalChecks.length := by
  let termVal : Nat × EmitEvalTerm → F := fun ct =>
    let t := evalTable d ct.2.poly
    sumTo (fun x =>
      mul (evalWeight ι pub d rho cw ct x)
        (evalF ι (rowEnv ι d pub Chat [] (tableIdx d ct.2.poly.table) x) ct.2.poly.value))
      (2 ^ t.logRows)
  -- Step 1: replace `ti` inside each term of `evalTermsOf d ti` with `tableIdx d ct.2.poly.table`.
  have h1 : Dsig.Piop.Verifier.sumF ((evalTables d).map (fun ti =>
        Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map (fun ct =>
          sumTo (fun x =>
            mul (evalWeight ι pub d rho cw ct x)
              (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value))
            (2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows)))))
      = Dsig.Piop.Verifier.sumF ((List.range d.tables.length).map (fun ti =>
          Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal))) := by
    have hcongr : ∀ ti, Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map (fun ct =>
          sumTo (fun x =>
            mul (evalWeight ι pub d rho cw ct x)
              (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value))
            (2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows)))
        = Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal) := by
      intro ti; congr 1
      apply List.map_congr_left; intro ct hct
      obtain ⟨heq, htab⟩ := evalTerm_table_eq hct
      dsimp only [termVal]
      rw [heq, htab]
    have hfilt : ∀ l : List Nat,
        Dsig.Piop.Verifier.sumF ((l.filter (fun ti => !(evalTermsOf d ti).isEmpty)).map (fun ti =>
          Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal)))
        = Dsig.Piop.Verifier.sumF (l.map (fun ti =>
          Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal))) := by
      intro l; induction l with
      | nil => rfl
      | cons ti l ih =>
        simp only [List.filter_cons, List.map_cons]
        cases hem : (evalTermsOf d ti).isEmpty
        · simp only [Bool.not_false, ite_true, List.map_cons]
          show add _ (Dsig.Piop.Verifier.sumF _) = add _ (Dsig.Piop.Verifier.sumF _)
          rw [ih]
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          have hnil : evalTermsOf d ti = [] := List.isEmpty_iff.mp hem
          show Dsig.Piop.Verifier.sumF _ = add (Dsig.Piop.Verifier.sumF _) (Dsig.Piop.Verifier.sumF _)
          rw [ih, hnil]
          show _ = add zero _
          rw [zero_add]
    rw [show (evalTables d).map _ = (evalTables d).map (fun ti => Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal)) from
      List.map_congr_left (fun ti _ => hcongr ti)]
    exact hfilt (List.range d.tables.length)
  rw [h1]
  have h1s : Dsig.Piop.Verifier.sumF ((List.range d.tables.length).map (fun ti =>
        Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal)))
      = sumTo (fun ti => Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map termVal)) d.tables.length :=
    sumTo_range_eq _ _
  rw [h1s]
  -- Step 2: every `(ci, tm) ∈ evalTermsAll d` falls in a unique `ti < d.tables.length`, so
  -- summing `evalTermsOf d ti` over `ti < d.tables.length` equals summing `evalTermsAll d`!
  have hpart : ∀ (l : List (Nat × EmitEvalTerm)),
      (∀ ct ∈ l, tableIdx d ct.2.poly.table < d.tables.length) →
      sumTo (fun ti => Dsig.Piop.Verifier.sumF ((l.filter (fun ct => tableIdx d ct.2.poly.table == ti)).map termVal))
        d.tables.length
      = Dsig.Piop.Verifier.sumF (l.map termVal) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact sumTo_eq_zero _ (fun _ _ => rfl)
    | cons ct l ih =>
      intro hl
      have hct_lt := hl ct List.mem_cons_self
      have hsplit : ∀ ti, Dsig.Piop.Verifier.sumF (((ct :: l).filter (fun ct' => tableIdx d ct'.2.poly.table == ti)).map termVal)
          = add (if tableIdx d ct.2.poly.table = ti then termVal ct else zero)
              (Dsig.Piop.Verifier.sumF ((l.filter (fun ct' => tableIdx d ct'.2.poly.table == ti)).map termVal)) := by
        intro ti
        simp only [List.filter_cons]
        by_cases h : tableIdx d ct.2.poly.table = ti
        · rw [ite_eq_left h, beq_iff_eq.mpr h]; simp only [ite_true, List.map_cons]; rfl
        · rw [ite_eq_right h, beq_false_of_ne h]; simp only [Bool.false_eq_true, ite_false]; exact (zero_add _).symm
      rw [sumTo_congr _ (fun ti _ => hsplit ti), sumTo_add,
        sumTo_ite_eq_single d.tables.length (tableIdx d ct.2.poly.table) hct_lt (termVal ct),
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      rfl
  change sumTo (fun ti => Dsig.Piop.Verifier.sumF (((evalTermsAll d).filter (fun ct => tableIdx d ct.2.poly.table == ti)).map termVal))
      d.tables.length = _
  rw [hpart (evalTermsAll d) (fun ct hct => by
    obtain ⟨hci, htm⟩ := evalTermsAll_mem_iff.mp hct
    exact ha.polyTableLt (List.getElem_mem hci) htm)]
  -- Step 3: expand `evalTermsAll d` by check index `ci < d.evalChecks.length` and apply `psum_evalCheckCoeff_eq`.
  unfold evalTermsAll
  have hzip : d.evalChecks.zipIdx =
      (List.range d.evalChecks.length).map (fun ci => (d.evalChecks.getD ci ⟨"", []⟩, ci)) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  rw [hzip, List.flatMap_map, sumF_flatMap, sumTo_range_eq]
  apply sumTo_congr; intro ci hci
  have hcmem : d.evalChecks.getD ci ⟨"", []⟩ ∈ d.evalChecks := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, Option.getD_some]
    exact List.getElem_mem hci
  rw [psum_evalCheckCoeff_eq ι hι d pub Chat ha hcmem rho, List.map_map]
  have hpull : ∀ (ts : List EmitEvalTerm),
      Dsig.Piop.Verifier.sumF (ts.map (fun tm => termVal (ci, tm)))
      = mul (cw.getD ci zero) (Dsig.Piop.Verifier.sumF (ts.map (fun tm =>
          let t := evalTable d tm.poly
          sumTo (fun x =>
            mul (mul (mul (factorOpt ι pub d tm.factor rho) (mul (ringPow rho tm.shift) (ι (Fp61.ofNat tm.coeff))))
                (mul (ringPow rho (fixedNat (colOf t tm.poly.exponent) x))
                  (fixedTable ι pub t (colOf t tm.poly.weight) x)))
              (evalF ι (rowEnv ι d pub Chat [] (tableIdx d tm.poly.table) x) tm.poly.value))
            (2 ^ t.logRows)))) := by
    intro ts
    induction ts with
    | nil => exact (mul_zero _).symm
    | cons tm ts ihts =>
      rw [List.map_cons, List.map_cons]
      show add (termVal (ci, tm)) (Dsig.Piop.Verifier.sumF _)
        = mul (cw.getD ci zero) (add _ (Dsig.Piop.Verifier.sumF _))
      rw [ihts, left_distrib]
      congr 1
      dsimp only [termVal]
      rw [← sumTo_mul_left]
      apply sumTo_congr; intro x _
      unfold evalWeight
      field_alg
  exact hpull (d.evalChecks.getD ci ⟨"", []⟩).terms

/-- **If check `c` fails `evalCheckSat`, its coefficient list up to `evalCheckDegree d c` has a nonzero entry in `F`.** -/
theorem evalCheck_nonzero_coeff (hι : FpHom ι) (d : CanonicalDescriptor)
    (pub Chat : TableAssignment) (ha : EvalAdmissible d) {c : EmitEvalCheck}
    (hc : c ∈ d.evalChecks) (hnot : ¬ evalCheckSat d pub Chat c) :
    ∃ n, n < evalCheckDegree d c + 1 ∧ ι (evalCheckCoeff d pub Chat c n) ≠ zero := by
  have hex : ∃ n, evalCheckCoeff d pub Chat c n ≠ CommRingOps.zero :=
    Classical.byContradiction (fun hall => hnot (fun n =>
      Classical.byContradiction (fun hne => hall ⟨n, hne⟩)))
  obtain ⟨n, hn⟩ := hex
  have hlt : n < evalCheckDegree d c + 1 := by
    refine Nat.lt_of_not_le (fun hge => hn ?_)
    exact evalCheckCoeff_above d pub Chat c (fun tm htm => ha.termWf hc htm) n (by omega)
  refine ⟨n, hlt, fun h0 => hn ?_⟩
  exact fpHom_injective hι (h0.trans hι.map_zero.symm)

/-- **Roots of `evalCheckAt` on a failing eval check:** at most `evalCheckDegree d c` points `rho ∈ S`. -/
theorem evalCheckAt_roots_le (hι : FpHom ι) (d : CanonicalDescriptor)
    (pub Chat : TableAssignment) (ha : EvalAdmissible d) {c : EmitEvalCheck}
    (hc : c ∈ d.evalChecks) (hnot : ¬ evalCheckSat d pub Chat c)
    (S : List F) (hS : S.Nodup) :
    (S.filter (fun rho => decide (evalCheckAt ι d pub Chat c rho = zero))).length
      ≤ evalCheckDegree d c := by
  obtain ⟨n0, hn0, hnz⟩ := evalCheck_nonzero_coeff ι hι d pub Chat ha hc hnot
  let cs : List F := (List.range (evalCheckDegree d c + 1)).map (fun n => ι (evalCheckCoeff d pub Chat c n))
  have hroots := schwartzZippel_roots_le_deg (evalCheckDegree d c) ⟨cs⟩ S hS
    (by simp [cs])
    ⟨ι (evalCheckCoeff d pub Chat c n0), List.mem_map.mpr ⟨n0, List.mem_range.mpr hn0, rfl⟩, hnz⟩
  refine Nat.le_trans (Nat.le_of_eq ?_) hroots
  congr 1
  apply List.filter_congr; intro rho _
  apply decide_eq_decide.mpr
  unfold evalCheckAt
  show psum (fun n => ι (evalCheckCoeff d pub Chat c n)) rho (evalCheckDegree d c + 1) = zero ↔
    UniPoly.evalCoeffs cs rho = zero
  rw [evalCoeffs_range]

/-- **Powers `cw = (powers eps (E + 1)).drop 1` satisfy `cw.getD ci 0 = eps^(ci + 1)`.** -/
theorem drop_powers_getD (eps : F) (E ci : Nat) (hci : ci < E) :
    ((powers eps (E + 1)).drop 1).getD ci zero = ringPow eps (ci + 1) := by
  have h1 : ((powers eps (E + 1)).drop 1).getD ci zero = (powers eps (E + 1)).getD (ci + 1) zero := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1 ci]
  rw [h1, powers_getD eps (E + 1) (ci + 1) (by omega)]

/-- **`B_0 + Σ_{ci < E} eps^(ci + 1) · E_{ci}` equals `UniPoly.evalCoeffs (B_0 :: Es) eps`.** -/
theorem evalCoeffs_cons_evalChecks (B0 eps : F) (Es : List F) :
    add B0 (sumTo (fun ci => mul (((powers eps (Es.length + 1)).drop 1).getD ci zero)
        (Es.getD ci zero)) Es.length)
      = UniPoly.evalCoeffs (B0 :: Es) eps := by
  show add B0 _ = add B0 (mul eps (UniPoly.evalCoeffs Es eps))
  congr 1
  have hEq : Es = (List.range Es.length).map (fun ci => Es.getD ci zero) := list_eq_range_getD Es
  conv => rhs; rw [hEq, evalCoeffs_range]
  unfold psum
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro ci hci
  rw [drop_powers_getD eps Es.length ci hci]
  show mul (mul eps (ringPow eps ci)) (Es.getD ci zero) = mul eps (mul (Es.getD ci zero) (ringPow eps ci))
  field_alg

end EvalBridge

/-! ## 4. Axiom audit -/

/-- info: 'Dsig.Piop.ZkEvalChecks.evalAdmissible_of_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalAdmissible_of_validate

/-- info: 'Dsig.Piop.ZkEvalChecks.sum_evalTables_eq_checkSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_evalTables_eq_checkSum

/-- info: 'Dsig.Piop.ZkEvalChecks.evalCheckAt_roots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalCheckAt_roots_le

/-- info: 'Dsig.Piop.ZkEvalChecks.evalCoeffs_cons_evalChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalCoeffs_cons_evalChecks

end Dsig.Piop.ZkEvalChecks
