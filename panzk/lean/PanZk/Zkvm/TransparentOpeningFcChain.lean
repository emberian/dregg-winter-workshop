import PanZk.Zkvm.TransparentOpeningFcB

/-! # The final codeword from the derivation

The entry calls the first final-codeword region on lane `0` of `2^(C+B)` and the second on lane `0`
of `2^(C+A)`, both carrying the codeword cell (`TransparentOpeningField.opening_fieldP`). Along the
first chain (`fca_chain`, `SpTri.region_ind`) every lane's run establishes `FcaLane`, so the advice
table `i1` holds the model's layer `A` (`i1_table`); along the second (`fcb_chain`) every lane's run
then establishes `FcbLane`, so the codeword table holds the model's layer `V` at every index below
`2^dF` (`fc_table`), which is `finalCodeword` (`TransparentOpeningFc.finalCodeword_fcS`).
`obligations_fc`: the final-codeword cells the last stage's leaf lanes check their folds against hold
the model's final codeword. -/

namespace PanZk.Zkvm.TransparentOpeningFcChain

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningFc
open PanZk.Zkvm.TransparentOpeningFcLane
open PanZk.Zkvm.TransparentOpeningFcA
open PanZk.Zkvm.TransparentOpeningFcB
open Dsig.BinField (BinExt320 GF2_64)
open Dsig.Piop (CommRingOps)
open Dsig.Spine.BinPcsVerify (Subspaces)

set_option autoImplicit false

/-- The advice cells lane `lam` of the first region checks: slot `l` at `β 2^V + rev A l 2^B + g`. -/
def FcaAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (fs : FcShape) (la : AdvLay)
    (p : BitVec 64) (lam : Nat) : Prop :=
  ∀ l < 2 ^ fs.la, advVal heap (p + BitVec.ofNat 64 (3 * la.nfc + 3 * (lam / 2 ^ fs.lb * 2 ^ fs.vars +
      rev fs.la l * 2 ^ fs.lb + lam % 2 ^ fs.lb))) =
    fcS tws fs.tf fs.vars fs.cb (f0 (heapStream heap 0#64) fs) fs.la
      (fcIdx fs.cb fs.la (lam / 2 ^ fs.lb) (l + 2 ^ fs.la * rev fs.lb (lam % 2 ^ fs.lb)))

/-- The codeword cells lane `μ` of the second region checks: slot `m` at `μ 2^B + rev B m`. -/
def FcbAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (fs : FcShape) (p : BitVec 64)
    (μ : Nat) : Prop :=
  ∀ m < 2 ^ fs.lb, advVal heap (p + BitVec.ofNat 64 (3 * (μ * 2 ^ fs.lb + rev fs.lb m))) =
    fcS tws fs.tf fs.vars fs.cb (f0 (heapStream heap 0#64) fs) fs.vars (μ * 2 ^ fs.lb + rev fs.lb m)

theorem fcaSrc_eq (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (ck : QpChecks) :
    fcaSrc rid tws fs la ck = SP.regionC rid "binpcs_fc_a" 1 1 (fcaProg rid tws fs la ck) := rfl

theorem fcbSrc_eq (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (ck : QpChecks) :
    fcbSrc rid tws fs la ck = SP.regionC rid "binpcs_fc_b" 1 1 (fcbProg rid tws fs la ck) := rfl

attribute [local irreducible] SP.regionC

/-- The next lane's argument: `lam + 1` below the lane count stays below `2^64`. -/
theorem succ_toNat (a : BitVec 64) (N : Nat) (hN : N < 2 ^ 64) (h : a.toNat + 1 < N) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega

set_option maxHeartbeats 1000000 in
/-- **The first chain.** In a book whose sources with the id `rid` are the first region: a status-`0`
record of it on lane `lam0` of `2^(C+B)`, carrying the codeword cell `p`, has every lane from `lam0`
on check its advice cells (`FcaAt`). -/
theorem fca_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = fcaSrc rid tws fs la {})
    (hlir : 1 ≤ fs.lir) (hdF : fs.fv + fs.lir < 64) (hfin : fs.finPos + 5 * 2 ^ fs.fv < 2 ^ 64) (p : BitVec 64) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 rid → r.status = 0#64 →
      r.arg1 = BitVec.ofNat 64 (2 ^ (fs.cb + fs.lb)) → r.carry = [p] → r.arg0.toNat < 2 ^ (fs.cb + fs.lb) →
      ∀ lam, r.arg0.toNat ≤ lam → lam < 2 ^ (fs.cb + fs.lb) → FcaAt heap tws fs la p lam := by
  have hN : 2 ^ (fs.cb + fs.lb) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by
    show fs.lir - 1 + (fs.fv + 1 - (fs.fv + 1) / 2) < 64; omega)
  refine region_ind b heap sponge rid "binpcs_fc_a" 1 1 (fcaProg rid tws fs la {})
    (fun src hs hid => (hsrc src hs hid).trans (fcaSrc_eq _ _ _ _ _)) _ ?_
  intro r hreg hst hcl E hE1 hE2 hlog hder hIH htri h1 hcarry hlt lam hle hlam
  let Hin : Prop := ∀ i < 2 + 1, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => (3 ≤ n ∧ (E.w 0).toNat < 2 ^ (fs.cb + fs.lb)) ∧ Hin)
    (fun _ _ _ => FcaLane E rid tws fs la ∧ Hin)
    (tri_frame E (tri_fcaProg E rid tws fs la hlir hdF hfin) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨Nat.le_refl _, by rw [hin 0 (by omega)]; exact hlt⟩, hin⟩
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h1' : E.w 1 = r.arg1 := hin 1 (by omega)
  have h2 : E.w 2 = p := by rw [hin 2 (by omega), hcarry]; rfl
  obtain ⟨hcells, hnext⟩ := hlane
  simp only [h0, h2, hE1] at hcells
  simp only [h0, h1', h2] at hnext
  by_cases he : lam = r.arg0.toNat
  · subst he
    exact hcells
  · have hs := succ_toNat r.arg0 _ hN (by omega)
    obtain ⟨f, rep, hmem, hst0⟩ := hnext (by rw [hs, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]; omega)
    exact hIH _ _ _ _ _ _ hmem rfl hst0 h1 rfl (by rw [hs]; omega) lam (by dsimp only; rw [hs]; omega) hlam

set_option maxHeartbeats 1000000 in
/-- **The second chain**, with the advice table `i1` as the first chain leaves it: a status-`0` record
on lane `μ0` of `2^(C+A)`, carrying the codeword cell `p`, has every lane from `μ0` on check its
codeword cells (`FcbAt`). -/
theorem fcb_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = fcbSrc rid tws fs la {})
    (hlir : 1 ≤ fs.lir) (hdF : fs.fv + fs.lir < 64) (p : BitVec 64) (hI1 : I1Table heap tws fs la p) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 rid → r.status = 0#64 →
      r.arg1 = BitVec.ofNat 64 (2 ^ (fs.cb + fs.la)) → r.carry = [p] → r.arg0.toNat < 2 ^ (fs.cb + fs.la) →
      ∀ μ, r.arg0.toNat ≤ μ → μ < 2 ^ (fs.cb + fs.la) → FcbAt heap tws fs p μ := by
  have hN : 2 ^ (fs.cb + fs.la) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by
    show fs.lir - 1 + (fs.fv + 1) / 2 < 64; omega)
  refine region_ind b heap sponge rid "binpcs_fc_b" 1 1 (fcbProg rid tws fs la {})
    (fun src hs hid => (hsrc src hs hid).trans (fcbSrc_eq _ _ _ _ _)) _ ?_
  intro r hreg hst hcl E hE1 hE2 hlog hder hIH htri h1 hcarry hlt μ hle hμ
  let Hin : Prop := ∀ i < 2 + 1, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => (3 ≤ n ∧ (E.w 0).toNat < 2 ^ (fs.cb + fs.la) ∧ E.w 2 = p) ∧ Hin)
    (fun _ _ _ => FcbLane E rid tws fs p ∧ Hin)
    (tri_frame E (tri_fcbProg E rid tws fs la p hlir hdF (by rw [hE1]; exact hI1)) (fun _ _ => Hin)
      fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨Nat.le_refl _, by rw [hin 0 (by omega)]; exact hlt, by rw [hin 2 (by omega), hcarry]; rfl⟩, hin⟩
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h1' : E.w 1 = r.arg1 := hin 1 (by omega)
  obtain ⟨hcells, hnext⟩ := hlane
  simp only [h0, hE1] at hcells
  simp only [h0, h1'] at hnext
  by_cases he : μ = r.arg0.toNat
  · subst he
    exact hcells
  · have hs := succ_toNat r.arg0 _ hN (by omega)
    obtain ⟨f, rep, hmem, hst0⟩ := hnext (by rw [hs, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]; omega)
    exact hIH _ _ _ _ _ _ hmem rfl hst0 h1 rfl (by rw [hs]; omega) μ (by dsimp only; rw [hs]; omega) hμ

/-- Every lane of the first region checked gives the table `i1` the second reads. -/
theorem i1_table (heap : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (fs : FcShape) (la : AdvLay)
    (p : BitVec 64) (h : ∀ lam < 2 ^ (fs.cb + fs.lb), FcaAt heap tws fs la p lam) : I1Table heap tws fs la p := by
  intro β hβ t ht g hg
  have hp := Nat.two_pow_pos fs.lb
  have hlam : β * 2 ^ fs.lb + g < 2 ^ (fs.cb + fs.lb) := by
    have : (β + 1) * 2 ^ fs.lb ≤ 2 ^ fs.cb * 2 ^ fs.lb := Nat.mul_le_mul_right _ hβ
    rw [Nat.pow_add]; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hd : (β * 2 ^ fs.lb + g) / 2 ^ fs.lb = β := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hg, Nat.zero_add]
  have hm : (β * 2 ^ fs.lb + g) % 2 ^ fs.lb = g := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
  have := h _ hlam (rev fs.la t) (rev_lt t fs.la)
  rw [hd, hm, rev_rev fs.la t ht] at this
  exact this

/-- Every lane of the second region checked gives the model's last layer at every index. -/
theorem fc_table (heap : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (fs : FcShape) (p : BitVec 64)
    (hAB : fs.vars = fs.la + fs.lb) (h : ∀ μ < 2 ^ (fs.cb + fs.la), FcbAt heap tws fs p μ) :
    ∀ q < 2 ^ (fs.vars + fs.cb), advVal heap (p + BitVec.ofNat 64 (3 * q)) =
      fcS tws fs.tf fs.vars fs.cb (f0 (heapStream heap 0#64) fs) fs.vars q := by
  intro q hq
  have hp := Nat.two_pow_pos fs.lb
  have hμ : q / 2 ^ fs.lb < 2 ^ (fs.cb + fs.la) := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [← Nat.pow_add]; rw [hAB] at hq; rw [show fs.cb + fs.la + fs.lb = fs.la + fs.lb + fs.cb by omega]; exact hq)
  have hj : q % 2 ^ fs.lb < 2 ^ fs.lb := Nat.mod_lt _ hp
  have := h _ hμ (rev fs.lb (q % 2 ^ fs.lb)) (rev_lt _ _)
  rw [rev_rev _ _ hj, Nat.div_add_mod'] at this
  exact this

#assert_std_axioms fcaSrc_eq fcbSrc_eq succ_toNat fca_chain fcb_chain i1_table fc_table

/-! ## `finalCodeword` from the derivation -/

open PanZk.Zkvm.TransparentOpening (openingPlan claimWord bindProg bindPairs stateWord rootWord openingBook)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentOpeningSound (arenaProof pfcOf)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Spine.BinPcsVerify (twBases d0 wordVars finalCodeword)

/-- **What `openingChecked` gives the final codeword**: at least two cosets, and an index of
`finalVars + logInvRate` bits below `64`. -/
theorem openingChecked_fc (r : Row) (p : SemVmTranscript.TxPlan) (srcs : List SemSrc) (base : Nat)
    (h : TransparentOpening.openingChecked r p srcs base = true) :
    1 ≤ r.logInvRate ∧ r.finalVars + r.logInvRate < 64 := by
  simp only [TransparentOpening.openingChecked, Bool.and_eq_true] at h
  have hF := h.1.2
  simp only [TransparentOpening.fieldChecked, Bool.and_eq_true, decide_eq_true_eq] at hF
  exact hF.2

theorem openingBook_fcAt (r : Row) (desc : List Nat) (o j : Nat) (hj : j < 2) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + j]? = some ([fcaSrc (o + 3 + 2 * r.folds.length)
      (twBases r.shape.d0 (r.shape.wordVars + 1)) (fcShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {},
      fcbSrc (o + 3 + 2 * r.folds.length + 1) (twBases r.shape.d0 (r.shape.wordVars + 1)) (fcShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}].getD j
        (fcaSrc 0 #[] ⟨0, 0, 0, 0⟩ ⟨0, 0⟩ {})) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
      TransparentOpeningEntry.qpStages_length]; simp)]
  rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
    TransparentOpeningEntry.qpStages_length]
  simp only [List.length_cons, List.length_nil,
    show 3 + 2 * r.folds.length + j - (0 + 1 + 1 + 1 + 2 * r.folds.length) = j by omega]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

set_option maxHeartbeats 2000000 in
/-- **The final codeword, from the derivation**: the codeword cells from the header's codeword cell
(`pfcOf`), which the last stage's leaf lanes check their folds against, hold `finalCodeword` of the
arena's final polynomial on the opening's coset domain. The entry calls both final-codeword regions
(`TransparentOpeningField.opening_fieldP`); along the first chain the advice table `i1` holds the
model's first `A` layers (`fca_chain`, `i1_table`), along the second the codeword table holds the last
layer (`fcb_chain`, `fc_table`), which is `finalCodeword` (`finalCodeword_fcS`). The emitter checks
`1 ≤ logInvRate`, `finalVars + logInvRate < 64` (`openingChecked_fc`) and that the final polynomial lies
below word `2^64` (`TransparentOpeningFe.openingChecked_finPos`). Hypotheses as
`TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_fc (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∀ q < 2 ^ (r.finalVars + r.logInvRate), advVal heap (pfcOf r heap + BitVec.ofNat 64 (3 * q)) =
      (finalCodeword r (twBases (d0 r) (wordVars r + 1)) (arenaProof r heap).final).getD q CommRingOps.zero := by
  let fs := fcShape r (openingPlan r)
  let la : AdvLay := ⟨2 ^ (fs.fv + fs.lir), (fdShape r (openingPlan r)).K⟩
  let tws := twBases r.shape.d0 (r.shape.wordVars + 1)
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  dsimp only at hoc
  have hfin : fs.finPos + 5 * 2 ^ fs.fv < 2 ^ 64 := TransparentOpeningFe.openingChecked_finPos _ _ _ _ hoc
  obtain ⟨hlir, hdF⟩ := openingChecked_fc _ _ _ _ hoc
  have hAB : fs.vars = fs.la + fs.lb := by
    show fs.fv + 1 = (fs.fv + 1) / 2 + (fs.fv + 1 - (fs.fv + 1) / 2); omega
  obtain ⟨hca, hcb, -⟩ := TransparentOpeningField.opening_fieldP steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  obtain ⟨fa, reta, fuela, hca⟩ := hca
  obtain ⟨fb, retb, fuelb, hcb⟩ := hcb
  have hasrc := TransparentOpeningW.opening_srcAt steps calls op r desc rootPos claimOff hop hchk 0 _
    (openingBook_fcAt r desc _ 0 (by decide))
  have hbsrc := TransparentOpeningW.opening_srcAt steps calls op r desc rootPos claimOff hop hchk 1 _
    (openingBook_fcAt r desc _ 1 (by decide))
  have hA := fca_chain _ heap _ _ tws fs la hasrc hlir hdF hfin (pfcOf r heap) _ hca rfl rfl rfl rfl
    (Nat.two_pow_pos _)
  have hI1 := i1_table heap tws fs la _ fun lam hlam => hA lam (Nat.zero_le _) hlam
  have hB := fcb_chain _ heap _ _ tws fs la hbsrc hlir hdF _ hI1 _ hcb rfl rfl rfl rfl (Nat.two_pow_pos _)
  have hT := fc_table heap tws fs _ hAB fun μ hμ => hB μ (Nat.zero_le _) hμ
  intro q hq
  have hC : r.finalVars + r.logInvRate = r.finalVars + 1 + fs.cb := by show _ = _ + 1 + (r.logInvRate - 1); omega
  exact (hT q (by rw [hC] at hq; exact hq)).trans (finalCodeword_fcS r tws _ fs.cb hC q hq).symm

#assert_std_axioms openingChecked_fc openingBook_fcAt obligations_fc

end PanZk.Zkvm.TransparentOpeningFcChain
