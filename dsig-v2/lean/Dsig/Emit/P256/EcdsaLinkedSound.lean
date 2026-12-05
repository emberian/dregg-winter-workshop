import Dsig.Emit.P256.EcdsaLinked
import Dsig.Emit.P256EcdsaASound
import Dsig.Tactics

/-!
# `Dsig.Emit.P256.EcdsaLinkedSound` — End-to-End Soundness of `p256_ecdsa_a_linked`

Proves the composed soundness theorem **`p256EcdsaALinked_sound`** for the deployed `352 KB`
linked P-256 descriptor (`p256EcdsaDescriptorALinked`, pinned under TurboSHAKE digest `91bc87e8...`
and cached as `p256_ecdsa_a_linked.ir` in commit `3752663`):

Given any witness `w` satisfying `SatEval p256EcdsaDescriptorALinked pub w` (where `pub` holds
the 3-repetition Phase-2 MAC challenges `A` and revealed MACs `M`):

1. **Link projection (`linkSatEval_of_linked`):** `w` (renaming `"link_rng"` to `"rng"`) satisfies
   `SatEval (Link.linkDescriptor 3) pub _`, so `Link.link_sound_r3` yields bit-valued masks,
   byte-bounded `link.limb[0..96]`, and `M r = Link.mac (A r) (Link.limbBlock w) (Link.maskOf w r)`
   for all `r < 3`.
2. **Interface binding (`iface_limbs_eq`):** `ifaceCheck` enforces exact equality between
   `link.limb[0..96]` and the committed ECDSA interface limbs `key.qx_l0..31[0]`,
   `key.qy_l0..31[0]`, and `fin.e_l0..31[0]`.
3. **ECDSA projection (`ecdsaSat_of_linked`):** because `"z0"` holds `[0, 0]` (zero on every row,
   agreeing with missing-column lookup `Fp61.ofNat 0` on `p256EcdsaDescriptorAShared`), promoting
   the committed interface limbs into `linkedPubOf pub w` gives an exact function-level column
   equality between `p256EcdsaDescriptorAShared` and `p256EcdsaDescriptorALinked` on all four
   ECDSA tables (`ec`, `fin`, `key`, `rng`), yielding `Sat p256EcdsaDescriptorAShared (linkedPubOf pub w) w`
   and FIPS 186-5 P-256 verification on the exact `(qx, qy, e)` authenticated by the 3 MACs.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Tactics.FieldAlg
open CommRingOps LawfulCommRing

set_option autoImplicit false

abbrev DL : CanonicalDescriptor := p256EcdsaDescriptorALinked
abbrev DE : CanonicalDescriptor := p256EcdsaDescriptorAShared
abbrev DK : CanonicalDescriptor := Link.linkDescriptor 3

/-- Remap `"rng"` to `"link_rng"` so a witness for `p256EcdsaDescriptorALinked` populates
    `Link.linkDescriptor 3`. -/
def linkWitOf (w : TableAssignment) : TableAssignment :=
  fun tbl col r => if tbl == "rng" then w "link_rng" col r else w tbl col r

/-- Promote the committed interface columns `(key.qx_l*, key.qy_l*, fin.e_l*)` of `w` into the
    public assignment expected by `p256EcdsaDescriptorAShared`. -/
def linkedPubOf (pub w : TableAssignment) : TableAssignment :=
  fun tbl col r =>
    if (tbl == "key" && (col ∈ p256EcdsaCfgAShared.keyPubCols)) ||
       (tbl == "fin" && (col ∈ p256EcdsaCfgAShared.finPubCols)) then
      w tbl col r
    else pub tbl col r

/-- Extracted 256-bit public key abscissa `qx` read from `link.limb[0..32]`. -/
def linkedQx (w : TableAssignment) : Nat :=
  Link.bytesVal 32 fun i => (w "link" "limb" i).val

/-- Extracted 256-bit public key ordinate `qy` read from `link.limb[32..64]`. -/
def linkedQy (w : TableAssignment) : Nat :=
  Link.bytesVal 32 fun i => (w "link" "limb" (32 + i)).val

/-- Extracted 256-bit digest `e` read from `link.limb[64..96]`. -/
def linkedE (w : TableAssignment) : Nat :=
  Link.bytesVal 32 fun i => (w "link" "limb" (64 + i)).val

/-! ## 1. Table lookup projections and byte-value arithmetic -/

private theorem find_dl_ec :
    DL.tables.find? (fun t => t.name == "ec") = some p256EcdsaCfgAShared.ecTable := rfl
private theorem find_dl_fin :
    DL.tables.find? (fun t => t.name == "fin") = some p256EcdsaCfgASharedCommitted.finTable := rfl
private theorem find_dl_key :
    DL.tables.find? (fun t => t.name == "key") = some p256EcdsaCfgASharedCommitted.keyTable := rfl
private theorem find_dl_rng :
    DL.tables.find? (fun t => t.name == "rng") = some p256EcdsaCfgAShared.rngTable := rfl
private theorem find_dl_link :
    DL.tables.find? (fun t => t.name == "link") = some (Link.linkTable 3) := rfl
private theorem find_dl_linkRng :
    DL.tables.find? (fun t => t.name == "link_rng") = some linkRngTable := rfl

private theorem find_de_ec :
    DE.tables.find? (fun t => t.name == "ec") = some p256EcdsaCfgAShared.ecTable := rfl
private theorem find_de_fin :
    DE.tables.find? (fun t => t.name == "fin") = some p256EcdsaCfgAShared.finTable := rfl
private theorem find_de_key :
    DE.tables.find? (fun t => t.name == "key") = some p256EcdsaCfgAShared.keyTable := rfl
private theorem find_de_rng :
    DE.tables.find? (fun t => t.name == "rng") = some p256EcdsaCfgAShared.rngTable := rfl

private theorem find_dk_link :
    DK.tables.find? (fun t => t.name == "link") = some (Link.linkTable 3) := rfl
private theorem find_dk_rng :
    DK.tables.find? (fun t => t.name == "rng") = some Link.rngTable := rfl

private theorem bytesVal_lt (L : Nat) (f : Nat → Nat) (hf : ∀ i, i < L → f i < 256) :
    Link.bytesVal L f < 256 ^ L := by
  induction L with
  | zero => simp [Link.bytesVal]
  | succ L ih =>
    simp only [Link.bytesVal, Nat.pow_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf L (by omega)
    have hmul : 256 ^ L * f L + 256 ^ L ≤ 256 ^ L * 256 := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

private theorem bytesVal_add (m n : Nat) (f : Nat → Nat) :
    Link.bytesVal (m + n) f = Link.bytesVal m f + 256 ^ m * Link.bytesVal n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [Link.bytesVal]
  | succ n ih =>
    rw [← Nat.add_assoc, Link.bytesVal, ih, Link.bytesVal, Nat.mul_add, ← Nat.mul_assoc,
      ← Nat.pow_add, Nat.add_assoc]

/-- Each 256-bit interface value equals the little-endian concatenation of its two 128-bit
    `Link.limbBlock` halves (`256^16 = 2^128`). -/
theorem limbBlock_split (w : TableAssignment) (k : Nat) :
    Link.limbBlock w (2 * k) + 2 ^ 128 * Link.limbBlock w (2 * k + 1) =
      Link.bytesVal 32 (fun i => (w "link" "limb" (32 * k + i)).val) := by
  have h1 : (32 : Nat) = 16 + 16 := rfl
  rw [h1, bytesVal_add 16 16]
  have hpow : (256 : Nat) ^ 16 = 2 ^ 128 := by decide
  rw [hpow]
  unfold Link.limbBlock
  congr 1
  · congr 1; funext l; rw [show 16 * (2 * k) + l = 32 * k + l by omega]
  · congr 1; congr 1; funext l; rw [show 16 * (2 * k + 1) + l = 32 * k + (16 + l) by omega]

private theorem digits_bytesVal : ∀ (L : Nat) (f : Nat → Nat),
    (∀ i, i < L → f i < 256) →
    digits 256 L (Link.bytesVal L f) = (List.range L).map f
  | 0, _, _ => rfl
  | L + 1, f, hf => by
    have hsplit : Link.bytesVal (L + 1) f = f 0 + 256 * Link.bytesVal L (fun i => f (i + 1)) := by
      rw [show L + 1 = 1 + L by omega, bytesVal_add 1 L f]
      simp only [Link.bytesVal, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one]
      have hfun : (fun i => f (1 + i)) = (fun i => f (i + 1)) := funext fun i => congrArg f (Nat.add_comm 1 i)
      rw [hfun]
    have hf0 : f 0 < 256 := hf 0 (Nat.zero_lt_succ _)
    have hmod : (f 0 + 256 * Link.bytesVal L (fun i => f (i + 1))) % 256 = f 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
    have hdiv : (f 0 + 256 * Link.bytesVal L (fun i => f (i + 1))) / 256 =
        Link.bytesVal L (fun i => f (i + 1)) := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hf0, Nat.zero_add]
    rw [digits, hsplit, hmod, hdiv,
      digits_bytesVal L (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-! ## 2. Projection 1: `SatEval DL pub w → SatEval (Link.linkDescriptor 3) pub (linkWitOf w)` -/

private theorem link_col_eq (pub w : TableAssignment) (r : Nat) (c : String) :
    evalEmitColAt (d := DK) pub (linkWitOf w) (Link.linkTable 3) r c =
      evalEmitColAt (d := DL) pub w (Link.linkTable 3) r c := by
  unfold evalEmitColAt linkWitOf
  cases (Link.linkTable 3).columns.find? (fun col => col.name == c) with
  | none => rfl
  | some col => cases col <;> rfl

private theorem linkRng_col_eq (pub w : TableAssignment) (r : Nat) (c : String) :
    evalEmitColAt (d := DK) pub (linkWitOf w) Link.rngTable r c =
      evalEmitColAt (d := DL) pub w linkRngTable r c := by
  unfold evalEmitColAt linkWitOf linkRngTable Link.rngTable
  simp only [List.find?_cons, List.find?_nil, EmitColumn.name]
  cases ("v" == c) <;> cases ("mult" == c) <;> rfl

private theorem link_evalPolyCoeff_eq (pub w : TableAssignment) (p : EmitEvalPoly)
    (hp : p.table = "link") (e : Nat) :
    evalPolyCoeff DK pub (linkWitOf w) p e = evalPolyCoeff DL pub w p e := by
  unfold evalPolyCoeff findTable
  rw [hp, find_dk_link, find_dl_link]
  apply Link.sumF_congr
  intro r _
  have henv : evalEmitColAt (d := DK) pub (linkWitOf w) (Link.linkTable 3) r =
      evalEmitColAt (d := DL) pub w (Link.linkTable 3) r := funext (link_col_eq pub w r)
  unfold evalRowExp evalRowVal
  rw [henv]

private theorem link_evalTermCoeff_eq (pub w : TableAssignment) (tm : EmitEvalTerm)
    (hp : tm.poly.table = "link")
    (hf : ∀ f, tm.factor = some f → f.table = "link") (n : Nat) :
    evalTermCoeff DK pub (linkWitOf w) tm n = evalTermCoeff DL pub w tm n := by
  unfold evalTermCoeff
  by_cases hn : n < tm.shift
  · simp [hn]
  · simp only [hn, ite_false]
    congr 1
    apply Link.sumF_congr
    intro e _
    rw [link_evalPolyCoeff_eq pub w tm.poly hp]
    cases hfac : tm.factor with
    | none => rfl
    | some f =>
      simp only [evalFactorCoeff]
      rw [link_evalPolyCoeff_eq pub w f (hf f hfac)]

private theorem link_evalCheck_all_link :
    DK.evalChecks.all (fun chk => chk.terms.all fun tm =>
      (tm.poly.table == "link") &&
      match tm.factor with | none => true | some f => f.table == "link") = true := by
  decide

/-- **Projection 1 (`SatEval DL → SatEval (Link.linkDescriptor 3)`).** -/
theorem linkSatEval_of_linked (pub w : TableAssignment) (hs : SatEval DL pub w) :
    SatEval DK pub (linkWitOf w) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    have hgDL : g ∈ DL.polyGates := List.mem_append_right _ hg
    have htbl : g.table = "link" := by
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · rcases List.mem_cons.mp hg with rfl | hg
        · rfl
        · rcases List.mem_cons.mp hg with rfl | hg
          · rfl
          · cases hg
    have hsat := hs.1.1 g hgDL
    unfold polyGateSat at hsat ⊢
    rw [htbl] at hsat ⊢
    rw [find_dl_link] at hsat
    rw [find_dk_link]
    rw [List.all_eq_true] at hsat ⊢
    intro r hr
    have henv : evalEmitColAt (d := DK) pub (linkWitOf w) (Link.linkTable 3) r =
        evalEmitColAt (d := DL) pub w (Link.linkTable 3) r := funext (link_col_eq pub w r)
    rw [henv]
    exact hsat r hr
  · intro p hp
    have hpEq : p = Link.qRange := List.mem_singleton.mp hp
    subst hpEq
    have hsat := hs.1.2.1 linkQRange (List.mem_append_right _ List.mem_cons_self)
    unfold logupPullSat at hsat ⊢
    have hsrc : pullSourcesEntries DK pub (linkWitOf w) Link.qRange.sources =
        pullSourcesEntries DL pub w linkQRange.sources := by
      have hs1 : Link.qRange.sources = [{ table := "link", selector := .const 1, tuple := [.col "q"] }] := rfl
      have hs2 : linkQRange.sources = [{ table := "link", selector := .const 1, tuple := [.col "q"] }] := rfl
      rw [hs1, hs2]
      unfold pullSourcesEntries pullSourcesEntriesWith pullSourceEntries
      dsimp only
      rw [find_dk_link, find_dl_link]
      simp only [Option.map_some]
      have hmap : ((List.range (1 <<< (Link.linkTable 3).logRows)).map fun r =>
          let env := evalEmitColAt (d := DK) pub (linkWitOf w) (Link.linkTable 3) r
          (evalEmitExpr env (.const 1), evalEmitTuple env [.col "q"])) =
        ((List.range (1 <<< (Link.linkTable 3).logRows)).map fun r =>
          let env := evalEmitColAt (d := DL) pub w (Link.linkTable 3) r
          (evalEmitExpr env (.const 1), evalEmitTuple env [.col "q"])) := by
        apply List.map_congr_left
        intro r _
        have henv : evalEmitColAt (d := DK) pub (linkWitOf w) (Link.linkTable 3) r =
            evalEmitColAt (d := DL) pub w (Link.linkTable 3) r := funext (link_col_eq pub w r)
        simp only [henv]
      rw [hmap]
      rfl
    have htgtDK : DK.tables.find? (fun t => t.name == Link.qRange.target) = some Link.rngTable := find_dk_rng
    have htgtDL : DL.tables.find? (fun t => t.name == linkQRange.target) = some linkRngTable := find_dl_linkRng
    rw [htgtDL] at hsat
    rw [hsrc, htgtDK]
    have hmul : Link.qRange.multiplicity = linkQRange.multiplicity := rfl
    have htup : Link.qRange.targetTuple = linkQRange.targetTuple := rfl
    have hlog : Link.rngTable.logRows = linkRngTable.logRows := rfl
    have htgtEnt :
        ((List.range (1 <<< Link.rngTable.logRows)).map fun j =>
          let env := evalEmitColAt (d := DK) pub (linkWitOf w) Link.rngTable j
          (evalEmitExpr env (.col Link.qRange.multiplicity), evalEmitTuple env Link.qRange.targetTuple)) =
        ((List.range (1 <<< linkRngTable.logRows)).map fun j =>
          let env := evalEmitColAt (d := DL) pub w linkRngTable j
          (evalEmitExpr env (.col linkQRange.multiplicity), evalEmitTuple env linkQRange.targetTuple)) := by
      rw [hlog, hmul, htup]
      apply List.map_congr_left
      intro j _
      have henv : evalEmitColAt (d := DK) pub (linkWitOf w) Link.rngTable j =
          evalEmitColAt (d := DL) pub w linkRngTable j := funext (linkRng_col_eq pub w j)
      simp only [henv]
    cases hse : pullSourcesEntries DL pub w linkQRange.sources with
    | none => rw [hse] at hsat; simp at hsat
    | some se =>
      rw [hse] at hsat
      dsimp only at hsat ⊢
      rw [htgtEnt]
      exact hsat
  · intro b hb; cases hb
  · intro b hb; cases hb
  · intro chk hchk n
    have hchkDL : chk ∈ DL.evalChecks := by
      rcases List.mem_cons.mp hchk with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
    have hall := List.all_eq_true.mp link_evalCheck_all_link chk hchk
    have hsat := hs.2 chk hchkDL n
    rw [← hsat]
    unfold evalCheckCoeff
    have htm : ∀ tm ∈ chk.terms,
        evalTermCoeff DK pub (linkWitOf w) tm n = evalTermCoeff DL pub w tm n := by
      intro tm htm
      have ht := List.all_eq_true.mp hall tm htm
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      refine link_evalTermCoeff_eq pub w tm ht.1 (fun f hf => ?_) n
      have h2 := ht.2
      rw [hf] at h2
      exact beq_iff_eq.mp h2
    generalize chk.terms = tms at htm ⊢
    induction tms with
    | nil => rfl
    | cons tm tms ih =>
      simp only [List.foldr_cons]
      rw [htm tm List.mem_cons_self, ih (fun t ht => htm t (List.mem_cons_of_mem _ ht))]

/-! ## 3. Projection 2: `SatEval DL pub w → Sat DE (linkedPubOf pub w) w` -/

private theorem find_col_map_comm (cs : List String) (c : String) :
    (cs.map EmitColumn.committed).find? (fun col => col.name == c) =
      if c ∈ cs then some (.committed c) else none := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons, List.find?_cons, EmitColumn.name, List.mem_cons]
    by_cases hca : a = c
    · subst hca; simp
    · have hne : (a == c) = false := beq_false_of_ne hca
      have hne' : c ≠ a := fun h => hca h.symm
      rw [hne]
      simp only [hne', false_or]
      exact ih

private theorem find_col_map_pub (cs : List String) (c : String) :
    (cs.map EmitColumn.pubCol).find? (fun col => col.name == c) =
      if c ∈ cs then some (.pubCol c) else none := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons, List.find?_cons, EmitColumn.name, List.mem_cons]
    by_cases hca : a = c
    · subst hca; simp
    · have hne : (a == c) = false := beq_false_of_ne hca
      have hne' : c ≠ a := fun h => hca h.symm
      rw [hne]
      simp only [hne', false_or]
      exact ih

private theorem find?_append_of_none {α : Type} {p : α → Bool} {l1 l2 : List α}
    (h : l1.find? p = none) : (l1 ++ l2).find? p = l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true => rw [hpa] at h; cases h
    | false =>
      rw [hpa] at h
      simp only [List.cons_append, List.find?_cons, hpa]
      exact ih h

private theorem find?_append_of_some {α : Type} {p : α → Bool} {l1 l2 : List α} {x : α}
    (h : l1.find? p = some x) : (l1 ++ l2).find? p = some x := by
  induction l1 with
  | nil => cases h
  | cons a l1 ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h
      simp only [List.cons_append, List.find?_cons, hpa]
      exact h
    | false =>
      rw [hpa] at h
      simp only [List.cons_append, List.find?_cons, hpa]
      exact ih h

private theorem fin_no_z0 :
    p256EcdsaCfgAShared.finTable.columns.find? (fun col => col.name == "z0") = none := by
  decide +kernel

private theorem key_no_z0 :
    p256EcdsaCfgAShared.keyTable.columns.find? (fun col => col.name == "z0") = none := by
  decide +kernel

private theorem zero_list_getD (r : Nat) : ([0, 0][r]?.getD 0) = 0 := by
  rcases r with _ | _ | r <;> rfl

/-- Exact column-level agreement on `fin` across ALL column names (including `"z0"`, where `[0, 0]`
    evaluates to `Fp61.ofNat 0`, matching missing-column lookup). -/
private theorem fin_col_eq (pub w : TableAssignment) (r : Nat) (c : String) :
    evalEmitColAt (d := DE) (linkedPubOf pub w) w p256EcdsaCfgAShared.finTable r c =
      evalEmitColAt (d := DL) pub w p256EcdsaCfgASharedCommitted.finTable r c := by
  by_cases hz0 : c = "z0"
  · subst hz0
    unfold evalEmitColAt
    rw [fin_no_z0]
    have hfind : p256EcdsaCfgASharedCommitted.finTable.columns.find? (fun col => col.name == "z0") =
        some (.preprocessedValues "z0" [0, 0]) := rfl
    rw [hfind]
    dsimp only
    rw [zero_list_getD]
  · unfold evalEmitColAt ECfg.finTable
    have h1 : p256EcdsaCfgAShared.committedInterface = false := rfl
    have h2 : p256EcdsaCfgASharedCommitted.committedInterface = true := rfl
    have hp : p256EcdsaCfgASharedCommitted.finPubCols = p256EcdsaCfgAShared.finPubCols := rfl
    have hv : p256EcdsaCfgASharedCommitted.finValueCols = p256EcdsaCfgAShared.finValueCols := rfl
    have hb : p256EcdsaCfgASharedCommitted.finBitCols = p256EcdsaCfgAShared.finBitCols := rfl
    simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, hp, hv, hb,
      List.cons_append, List.nil_append, List.find?_cons, List.map_append, List.append_assoc]
    by_cases hlive : c = "live"
    · subst hlive; rfl
    · have hnl : ((EmitColumn.preprocessedValues "live" [1, 0]).name == c) = false :=
        beq_false_of_ne (fun h => hlive h.symm)
      have hnz : ((EmitColumn.preprocessedValues "z0" [0, 0]).name == c) = false :=
        beq_false_of_ne (fun h => hz0 h.symm)
      rw [hnl, hnz]
      dsimp only
      by_cases hpub : c ∈ p256EcdsaCfgAShared.finPubCols
      · have hf1 : (p256EcdsaCfgAShared.finPubCols.map EmitColumn.pubCol).find? (fun col => col.name == c) =
            some (.pubCol c) := by rw [find_col_map_pub, ite_eq_left hpub]
        have hf2 : (p256EcdsaCfgAShared.finPubCols.map EmitColumn.committed).find? (fun col => col.name == c) =
            some (.committed c) := by rw [find_col_map_comm, ite_eq_left hpub]
        rw [find?_append_of_some hf1, find?_append_of_some hf2]
        simp [linkedPubOf, ECfg.finT, hpub]
      · have hf1 : (p256EcdsaCfgAShared.finPubCols.map EmitColumn.pubCol).find? (fun col => col.name == c) =
            none := by rw [find_col_map_pub, ite_eq_right hpub]
        have hf2 : (p256EcdsaCfgAShared.finPubCols.map EmitColumn.committed).find? (fun col => col.name == c) =
            none := by rw [find_col_map_comm, ite_eq_right hpub]
        rw [find?_append_of_none hf1, find?_append_of_none hf2]
        cases hrem : ((p256EcdsaCfgAShared.finValueCols.map EmitColumn.committed) ++
            (p256EcdsaCfgAShared.finBitCols.map EmitColumn.committed)).find? (fun col => col.name == c) with
        | none => rfl
        | some col =>
          have hmem := List.mem_of_find?_eq_some hrem
          rcases List.mem_append.mp hmem with hmem | hmem
          · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hmem; rfl
          · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hmem; rfl

/-- Exact column-level agreement on `key` across ALL column names (including `"z0"`). -/
private theorem key_col_eq (pub w : TableAssignment) (r : Nat) (c : String) :
    evalEmitColAt (d := DE) (linkedPubOf pub w) w p256EcdsaCfgAShared.keyTable r c =
      evalEmitColAt (d := DL) pub w p256EcdsaCfgASharedCommitted.keyTable r c := by
  by_cases hz0 : c = "z0"
  · subst hz0
    unfold evalEmitColAt
    rw [key_no_z0]
    have hfind : p256EcdsaCfgASharedCommitted.keyTable.columns.find? (fun col => col.name == "z0") =
        some (.preprocessedValues "z0" [0, 0]) := rfl
    rw [hfind]
    dsimp only
    rw [zero_list_getD]
  · unfold evalEmitColAt ECfg.keyTable
    have h1 : p256EcdsaCfgAShared.committedInterface = false := rfl
    have h2 : p256EcdsaCfgASharedCommitted.committedInterface = true := rfl
    have hp : p256EcdsaCfgASharedCommitted.keyPubCols = p256EcdsaCfgAShared.keyPubCols := rfl
    have hv : p256EcdsaCfgASharedCommitted.keyValueCols = p256EcdsaCfgAShared.keyValueCols := rfl
    have hb : p256EcdsaCfgASharedCommitted.keyBitCols = p256EcdsaCfgAShared.keyBitCols := rfl
    have hkp : p256EcdsaCfgASharedCommitted.keyPull = p256EcdsaCfgAShared.keyPull := rfl
    simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, hp, hv, hb, hkp,
      List.cons_append, List.nil_append, List.find?_cons, List.map_append, List.append_assoc]
    by_cases hlive : c = "live"
    · subst hlive; rfl
    · have hnl : ((EmitColumn.preprocessedValues "live" [1, 0]).name == c) = false :=
        beq_false_of_ne (fun h => hlive h.symm)
      have hnz : ((EmitColumn.preprocessedValues "z0" [0, 0]).name == c) = false :=
        beq_false_of_ne (fun h => hz0 h.symm)
      rw [hnl, hnz]
      dsimp only
      by_cases hpub : c ∈ p256EcdsaCfgAShared.keyPubCols
      · have hf1 : (p256EcdsaCfgAShared.keyPubCols.map EmitColumn.pubCol).find? (fun col => col.name == c) =
            some (.pubCol c) := by rw [find_col_map_pub, ite_eq_left hpub]
        have hf2 : (p256EcdsaCfgAShared.keyPubCols.map EmitColumn.committed).find? (fun col => col.name == c) =
            some (.committed c) := by rw [find_col_map_comm, ite_eq_left hpub]
        rw [find?_append_of_some hf1, find?_append_of_some hf2]
        simp [linkedPubOf, ECfg.keyT, hpub]
      · have hf1 : (p256EcdsaCfgAShared.keyPubCols.map EmitColumn.pubCol).find? (fun col => col.name == c) =
            none := by rw [find_col_map_pub, ite_eq_right hpub]
        have hf2 : (p256EcdsaCfgAShared.keyPubCols.map EmitColumn.committed).find? (fun col => col.name == c) =
            none := by rw [find_col_map_comm, ite_eq_right hpub]
        rw [find?_append_of_none hf1, find?_append_of_none hf2]
        cases hrem : ((p256EcdsaCfgAShared.keyValueCols.map EmitColumn.committed) ++
            ((p256EcdsaCfgAShared.keyBitCols.map EmitColumn.committed) ++
            ((if p256EcdsaCfgAShared.keyPull then ["km"] else []).map EmitColumn.committed))).find?
              (fun col => col.name == c) with
        | none => rfl
        | some col =>
          have hmem := List.mem_of_find?_eq_some hrem
          rcases List.mem_append.mp hmem with hmem | hmem
          · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hmem; rfl
          · rcases List.mem_append.mp hmem with hmem | hmem
            · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hmem; rfl
            · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hmem; rfl

private theorem ec_col_eq (pub w : TableAssignment) (r : Nat) (c : String) :
    evalEmitColAt (d := DE) (linkedPubOf pub w) w p256EcdsaCfgAShared.ecTable r c =
      evalEmitColAt (d := DL) pub w p256EcdsaCfgAShared.ecTable r c := by
  unfold evalEmitColAt linkedPubOf
  cases p256EcdsaCfgAShared.ecTable.columns.find? (fun col => col.name == c) with
  | none => rfl
  | some col => cases col <;> rfl

private theorem rng_col_eq (pub w : TableAssignment) (r : Nat) (c : String) :
    evalEmitColAt (d := DE) (linkedPubOf pub w) w p256EcdsaCfgAShared.rngTable r c =
      evalEmitColAt (d := DL) pub w p256EcdsaCfgAShared.rngTable r c := by
  unfold evalEmitColAt linkedPubOf
  cases p256EcdsaCfgAShared.rngTable.columns.find? (fun col => col.name == c) with
  | none => rfl
  | some col => cases col <;> rfl

private theorem de_find_bridge (pub w : TableAssignment) (tbl : String)
    (tE : EmitTable) (hE : DE.tables.find? (fun t => t.name == tbl) = some tE) :
    ∃ tL,
      DL.tables.find? (fun t => t.name == tbl) = some tL ∧
      tE.logRows = tL.logRows ∧
      ∀ r, evalEmitColAt (d := DE) (linkedPubOf pub w) w tE r =
        evalEmitColAt (d := DL) pub w tL r := by
  have hmem := List.mem_of_find?_eq_some hE
  have hpred := List.find?_some hE
  have hname : tE.name = tbl := beq_iff_eq.mp hpred
  have htabs : DE.tables = [p256EcdsaCfgAShared.ecTable, p256EcdsaCfgAShared.finTable,
      p256EcdsaCfgAShared.keyTable, p256EcdsaCfgAShared.rngTable] := rfl
  rw [htabs] at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have ht : tbl = "ec" := hname.symm; subst ht
    exact ⟨_, find_dl_ec, rfl, fun r => funext (ec_col_eq pub w r)⟩
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · have ht : tbl = "fin" := hname.symm; subst ht
      exact ⟨_, find_dl_fin, rfl, fun r => funext (fin_col_eq pub w r)⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · have ht : tbl = "key" := hname.symm; subst ht
        exact ⟨_, find_dl_key, rfl, fun r => funext (key_col_eq pub w r)⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · have ht : tbl = "rng" := hname.symm; subst ht
          exact ⟨_, find_dl_rng, rfl, fun r => funext (rng_col_eq pub w r)⟩
        · cases hmem

private theorem ecdsaDescriptor_gates_comm (c : ECfg) :
    (ecdsaDescriptor c).polyGates = (ecdsaDescriptor { c with committedInterface := true }).polyGates := rfl
private theorem ecdsaDescriptor_pulls_comm (c : ECfg) :
    (ecdsaDescriptor c).logupPulls = (ecdsaDescriptor { c with committedInterface := true }).logupPulls := rfl
private theorem ecdsaDescriptor_buses_comm (c : ECfg) :
    (ecdsaDescriptor c).linmemBuses = (ecdsaDescriptor { c with committedInterface := true }).linmemBuses := rfl

private theorem de_gates_sub :
    DE.polyGates = (ecdsaDescriptor p256EcdsaCfgASharedCommitted).polyGates :=
  ecdsaDescriptor_gates_comm p256EcdsaCfgAShared
private theorem de_pulls_sub :
    DE.logupPulls = (ecdsaDescriptor p256EcdsaCfgASharedCommitted).logupPulls :=
  ecdsaDescriptor_pulls_comm p256EcdsaCfgAShared
private theorem de_buses_eq :
    DE.linmemBuses = DL.linmemBuses :=
  ecdsaDescriptor_buses_comm p256EcdsaCfgAShared

private theorem pullSource_eq_of_dl (pub w : TableAssignment) (s : EmitPullSource)
    (hE : (DE.tables.find? (fun t => t.name == s.table)).isSome = true) :
    pullSourceEntries DE (linkedPubOf pub w) w s = pullSourceEntries DL pub w s := by
  cases hf : DE.tables.find? (fun t => t.name == s.table) with
  | none => rw [hf] at hE; simp at hE
  | some tE =>
    obtain ⟨tL, hfL, hlog, henv⟩ := de_find_bridge pub w s.table tE hf
    unfold pullSourceEntries
    rw [hf, hfL, Option.map_some, Option.map_some, hlog]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [henv r]

/-- **Projection 2 (`SatEval DL → Sat DE (linkedPubOf pub w) w`).** -/
theorem ecdsaSat_of_linked (pub w : TableAssignment) (hs : SatEval DL pub w) :
    Sat DE (linkedPubOf pub w) w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have hgDL : g ∈ DL.polyGates := List.mem_append_left _ (de_gates_sub ▸ hg)
    have hsat := hs.1.1 g hgDL
    have hmemT : (DE.tables.find? (fun t => t.name == g.table)).isSome = true := by
      have hgT : g.table = "ec" ∨ g.table = "fin" ∨ g.table = "key" := by
        have hdef : DE.polyGates = p256EcdsaCfgAShared.ecGates ++
            p256EcdsaCfgAShared.finGates ++ p256EcdsaCfgAShared.keyGates := rfl
        rw [hdef] at hg
        rcases List.mem_append.mp hg with h1 | hk
        · rcases List.mem_append.mp h1 with he | hf
          · left; exact ECfg.ecGates_table p256EcdsaCfgAShared g he
          · right; left; exact ECfg.finGates_table p256EcdsaCfgAShared g hf
        · right; right; exact ECfg.keyGates_table p256EcdsaCfgAShared g hk
      rcases hgT with h | h | h <;> rw [h] <;> rfl
    cases hf : DE.tables.find? (fun t => t.name == g.table) with
    | none => rw [hf] at hmemT; simp at hmemT
    | some tE =>
      obtain ⟨tL, hfL, hlog, henv⟩ := de_find_bridge pub w g.table tE hf
      unfold polyGateSat at hsat ⊢
      rw [hfL] at hsat
      rw [hf]
      dsimp only at hsat ⊢
      rw [hlog]
      rw [List.all_eq_true] at hsat ⊢
      intro r hr
      rw [henv r]
      exact hsat r hr
  · intro p hp
    have hpDL : p ∈ DL.logupPulls := List.mem_append_left _ (de_pulls_sub ▸ hp)
    have hsat := hs.1.2.1 p hpDL
    have hpForm : p = p256EcdsaCfgAShared.gqPull ∨
        p ∈ p256EcdsaCfgAShared.rangePulls ∨ p = p256EcdsaCfgAShared.keyPullE := by
      have hdef : DE.logupPulls = p256EcdsaCfgAShared.gqPull ::
          (p256EcdsaCfgAShared.rangePulls ++ [p256EcdsaCfgAShared.keyPullE]) := rfl
      rw [hdef] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl rfl
      · rcases List.mem_append.mp hp with hr | hk
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (List.mem_singleton.mp hk))
    have hSrcAndTgt :
        (∀ s ∈ p.sources, (DE.tables.find? (fun t => t.name == s.table)).isSome = true) ∧
        (DE.tables.find? (fun t => t.name == p.target)).isSome = true := by
      rcases hpForm with rfl | hr | rfl
      · refine ⟨fun s hs' => ?_, rfl⟩
        rcases List.mem_cons.mp hs' with rfl | hs'
        · rfl
        · cases hs'
      · have hsr : p256EcdsaCfgAShared.rangePulls =
            match p256EcdsaCfgAShared.ecRangeCols with
            | [] => []
            | k0 :: ks => [ECfg.rngShared k0 ks] := rfl
        rw [hsr] at hr
        cases hrc : p256EcdsaCfgAShared.ecRangeCols with
        | nil => rw [hrc] at hr; cases hr
        | cons k0 ks =>
          rw [hrc] at hr
          have hpEq : p = ECfg.rngShared k0 ks := List.mem_singleton.mp hr
          subst hpEq
          refine ⟨fun s hs' => ?_, rfl⟩
          rcases List.mem_cons.mp hs' with rfl | hs'
          · rfl
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs'; rfl
      · refine ⟨fun s hs' => ?_, rfl⟩
        rcases List.mem_cons.mp hs' with rfl | hs'
        · rfl
        · cases hs'
    have hsrcsEq : pullSourcesEntries DE (linkedPubOf pub w) w p.sources =
        pullSourcesEntries DL pub w p.sources := by
      unfold pullSourcesEntries
      have hAll := hSrcAndTgt.1
      generalize p.sources = ss at hAll ⊢
      induction ss with
      | nil => rfl
      | cons s ss ih =>
        simp only [pullSourcesEntriesWith]
        rw [pullSource_eq_of_dl pub w s (hAll s List.mem_cons_self),
          ih (fun s' hs' => hAll s' (List.mem_cons_of_mem _ hs'))]
    cases hfT : DE.tables.find? (fun t => t.name == p.target) with
    | none => rw [hfT] at hSrcAndTgt; simp at hSrcAndTgt
    | some tE =>
      obtain ⟨tL, hfL, hlog, henv⟩ := de_find_bridge pub w p.target tE hfT
      unfold logupPullSat at hsat ⊢
      rw [hfL] at hsat
      rw [hsrcsEq, hfT]
      have htgtEnt :
          ((List.range (1 <<< tE.logRows)).map fun j =>
            let env := evalEmitColAt (d := DE) (linkedPubOf pub w) w tE j
            (evalEmitExpr env (.col p.multiplicity), evalEmitTuple env p.targetTuple)) =
          ((List.range (1 <<< tL.logRows)).map fun j =>
            let env := evalEmitColAt (d := DL) pub w tL j
            (evalEmitExpr env (.col p.multiplicity), evalEmitTuple env p.targetTuple)) := by
        rw [hlog]
        apply List.map_congr_left
        intro j _
        simp only [henv j]
      cases hse : pullSourcesEntries DL pub w p.sources with
      | none => rw [hse] at hsat; simp at hsat
      | some se =>
        rw [hse] at hsat
        dsimp only at hsat ⊢
        rw [htgtEnt]
        exact hsat
  · intro b hb
    have hbDL : b ∈ DL.linmemBuses := de_buses_eq ▸ hb
    have hsat := hs.1.2.2.1 b hbDL
    have htmTables : ∀ tm ∈ b.terms, (DE.tables.find? (fun t => t.name == tm.table)).isSome = true := by
      have hdef : DE.linmemBuses = [p256EcdsaCfgAShared.stateBus, p256EcdsaCfgAShared.xcBus] := rfl
      rw [hdef] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · intro tm htm
        rcases List.mem_cons.mp htm with rfl | htm
        · rfl
        · rcases List.mem_cons.mp htm with rfl | htm
          · rfl
          · rcases List.mem_cons.mp htm with rfl | htm
            · rfl
            · rcases List.mem_cons.mp htm with rfl | htm
              · rfl
              · cases htm
      · rcases List.mem_cons.mp hb with rfl | hb
        · intro tm htm
          rcases List.mem_cons.mp htm with rfl | htm
          · rfl
          · rcases List.mem_cons.mp htm with rfl | htm
            · rfl
            · cases htm
        · cases hb
    have hcolOp : ∀ op, collectLinMemOp DE (linkedPubOf pub w) w op b.terms =
        collectLinMemOp DL pub w op b.terms := by
      intro op
      generalize b.terms = tms at htmTables ⊢
      induction tms with
      | nil => rfl
      | cons tm tms ih =>
        have hT := htmTables tm List.mem_cons_self
        have htmEq : linmemTermCollect DE (linkedPubOf pub w) w tm = linmemTermCollect DL pub w tm := by
          cases hf : DE.tables.find? (fun t => t.name == tm.table) with
          | none => rw [hf] at hT; simp at hT
          | some tE =>
            obtain ⟨tL, hfL, hlog, henv⟩ := de_find_bridge pub w tm.table tE hf
            unfold linmemTermCollect
            rw [hf, hfL]
            dsimp only
            rw [hlog]
            have hallEq : ((List.range (1 <<< tL.logRows)).all fun r =>
                let wt := evalEmitExpr (evalEmitColAt (d := DE) (linkedPubOf pub w) w tE r) tm.multiplicity
                wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) =
              ((List.range (1 <<< tL.logRows)).all fun r =>
                let wt := evalEmitExpr (evalEmitColAt (d := DL) pub w tL r) tm.multiplicity
                wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) := by
              congr 1; funext r; simp only [henv r]
            rw [hallEq]
            split
            · congr 1
              have hfiltFn : (fun r =>
                  evalEmitExpr (evalEmitColAt (d := DE) (linkedPubOf pub w) w tE r) tm.multiplicity == Fp61.ofNat 1) =
                (fun r =>
                  evalEmitExpr (evalEmitColAt (d := DL) pub w tL r) tm.multiplicity == Fp61.ofNat 1) :=
                funext fun r => by simp only [henv r]
              rw [hfiltFn]
              apply List.map_congr_left; intro r _; simp only [henv r]
            · rfl
        unfold collectLinMemOp
        rw [htmEq, ih (fun t ht => htmTables t (List.mem_cons_of_mem _ ht))]
    unfold linmemBusSat at hsat ⊢
    rw [hcolOp "push", hcolOp "pop"]
    exact hsat
  · intro b hb; cases hb

/-! ## 4. Projection 3: `ifaceCheck` Binds `key.qx_l*`, `key.qy_l*`, `fin.e_l*` to `link.limb[0..96]` -/

private theorem dl_evalTermCoeff_none (pub w : TableAssignment) (tm : EmitEvalTerm)
    (hf : tm.factor = none) (n : Nat) :
    evalTermCoeff DL pub w tm n =
      if n < tm.shift then CommRingOps.zero
      else CommRingOps.mul (Fp61.ofNat tm.coeff) (evalPolyCoeff DL pub w tm.poly (n - tm.shift)) := by
  unfold evalTermCoeff
  by_cases hn : n < tm.shift
  · simp [hn]
  · simp only [hn, ite_false, hf]
    congr 1
    rw [Link.sumF_single 0 _ (by omega) (fun i _ hi => by
      simp only [evalFactorCoeff, ite_eq_right hi]; exact LawfulCommRing.zero_mul _)]
    simp only [evalFactorCoeff, ite_true, Nat.sub_zero]
    exact LawfulCommRing.one_mul _

private theorem dl_limb_poly_coeff (pub w : TableAssignment) (n : Nat) (hn : n < 96) :
    evalPolyCoeff DL pub w (Link.lpoly "lw" "e128" (.col "limb")) n = w "link" "limb" n := by
  rw [← link_evalPolyCoeff_eq pub w _ rfl n]
  rw [Link.coeff_limb 3 pub (linkWitOf w) Link.linkCols_three n hn]
  have hcol : (Link.linkTable 3).columns.find? (fun col => col.name == "limb") =
      some (.committed "limb") := rfl
  have hz : Link.zl 3 pub (linkWitOf w) "limb" n = ((w "link" "limb" n).val : Int) := by
    unfold Link.zl rowZ evalEmitColAt
    rw [hcol]
    rfl
  rw [hz, ← ofNat_eq_ofInt]
  exact Fp61.ext (Nat.mod_eq_of_lt (w "link" "limb" n).isLt)

private def ifaceNegLimb (tbl nm : String) (base i : Nat) : EmitEvalTerm :=
  { coeff := p61 - 1
    shift := base + i
    factor := none
    poly := { table := tbl, weight := "live", exponent := "z0", value := .col (limbCol nm i) } }

private theorem dl_key_find_live :
    p256EcdsaCfgASharedCommitted.keyTable.columns.find? (fun col => col.name == "live") =
      some (.preprocessedValues "live" [1, 0]) := rfl
private theorem dl_key_find_z0 :
    p256EcdsaCfgASharedCommitted.keyTable.columns.find? (fun col => col.name == "z0") =
      some (.preprocessedValues "z0" [0, 0]) := rfl
private theorem dl_fin_find_live :
    p256EcdsaCfgASharedCommitted.finTable.columns.find? (fun col => col.name == "live") =
      some (.preprocessedValues "live" [1, 0]) := rfl
private theorem dl_fin_find_z0 :
    p256EcdsaCfgASharedCommitted.finTable.columns.find? (fun col => col.name == "z0") =
      some (.preprocessedValues "z0" [0, 0]) := rfl

private theorem key_pub_ne_live_z0 :
    p256EcdsaCfgAShared.keyPubCols.all (fun s => (s != "live") && (s != "z0")) = true := by
  decide +kernel

private theorem fin_pub_ne_live_z0 :
    p256EcdsaCfgAShared.finPubCols.all (fun s => (s != "live") && (s != "z0")) = true := by
  decide +kernel

private theorem dl_key_find_pubCol (c : String) (hc : c ∈ p256EcdsaCfgAShared.keyPubCols) :
    p256EcdsaCfgASharedCommitted.keyTable.columns.find? (fun col => col.name == c) =
      some (.committed c) := by
  have hne := List.all_eq_true.mp key_pub_ne_live_z0 c hc
  simp only [Bool.and_eq_true, bne_iff_ne] at hne
  unfold ECfg.keyTable
  have h2 : p256EcdsaCfgASharedCommitted.committedInterface = true := rfl
  have hp : p256EcdsaCfgASharedCommitted.keyPubCols = p256EcdsaCfgAShared.keyPubCols := rfl
  simp only [h2, ite_true, hp, List.cons_append, List.nil_append, List.find?_cons, List.map_append]
  have hnl : ((EmitColumn.preprocessedValues "live" [1, 0]).name == c) = false :=
    beq_false_of_ne (fun h => hne.1 h.symm)
  have hnz : ((EmitColumn.preprocessedValues "z0" [0, 0]).name == c) = false :=
    beq_false_of_ne (fun h => hne.2 h.symm)
  rw [hnl, hnz]
  have hf : (p256EcdsaCfgAShared.keyPubCols.map EmitColumn.committed).find?
      (fun col => col.name == c) = some (.committed c) := by
    rw [find_col_map_comm, ite_eq_left hc]
  exact find?_append_of_some (find?_append_of_some (find?_append_of_some hf))

private theorem dl_fin_find_pubCol (c : String) (hc : c ∈ p256EcdsaCfgAShared.finPubCols) :
    p256EcdsaCfgASharedCommitted.finTable.columns.find? (fun col => col.name == c) =
      some (.committed c) := by
  have hne := List.all_eq_true.mp fin_pub_ne_live_z0 c hc
  simp only [Bool.and_eq_true, bne_iff_ne] at hne
  unfold ECfg.finTable
  have h2 : p256EcdsaCfgASharedCommitted.committedInterface = true := rfl
  have hp : p256EcdsaCfgASharedCommitted.finPubCols = p256EcdsaCfgAShared.finPubCols := rfl
  simp only [h2, ite_true, hp, List.cons_append, List.nil_append, List.find?_cons, List.map_append]
  have hnl : ((EmitColumn.preprocessedValues "live" [1, 0]).name == c) = false :=
    beq_false_of_ne (fun h => hne.1 h.symm)
  have hnz : ((EmitColumn.preprocessedValues "z0" [0, 0]).name == c) = false :=
    beq_false_of_ne (fun h => hne.2 h.symm)
  rw [hnl, hnz]
  have hf : (p256EcdsaCfgAShared.finPubCols.map EmitColumn.committed).find?
      (fun col => col.name == c) = some (.committed c) := by
    rw [find_col_map_comm, ite_eq_left hc]
  exact find?_append_of_some (find?_append_of_some hf)

private theorem negLimb_term_coeff (pub w : TableAssignment)
    (tbl nm : String) (base i n : Nat)
    (t : EmitTable) (ht : DL.tables.find? (fun x => x.name == tbl) = some t)
    (htName : t.name = tbl) (htLog : t.logRows = 1)
    (hlive : t.columns.find? (fun col => col.name == "live") = some (.preprocessedValues "live" [1, 0]))
    (hz0 : t.columns.find? (fun col => col.name == "z0") = some (.preprocessedValues "z0" [0, 0]))
    (hcol : t.columns.find? (fun col => col.name == limbCol nm i) = some (.committed (limbCol nm i))) :
    evalTermCoeff DL pub w (ifaceNegLimb tbl nm base i) n =
      if n = base + i then CommRingOps.neg (w tbl (limbCol nm i) 0) else CommRingOps.zero := by
  rw [dl_evalTermCoeff_none pub w _ rfl]
  simp only [ifaceNegLimb]
  have hneg1 : Fp61.ofNat (p61 - 1) = CommRingOps.neg (CommRingOps.one : Fp61) := by decide
  by_cases hlt : n < base + i
  · simp [hlt, show n ≠ base + i by omega]
  · simp only [hlt, ite_false]
    unfold evalPolyCoeff findTable
    rw [ht]
    dsimp only
    rw [htLog]
    have h12 : 1 <<< 1 = 2 := rfl
    rw [h12]
    have hexp : ∀ r, r < 2 →
        evalRowExp (d := DL) pub w t
          { table := tbl, weight := "live", exponent := "z0", value := .col (limbCol nm i) } r = 0 := by
      intro r hr
      unfold evalRowExp evalEmitColAt
      rw [hz0]
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
    by_cases heq : n = base + i
    · subst heq
      simp only [Nat.sub_self, ite_true]
      simp only [sumF, hexp 0 (by decide), hexp 1 (by decide), ite_true]
      have h0 : evalRowVal (d := DL) pub w t
          { table := tbl, weight := "live", exponent := "z0", value := .col (limbCol nm i) } 0 =
          w tbl (limbCol nm i) 0 := by
        unfold evalRowVal evalEmitExpr evalEmitColAt
        rw [hlive, hcol, htName]
        show CommRingOps.mul (CommRingOps.one : Fp61) (w tbl (limbCol nm i) 0) = _
        field_alg
      have h1 : evalRowVal (d := DL) pub w t
          { table := tbl, weight := "live", exponent := "z0", value := .col (limbCol nm i) } 1 =
          CommRingOps.zero := by
        unfold evalRowVal evalEmitExpr evalEmitColAt
        rw [hlive]
        show CommRingOps.mul (CommRingOps.zero : Fp61) _ = CommRingOps.zero
        field_alg
      rw [h0, h1, hneg1]
      field_alg
    · have hne0 : (0 : Nat) ≠ n - (base + i) := by omega
      simp only [heq, ite_false]
      simp only [sumF, hexp 0 (by decide), hexp 1 (by decide), hne0, ite_false]
      field_alg

private theorem foldr_add_zero {α : Type} (f : α → Fp61) : ∀ l : List α,
    (∀ x ∈ l, f x = CommRingOps.zero) →
    l.foldr (fun x acc => CommRingOps.add (f x) acc) CommRingOps.zero = CommRingOps.zero
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldr_cons]
    rw [h x List.mem_cons_self, foldr_add_zero f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    field_alg

private theorem foldr_add_append {α : Type} (f : α → Fp61) : ∀ (l1 l2 : List α),
    (l1 ++ l2).foldr (fun x acc => CommRingOps.add (f x) acc) CommRingOps.zero =
      CommRingOps.add
        (l1.foldr (fun x acc => CommRingOps.add (f x) acc) CommRingOps.zero)
        (l2.foldr (fun x acc => CommRingOps.add (f x) acc) CommRingOps.zero)
  | [], l2 => by simp only [List.nil_append, List.foldr_nil]; field_alg
  | x :: xs, l2 => by
    simp only [List.cons_append, List.foldr_cons]
    rw [foldr_add_append f xs l2]
    field_alg

private theorem foldr_range_single (f : Nat → Fp61) (i0 : Nat) : ∀ (N : Nat), i0 < N →
    (∀ i, i < N → i ≠ i0 → f i = CommRingOps.zero) →
    (List.range N).foldr (fun i acc => CommRingOps.add (f i) acc) CommRingOps.zero = f i0
  | 0, hi, _ => absurd hi (Nat.not_lt_zero _)
  | N + 1, hi, h => by
    rw [List.range_succ, foldr_add_append]
    simp only [List.foldr_cons, List.foldr_nil]
    by_cases hEq : i0 = N
    · subst hEq
      rw [foldr_add_zero f (List.range i0) (fun j hj => h j (by rw [List.mem_range] at hj; omega)
        (by rw [List.mem_range] at hj; omega))]
      field_alg
    · rw [foldr_range_single f i0 N (by omega) (fun j hj hne => h j (by omega) hne),
        h N (by omega) (fun e => hEq e.symm)]
      field_alg

private theorem foldr_map_eq {α β : Type} (g : α → β) (f : β → Fp61) : ∀ l : List α,
    (l.map g).foldr (fun b acc => CommRingOps.add (f b) acc) CommRingOps.zero =
      l.foldr (fun a acc => CommRingOps.add (f (g a)) acc) CommRingOps.zero
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, List.foldr_cons, foldr_map_eq g f xs]

private theorem iface_terms_eq :
    ifaceCheck.terms =
      { coeff := 1, shift := 0, factor := none, poly := Link.lpoly "lw" "e128" (.col "limb") } ::
      ((List.range 32).map (ifaceNegLimb "key" "qx" 0) ++
       (List.range 32).map (ifaceNegLimb "key" "qy" 32) ++
       (List.range 32).map (ifaceNegLimb "fin" "e" 64)) := rfl

/-- **Interface binding (`ifaceCheck`):** every byte limb of `key.qx`, `key.qy`, and `fin.e` on
    row `0` equals the corresponding committed byte in `link.limb[0..96]`. -/
theorem iface_limbs_eq (pub w : TableAssignment) (hs : SatEval DL pub w) :
    (∀ i, i < 32 → w "key" (limbCol "qx" i) 0 = w "link" "limb" i) ∧
    (∀ i, i < 32 → w "key" (limbCol "qy" i) 0 = w "link" "limb" (32 + i)) ∧
    (∀ i, i < 32 → w "fin" (limbCol "e" i) 0 = w "link" "limb" (64 + i)) := by
  have hiface : evalCheckSat DL pub w ifaceCheck :=
    hs.2 ifaceCheck (List.mem_cons_of_mem _ List.mem_cons_self)
  have hterms : ∀ n,
      evalCheckCoeff DL pub w ifaceCheck n =
        CommRingOps.add (evalTermCoeff DL pub w
          { coeff := 1, shift := 0, factor := none, poly := Link.lpoly "lw" "e128" (.col "limb") } n)
          (CommRingOps.add
            (CommRingOps.add
              ((List.range 32).foldr (fun i acc => CommRingOps.add (evalTermCoeff DL pub w (ifaceNegLimb "key" "qx" 0 i) n) acc) CommRingOps.zero)
              ((List.range 32).foldr (fun i acc => CommRingOps.add (evalTermCoeff DL pub w (ifaceNegLimb "key" "qy" 32 i) n) acc) CommRingOps.zero))
            ((List.range 32).foldr (fun i acc => CommRingOps.add (evalTermCoeff DL pub w (ifaceNegLimb "fin" "e" 64 i) n) acc) CommRingOps.zero)) := by
    intro n
    unfold evalCheckCoeff
    rw [iface_terms_eq, List.foldr_cons, foldr_add_append, foldr_add_append,
      foldr_map_eq, foldr_map_eq, foldr_map_eq]
  have hqxT : ∀ i n, i < 32 →
      evalTermCoeff DL pub w (ifaceNegLimb "key" "qx" 0 i) n =
        if n = i then CommRingOps.neg (w "key" (limbCol "qx" i) 0) else CommRingOps.zero := fun i n hi => by
    have hmem : limbCol "qx" i ∈ p256EcdsaCfgAShared.keyPubCols :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simpa [Nat.zero_add] using negLimb_term_coeff pub w "key" "qx" 0 i n
      p256EcdsaCfgASharedCommitted.keyTable find_dl_key rfl rfl dl_key_find_live dl_key_find_z0
      (dl_key_find_pubCol _ hmem)
  have hqyT : ∀ i n, i < 32 →
      evalTermCoeff DL pub w (ifaceNegLimb "key" "qy" 32 i) n =
        if n = 32 + i then CommRingOps.neg (w "key" (limbCol "qy" i) 0) else CommRingOps.zero := fun i n hi => by
    have hmem : limbCol "qy" i ∈ p256EcdsaCfgAShared.keyPubCols :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact negLimb_term_coeff pub w "key" "qy" 32 i n
      p256EcdsaCfgASharedCommitted.keyTable find_dl_key rfl rfl dl_key_find_live dl_key_find_z0
      (dl_key_find_pubCol _ hmem)
  have heT : ∀ i n, i < 32 →
      evalTermCoeff DL pub w (ifaceNegLimb "fin" "e" 64 i) n =
        if n = 64 + i then CommRingOps.neg (w "fin" (limbCol "e" i) 0) else CommRingOps.zero := fun i n hi => by
    have hmem : limbCol "e" i ∈ p256EcdsaCfgAShared.finPubCols :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact negLimb_term_coeff pub w "fin" "e" 64 i n
      p256EcdsaCfgASharedCommitted.finTable find_dl_fin rfl rfl dl_fin_find_live dl_fin_find_z0
      (dl_fin_find_pubCol _ hmem)
  have hhead : ∀ n, n < 96 →
      evalTermCoeff DL pub w
        { coeff := 1, shift := 0, factor := none, poly := Link.lpoly "lw" "e128" (.col "limb") } n =
        w "link" "limb" n := fun n hn => by
    rw [dl_evalTermCoeff_none pub w _ rfl]
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, dl_limb_poly_coeff pub w n hn]
    show CommRingOps.mul (CommRingOps.one : Fp61) (w "link" "limb" n) = _
    field_alg
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h := hiface i
    rw [hterms i, hhead i (by omega)] at h
    rw [foldr_range_single _ i 32 hi (fun j hj hne => by rw [hqxT j i hj, ite_eq_right (Ne.symm hne)]),
      hqxT i i hi, ite_eq_left rfl,
      foldr_add_zero _ (List.range 32) (fun j hj => by
        rw [List.mem_range] at hj; rw [hqyT j i hj, ite_eq_right (by omega)]),
      foldr_add_zero _ (List.range 32) (fun j hj => by
        rw [List.mem_range] at hj; rw [heT j i hj, ite_eq_right (by omega)])] at h
    have hsub : CommRingOps.sub (w "link" "limb" i) (w "key" (limbCol "qx" i) 0) = CommRingOps.zero := by
      rw [← h]; field_alg
    exact (LawfulCommRing.eq_of_sub_eq_zero hsub).symm
  · have h := hiface (32 + i)
    rw [hterms (32 + i), hhead (32 + i) (by omega)] at h
    rw [foldr_add_zero _ (List.range 32) (fun j hj => by
        rw [List.mem_range] at hj; rw [hqxT j (32 + i) hj, ite_eq_right (by omega)]),
      foldr_range_single _ i 32 hi (fun j hj hne => by rw [hqyT j (32 + i) hj, ite_eq_right (by omega)]),
      hqyT i (32 + i) hi, ite_eq_left rfl,
      foldr_add_zero _ (List.range 32) (fun j hj => by
        rw [List.mem_range] at hj; rw [heT j (32 + i) hj, ite_eq_right (by omega)])] at h
    have hsub : CommRingOps.sub (w "link" "limb" (32 + i)) (w "key" (limbCol "qy" i) 0) = CommRingOps.zero := by
      rw [← h]; field_alg
    exact (LawfulCommRing.eq_of_sub_eq_zero hsub).symm
  · have h := hiface (64 + i)
    rw [hterms (64 + i), hhead (64 + i) (by omega)] at h
    rw [foldr_add_zero _ (List.range 32) (fun j hj => by
        rw [List.mem_range] at hj; rw [hqxT j (64 + i) hj, ite_eq_right (by omega)]),
      foldr_add_zero _ (List.range 32) (fun j hj => by
        rw [List.mem_range] at hj; rw [hqyT j (64 + i) hj, ite_eq_right (by omega)]),
      foldr_range_single _ i 32 hi (fun j hj hne => by rw [heT j (64 + i) hj, ite_eq_right (by omega)]),
      heT i (64 + i) hi, ite_eq_left rfl] at h
    have hsub : CommRingOps.sub (w "link" "limb" (64 + i)) (w "fin" (limbCol "e" i) 0) = CommRingOps.zero := by
      rw [← h]; field_alg
    exact (LawfulCommRing.eq_of_sub_eq_zero hsub).symm

/-! ## 5. Apex Composed Soundness Theorem for `p256_ecdsa_a_linked` -/

/-- **End-to-end soundness of the deployed `p256_ecdsa_a_linked` descriptor (`commit 3752663`).**
    For ANY witness `w` satisfying `SatEval p256EcdsaDescriptorALinked pub w` whose Phase-2 public
    columns hold the 3-repetition `GF(2^128)` MAC challenges `A` and revealed MACs `M`:
    1. The committed interface values `(linkedQx w, linkedQy w, linkedE w)` are valid 256-bit
       unsigned integers (`< 2^256`) matching the exact six 128-bit `Link.limbBlock` halves.
    2. The extracted signature `(sigR, sigS)` passes FIPS 186-5 P-256 ECDSA verification
       (`ecdsaP256Verify (linkedQx w, linkedQy w) (linkedE w) sigR sigS = true`).
    3. Every revealed MAC `M r` (`r < 3`) equals `Link.mac (A r) (Link.limbBlock w) (Link.maskOf w r)`
       on the **same** `(linkedQx w, linkedQy w, linkedE w)` interface bits, with bit-valued masks. -/
theorem p256EcdsaALinked_sound (pub w : TableAssignment)
    (hs : SatEval p256EcdsaDescriptorALinked pub w)
    (A : Nat → Nat → Nat) (M : Nat → Nat)
    (hA : ∀ r, r < 3 → ∀ j, j < 6 → A r j < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" (Link.aCol r) (128 * j + i) = Fp61.ofNat ((A r j).testBit i).toNat)
    (hM : ∀ r, r < 3 → M r < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" "m" (128 * r + i) = Fp61.ofNat ((M r).testBit i).toNat) :
    linkedQx w < 2 ^ 256 ∧
    linkedQy w < 2 ^ 256 ∧
    linkedE w < 2 ^ 256 ∧
    ecdsaP256Verify (linkedQx w, linkedQy w) (linkedE w)
      (p256EcdsaCfgAShared.sigR (linkedPubOf pub w) w)
      (p256EcdsaCfgAShared.sigS (linkedPubOf pub w) w) = true ∧
    (∀ r, r < 3 → ∀ i, i < 128 → (w "link" "b" (128 * r + i)).val ≤ 1) ∧
    (∀ r, r < 3 → M r = Link.mac (A r) (Link.limbBlock w) (Link.maskOf w r)) ∧
    Link.limbBlock w 0 + 2 ^ 128 * Link.limbBlock w 1 = linkedQx w ∧
    Link.limbBlock w 2 + 2 ^ 128 * Link.limbBlock w 3 = linkedQy w ∧
    Link.limbBlock w 4 + 2 ^ 128 * Link.limbBlock w 5 = linkedE w := by
  have hLinkSat := linkSatEval_of_linked pub w hs
  obtain ⟨hbBit, hLimbLt, hMac⟩ := Link.link_sound_r3 pub (linkWitOf w) hLinkSat A M hA hM
  have hbBit' : ∀ r, r < 3 → ∀ i, i < 128 → (w "link" "b" (128 * r + i)).val ≤ 1 := hbBit
  have hLimbLt' : ∀ l, l < 96 → (w "link" "limb" l).val < 256 := hLimbLt
  have hMac' : ∀ r, r < 3 → M r = Link.mac (A r) (Link.limbBlock w) (Link.maskOf w r) := hMac
  have h256 : (256 : Nat) ^ 32 = 2 ^ 256 := by decide
  have hqxLt : linkedQx w < 2 ^ 256 := h256 ▸ bytesVal_lt 32 _ (fun i hi => hLimbLt' i (by omega))
  have hqyLt : linkedQy w < 2 ^ 256 := h256 ▸ bytesVal_lt 32 _ (fun i hi => hLimbLt' (32 + i) (by omega))
  have heLt : linkedE w < 2 ^ 256 := h256 ▸ bytesVal_lt 32 _ (fun i hi => hLimbLt' (64 + i) (by omega))
  obtain ⟨hQxEq, hQyEq, hEEq⟩ := iface_limbs_eq pub w hs
  have mkPubNum : ∀ (tbl nm : String) (base : Nat),
      (∀ i, i < 32 → linkedPubOf pub w tbl (limbCol nm i) 0 = w "link" "limb" (base + i)) →
      (∀ i, i < 32 → (w "link" "limb" (base + i)).val < 256) →
      PubNum (linkedPubOf pub w) tbl nm 256 32 0
        (Link.bytesVal 32 fun i => (w "link" "limb" (base + i)).val) := by
    intro tbl nm base hEq hLt
    unfold PubNum limbCols
    rw [digits_bytesVal 32 _ hLt, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi32 := List.mem_range.mp hi
    simp only [Function.comp_def]
    rw [hEq i hi32]
    exact Fp61.ext (Nat.mod_eq_of_lt (w "link" "limb" (base + i)).isLt).symm
  have hpQx : PubNum (linkedPubOf pub w) "key" "qx" 256 32 0 (linkedQx w) :=
    mkPubNum "key" "qx" 0 (fun i hi => by
      have hmem : limbCol "qx" i ∈ p256EcdsaCfgAShared.keyPubCols :=
        List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      unfold linkedPubOf
      rw [ite_eq_left (by simp [hmem]), Nat.zero_add]
      exact hQxEq i hi) (fun i hi => by rw [Nat.zero_add]; exact hLimbLt' i (by omega))
  have hpQy : PubNum (linkedPubOf pub w) "key" "qy" 256 32 0 (linkedQy w) :=
    mkPubNum "key" "qy" 32 (fun i hi => by
      have hmem : limbCol "qy" i ∈ p256EcdsaCfgAShared.keyPubCols :=
        List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      unfold linkedPubOf
      rw [ite_eq_left (by simp [hmem])]
      exact hQyEq i hi) (fun i hi => hLimbLt' (32 + i) (by omega))
  have hpE : PubNum (linkedPubOf pub w) "fin" "e" 256 32 0 (linkedE w) :=
    mkPubNum "fin" "e" 64 (fun i hi => by
      have hmem : limbCol "e" i ∈ p256EcdsaCfgAShared.finPubCols :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      unfold linkedPubOf
      rw [ite_eq_left (by simp [hmem])]
      exact hEEq i hi) (fun i hi => hLimbLt' (64 + i) (by omega))
  have hEcdsaSat := ecdsaSat_of_linked pub w hs
  have hVer := p256EcdsaAShared_sound (linkedPubOf pub w) w hEcdsaSat
    (linkedQx w) (linkedQy w) (linkedE w) hqxLt hqyLt heLt ⟨hpQx, hpQy⟩ hpE
  exact ⟨hqxLt, hqyLt, heLt, hVer, hbBit', hMac',
    limbBlock_split w 0, limbBlock_split w 1, limbBlock_split w 2⟩

/-! ## 6. Compile-Time IACR Axiom & Vacuity Audit -/

/--
info: [IACR-AUDIT PASS] Dsig.Emit.P256.linkSatEval_of_linked | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.SatEval]
[IACR-AUDIT PASS] Dsig.Emit.P256.ecdsaSat_of_linked | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.SatEval]
[IACR-AUDIT PASS] Dsig.Emit.P256.iface_limbs_eq | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.SatEval]
[IACR-AUDIT PASS] Dsig.Emit.P256.p256EcdsaALinked_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Emit.P256.Link.aCol, Dsig.Ir.SatEval, param:A, param:M, param:pub]
-/
#guard_msgs in
#audit_iacr_theorems [
  linkSatEval_of_linked,
  ecdsaSat_of_linked,
  iface_limbs_eq,
  p256EcdsaALinked_sound
]

end Dsig.Emit.P256
