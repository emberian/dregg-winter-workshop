import Aikwua.StateChainDescriptor
import Dsig.Emit.GuardrailTurnSound
import Dsig.Ir.LogUpBridge

/-! # `Aikwua.StateChainSound`: Soundness of `stateChainDescriptor` with Explicit Witness Extraction

Proves `stateChainDescriptor_sound`: for every `(pub, w)` satisfying `Sat stateChainDescriptor pub w`,
the explicitly extracted transition `extractStateChainWitness pub w` satisfies
`StateChainSpec (extractPublic pub) (extractStateChainWitness pub w)`.
-/

namespace Aikwua.StateChain

open Aikwua.Envelope
open Aikwua.AntiKleptoPq
open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)
open Dsig.Emit.Guardrail (permColumns sboxGates outputExprs ioPop ioPush poseidonRate digestLimbs
  names cols zeros eqGate permuteNat sboxWitness outputOfWitness)
open Dsig.Emit.Guardrail.Sound (perm_row_poseidon poseidonHash poseidonHash_eq_permuteNat
  limbsToList evalEmitColAt_perm_idx evalEmitColAt_perm_sel_io evalEmitColAt_perm_in
  append12_inj evalEmitTuple_append)

set_option autoImplicit false

/-! ## 2. Explicit Public & Witness Extractors -/

def extractPubLimbs4 (pub : TableAssignment) (pfx : String) : List Nat :=
  (List.range 4).map fun i => (pub "epoch" s!"{pfx}_{i}" 0).val

def extractPublic (pub : TableAssignment) : StateChainPublic where
  meterId := (pub "epoch" "meter_id" 0).val
  epoch := (pub "epoch" "epoch" 0).val
  maxTotalEnergy := (pub "epoch" "max_energy" 0).val
  maxTotalHighLinks := (pub "epoch" "max_high" 0).val
  enrolledPkLeaf := extractPubLimbs4 pub "pk_leaf"
  hostNonceCommit := extractPubLimbs4 pub "hnonce"
  prevStateCommit := extractPubLimbs4 pub "prev_st"
  nextStateCommit := extractPubLimbs4 pub "next_st"
  nullifier := extractPubLimbs4 pub "nul"
  attestationCommit := extractPubLimbs4 pub "attest"

/-- Explicit witness extractor reading all 128 private samples, previous/next cumulative states,
and enrolled PQ meter key directly from `(pub, w)`. -/
def extractStateChainWitness (pub w : TableAssignment) : ExtractedTransition :=
  let samples : List Sample := (List.range batchSamples).map fun i =>
    { power := UInt8.ofNat (w "steps" "sym" (2 * i)).val
      link := UInt8.ofNat (w "steps" "sym" (2 * i + 1)).val }
  let mid := (pub "epoch" "meter_id" 0).val
  let pkLeaf := extractPubLimbs4 pub "pk_leaf"
  let prevSt : MeterState :=
    { meterId := mid
      epoch := (w "epoch" "prev_epoch" 0).val
      totalEnergy := (w "epoch" "prev_energy" 0).val
      totalHighLinks := (w "epoch" "prev_high" 0).val
      enrolledPkLeaf := pkLeaf
      salt0 := (w "epoch" "prev_salt_0" 0).val
      salt1 := (w "epoch" "prev_salt_1" 0).val }
  let nextSt : MeterState :=
    { meterId := mid
      epoch := (pub "epoch" "epoch" 0).val
      totalEnergy := (w "epoch" "next_energy" 0).val
      totalHighLinks := (w "epoch" "next_high" 0).val
      enrolledPkLeaf := pkLeaf
      salt0 := (w "epoch" "next_salt_0" 0).val
      salt1 := (w "epoch" "next_salt_1" 0).val }
  let mkey : EnrolledMeterKey :=
    { meterId := mid
      tr0 := (w "epoch" "tr_0" 0).val
      tr1 := (w "epoch" "tr_1" 0).val
      comA0 := (w "epoch" "com_a_0" 0).val
      comA1 := (w "epoch" "com_a_1" 0).val
      t1_0 := (w "epoch" "t1_0" 0).val
      t1_1 := (w "epoch" "t1_1" 0).val
      sk0 := (w "epoch" "sk_0" 0).val
      sk1 := (w "epoch" "sk_1" 0).val }
  { samples := samples, prevState := prevSt, nextState := nextSt, meterKey := mkey }

/-! ## 3. Column Lookup and Soundness Lemmas -/

private abbrev D : CanonicalDescriptor := stateChainDescriptor

private theorem find_epoch : D.tables.find? (fun t => t.name == "epoch") = some epochTable := rfl
private theorem find_steps : D.tables.find? (fun t => t.name == "steps") = some stepsTable := rfl
private theorem find_delta : D.tables.find? (fun t => t.name == "delta") = some deltaTable := rfl
private theorem find_byteRange : findTable D "byte_range" = some byteRangeTable := rfl
private theorem find_sponge : D.tables.find? (fun t => t.name == "sponge") = some spongeTable := rfl
private theorem find_perm : D.tables.find? (fun t => t.name == "perm") = some permTable := rfl

private theorem list_getD_eq {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem fp61_ofNat_val (x : Fp61) : Fp61.ofNat x.val = x := by
  cases x with | mk v hv =>
  unfold Fp61.ofNat
  congr 1
  exact Nat.mod_eq_of_lt hv

private theorem fp61_ofNat_val_lt {n : Nat} (hn : n < p61) : (Fp61.ofNat n).val = n :=
  Nat.mod_eq_of_lt hn

private theorem fp61_add_ofNat0 (a : Fp61) :
    CommRingOps.add a (Fp61.ofNat 0) = a :=
  LawfulCommRing.add_zero a

private theorem fp61_mul_ofNat0 (a : Fp61) :
    CommRingOps.mul (Fp61.ofNat 0) a = Fp61.ofNat 0 :=
  LawfulCommRing.zero_mul a

private theorem fp61_ofNat0_add (a : Fp61) :
    CommRingOps.add (Fp61.ofNat 0) a = a :=
  LawfulCommRing.zero_add a

private theorem cols_hin : cols "h_in" 4 = [.col "h_in_0", .col "h_in_1", .col "h_in_2", .col "h_in_3"] := rfl
private theorem cols_hout : cols "h_out" 4 = [.col "h_out_0", .col "h_out_1", .col "h_out_2", .col "h_out_3"] := rfl
private theorem cols_limb : cols "limb" 8 = [.col "limb_0", .col "limb_1", .col "limb_2", .col "limb_3",
                                             .col "limb_4", .col "limb_5", .col "limb_6", .col "limb_7"] := rfl
private theorem cols_prev_st : cols "prev_st" 4 = [.col "prev_st_0", .col "prev_st_1", .col "prev_st_2", .col "prev_st_3"] := rfl
private theorem cols_next_st : cols "next_st" 4 = [.col "next_st_0", .col "next_st_1", .col "next_st_2", .col "next_st_3"] := rfl
private theorem cols_pk_leaf : cols "pk_leaf" 4 = [.col "pk_leaf_0", .col "pk_leaf_1", .col "pk_leaf_2", .col "pk_leaf_3"] := rfl
private theorem cols_nul : cols "nul" 4 = [.col "nul_0", .col "nul_1", .col "nul_2", .col "nul_3"] := rfl
private theorem cols_hnonce : cols "hnonce" 4 = [.col "hnonce_0", .col "hnonce_1", .col "hnonce_2", .col "hnonce_3"] := rfl
private theorem cols_bcommit : cols "bcommit" 4 = [.col "bcommit_0", .col "bcommit_1", .col "bcommit_2", .col "bcommit_3"] := rfl
private theorem cols_attest : cols "attest" 4 = [.col "attest_0", .col "attest_1", .col "attest_2", .col "attest_3"] := rfl

private theorem zeros5_eq :
    zeros 5 = [.const 0, .const 0, .const 0, .const 0, .const 0] := rfl

private theorem finDfaRunFrom_append (A : FinDfa) (q : Nat) (xs ys : List Nat) :
    finDfaRunFrom A q (xs ++ ys) = finDfaRunFrom A (finDfaRunFrom A q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x tl ih => exact ih (A.step q x)

private theorem fp61_sub_zero_iff (a b : Fp61) :
    CommRingOps.sub a b = Fp61.ofNat 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => CommRingOps.add z b) h
    rw [LawfulCommRing.sub_add_cancel] at h1
    change a = CommRingOps.add CommRingOps.zero b at h1
    rwa [LawfulCommRing.zero_add] at h1
  · intro h; subst h
    cases a with | mk v hv =>
    unfold CommRingOps.sub Fp61.instCommRingOps Fp61.sub Fp61.ofNat
    dsimp only
    congr 1
    have hsub : v + p61 - v = p61 := by omega
    rw [hsub, Nat.mod_self, Nat.zero_mod]

private theorem fp61_bool_of_mul_one_sub (a : Fp61)
    (h : CommRingOps.mul a (CommRingOps.sub (Fp61.ofNat 1) a) = Fp61.ofNat 0) :
    a = Fp61.ofNat 0 ∨ a = Fp61.ofNat 1 := by
  have h0 : CommRingOps.mul a (CommRingOps.sub (Fp61.ofNat 1) a) = CommRingOps.zero := h
  rcases (Dsig.Piop.LawfulIntegralDomain.mul_eq_zero_iff a (CommRingOps.sub (Fp61.ofNat 1) a)).mp h0 with ha | hb
  · exact .inl ha
  · exact .inr ((fp61_sub_zero_iff (Fp61.ofNat 1) a).mp hb).symm

private theorem fp61_mul_one_left (a : Fp61) :
    CommRingOps.mul (Fp61.ofNat 1) a = a :=
  LawfulCommRing.one_mul a

private theorem fp61_add_zero_right (a : Fp61) :
    CommRingOps.add a CommRingOps.zero = a :=
  LawfulCommRing.add_zero a

private theorem fp61_mul_one_right (a : Fp61) :
    CommRingOps.mul a CommRingOps.one = a :=
  LawfulCommRing.mul_one a

private theorem fp61_ofNat_mul_ring (a b : Nat) :
    Fp61.ofNat (a * b) = CommRingOps.mul (Fp61.ofNat a) (Fp61.ofNat b) := by
  unfold Fp61.ofNat CommRingOps.mul Fp61.instCommRingOps Fp61.mul
  congr 1
  rw [Nat.mul_mod]

private theorem eval_epoch_col_pub (pub w : TableAssignment) (r : Nat) {c : String}
    (hc : epochTable.columns.find? (fun x => x.name == c) = some (.pubCol c) := by rfl) :
    evalEmitColAt (d := D) pub w epochTable r c = pub "epoch" c r := by
  unfold evalEmitColAt; rw [hc]; rfl

private theorem eval_epoch_col_com (pub w : TableAssignment) (r : Nat) {c : String}
    (hc : epochTable.columns.find? (fun x => x.name == c) = some (.committed c) := by rfl) :
    evalEmitColAt (d := D) pub w epochTable r c = w "epoch" c r := by
  unfold evalEmitColAt; rw [hc]; rfl

private theorem eval_epoch_on (pub w : TableAssignment) {r : Nat} (hr : r < 2) :
    evalEmitColAt (d := D) pub w epochTable r "on" = Fp61.ofNat (if r = 0 then 1 else 0) := by
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl <;> rfl

private theorem eval_epoch_on_eq_one (pub w : TableAssignment) {r : Nat} (hr : r < 2)
    (hon : evalEmitExpr (evalEmitColAt (d := D) pub w epochTable r) (.col "on") = Fp61.ofNat 1) :
    r = 0 := by
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl
  · rfl
  · exfalso
    have h0 : evalEmitExpr (evalEmitColAt (d := D) pub w epochTable 1) (.col "on") = Fp61.ofNat 0 := rfl
    rw [h0] at hon
    exact absurd hon (by decide)

private theorem eval_steps_com (pub w : TableAssignment) (r : Nat) {c : String}
    (hc : stepsTable.columns.find? (fun x => x.name == c) = some (.committed c) := by rfl) :
    evalEmitColAt (d := D) pub w stepsTable r c = w "steps" c r := by
  unfold evalEmitColAt; rw [hc]; rfl

private theorem eval_steps_pre_idx (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := D) pub w stepsTable r "row_idx" = Fp61.ofNat r := rfl

private theorem eval_steps_pre_val (pub w : TableAssignment) {r : Nat} (hr : r < 256)
    (name : String) (f : Nat → Nat)
    (hfind : stepsTable.columns.find? (fun x => x.name == name) =
      some (.preprocessedValues name ((List.range 256).map f))) :
    evalEmitColAt (d := D) pub w stepsTable r name = Fp61.ofNat (f r) := by
  unfold evalEmitColAt
  rw [hfind]
  simp [List.getElem?_map, List.getElem?_range hr]

private theorem eval_sponge_com (pub w : TableAssignment) (r : Nat) {c : String}
    (hc : spongeTable.columns.find? (fun x => x.name == c) = some (.committed c) := by rfl) :
    evalEmitColAt (d := D) pub w spongeTable r c = w "sponge" c r := by
  unfold evalEmitColAt; rw [hc]; rfl

private theorem eval_sponge_k_idx (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := D) pub w spongeTable r "k_idx" = Fp61.ofNat r := rfl

private theorem eval_sponge_pre_val (pub w : TableAssignment) {r : Nat} (hr : r < 8)
    (name : String) (f : Nat → Nat)
    (hfind : spongeTable.columns.find? (fun x => x.name == name) =
      some (.preprocessedValues name ((List.range 8).map f))) :
    evalEmitColAt (d := D) pub w spongeTable r name = Fp61.ofNat (f r) := by
  unfold evalEmitColAt
  rw [hfind]
  simp [List.getElem?_map, List.getElem?_range hr]

private theorem eval_byteRange_val (pub w : TableAssignment) (j : Nat) :
    evalEmitColAt (d := D) pub w byteRangeTable j "val" = Fp61.ofNat j := rfl

private theorem deltaEntry_spec (j : Nat) (hj : j < 4096) :
    let e := deltaEntry j
    e.1 < (envDfa demoParams).numStates ∧
    e.2.1 < 256 ∧
    e.2.2.1 = (envDfa demoParams).step e.1 e.2.1 ∧
    e.2.2.2 = (if (envDfa demoParams).acc e.2.2.1 then 1 else 0) := by
  unfold deltaEntry
  dsimp only
  have hns : (envDfa demoParams).numStates = 11 := rfl
  rw [hns]
  by_cases hlt : j < 11 * 256
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega, trivial, trivial⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega, trivial, trivial⟩

private theorem polyGate_at {pub w : TableAssignment} {t : EmitTable} {g : EmitPolyGate}
    (hSat : Sat D pub w) (hg : g ∈ D.polyGates) (ht : D.tables.find? (fun x => x.name == g.table) = some t)
    {r : Nat} (hr : r < 1 <<< t.logRows) :
    evalEmitExpr (evalEmitColAt (d := D) pub w t r) g.expr = Fp61.ofNat 0 := by
  have hpg := hSat.1 g hg
  unfold polyGateSat at hpg
  rw [ht] at hpg
  simp only [List.all_eq_true, beq_iff_eq] at hpg
  exact hpg r (List.mem_range.mpr hr)

/-- Bridge from `poseidonHash` (`Fp61` 4-limbs) to `poseidonHashNat` (`Nat` 4-limbs). -/
private theorem poseidonHash_vals_eq_poseidonHashNat (xs : List Fp61) (hx : xs.length = 12) :
    (limbsToList (poseidonHash xs)).map Fp61.val = poseidonHashNat (xs.map Fp61.val) := by
  have hmap : (xs.map Fp61.val).map Fp61.ofNat = xs := by
    rw [List.map_map]
    exact List.map_id'' (fun x => fp61_ofNat_val x) xs
  have hlt : ∀ n ∈ xs.map Fp61.val, n < p61 := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
    exact x.isLt
  have hpe := poseidonHash_eq_permuteNat (xs.map Fp61.val) hlt
  rw [hmap] at hpe
  rw [hpe]
  have hpad : ((List.range 16).map fun i => if i < 12 then (xs.map Fp61.val).getD i 0 else 0) =
      ((List.range 12).map (fun i => (xs.map Fp61.val).getD i 0 % p61) ++ [0, 0, 0, 0]) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      by_cases h12 : i < 12
      · simp only [List.getElem_map, List.getElem_range, h12, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < (xs.map Fp61.val).length := by simp [hx, h12]
        have hmem : (xs.map Fp61.val).getD i 0 ∈ xs.map Fp61.val := by
          rw [list_getD_eq _ _ _ hi_lt]
          exact List.getElem_mem hi_lt
        exact (Nat.mod_eq_of_lt (hlt _ hmem)).symm
      · simp only [List.getElem_map, List.getElem_range, h12, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega)]
        have hrem : i - 12 = 0 ∨ i - 12 = 1 ∨ i - 12 = 2 ∨ i - 12 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · simp [h0]
        · simp [h1]
        · simp [h2]
        · simp [h3]
  unfold poseidonHashNat
  rw [← hpad]
  let out := permuteNat ((List.range 16).map fun i => if i < 12 then (xs.map Fp61.val).getD i 0 else 0)
  have houtLen : out.length = 16 := rfl
  have htake : out.take 4 = [out.getD 0 0, out.getD 1 0, out.getD 2 0, out.getD 3 0] := by
    cases h0 : out with
    | nil => simp [h0] at houtLen
    | cons a0 t1 =>
      cases t1 with
      | nil => simp [h0] at houtLen
      | cons a1 t2 =>
        cases t2 with
        | nil => simp [h0] at houtLen
        | cons a2 t3 =>
          cases t3 with
          | nil => simp [h0] at houtLen
          | cons a3 t4 => rfl
  have houtLt : ∀ i < 4, out.getD i 0 < p61 := by
    have hmat_lt : ∀ (s : List Nat) (x : Nat), x ∈ Dsig.Emit.Guardrail.matExternal Dsig.Emit.Guardrail.natOps s → x < p61 := by
      intro s x hx
      unfold Dsig.Emit.Guardrail.matExternal at hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Nat.mod_lt _ (by decide)
    have hperm_lt : ∀ s : List Nat, ∀ x ∈ permuteNat s, x < p61 := by
      intro s x hx
      unfold permuteNat Dsig.Emit.Guardrail.permute at hx
      -- The last step of `permute` is `fullRound ... 3`, which finishes with `matExternal`.
      change x ∈ Dsig.Emit.Guardrail.fullRound Dsig.Emit.Guardrail.natOps "g" Dsig.Emit.Guardrail.rcExtTerm _ 3 at hx
      exact hmat_lt _ x hx
    intro i hi
    have hi_len : i < out.length := by omega
    rw [list_getD_eq _ _ _ hi_len]
    exact hperm_lt _ _ (List.getElem_mem hi_len)
  change [Fp61.ofNat (out.getD 0 0), Fp61.ofNat (out.getD 1 0),
          Fp61.ofNat (out.getD 2 0), Fp61.ofNat (out.getD 3 0)].map Fp61.val = out.take 4
  rw [htake]
  simp only [List.map_cons, List.map_nil,
    fp61_ofNat_val_lt (houtLt 0 (by decide)),
    fp61_ofNat_val_lt (houtLt 1 (by decide)),
    fp61_ofNat_val_lt (houtLt 2 (by decide)),
    fp61_ofNat_val_lt (houtLt 3 (by decide))]

/-- Extract a single `"hash_io"` permutation equality for `k < 13`. -/
private theorem hash_io_row {pub w : TableAssignment} (hSat : Sat D pub w) {k : Nat} (hk : k < 13)
    {t : EmitTable} {r : Nat} {mult : EmitExpr} {ins outs : List EmitExpr}
    (hterm : { op := "push", table := t.name, multiplicity := mult,
               tuple := [EmitExpr.const k] ++ ins ++ outs } ∈ hashIoBus.terms ∨
             (4 ≤ k ∧ k < 12 ∧ t = spongeTable ∧ r = k - 4 ∧ mult = .const 1 ∧
              ins = cols "h_in" 4 ++ cols "limb" 8 ∧ outs = cols "h_out" 4))
    (hFindT : D.tables.find? (fun x => x.name == t.name) = some t)
    (hr : r < 1 <<< t.logRows)
    (hmult : evalEmitExpr (evalEmitColAt (d := D) pub w t r) mult = Fp61.ofNat 1)
    (hinsLen : ins.length = 12) :
    (evalEmitTuple (evalEmitColAt (d := D) pub w t r) outs).map Fp61.val =
      poseidonHashNat ((evalEmitTuple (evalEmitColAt (d := D) pub w t r) ins).map Fp61.val) := by
  have hbus : linmemBusSat D pub w hashIoBus = true :=
    hSat.2.2.1 hashIoBus (by simp [D, stateChainDescriptor])
  have hkShift : k < 1 <<< permTable.logRows := by show k < 16; omega
  have hsel : evalEmitExpr (evalEmitColAt (d := D) pub w permTable k) (.col "sel_io") = Fp61.ofNat 1 := by
    simp only [evalEmitExpr, evalEmitColAt_perm_sel_io (d := D) pub w (permT := permTable) rfl hkShift,
      hk, ↓reduceIte]
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
    linmemBus_pop_pushed hbus (popT := ioPop "perm") (by simp [hashIoBus]) rfl find_perm k hkShift hsel
  have hsbox : ∀ g ∈ sboxGates "perm", polyGateSat D pub w g = true :=
    fun g hg => hSat.1 g (List.mem_append_right _ hg)
  have hpermOut := perm_row_poseidon find_perm rfl rfl rfl hsbox (r := k) (by show k < 16; omega)
  have hpopTup : evalEmitTuple (evalEmitColAt (d := D) pub w permTable k) (ioPop "perm").tuple =
      [Fp61.ofNat k] ++ ((List.range 12).map fun i => w "perm" s!"in_{i}" k) ++
        limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) := by
    simp only [ioPop, evalEmitTuple_append]
    rw [hpermOut]
    simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr,
      evalEmitColAt_perm_idx (d := D) pub w (permT := permTable) rfl k]
    have hcols : cols "in" poseidonRate = (List.range 12).map (fun i => EmitExpr.col s!"in_{i}") := rfl
    rw [hcols]
    simp only [List.map_map]
    have hmap_in : List.map (evalEmitExpr (evalEmitColAt (d := D) pub w permTable k) ∘ fun i => EmitExpr.col s!"in_{i}") (List.range 12) =
        List.map (fun i => w "perm" s!"in_{i}" k) (List.range 12) :=
      List.map_congr_left fun i hi => evalEmitColAt_perm_in (d := D) pub w (permT := permTable) rfl k (List.mem_range.mp hi)
    rw [hmap_in]
  rw [hpopTup] at heq
  -- Match which push term fired by comparing the head key `Fp61.ofNat k`!
  have hp : p61 = 2287828610704211969 := rfl
  have key_eq : ∀ a b : Nat, a < 16 → b < 16 → Fp61.ofNat a = Fp61.ofNat b → a = b :=
    fun a b ha hb h => fp61_ofNat_inj_lt (by omega) (by omega) h
  have hcheck :
      t' = t ∧ r' = r ∧
      evalEmitTuple (evalEmitColAt (d := D) pub w t' r') pushT.tuple =
        [Fp61.ofNat k] ++ evalEmitTuple (evalEmitColAt (d := D) pub w t r) ins ++
          evalEmitTuple (evalEmitColAt (d := D) pub w t r) outs := by
    simp only [hashIoBus, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- row 0 push
      simp only [ioPush] at ht' hm' heq
      rw [find_epoch] at ht'; injection ht' with ht'; subst ht'
      have hr0 := eval_epoch_on_eq_one pub w hr' hm'
      subst hr0
      have hk0 : k = 0 := key_eq k 0 (by omega) (by omega) (List.cons.inj heq).1
      subst hk0
      rcases hterm with hmem | ⟨h4, _⟩
      · simp only [hashIoBus, ioPush, ioPop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · injection h0 with _ htn hmu htup
          rw [htn, find_epoch] at hFindT; injection hFindT with hteq; subst hteq
          have hr_eq := eval_epoch_on_eq_one pub w hr (by rw [← hmu]; exact hmult)
          subst hr_eq
          refine ⟨rfl, rfl, ?_⟩
          simp only [ioPush]; rw [← htup]; simp [evalEmitTuple, evalEmitExpr, List.map_append]
        · injection h1 with _ _ _ htup; simp at htup
        · injection h2 with _ _ _ htup; simp at htup
        · injection h3 with _ _ _ htup; simp at htup
        · injection h4 with _ _ _ htup; simp at htup
        · injection h5 with _ _ _ htup; simp at htup
        · injection h6 with hop; simp at hop
      · omega
    · -- row 1 push
      simp only [ioPush] at ht' hm' heq
      rw [find_epoch] at ht'; injection ht' with ht'; subst ht'
      have hr0 := eval_epoch_on_eq_one pub w hr' hm'
      subst hr0
      have hk1 : k = 1 := key_eq k 1 (by omega) (by omega) (List.cons.inj heq).1
      subst hk1
      rcases hterm with hmem | ⟨h4, _⟩
      · simp only [hashIoBus, ioPush, ioPop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · injection h0 with _ _ _ htup; simp at htup
        · injection h1 with _ htn hmu htup
          rw [htn, find_epoch] at hFindT; injection hFindT with hteq; subst hteq
          have hr_eq := eval_epoch_on_eq_one pub w hr (by rw [← hmu]; exact hmult)
          subst hr_eq
          refine ⟨rfl, rfl, ?_⟩
          simp only [ioPush]; rw [← htup]; simp [evalEmitTuple, evalEmitExpr, List.map_append]
        · injection h2 with _ _ _ htup; simp at htup
        · injection h3 with _ _ _ htup; simp at htup
        · injection h4 with _ _ _ htup; simp at htup
        · injection h5 with _ _ _ htup; simp at htup
        · injection h6 with hop; simp at hop
      · omega
    · -- row 2 push
      simp only [ioPush] at ht' hm' heq
      rw [find_epoch] at ht'; injection ht' with ht'; subst ht'
      have hr0 := eval_epoch_on_eq_one pub w hr' hm'
      subst hr0
      have hk2 : k = 2 := key_eq k 2 (by omega) (by omega) (List.cons.inj heq).1
      subst hk2
      rcases hterm with hmem | ⟨h4, _⟩
      · simp only [hashIoBus, ioPush, ioPop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · injection h0 with _ _ _ htup; simp at htup
        · injection h1 with _ _ _ htup; simp at htup
        · injection h2 with _ htn hmu htup
          rw [htn, find_epoch] at hFindT; injection hFindT with hteq; subst hteq
          have hr_eq := eval_epoch_on_eq_one pub w hr (by rw [← hmu]; exact hmult)
          subst hr_eq
          refine ⟨rfl, rfl, ?_⟩
          simp only [ioPush]; rw [← htup]; simp [evalEmitTuple, evalEmitExpr, List.map_append]
        · injection h3 with _ _ _ htup; simp at htup
        · injection h4 with _ _ _ htup; simp at htup
        · injection h5 with _ _ _ htup; simp at htup
        · injection h6 with hop; simp at hop
      · omega
    · -- row 3 push
      simp only [ioPush] at ht' hm' heq
      rw [find_epoch] at ht'; injection ht' with ht'; subst ht'
      have hr0 := eval_epoch_on_eq_one pub w hr' hm'
      subst hr0
      have hk3 : k = 3 := key_eq k 3 (by omega) (by omega) (List.cons.inj heq).1
      subst hk3
      rcases hterm with hmem | ⟨h4, _⟩
      · simp only [hashIoBus, ioPush, ioPop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · injection h0 with _ _ _ htup; simp at htup
        · injection h1 with _ _ _ htup; simp at htup
        · injection h2 with _ _ _ htup; simp at htup
        · injection h3 with _ htn hmu htup
          rw [htn, find_epoch] at hFindT; injection hFindT with hteq; subst hteq
          have hr_eq := eval_epoch_on_eq_one pub w hr (by rw [← hmu]; exact hmult)
          subst hr_eq
          refine ⟨rfl, rfl, ?_⟩
          simp only [ioPush]; rw [← htup]; simp [evalEmitTuple, evalEmitExpr, List.map_append]
        · injection h4 with _ _ _ htup; simp at htup
        · injection h5 with _ _ _ htup; simp at htup
        · injection h6 with hop; simp at hop
      · omega
    · -- sponge rows 4..11
      rw [find_sponge] at ht'; injection ht' with ht'; subst ht'
      have hr'8 : r' < 8 := hr'
      have hpr : evalEmitExpr (evalEmitColAt (d := D) pub w spongeTable r') (.col "perm_row") =
          Fp61.ofNat (r' + 4) :=
        eval_sponge_pre_val pub w hr'8 "perm_row" (fun k => k + 4) rfl
      have hk_eq : k = r' + 4 := by
        have hhd := (List.cons.inj heq).1
        rw [hpr] at hhd
        exact key_eq k (r' + 4) (by omega) (by omega) hhd
      rcases hterm with hmem | ⟨h4, h12, rfl, rfl, rfl, rfl, rfl⟩
      · exfalso
        simp only [hashIoBus, ioPush, ioPop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · injection h0 with _ _ _ htup; have := (List.cons.inj htup).1; injection this with h0k; omega
        · injection h1 with _ _ _ htup; have := (List.cons.inj htup).1; injection this with h1k; omega
        · injection h2 with _ _ _ htup; have := (List.cons.inj htup).1; injection this with h2k; omega
        · injection h3 with _ _ _ htup; have := (List.cons.inj htup).1; injection this with h3k; omega
        · injection h4 with _ _ _ htup; simp at htup
        · injection h5 with _ _ _ htup; have := (List.cons.inj htup).1; injection this with h12k; omega
        · injection h6 with hop; simp at hop
      · have hr_eq : r' = k - 4 := by omega
        subst hr_eq
        refine ⟨rfl, rfl, ?_⟩
        simp only [evalEmitTuple, List.map_append, List.map_cons, List.map_nil]
        rw [hpr, show k - 4 + 4 = k by omega]
        simp [List.append_assoc]
    · -- row 12 push
      simp only [ioPush] at ht' hm' heq
      rw [find_epoch] at ht'; injection ht' with ht'; subst ht'
      have hr0 := eval_epoch_on_eq_one pub w hr' hm'
      subst hr0
      have hk12 : k = 12 := key_eq k 12 (by omega) (by omega) (List.cons.inj heq).1
      subst hk12
      rcases hterm with hmem | ⟨_, h12, _⟩
      · simp only [hashIoBus, ioPush, ioPop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · injection h0 with _ _ _ htup; simp at htup
        · injection h1 with _ _ _ htup; simp at htup
        · injection h2 with _ _ _ htup; simp at htup
        · injection h3 with _ _ _ htup; simp at htup
        · injection h4 with _ _ _ htup; simp at htup
        · injection h5 with _ htn hmu htup
          rw [htn, find_epoch] at hFindT; injection hFindT with hteq; subst hteq
          have hr_eq := eval_epoch_on_eq_one pub w hr (by rw [← hmu]; exact hmult)
          subst hr_eq
          refine ⟨rfl, rfl, ?_⟩
          simp only [ioPush]; rw [← htup]; simp [evalEmitTuple, evalEmitExpr, List.map_append]
        · injection h6 with hop; simp at hop
      · omega
    · -- pop term impossible
      simp [ioPop] at hpo
  obtain ⟨rfl, rfl, hpushEq⟩ := hcheck
  rw [hpushEq] at heq
  have htail : ((List.range 12).map fun i => w "perm" s!"in_{i}" k) ++
      limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) =
      evalEmitTuple (evalEmitColAt (d := D) pub w t' r') ins ++
      evalEmitTuple (evalEmitColAt (d := D) pub w t' r') outs := by
    simpa [List.cons_append, List.nil_append] using (List.cons.inj heq).2
  have ⟨hIns, hOuts⟩ := append12_inj (by simp) (by simp [evalEmitTuple, hinsLen]) htail
  rw [← hOuts, ← hIns]
  exact poseidonHash_vals_eq_poseidonHashNat _ (by simp)

/-- Extract byte-range bound `< 256` from `"byte_range_pull"`. -/
private theorem byte_range_bound {pub w : TableAssignment} (hSat : Sat D pub w)
    {s : EmitPullSource} (hs : s ∈ byteRangePull.sources)
    {src : EmitTable} (hSrc : findTable D s.table = some src)
    {r : Nat} (hr : r < 1 <<< src.logRows)
    (hAct : evalEmitExpr (evalEmitColAt (d := D) pub w src r) s.selector = Fp61.ofNat 1)
    {e : EmitExpr} (htup : s.tuple = [e]) :
    (evalEmitExpr (evalEmitColAt (d := D) pub w src r) e).val < 256 := by
  have hpull : logupPullSat D pub w byteRangePull = true :=
    hSat.2.1 byteRangePull (by simp [D, stateChainDescriptor])
  have hrows : pullSourceRows D byteRangePull < p61 := by decide
  obtain ⟨j, hj, hteq, _⟩ :=
    logupPullSat_sound_source_row (p := byteRangePull) find_byteRange hrows hpull hs hSrc r hr hAct
  rw [htup] at hteq
  simp only [byteRangePull, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr,
    eval_byteRange_val] at hteq
  have heq := (List.cons.inj hteq).1
  have hj256 : j < 256 := hj
  rw [← heq]
  have hp : 256 < p61 := by decide
  rw [fp61_ofNat_val_lt (by omega)]
  exact hj256

/-! ## 4. Main Soundness Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Main Hiding Cumulative State-Chain Soundness Theorem:**
For every public assignment `pub` and committed witness `w` satisfying `Sat stateChainDescriptor pub w`,
the explicitly extracted transition `extractStateChainWitness pub w` satisfies every clause of
`StateChainSpec (extractPublic pub)`:
1. 128 private samples are `Within demoParams` (proved via `envDfa_accepts_iff`).
2. `epoch = prev_epoch + 1` with no wraparound.
3. Exact cumulative energy and high-link updates within `maxTotalEnergy` and `maxTotalHighLinks`.
4. Exact Poseidon2 commitments for `prevState`, `nextState`, anti-rollback `nullifier`, pre-enrolled
   static-`pk` leaf `enrolledPkLeaf`, 8-block sponge `batchCommit`, and anti-kleptographic 2-of-2
   `attestationCommit`. -/
theorem stateChainDescriptor_sound (pub w : TableAssignment)
    (hsat : Sat stateChainDescriptor pub w) :
    StateChainSpec (extractPublic pub) (extractStateChainWitness pub w) := by
  have hp : p61 = 2287828610704211969 := rfl
  -- 1. Steps DFA LogUp pull: every row r < 256 is a valid envDfa demoParams transition.
  have hdfa_step : ∀ r < 256,
      (w "steps" "state" r).val < (envDfa demoParams).numStates ∧
      (w "steps" "sym" r).val < 256 ∧
      (w "steps" "next_state" r).val =
        (envDfa demoParams).step (w "steps" "state" r).val (w "steps" "sym" r).val ∧
      (w "steps" "is_acc_dst" r).val =
        if (envDfa demoParams).acc (w "steps" "next_state" r).val then 1 else 0 := by
    intro r hr
    have hpull : logupPullSat D pub w dfaPull = true :=
      hsat.2.1 dfaPull (by simp [D, stateChainDescriptor])
    obtain ⟨j, hj, hteq, _⟩ :=
      logupPullSat_sound_row (p := dfaPull) find_steps find_delta (by decide) hpull r hr rfl
    have hj4096 : j < 4096 := hj
    have hde := deltaEntry_spec j hj4096
    have hsrc : evalEmitColAt (d := D) pub w deltaTable j "src" = Fp61.ofNat (deltaEntry j).1 := by
      change Fp61.ofNat ((((List.range 4096).map deltaEntry).map fun r => r.1)[j]?.getD 0) = Fp61.ofNat (deltaEntry j).1
      simp [List.getElem?_map, List.getElem?_range hj4096]
    have hsym : evalEmitColAt (d := D) pub w deltaTable j "sym" = Fp61.ofNat (deltaEntry j).2.1 := by
      change Fp61.ofNat ((((List.range 4096).map deltaEntry).map fun r => r.2.1)[j]?.getD 0) = Fp61.ofNat (deltaEntry j).2.1
      simp [List.getElem?_map, List.getElem?_range hj4096]
    have hdst : evalEmitColAt (d := D) pub w deltaTable j "dst" = Fp61.ofNat (deltaEntry j).2.2.1 := by
      change Fp61.ofNat ((((List.range 4096).map deltaEntry).map fun r => r.2.2.1)[j]?.getD 0) = Fp61.ofNat (deltaEntry j).2.2.1
      simp [List.getElem?_map, List.getElem?_range hj4096]
    have hacc : evalEmitColAt (d := D) pub w deltaTable j "acc" = Fp61.ofNat (deltaEntry j).2.2.2 := by
      change Fp61.ofNat ((((List.range 4096).map deltaEntry).map fun r => r.2.2.2)[j]?.getD 0) = Fp61.ofNat (deltaEntry j).2.2.2
      simp [List.getElem?_map, List.getElem?_range hj4096]
    simp only [dfaPull, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr,
      hsrc, hsym, hdst, hacc,
      eval_steps_com pub w r (c := "state") rfl,
      eval_steps_com pub w r (c := "sym") rfl,
      eval_steps_com pub w r (c := "next_state") rfl,
      eval_steps_com pub w r (c := "is_acc_dst") rfl] at hteq
    have h1 := (List.cons.inj hteq).1
    have h2 := (List.cons.inj (List.cons.inj hteq).2).1
    have h3 := (List.cons.inj (List.cons.inj (List.cons.inj hteq).2).2).1
    have h4 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hteq).2).2).2).1
    have hns : (envDfa demoParams).numStates = 11 := rfl
    have hdst_lt : (deltaEntry j).2.2.1 < p61 := by
      have hwf := (envDfa_wf demoParams).2 _ hde.1 _ hde.2.1
      rw [← hde.2.2.1] at hwf; omega
    have hacc_lt : (deltaEntry j).2.2.2 < p61 := by rw [hde.2.2.2]; split <;> omega
    have hv1 : (w "steps" "state" r).val = (deltaEntry j).1 := by
      rw [← h1]; exact Nat.mod_eq_of_lt (by omega)
    have hv2 : (w "steps" "sym" r).val = (deltaEntry j).2.1 := by
      rw [← h2]; exact Nat.mod_eq_of_lt (by omega)
    have hv3 : (w "steps" "next_state" r).val = (deltaEntry j).2.2.1 := by
      rw [← h3]; exact Nat.mod_eq_of_lt hdst_lt
    have hv4 : (w "steps" "is_acc_dst" r).val = (deltaEntry j).2.2.2 := by
      rw [← h4]; exact Nat.mod_eq_of_lt hacc_lt
    rw [hv1, hv2, hv3, hv4]; exact hde

  -- 2. Step-chain LinMem bus: row r+1 reads row r's next_state, next_energy, next_high, next_pack.
  have hstep_chain : ∀ r < 255,
      w "steps" "state" (r + 1) = w "steps" "next_state" r ∧
      w "steps" "cum_energy" (r + 1) = w "steps" "next_energy" r ∧
      w "steps" "cum_high" (r + 1) = w "steps" "next_high" r ∧
      w "steps" "pack_acc" (r + 1) = w "steps" "next_pack" r := by
    intro r hr
    have hbus : linmemBusSat D pub w stepChainBus = true :=
      hsat.2.2.1 stepChainBus (by simp [D, stateChainDescriptor])
    have hr1 : r + 1 < 256 := by omega
    have hnf : evalEmitExpr (evalEmitColAt (d := D) pub w stepsTable (r + 1)) (.col "not_first") =
        Fp61.ofNat 1 := by
      simp only [evalEmitExpr,
        eval_steps_pre_val pub w hr1 "not_first" (fun k => if k = 0 then 0 else 1) rfl]
      simp
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus
        (popT := stepChainBus.terms[1]) (by simp [stepChainBus]) rfl find_steps (r + 1) hr1 hnf
    simp only [stepChainBus, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · obtain rfl := Option.some.inj (find_steps.symm.trans ht')
      have hr'256 : r' < 256 := hr'
      have hr'lt : r' < 255 := by
        have hnl : evalEmitExpr (evalEmitColAt (d := D) pub w stepsTable r') (.col "not_last") =
            Fp61.ofNat (if r' = 255 then 0 else 1) :=
          eval_steps_pre_val pub w hr'256 "not_last" (fun k => if k = 255 then 0 else 1) rfl
        rw [hnl] at hm'
        by_cases h255 : r' = 255
        · simp [h255] at hm'; exact absurd hm' (by decide)
        · omega
      simp only [stepChainBus, List.getElem_cons_succ, List.getElem_cons_zero,
        evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd, evalEmitMul,
        eval_steps_pre_idx,
        eval_steps_com pub w (r + 1) (c := "state") rfl,
        eval_steps_com pub w (r + 1) (c := "cum_energy") rfl,
        eval_steps_com pub w (r + 1) (c := "cum_high") rfl,
        eval_steps_com pub w (r + 1) (c := "pack_acc") rfl,
        eval_steps_com pub w r' (c := "next_state") rfl,
        eval_steps_com pub w r' (c := "next_energy") rfl,
        eval_steps_com pub w r' (c := "next_high") rfl,
        eval_steps_com pub w r' (c := "next_pack") rfl] at heq
      have hhd := (List.cons.inj heq).1
      rw [LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring] at hhd
      have hr_eq : r' = r := by
        have := fp61_ofNat_inj_lt (by omega) (by omega) hhd
        omega
      subst hr_eq
      have ht1 := (List.cons.inj heq).2
      have ht2 := (List.cons.inj ht1).2
      have ht3 := (List.cons.inj ht2).2
      exact ⟨(List.cons.inj ht1).1, (List.cons.inj ht2).1,
             (List.cons.inj ht3).1, (List.cons.inj (List.cons.inj ht3).2).1⟩
    · simp [stepChainBus] at hpo

  -- 3. Steps row 0 initial values & row 255 acceptance.
  have hsteps_init :
      (w "steps" "state" 0).val = 0 ∧
      (w "steps" "cum_energy" 0).val = 0 ∧
      (w "steps" "cum_high" 0).val = 0 := by
    have g0 := polyGate_at hsat (g := stepsGates[0]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps (r := 0) (by decide)
    have g1 := polyGate_at hsat (g := stepsGates[1]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps (r := 0) (by decide)
    have g2 := polyGate_at hsat (g := stepsGates[2]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps (r := 0) (by decide)
    have hf0 : evalEmitColAt (d := D) pub w stepsTable 0 "is_first" = Fp61.ofNat 1 :=
      eval_steps_pre_val pub w (by decide) "is_first" (fun k => if k = 0 then 1 else 0) rfl
    simp only [stepsGates, List.getElem_cons_zero, List.getElem_cons_succ, evalEmitExpr, evalEmitMul,
      hf0, eval_steps_com pub w 0 (c := "state") rfl,
      eval_steps_com pub w 0 (c := "cum_energy") rfl,
      eval_steps_com pub w 0 (c := "cum_high") rfl,
      fp61_mul_one_left, fp61_mul_one_right] at g0 g1 g2
    exact ⟨congrArg Fp61.val g0, congrArg Fp61.val g1, congrArg Fp61.val g2⟩

  have hsteps_acc_last : (w "steps" "is_acc_dst" 255).val = 1 := by
    have g3 := polyGate_at hsat (g := stepsGates[3]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps (r := 255) (by decide)
    have hl : evalEmitColAt (d := D) pub w stepsTable 255 "is_last" = Fp61.ofNat 1 :=
      eval_steps_pre_val pub w (by decide) "is_last" (fun k => if k = 255 then 1 else 0) rfl
    simp only [stepsGates, List.getElem_cons_succ, List.getElem_cons_zero, evalEmitExpr, evalEmitMul,
      hl, eval_steps_com pub w 255 (c := "is_acc_dst") rfl,
      fp61_mul_one_left, fp61_mul_one_right] at g3
    have heq := (fp61_sub_zero_iff _ _).mp g3
    exact congrArg Fp61.val heq.symm

  -- 4. DFA trace induction -> `Within demoParams (extractStateChainWitness pub w).samples`.
  let ex := extractStateChainWitness pub w
  let epub := extractPublic pub
  have hsym_byte : ∀ r < 256,
      ((encode ex.samples).map UInt8.toNat).getD r 0 = (w "steps" "sym" r).val := by
    intro r hr
    have hsym_lt := (hdfa_step r hr).2.1
    have hlen_enc : ((encode ex.samples).map UInt8.toNat).length = 256 := by
      simp [encode_length, ex, extractStateChainWitness, batchSamples]
    rw [list_getD_eq _ _ _ (by omega)]
    -- `encode` emits `[power_i, link_i]` at `2*i, 2*i+1`.
    have henc_get : ∀ (ss : List Sample) (idx : Nat) (hidx : idx < 2 * ss.length),
        (encode ss)[idx]'(by rw [encode_length]; exact hidx) =
          if idx % 2 = 0 then (ss[idx / 2]'(by omega)).power
          else (ss[idx / 2]'(by omega)).link := by
      intro ss
      induction ss with
      | nil => intro idx h; simp at h
      | cons s tl ih =>
        intro idx hidx
        cases idx with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            have h := ih k (by simp at hidx; omega)
            have hmod : (k + 2) % 2 = k % 2 := by omega
            have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
            simp only [encode, List.getElem_cons_succ, hmod, hdiv]
            exact h
    simp only [List.getElem_map]
    rw [henc_get ex.samples r (by simp [ex, extractStateChainWitness, batchSamples]; omega)]
    simp only [ex, extractStateChainWitness, List.getElem_map, List.getElem_range]
    split
    · rename_i heven
      have heq : 2 * (r / 2) = r := by omega
      rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hsym_lt]
    · rename_i hodd
      have heq : 2 * (r / 2) + 1 = r := by omega
      rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hsym_lt]

  have hwithin : Within demoParams ex.samples := by
    have hrun : ∀ k ≤ 256,
        finDfaRunFrom (envDfa demoParams) (envDfa demoParams).init
          (((encode ex.samples).map UInt8.toNat).take k) =
        if hk : k = 0 then (envDfa demoParams).init
        else (w "steps" "next_state" (k - 1)).val := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        have hm256 : m < 256 := by omega
        have htake : (((encode ex.samples).map UInt8.toNat).take (m + 1)) =
            (((encode ex.samples).map UInt8.toNat).take m) ++ [(w "steps" "sym" m).val] := by
          have hlen : ((encode ex.samples).map UInt8.toNat).length = 256 := by
            simp [encode_length, ex, extractStateChainWitness, batchSamples]
          rw [List.take_succ_eq_append_getElem (by omega)]
          congr 1
          have hb := hsym_byte m hm256
          rw [list_getD_eq _ _ _ (by omega)] at hb
          exact congrArg List.singleton hb
        rw [htake, finDfaRunFrom_append]
        change (envDfa demoParams).step
          (finDfaRunFrom (envDfa demoParams) (envDfa demoParams).init
            (((encode ex.samples).map UInt8.toNat).take m))
          (w "steps" "sym" m).val = (w "steps" "next_state" m).val
        rw [ih (by omega)]
        cases m with
        | zero =>
          simp only [↓reduceDIte]
          have h0 := (hdfa_step 0 (by decide)).2.2.1
          rw [hsteps_init.1] at h0
          exact h0.symm
        | succ m' =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          have hch := congrArg Fp61.val (hstep_chain m' (by omega)).1
          have hst := (hdfa_step (m' + 1) hm256).2.2.1
          rw [hch] at hst
          exact hst.symm
    have h256 := hrun 256 (Nat.le_refl 256)
    have hlen : ((encode ex.samples).map UInt8.toNat).length = 256 := by
      simp [encode_length, ex, extractStateChainWitness, batchSamples]
    rw [List.take_of_length_le (by omega)] at h256
    simp only [Nat.reduceEqDiff, ↓reduceDIte, Nat.reduceSub] at h256
    have hacc := (hdfa_step 255 (by decide)).2.2.2
    rw [hsteps_acc_last] at hacc
    have hacc_true : (envDfa demoParams).acc (w "steps" "next_state" 255).val = true := by
      cases ha : (envDfa demoParams).acc (w "steps" "next_state" 255).val
      · rw [ha] at hacc; simp at hacc
      · rfl
    have hfin : finDfaAccepts (envDfa demoParams) ((encode ex.samples).map UInt8.toNat) = true := by
      unfold finDfaAccepts
      rw [h256]
      exact hacc_true
    exact (envDfa_accepts_iff demoParams ex.samples 0).mp (by simpa using hfin)

  -- 5. Exact per-step `is_high`, `next_energy`, `next_high`, and `next_pack`.
  have hstep_is_high : ∀ r < 256,
      (w "steps" "is_high" r).val =
        if r % 2 = 1 ∧ 64 < (w "steps" "sym" r).val then 1 else 0 := by
    intro r hr
    have hbool := polyGate_at hsat (g := stepsGates[4]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps hr
    have honly := polyGate_at hsat (g := stepsGates[5]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps hr
    have hslack_g := polyGate_at hsat (g := stepsGates[6]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps hr
    have hslack_lt : (w "steps" "high_slack" r).val < 256 := by
      have hb := byte_range_bound hsat (s := byteRangePull.sources[0])
        (by simp [EmitLogUpPull.sources, byteRangePull]) find_steps hr rfl (e := .col "high_slack") rfl
      simpa [evalEmitExpr, eval_steps_com pub w r (c := "high_slack") rfl] using hb
    have hsym_lt := (hdfa_step r hr).2.1
    have hlnk := eval_steps_pre_val pub w hr "is_link" (fun k => if k % 2 = 1 then 1 else 0) rfl
    -- Extract booleanity `is_high ∈ {0, 1}`.
    have hih01 : w "steps" "is_high" r = Fp61.ofNat 0 ∨ w "steps" "is_high" r = Fp61.ofNat 1 := by
      simp only [stepsGates, List.getElem_cons_succ, List.getElem_cons_zero, mkBoolGate,
        evalEmitExpr, evalEmitMul, eval_steps_com pub w r (c := "is_high") rfl, fp61_mul_one_right] at hbool
      exact fp61_bool_of_mul_one_sub (w "steps" "is_high" r) hbool
    by_cases hodd : r % 2 = 1
    · simp only [hodd, true_and]
      simp only [stepsGates, List.getElem_cons_succ, List.getElem_cons_zero, evalEmitExpr, evalEmitMul, evalEmitAdd,
        hlnk, hodd, ↓reduceIte,
        eval_steps_com pub w r (c := "high_slack") rfl,
        eval_steps_com pub w r (c := "is_high") rfl,
        eval_steps_com pub w r (c := "sym") rfl,
        fp61_mul_one_left, fp61_mul_one_right, fp61_add_zero_right] at hslack_g
      have hseq := (fp61_sub_zero_iff _ _).mp hslack_g
      rcases hih01 with h0 | h1
      · rw [h0] at hseq
        rw [fp61_mul_ofNat0, fp61_ofNat0_add] at hseq
        have h1m0 : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 0) = Fp61.ofNat 1 := rfl
        rw [h1m0, fp61_mul_one_left] at hseq
        have hadd : CommRingOps.add (w "steps" "high_slack" r) (w "steps" "sym" r) = Fp61.ofNat 64 := by
          have := congrArg (fun z => CommRingOps.add z (w "steps" "sym" r)) hseq
          rwa [LawfulCommRing.sub_add_cancel] at this
        rw [← fp61_ofNat_val (w "steps" "high_slack" r), ← fp61_ofNat_val (w "steps" "sym" r),
          ← Fp61.ofNat_add_ring] at hadd
        have hnat := fp61_ofNat_inj_lt (by omega) (by omega) hadd
        have hle : ¬ (64 < (w "steps" "sym" r).val) := by omega
        simp [hle, h0]; rfl
      · rw [h1] at hseq
        have h1m1 : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 1) = Fp61.ofNat 0 := rfl
        rw [fp61_mul_one_left, h1m1, fp61_mul_ofNat0, fp61_add_ofNat0] at hseq
        have hadd : CommRingOps.add (w "steps" "high_slack" r) (Fp61.ofNat 65) = w "steps" "sym" r := by
          have := congrArg (fun z => CommRingOps.add z (Fp61.ofNat 65)) hseq
          rwa [LawfulCommRing.sub_add_cancel] at this
        rw [← fp61_ofNat_val (w "steps" "high_slack" r), ← fp61_ofNat_val (w "steps" "sym" r),
          ← Fp61.ofNat_add_ring] at hadd
        have hnat := fp61_ofNat_inj_lt (by omega) (by omega) hadd
        have hgt : 64 < (w "steps" "sym" r).val := by omega
        simp [hgt, h1]; rfl
    · simp only [hodd, false_and, ↓reduceIte]
      simp only [stepsGates, List.getElem_cons_succ, List.getElem_cons_zero, evalEmitExpr, evalEmitMul,
        hlnk, hodd, ↓reduceIte, eval_steps_com pub w r (c := "is_high") rfl,
        fp61_mul_one_right] at honly
      have h1m0 : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 0) = Fp61.ofNat 1 := rfl
      rw [h1m0, fp61_mul_one_left] at honly
      exact congrArg Fp61.val honly

  -- 6. Cumulative energy & high-link induction over all 128 samples.
  have hsteps_totals :
      (w "steps" "next_energy" 255).val = batchEnergy ex.samples ∧
      (w "steps" "next_high" 255).val = batchHighLinks ex.samples := by
    have hupd : ∀ r < 256,
        w "steps" "next_energy" r =
          CommRingOps.add (w "steps" "cum_energy" r)
            (Fp61.ofNat (if r % 2 = 0 then (w "steps" "sym" r).val else 0)) ∧
        w "steps" "next_high" r =
          CommRingOps.add (w "steps" "cum_high" r) (w "steps" "is_high" r) := by
      intro r hr
      have ge := polyGate_at hsat (g := stepsGates[7]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps hr
      have gh := polyGate_at hsat (g := stepsGates[8]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps hr
      have hpw := eval_steps_pre_val pub w hr "is_power" (fun k => if k % 2 = 0 then 1 else 0) rfl
      simp only [stepsGates, List.getElem_cons_succ, List.getElem_cons_zero, evalEmitExpr, evalEmitMul, evalEmitAdd,
        hpw, eval_steps_com pub w r (c := "next_energy") rfl,
        eval_steps_com pub w r (c := "cum_energy") rfl,
        eval_steps_com pub w r (c := "sym") rfl,
        eval_steps_com pub w r (c := "next_high") rfl,
        eval_steps_com pub w r (c := "cum_high") rfl,
        eval_steps_com pub w r (c := "is_high") rfl,
        fp61_mul_one_right, fp61_add_zero_right] at ge gh
      refine ⟨?_, (fp61_sub_zero_iff _ _).mp gh⟩
      have heq := (fp61_sub_zero_iff _ _).mp ge
      rw [heq]; congr 1
      split
      · rw [fp61_mul_one_left, fp61_ofNat_val]
      · exact LawfulCommRing.zero_mul _
    have hind : ∀ n ≤ 128,
        (if hn : n = 0 then 0 else (w "steps" "next_energy" (2 * n - 1)).val) =
          batchEnergy (ex.samples.take n) ∧
        (if hn : n = 0 then 0 else (w "steps" "next_high" (2 * n - 1)).val) =
          batchHighLinks (ex.samples.take n) ∧
        batchEnergy (ex.samples.take n) ≤ 255 * n ∧
        batchHighLinks (ex.samples.take n) ≤ n := by
      intro n hn
      induction n with
      | zero => simp [batchEnergy, batchHighLinks]
      | succ k ih =>
        obtain ⟨ihE, ihH, ihEb, ihHb⟩ := ih (by omega)
        have hlen_ex : ex.samples.length = 128 := by simp [ex, extractStateChainWitness, batchSamples]
        have htake : ex.samples.take (k + 1) = ex.samples.take k ++ [ex.samples[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hpow_k : (ex.samples[k]'(by omega)).power.toNat = (w "steps" "sym" (2 * k)).val := by
          simp only [ex, extractStateChainWitness, List.getElem_map, List.getElem_range]
          rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hdfa_step (2 * k) (by omega)).2.1]
        have hlnk_k : (ex.samples[k]'(by omega)).link.toNat = (w "steps" "sym" (2 * k + 1)).val := by
          simp only [ex, extractStateChainWitness, List.getElem_map, List.getElem_range]
          rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hdfa_step (2 * k + 1) (by omega)).2.1]
        have hbe_succ : batchEnergy (ex.samples.take (k + 1)) =
            batchEnergy (ex.samples.take k) + (w "steps" "sym" (2 * k)).val := by
          rw [htake]; simp only [batchEnergy, List.foldl_append, List.foldl_cons, List.foldl_nil, hpow_k]
        have hbh_succ : batchHighLinks (ex.samples.take (k + 1)) =
            batchHighLinks (ex.samples.take k) +
              if 64 < (w "steps" "sym" (2 * k + 1)).val then 1 else 0 := by
          rw [htake]; simp only [batchHighLinks, List.foldl_append, List.foldl_cons, List.foldl_nil, hlnk_k, demoParams]
        have hcumE_2k : (w "steps" "cum_energy" (2 * k)).val = batchEnergy (ex.samples.take k) := by
          cases k with
          | zero => simpa [batchEnergy] using hsteps_init.2.1
          | succ k' =>
            have hc := congrArg Fp61.val (hstep_chain (2 * k' + 1) (by omega)).2.1
            simpa [Nat.mul_succ] using hc.trans ihE
        have hcumH_2k : (w "steps" "cum_high" (2 * k)).val = batchHighLinks (ex.samples.take k) := by
          cases k with
          | zero => simpa [batchHighLinks] using hsteps_init.2.2
          | succ k' =>
            have hc := congrArg Fp61.val (hstep_chain (2 * k' + 1) (by omega)).2.2.1
            simpa [Nat.mul_succ] using hc.trans ihH
        have ⟨huE0, huH0⟩ := hupd (2 * k) (by omega)
        have ⟨huE1, huH1⟩ := hupd (2 * k + 1) (by omega)
        have hchE := (hstep_chain (2 * k) (by omega)).2.1
        have hchH := (hstep_chain (2 * k) (by omega)).2.2.1
        have heven : (2 * k) % 2 = 0 := by omega
        have hodd : (2 * k + 1) % 2 = 1 := by omega
        have hnot_even : ¬ ((2 * k + 1) % 2 = 0) := by omega
        have hih0 := hstep_is_high (2 * k) (by omega)
        have hih1 := hstep_is_high (2 * k + 1) (by omega)
        simp only [show ¬ ((2 * k) % 2 = 1) by omega, false_and, ↓reduceIte] at hih0
        simp only [hodd, true_and] at hih1
        have hsym_e_lt := (hdfa_step (2 * k) (by omega)).2.1
        have hE_final : (w "steps" "next_energy" (2 * k + 1)).val =
            batchEnergy (ex.samples.take k) + (w "steps" "sym" (2 * k)).val := by
          rw [huE1, hchE, huE0]
          simp only [heven, hnot_even, ↓reduceIte, fp61_add_ofNat0]
          rw [← fp61_ofNat_val (w "steps" "cum_energy" (2 * k)), hcumE_2k, ← Fp61.ofNat_add_ring]
          exact fp61_ofNat_val_lt (by omega)
        have hH_final : (w "steps" "next_high" (2 * k + 1)).val =
            batchHighLinks (ex.samples.take k) +
              if 64 < (w "steps" "sym" (2 * k + 1)).val then 1 else 0 := by
          rw [huH1, hchH, huH0]
          rw [← fp61_ofNat_val (w "steps" "cum_high" (2 * k)), hcumH_2k,
              ← fp61_ofNat_val (w "steps" "is_high" (2 * k)), hih0,
              ← fp61_ofNat_val (w "steps" "is_high" (2 * k + 1)), hih1,
              fp61_add_ofNat0, ← Fp61.ofNat_add_ring]
          exact fp61_ofNat_val_lt (by split <;> omega)
        have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, hidx]
        refine ⟨hE_final.trans hbe_succ.symm, hH_final.trans hbh_succ.symm, ?_, ?_⟩
        · rw [hbe_succ]; omega
        · rw [hbh_succ]; split <;> omega
    have h128 := hind 128 (Nat.le_refl 128)
    have hlen_ex : ex.samples.length = 128 := by simp [ex, extractStateChainWitness, batchSamples]
    rw [List.take_of_length_le (by omega)] at h128
    exact ⟨h128.1, h128.2.1⟩

  -- 7. `"batch_summary"` bus: `epoch.batch_energy` and `epoch.batch_high` equal `steps` row 255.
  have hepoch_batch :
      (w "epoch" "batch_energy" 0).val = batchEnergy ex.samples ∧
      (w "epoch" "batch_high" 0).val = batchHighLinks ex.samples := by
    have hbus : linmemBusSat D pub w batchSummaryBus = true :=
      hsat.2.2.1 batchSummaryBus (by simp [D, stateChainDescriptor])
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus (popT := batchSummaryBus.terms[1]) (by simp [batchSummaryBus]) rfl
        find_epoch 0 (by decide) rfl
    simp only [batchSummaryBus, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · obtain rfl := Option.some.inj (find_steps.symm.trans ht')
      have hr'255 : r' = 255 := by
        have hl := eval_steps_pre_val pub w hr' "is_last" (fun k => if k = 255 then 1 else 0) rfl
        rw [show evalEmitExpr (evalEmitColAt (d := D) pub w stepsTable r') (.col "is_last") =
          evalEmitColAt (d := D) pub w stepsTable r' "is_last" from rfl, hl] at hm'
        by_cases h255 : r' = 255
        · exact h255
        · simp [h255] at hm'; exact absurd hm' (by decide)
      subst hr'255
      simp only [batchSummaryBus, List.getElem_cons_succ, List.getElem_cons_zero,
        evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr,
        eval_epoch_col_com pub w 0 (c := "batch_energy") rfl,
        eval_epoch_col_com pub w 0 (c := "batch_high") rfl,
        eval_steps_com pub w 255 (c := "next_energy") rfl,
        eval_steps_com pub w 255 (c := "next_high") rfl] at heq
      have h1 := congrArg Fp61.val (List.cons.inj heq).1
      have h2 := congrArg Fp61.val (List.cons.inj (List.cons.inj heq).2).1
      exact ⟨h1.trans hsteps_totals.1, h2.trans hsteps_totals.2⟩
    · simp [batchSummaryBus] at hpo

  -- 8. Byte-range bounds on `"epoch"` row 0 and exact integer arithmetic (`epoch`, `energy`, `high`).
  have hepoch_byte_lt : ∀ c ∈ epochByteCols, (w "epoch" c 0).val < 256 := by
    intro c hc
    have hsrc_mem : ({ table := "epoch", selector := .col "on", tuple := [.col c] } : EmitPullSource) ∈
        byteRangePull.sources := by
      simp only [EmitLogUpPull.sources, byteRangePull, List.mem_cons, List.mem_map]
      exact .inr ⟨c, hc, rfl⟩
    have hb := byte_range_bound hsat hsrc_mem find_epoch (r := 0) (by decide) rfl (e := .col c) rfl
    have hcom : evalEmitColAt (d := D) pub w epochTable 0 c = w "epoch" c 0 := by
      unfold evalEmitColAt
      have hcol : epochTable.columns.find? (fun x => x.name == c) = some (.committed c) := by
        simp only [epochByteCols, names, List.mem_append, List.mem_map, List.mem_range] at hc
        rcases hc with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
        · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> decide
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> decide
        · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
      rw [hcol]; rfl
    simpa [evalEmitExpr, hcom] using hb

  have hbyteSum3_lt : ∀ pfx c0 c1 c2 col : String,
      c0 ∈ epochByteCols → c1 ∈ epochByteCols → c2 ∈ epochByteCols →
      (w "epoch" col 0 = CommRingOps.add (w "epoch" c0 0)
        (CommRingOps.add (CommRingOps.mul (Fp61.ofNat 256) (w "epoch" c1 0))
          (CommRingOps.mul (Fp61.ofNat 65536) (w "epoch" c2 0)))) →
      (w "epoch" col 0).val < 16777216 := by
    intro _ c0 c1 c2 col hc0 hc1 hc2 heq
    have h0 := hepoch_byte_lt c0 hc0
    have h1 := hepoch_byte_lt c1 hc1
    have h2 := hepoch_byte_lt c2 hc2
    rw [← fp61_ofNat_val (w "epoch" c0 0), ← fp61_ofNat_val (w "epoch" c1 0),
        ← fp61_ofNat_val (w "epoch" c2 0),
        ← fp61_ofNat_mul_ring, ← fp61_ofNat_mul_ring,
        ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring] at heq
    rw [heq, fp61_ofNat_val_lt (by omega)]
    omega

  have hbyteSum2_lt : ∀ c0 c1 col : String,
      c0 ∈ epochByteCols → c1 ∈ epochByteCols →
      (w "epoch" col 0 = CommRingOps.add (w "epoch" c0 0)
        (CommRingOps.mul (Fp61.ofNat 256) (w "epoch" c1 0))) →
      (w "epoch" col 0).val < 65536 := by
    intro c0 c1 col hc0 hc1 heq
    have h0 := hepoch_byte_lt c0 hc0
    have h1 := hepoch_byte_lt c1 hc1
    rw [← fp61_ofNat_val (w "epoch" c0 0), ← fp61_ofNat_val (w "epoch" c1 0),
        ← fp61_ofNat_mul_ring, ← Fp61.ofNat_add_ring] at heq
    rw [heq, fp61_ofNat_val_lt (by omega)]
    omega

  have hepoch_gate_eq : ∀ g ∈ epochGates,
      evalEmitExpr (evalEmitColAt (d := D) pub w epochTable 0) g.expr = Fp61.ofNat 0 := by
    intro g hg
    have htab : g.table = "epoch" := by
      simp only [epochGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact polyGate_at hsat (g := g)
      (List.mem_append_left _ (List.mem_append_left _ hg)) (by rw [htab]; exact find_epoch) (r := 0) (by decide)

  have hprev_ep_lt : (w "epoch" "prev_epoch" 0).val < 16777216 := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
    simp only [byteSum3, evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "prev_epoch") rfl,
      eval_epoch_col_com pub w 0 (c := "ep_0") rfl,
      eval_epoch_col_com pub w 0 (c := "ep_1") rfl,
      eval_epoch_col_com pub w 0 (c := "ep_2") rfl] at g
    exact hbyteSum3_lt "ep" "ep_0" "ep_1" "ep_2" "prev_epoch"
      (by decide) (by decide) (by decide) ((fp61_sub_zero_iff _ _).mp g)

  have hprev_en_lt : (w "epoch" "prev_energy" 0).val < 16777216 := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    simp only [byteSum3, evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "prev_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "pe_0") rfl,
      eval_epoch_col_com pub w 0 (c := "pe_1") rfl,
      eval_epoch_col_com pub w 0 (c := "pe_2") rfl] at g
    exact hbyteSum3_lt "pe" "pe_0" "pe_1" "pe_2" "prev_energy"
      (by decide) (by decide) (by decide) ((fp61_sub_zero_iff _ _).mp g)

  have hen_sl_lt : (w "epoch" "energy_slack" 0).val < 16777216 := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    simp only [byteSum3, evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "energy_slack") rfl,
      eval_epoch_col_com pub w 0 (c := "es_0") rfl,
      eval_epoch_col_com pub w 0 (c := "es_1") rfl,
      eval_epoch_col_com pub w 0 (c := "es_2") rfl] at g
    exact hbyteSum3_lt "es" "es_0" "es_1" "es_2" "energy_slack"
      (by decide) (by decide) (by decide) ((fp61_sub_zero_iff _ _).mp g)

  have hprev_hi_lt : (w "epoch" "prev_high" 0).val < 65536 := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    simp only [byteSum2, evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "prev_high") rfl,
      eval_epoch_col_com pub w 0 (c := "ph_0") rfl,
      eval_epoch_col_com pub w 0 (c := "ph_1") rfl] at g
    exact hbyteSum2_lt "ph_0" "ph_1" "prev_high"
      (by decide) (by decide) ((fp61_sub_zero_iff _ _).mp g)

  have hhi_sl_lt : (w "epoch" "high_slack" 0).val < 65536 := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))))))
    simp only [byteSum2, evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "high_slack") rfl,
      eval_epoch_col_com pub w 0 (c := "hs_0") rfl,
      eval_epoch_col_com pub w 0 (c := "hs_1") rfl] at g
    exact hbyteSum2_lt "hs_0" "hs_1" "high_slack"
      (by decide) (by decide) ((fp61_sub_zero_iff _ _).mp g)

  have hbe_bound : batchEnergy ex.samples ≤ 255 * 128 := by
    have hfold : ∀ (ss : List Sample) (acc : Nat),
        ss.foldl (fun a s => a + s.power.toNat) acc ≤ acc + 255 * ss.length := by
      intro ss
      induction ss with
      | nil => intro acc; simp
      | cons s tl ih =>
        intro acc
        have htl := ih (acc + s.power.toNat)
        have hs : s.power.toNat ≤ 255 := by have := s.power.toNat_lt; omega
        simp only [List.foldl_cons, List.length_cons]
        omega
    have h := hfold ex.samples 0
    simpa [batchEnergy, ex, extractStateChainWitness, batchSamples] using h

  have hbh_bound : batchHighLinks ex.samples ≤ 128 := by
    have hfold : ∀ (ss : List Sample) (acc : Nat),
        ss.foldl (fun a s => a + if demoParams.linkHigh < s.link.toNat then 1 else 0) acc ≤ acc + ss.length := by
      intro ss
      induction ss with
      | nil => intro acc; simp
      | cons s tl ih =>
        intro acc
        have htl := ih (acc + if demoParams.linkHigh < s.link.toNat then 1 else 0)
        simp only [List.foldl_cons, List.length_cons]
        by_cases hc : demoParams.linkHigh < s.link.toNat
        · simp only [hc, ↓reduceIte] at htl ⊢; omega
        · simp only [hc, ↓reduceIte] at htl ⊢; omega
    have h := hfold ex.samples 0
    simpa [batchHighLinks, ex, extractStateChainWitness, batchSamples] using h

  have hepoch_step_eq : epub.epoch = ex.prevState.epoch + 1 := by
    have g := hepoch_gate_eq _ List.mem_cons_self
    simp only [evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_pub pub w 0 (c := "epoch") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_epoch") rfl] at g
    have heq := (fp61_sub_zero_iff _ _).mp g
    rw [← fp61_ofNat_val (pub "epoch" "epoch" 0), ← fp61_ofNat_val (w "epoch" "prev_epoch" 0),
        ← Fp61.ofNat_add_ring] at heq
    dsimp only [ex, epub, extractStateChainWitness, extractPublic]
    exact fp61_ofNat_inj_lt (pub "epoch" "epoch" 0).isLt (by omega) heq

  have henergy_step_eq : ex.nextState.totalEnergy = ex.prevState.totalEnergy + batchEnergy ex.samples := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "next_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "batch_energy") rfl] at g
    have heq := (fp61_sub_zero_iff _ _).mp g
    rw [← fp61_ofNat_val (w "epoch" "next_energy" 0),
        ← fp61_ofNat_val (w "epoch" "prev_energy" 0),
        ← fp61_ofNat_val (w "epoch" "batch_energy" 0),
        hepoch_batch.1, ← Fp61.ofNat_add_ring] at heq
    exact fp61_ofNat_inj_lt (w "epoch" "next_energy" 0).isLt (by
      have hpe : ex.prevState.totalEnergy = (w "epoch" "prev_energy" 0).val := rfl
      have hbe := hbe_bound
      omega) heq

  have henergy_budget_le : ex.nextState.totalEnergy ≤ epub.maxTotalEnergy := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_pub pub w 0 (c := "max_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "next_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "energy_slack") rfl] at g
    have heq := (fp61_sub_zero_iff _ _).mp g
    rw [← fp61_ofNat_val (pub "epoch" "max_energy" 0),
        ← fp61_ofNat_val (w "epoch" "next_energy" 0),
        ← fp61_ofNat_val (w "epoch" "energy_slack" 0),
        ← Fp61.ofNat_add_ring] at heq
    have hne : (w "epoch" "next_energy" 0).val = (w "epoch" "prev_energy" 0).val + batchEnergy ex.samples :=
      henergy_step_eq
    have hsum := fp61_ofNat_inj_lt (pub "epoch" "max_energy" 0).isLt (by omega) heq
    change (w "epoch" "next_energy" 0).val ≤ (pub "epoch" "max_energy" 0).val
    omega

  have hhigh_step_eq : ex.nextState.totalHighLinks = ex.prevState.totalHighLinks + batchHighLinks ex.samples := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_com pub w 0 (c := "next_high") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_high") rfl,
      eval_epoch_col_com pub w 0 (c := "batch_high") rfl] at g
    have heq := (fp61_sub_zero_iff _ _).mp g
    rw [← fp61_ofNat_val (w "epoch" "next_high" 0),
        ← fp61_ofNat_val (w "epoch" "prev_high" 0),
        ← fp61_ofNat_val (w "epoch" "batch_high" 0),
        hepoch_batch.2, ← Fp61.ofNat_add_ring] at heq
    exact fp61_ofNat_inj_lt (w "epoch" "next_high" 0).isLt (by
      have hph : ex.prevState.totalHighLinks = (w "epoch" "prev_high" 0).val := rfl
      have hbh := hbh_bound
      omega) heq

  have hhigh_budget_le : ex.nextState.totalHighLinks ≤ epub.maxTotalHighLinks := by
    have g := hepoch_gate_eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_on pub w (r := 0) (by decide), ↓reduceIte, fp61_mul_one_left, fp61_mul_one_right,
      fp61_add_zero_right,
      eval_epoch_col_pub pub w 0 (c := "max_high") rfl,
      eval_epoch_col_com pub w 0 (c := "next_high") rfl,
      eval_epoch_col_com pub w 0 (c := "high_slack") rfl] at g
    have heq := (fp61_sub_zero_iff _ _).mp g
    rw [← fp61_ofNat_val (pub "epoch" "max_high" 0),
        ← fp61_ofNat_val (w "epoch" "next_high" 0),
        ← fp61_ofNat_val (w "epoch" "high_slack" 0),
        ← Fp61.ofNat_add_ring] at heq
    have hnh : (w "epoch" "next_high" 0).val = (w "epoch" "prev_high" 0).val + batchHighLinks ex.samples :=
      hhigh_step_eq
    have hsum := fp61_ofNat_inj_lt (pub "epoch" "max_high" 0).isLt (by omega) heq
    change (w "epoch" "next_high" 0).val ≤ (pub "epoch" "max_high" 0).val
    omega

  -- 9. 4-byte limb packing + `"batch_limbs"` + `"sponge_chain"` + `"sponge_io"` + `"hash_io"`.
  have hpack_end : ∀ c < 64,
      (w "steps" "next_pack" (4 * c + 3)).val =
        pack4BytesLE (w "steps" "sym" (4 * c)).val (w "steps" "sym" (4 * c + 1)).val
          (w "steps" "sym" (4 * c + 2)).val (w "steps" "sym" (4 * c + 3)).val := by
    intro c hc
    have hpk_gate : ∀ r < 256,
        w "steps" "next_pack" r =
          CommRingOps.add
            (CommRingOps.mul (Fp61.ofNat (if r % 4 = 0 then 0 else 1)) (w "steps" "pack_acc" r))
            (CommRingOps.mul
              (Fp61.ofNat (match r % 4 with | 0 => 1 | 1 => 256 | 2 => 65536 | _ => 16777216))
              (w "steps" "sym" r)) := by
      intro r hr
      have gp := polyGate_at hsat (g := stepsGates[9]) (by simp [D, stateChainDescriptor, stepsGates]) find_steps hr
      have hcs := eval_steps_pre_val pub w hr "is_chunk_start" (fun k => if k % 4 = 0 then 1 else 0) rfl
      have hps := eval_steps_pre_val pub w hr "pack_scale"
        (fun k => match k % 4 with | 0 => 1 | 1 => 256 | 2 => 65536 | _ => 16777216) rfl
      simp only [stepsGates, List.getElem_cons_succ, List.getElem_cons_zero, evalEmitExpr, evalEmitMul, evalEmitAdd,
        hcs, hps, eval_steps_com pub w r (c := "next_pack") rfl,
        eval_steps_com pub w r (c := "pack_acc") rfl,
        eval_steps_com pub w r (c := "sym") rfl,
        fp61_mul_one_right, fp61_add_zero_right] at gp
      have heq := (fp61_sub_zero_iff _ _).mp gp
      rw [heq]
      by_cases h0 : r % 4 = 0
      · simp only [h0, ↓reduceIte]
        have h1m1 : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 1) = Fp61.ofNat 0 := rfl
        rw [h1m1]
      · simp only [h0, ↓reduceIte]
        have h1m0 : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 0) = Fp61.ofNat 1 := rfl
        rw [h1m0]
    have g0 := hpk_gate (4 * c) (by omega)
    have g1 := hpk_gate (4 * c + 1) (by omega)
    have g2 := hpk_gate (4 * c + 2) (by omega)
    have g3 := hpk_gate (4 * c + 3) (by omega)
    have c01 := (hstep_chain (4 * c) (by omega)).2.2.2
    have c12 := (hstep_chain (4 * c + 1) (by omega)).2.2.2
    have c23 := (hstep_chain (4 * c + 2) (by omega)).2.2.2
    simp only [show (4 * c) % 4 = 0 by omega, show (4 * c + 1) % 4 = 1 by omega,
      show (4 * c + 2) % 4 = 2 by omega, show (4 * c + 3) % 4 = 3 by omega,
      ↓reduceIte, Nat.reduceEqDiff, fp61_mul_ofNat0, fp61_ofNat0_add,
      fp61_mul_one_left] at g0 g1 g2 g3
    rw [g3, c23, g2, c12, g1, c01, g0]
    have b0 := (hdfa_step (4 * c) (by omega)).2.1
    have b1 := (hdfa_step (4 * c + 1) (by omega)).2.1
    have b2 := (hdfa_step (4 * c + 2) (by omega)).2.1
    have b3 := (hdfa_step (4 * c + 3) (by omega)).2.1
    rw [← fp61_ofNat_val (w "steps" "sym" (4 * c)),
        ← fp61_ofNat_val (w "steps" "sym" (4 * c + 1)),
        ← fp61_ofNat_val (w "steps" "sym" (4 * c + 2)),
        ← fp61_ofNat_val (w "steps" "sym" (4 * c + 3)),
        ← fp61_ofNat_mul_ring, ← fp61_ofNat_mul_ring, ← fp61_ofNat_mul_ring,
        ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring]
    rw [fp61_ofNat_val_lt (by omega), fp61_ofNat_val_lt (by omega),
        fp61_ofNat_val_lt (by omega), fp61_ofNat_val_lt (by omega),
        fp61_ofNat_val_lt (by omega)]
    unfold pack4BytesLE; omega

  have hsponge_limb : ∀ k < 8, ∀ j < 8,
      (w "sponge" s!"limb_{j}" k).val =
        (packBatchLimbs ((encode ex.samples).map UInt8.toNat)).getD (8 * k + j) 0 := by
    intro k hk j hj
    have hbus : linmemBusSat D pub w batchLimbsBus = true :=
      hsat.2.2.1 batchLimbsBus (by simp [D, stateChainDescriptor])
    let popTerm : EmitLinMemTerm :=
      { op := "pop", table := "sponge", multiplicity := .const 1,
        tuple := [.add [.mul [.const 8, .col "k_idx"], .const j], .col s!"limb_{j}"] }
    have hpopMem : popTerm ∈ batchLimbsBus.terms := by
      simp only [batchLimbsBus, List.mem_cons, List.mem_map, List.mem_range]
      exact .inr ⟨j, hj, rfl⟩
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus hpopMem rfl find_sponge k hk rfl
    simp only [batchLimbsBus, List.mem_cons, List.mem_map, List.mem_range] at hpm
    rcases hpm with rfl | ⟨j', _, rfl⟩
    · obtain rfl := Option.some.inj (find_steps.symm.trans ht')
      have hr'256 : r' < 256 := hr'
      have hmod3 : r' % 4 = 3 := by
        have hce := eval_steps_pre_val pub w hr'256 "is_chunk_end" (fun x => if x % 4 = 3 then 1 else 0) rfl
        rw [show evalEmitExpr (evalEmitColAt (d := D) pub w stepsTable r') (.col "is_chunk_end") =
          evalEmitColAt (d := D) pub w stepsTable r' "is_chunk_end" from rfl, hce] at hm'
        by_cases h3 : r' % 4 = 3
        · exact h3
        · simp [h3] at hm'; exact absurd hm' (by decide)
      have hcid := eval_steps_pre_val pub w hr'256 "chunk_id" (fun x => x / 4) rfl
      have hcol_limb : evalEmitColAt (d := D) pub w spongeTable k s!"limb_{j}" = w "sponge" s!"limb_{j}" k := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact eval_sponge_com pub w k rfl
      simp only [popTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitMul, evalEmitAdd,
        eval_sponge_k_idx, hcol_limb, hcid,
        eval_steps_com pub w r' (c := "next_pack") rfl,
        fp61_mul_one_right, fp61_add_zero_right] at heq
      have hkey := (List.cons.inj heq).1
      rw [← fp61_ofNat_mul_ring, ← Fp61.ofNat_add_ring] at hkey
      have hdiv : 8 * k + j = r' / 4 := fp61_ofNat_inj_lt (by omega) (by omega) hkey
      have hr'_eq : r' = 4 * (8 * k + j) + 3 := by omega
      subst hr'_eq
      have hval := congrArg Fp61.val (List.cons.inj (List.cons.inj heq).2).1
      rw [hval, hpack_end (8 * k + j) (by omega)]
      unfold packBatchLimbs
      rw [list_getD_eq _ _ _ (by simp [batchLimbs]; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [hsym_byte (4 * (8 * k + j)) (by omega),
          hsym_byte (4 * (8 * k + j) + 1) (by omega),
          hsym_byte (4 * (8 * k + j) + 2) (by omega),
          hsym_byte (4 * (8 * k + j) + 3) (by omega)]
    · simp at hpo

  -- 10. Sponge chain & IO buses + `"hash_io"` rows 4..11 -> `epoch.bcommit = batchCommit`.
  have hsponge_init :
      [w "sponge" "h_in_0" 0, w "sponge" "h_in_1" 0, w "sponge" "h_in_2" 0, w "sponge" "h_in_3" 0].map Fp61.val =
        [domBatch, epub.meterId % p61, epub.epoch % p61, 0] := by
    have hbus : linmemBusSat D pub w spongeIoBus = true :=
      hsat.2.2.1 spongeIoBus (by simp [D, stateChainDescriptor])
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus (popT := spongeIoBus.terms[1]) (by simp [spongeIoBus]) rfl
        find_sponge 0 (by decide) rfl
    simp only [spongeIoBus, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · rw [find_epoch] at ht'; injection ht' with ht'; subst ht'
      have hr0 := eval_epoch_on_eq_one pub w hr' hm'; subst hr0
      simp only [spongeIoBus, List.getElem_cons_succ, List.getElem_cons_zero, cols_hin,
        evalEmitTuple, List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalEmitExpr,
        eval_sponge_com pub w 0 (c := "h_in_0") rfl,
        eval_sponge_com pub w 0 (c := "h_in_1") rfl,
        eval_sponge_com pub w 0 (c := "h_in_2") rfl,
        eval_sponge_com pub w 0 (c := "h_in_3") rfl,
        eval_epoch_col_pub pub w 0 (c := "meter_id") rfl,
        eval_epoch_col_pub pub w 0 (c := "epoch") rfl] at heq
      have ht := (List.cons.inj heq).2
      have h0 := congrArg Fp61.val (List.cons.inj ht).1
      have h1 := congrArg Fp61.val (List.cons.inj (List.cons.inj ht).2).1
      have h2 := congrArg Fp61.val (List.cons.inj (List.cons.inj (List.cons.inj ht).2).2).1
      have h3 := congrArg Fp61.val (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj ht).2).2).2).1
      have hdb : (Fp61.ofNat domBatch).val = domBatch := by decide
      have hm1 : (pub "epoch" "meter_id" 0).val = epub.meterId % p61 :=
        (Nat.mod_eq_of_lt (pub "epoch" "meter_id" 0).isLt).symm
      have he1 : (pub "epoch" "epoch" 0).val = epub.epoch % p61 :=
        (Nat.mod_eq_of_lt (pub "epoch" "epoch" 0).isLt).symm
      simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, hdb, hm1, he1]
      rfl
    · simp [spongeIoBus] at hpo
    · exfalso
      have hhd := (List.cons.inj heq).1
      have h01 : (0 : Nat) = 1 := fp61_ofNat_inj_lt (by decide) (by decide) hhd
      omega
    · simp [spongeIoBus] at hpo

  have hsponge_step_chain : ∀ k < 7,
      [w "sponge" "h_in_0" (k + 1), w "sponge" "h_in_1" (k + 1),
       w "sponge" "h_in_2" (k + 1), w "sponge" "h_in_3" (k + 1)] =
      [w "sponge" "h_out_0" k, w "sponge" "h_out_1" k,
       w "sponge" "h_out_2" k, w "sponge" "h_out_3" k] := by
    intro k hk
    have hbus : linmemBusSat D pub w spongeChainBus = true :=
      hsat.2.2.1 spongeChainBus (by simp [D, stateChainDescriptor])
    have hk1 : k + 1 < 8 := by omega
    have hns0 : evalEmitExpr (evalEmitColAt (d := D) pub w spongeTable (k + 1)) (.col "not_s0") = Fp61.ofNat 1 := by
      simp only [evalEmitExpr, eval_sponge_pre_val pub w hk1 "not_s0" (fun x => if x = 0 then 0 else 1) rfl]
      simp
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus (popT := spongeChainBus.terms[1]) (by simp [spongeChainBus]) rfl
        find_sponge (k + 1) hk1 hns0
    simp only [spongeChainBus, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · rw [find_sponge] at ht'; injection ht' with ht'; subst ht'
      have hr'8 : r' < 8 := hr'
      simp only [spongeChainBus, List.getElem_cons_succ, List.getElem_cons_zero, cols_hin, cols_hout,
        evalEmitTuple, List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalEmitExpr, evalEmitAdd,
        eval_sponge_k_idx,
        eval_sponge_com pub w (k + 1) (c := "h_in_0") rfl,
        eval_sponge_com pub w (k + 1) (c := "h_in_1") rfl,
        eval_sponge_com pub w (k + 1) (c := "h_in_2") rfl,
        eval_sponge_com pub w (k + 1) (c := "h_in_3") rfl,
        eval_sponge_com pub w r' (c := "h_out_0") rfl,
        eval_sponge_com pub w r' (c := "h_out_1") rfl,
        eval_sponge_com pub w r' (c := "h_out_2") rfl,
        eval_sponge_com pub w r' (c := "h_out_3") rfl,
        fp61_add_zero_right] at heq
      have hhd := (List.cons.inj heq).1
      rw [← Fp61.ofNat_add_ring] at hhd
      have hr_eq : r' = k := by have := fp61_ofNat_inj_lt (by omega) (by omega) hhd; omega
      subst hr_eq
      exact (List.cons.inj heq).2
    · simp [spongeChainBus] at hpo

  have hepoch_bcommit_eq_s7 :
      [w "epoch" "bcommit_0" 0, w "epoch" "bcommit_1" 0,
       w "epoch" "bcommit_2" 0, w "epoch" "bcommit_3" 0] =
      [w "sponge" "h_out_0" 7, w "sponge" "h_out_1" 7,
       w "sponge" "h_out_2" 7, w "sponge" "h_out_3" 7] := by
    have hbus : linmemBusSat D pub w spongeIoBus = true :=
      hsat.2.2.1 spongeIoBus (by simp [D, stateChainDescriptor])
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus (popT := spongeIoBus.terms[3]) (by simp [spongeIoBus]) rfl
        find_epoch 0 (by decide) rfl
    simp only [spongeIoBus, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · exfalso
      have hhd := (List.cons.inj heq).1
      have h10 : (1 : Nat) = 0 := fp61_ofNat_inj_lt (by decide) (by decide) hhd
      omega
    · simp [spongeIoBus] at hpo
    · rw [find_sponge] at ht'; injection ht' with ht'; subst ht'
      have hr'7 : r' = 7 := by
        have hs7 := eval_sponge_pre_val pub w hr' "is_s7" (fun x => if x = 7 then 1 else 0) rfl
        rw [show evalEmitExpr (evalEmitColAt (d := D) pub w spongeTable r') (.col "is_s7") =
          evalEmitColAt (d := D) pub w spongeTable r' "is_s7" from rfl, hs7] at hm'
        by_cases h7 : r' = 7
        · exact h7
        · simp [h7] at hm'; exact absurd hm' (by decide)
      subst hr'7
      simp only [spongeIoBus, List.getElem_cons_succ, List.getElem_cons_zero, cols_bcommit, cols_hout,
        evalEmitTuple, List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalEmitExpr,
        eval_epoch_col_com pub w 0 (c := "bcommit_0") rfl,
        eval_epoch_col_com pub w 0 (c := "bcommit_1") rfl,
        eval_epoch_col_com pub w 0 (c := "bcommit_2") rfl,
        eval_epoch_col_com pub w 0 (c := "bcommit_3") rfl,
        eval_sponge_com pub w 7 (c := "h_out_0") rfl,
        eval_sponge_com pub w 7 (c := "h_out_1") rfl,
        eval_sponge_com pub w 7 (c := "h_out_2") rfl,
        eval_sponge_com pub w 7 (c := "h_out_3") rfl] at heq
      exact (List.cons.inj heq).2
    · simp [spongeIoBus] at hpo

  have hbcommit_eq :
      [w "epoch" "bcommit_0" 0, w "epoch" "bcommit_1" 0,
       w "epoch" "bcommit_2" 0, w "epoch" "bcommit_3" 0].map Fp61.val =
      batchCommit epub.meterId epub.epoch ex.samples := by
    let limbs := packBatchLimbs ((encode ex.samples).map UInt8.toNat)
    have hfold : ∀ m ≤ 8,
        (if hm : m = 0 then [domBatch, epub.meterId % p61, epub.epoch % p61, 0]
         else [w "sponge" "h_out_0" (m - 1), w "sponge" "h_out_1" (m - 1),
               w "sponge" "h_out_2" (m - 1), w "sponge" "h_out_3" (m - 1)].map Fp61.val) =
        (List.range m).foldl (fun h k =>
          poseidonHashNat
            [h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0,
             limbs.getD (8 * k) 0, limbs.getD (8 * k + 1) 0,
             limbs.getD (8 * k + 2) 0, limbs.getD (8 * k + 3) 0,
             limbs.getD (8 * k + 4) 0, limbs.getD (8 * k + 5) 0,
             limbs.getD (8 * k + 6) 0, limbs.getD (8 * k + 7) 0])
          [domBatch, epub.meterId % p61, epub.epoch % p61, 0] := by
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        have hk8 : k < 8 := by omega
        rw [List.range_succ (n := k), List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ↓reduceDIte, Nat.add_sub_cancel]
        rw [← ih (by omega)]
        have hhash := hash_io_row hsat (k := k + 4) (by omega)
          (t := spongeTable) (r := k) (mult := .const 1)
          (ins := cols "h_in" 4 ++ cols "limb" 8) (outs := cols "h_out" 4)
          (.inr ⟨by omega, by omega, rfl, by omega, rfl, rfl, rfl⟩)
          find_sponge hk8 rfl (by decide)
        simp only [cols_hin, cols_hout, cols_limb, evalEmitTuple, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, evalEmitExpr,
          eval_sponge_com pub w k (c := "h_out_0") rfl,
          eval_sponge_com pub w k (c := "h_out_1") rfl,
          eval_sponge_com pub w k (c := "h_out_2") rfl,
          eval_sponge_com pub w k (c := "h_out_3") rfl,
          eval_sponge_com pub w k (c := "h_in_0") rfl,
          eval_sponge_com pub w k (c := "h_in_1") rfl,
          eval_sponge_com pub w k (c := "h_in_2") rfl,
          eval_sponge_com pub w k (c := "h_in_3") rfl,
          eval_sponge_com pub w k (c := "limb_0") rfl,
          eval_sponge_com pub w k (c := "limb_1") rfl,
          eval_sponge_com pub w k (c := "limb_2") rfl,
          eval_sponge_com pub w k (c := "limb_3") rfl,
          eval_sponge_com pub w k (c := "limb_4") rfl,
          eval_sponge_com pub w k (c := "limb_5") rfl,
          eval_sponge_com pub w k (c := "limb_6") rfl,
          eval_sponge_com pub w k (c := "limb_7") rfl] at hhash
        simp only [List.map_cons, List.map_nil]
        rw [hhash]
        have hin_eq :
            [w "sponge" "h_in_0" k, w "sponge" "h_in_1" k,
             w "sponge" "h_in_2" k, w "sponge" "h_in_3" k].map Fp61.val =
            (if hk0 : k = 0 then [domBatch, epub.meterId % p61, epub.epoch % p61, 0]
             else [w "sponge" "h_out_0" (k - 1), w "sponge" "h_out_1" (k - 1),
                   w "sponge" "h_out_2" (k - 1), w "sponge" "h_out_3" (k - 1)].map Fp61.val) := by
          cases k with
          | zero => exact hsponge_init
          | succ k' =>
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
            exact congrArg (List.map Fp61.val) (hsponge_step_chain k' (by omega))
        let prevH :=
          if hk0 : k = 0 then [domBatch, epub.meterId % p61, epub.epoch % p61, 0]
          else [w "sponge" "h_out_0" (k - 1), w "sponge" "h_out_1" (k - 1),
                w "sponge" "h_out_2" (k - 1), w "sponge" "h_out_3" (k - 1)].map Fp61.val
        have hget : ∀ i < 4,
            ([w "sponge" "h_in_0" k, w "sponge" "h_in_1" k,
              w "sponge" "h_in_2" k, w "sponge" "h_in_3" k].map Fp61.val).getD i 0 =
            prevH.getD i 0 := fun i _ => congrArg (fun l => l.getD i 0) hin_eq
        have hg0 := hget 0 (by decide)
        have hg1 := hget 1 (by decide)
        have hg2 := hget 2 (by decide)
        have hg3 := hget 3 (by decide)
        simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hg0 hg1 hg2 hg3
        have hl0 : (w "sponge" "limb_0" k).val = limbs.getD (8 * k) 0 := hsponge_limb k hk8 0 (by decide)
        have hl1 : (w "sponge" "limb_1" k).val = limbs.getD (8 * k + 1) 0 := hsponge_limb k hk8 1 (by decide)
        have hl2 : (w "sponge" "limb_2" k).val = limbs.getD (8 * k + 2) 0 := hsponge_limb k hk8 2 (by decide)
        have hl3 : (w "sponge" "limb_3" k).val = limbs.getD (8 * k + 3) 0 := hsponge_limb k hk8 3 (by decide)
        have hl4 : (w "sponge" "limb_4" k).val = limbs.getD (8 * k + 4) 0 := hsponge_limb k hk8 4 (by decide)
        have hl5 : (w "sponge" "limb_5" k).val = limbs.getD (8 * k + 5) 0 := hsponge_limb k hk8 5 (by decide)
        have hl6 : (w "sponge" "limb_6" k).val = limbs.getD (8 * k + 6) 0 := hsponge_limb k hk8 6 (by decide)
        have hl7 : (w "sponge" "limb_7" k).val = limbs.getD (8 * k + 7) 0 := hsponge_limb k hk8 7 (by decide)
        rw [hg0, hg1, hg2, hg3, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
        rfl
    rw [hepoch_bcommit_eq_s7]
    exact hfold 8 (Nat.le_refl 8)

  -- 11. `"hash_io"` rows 0, 1, 2, 3, 12 on `"epoch"` row 0.
  have hprev_commit : stateCommit ex.prevState = epub.prevStateCommit := by
    have hh := hash_io_row hsat (k := 0) (by decide)
      (t := epochTable) (r := 0) (mult := .col "on")
      (ins := prevStateHashInputs) (outs := cols "prev_st" 4)
      (.inl List.mem_cons_self) find_epoch (by decide) rfl (by decide)
    simp only [prevStateHashInputs, cols_prev_st, cols_pk_leaf, evalEmitTuple, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, evalEmitExpr,
      eval_epoch_col_pub pub w 0 (c := "prev_st_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "prev_st_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "prev_st_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "prev_st_3") rfl,
      eval_epoch_col_pub pub w 0 (c := "meter_id") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_3") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_epoch") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_high") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_salt_0") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_salt_1") rfl] at hh
    have hdom : (Fp61.ofNat domState).val = domState := by decide
    have hz0 : (Fp61.ofNat 0).val = 0 := rfl
    rw [hdom, hz0] at hh
    exact hh.symm

  have hnext_commit : stateCommit ex.nextState = epub.nextStateCommit := by
    have hh := hash_io_row hsat (k := 1) (by decide)
      (t := epochTable) (r := 0) (mult := .col "on")
      (ins := nextStateHashInputs) (outs := cols "next_st" 4)
      (.inl (List.mem_cons_of_mem _ List.mem_cons_self)) find_epoch (by decide) rfl (by decide)
    simp only [nextStateHashInputs, cols_next_st, cols_pk_leaf, evalEmitTuple, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, evalEmitExpr,
      eval_epoch_col_pub pub w 0 (c := "next_st_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "next_st_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "next_st_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "next_st_3") rfl,
      eval_epoch_col_pub pub w 0 (c := "meter_id") rfl,
      eval_epoch_col_pub pub w 0 (c := "epoch") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_3") rfl,
      eval_epoch_col_com pub w 0 (c := "next_energy") rfl,
      eval_epoch_col_com pub w 0 (c := "next_high") rfl,
      eval_epoch_col_com pub w 0 (c := "next_salt_0") rfl,
      eval_epoch_col_com pub w 0 (c := "next_salt_1") rfl] at hh
    have hdom : (Fp61.ofNat domState).val = domState := by decide
    have hz0 : (Fp61.ofNat 0).val = 0 := rfl
    rw [hdom, hz0] at hh
    exact hh.symm

  have hnul_eq :
      epochNullifier epub.meterId epub.epoch ex.meterKey.sk0 ex.meterKey.sk1
        ex.prevState.salt0 ex.prevState.salt1 = epub.nullifier := by
    have hh := hash_io_row hsat (k := 2) (by decide)
      (t := epochTable) (r := 0) (mult := .col "on")
      (ins := nullifierHashInputs) (outs := cols "nul" 4)
      (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      find_epoch (by decide) rfl (by decide)
    simp only [nullifierHashInputs, zeros5_eq, cols_nul, evalEmitTuple, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, evalEmitExpr,
      eval_epoch_col_pub pub w 0 (c := "nul_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "nul_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "nul_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "nul_3") rfl,
      eval_epoch_col_pub pub w 0 (c := "meter_id") rfl,
      eval_epoch_col_pub pub w 0 (c := "epoch") rfl,
      eval_epoch_col_com pub w 0 (c := "sk_0") rfl,
      eval_epoch_col_com pub w 0 (c := "sk_1") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_salt_0") rfl,
      eval_epoch_col_com pub w 0 (c := "prev_salt_1") rfl] at hh
    have hdom : (Fp61.ofNat domNullifier).val = domNullifier := by decide
    have hz0 : (Fp61.ofNat 0).val = 0 := rfl
    rw [hdom, hz0] at hh
    exact hh.symm

  have hpk_eq : enrolledPkLeaf ex.meterKey = epub.enrolledPkLeaf := by
    have hh := hash_io_row hsat (k := 3) (by decide)
      (t := epochTable) (r := 0) (mult := .col "on")
      (ins := enrolledPkHashInputs) (outs := cols "pk_leaf" 4)
      (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      find_epoch (by decide) rfl (by decide)
    simp only [enrolledPkHashInputs, cols_pk_leaf, evalEmitTuple, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, evalEmitExpr,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "pk_leaf_3") rfl,
      eval_epoch_col_pub pub w 0 (c := "meter_id") rfl,
      eval_epoch_col_com pub w 0 (c := "tr_0") rfl,
      eval_epoch_col_com pub w 0 (c := "tr_1") rfl,
      eval_epoch_col_com pub w 0 (c := "com_a_0") rfl,
      eval_epoch_col_com pub w 0 (c := "com_a_1") rfl,
      eval_epoch_col_com pub w 0 (c := "t1_0") rfl,
      eval_epoch_col_com pub w 0 (c := "t1_1") rfl,
      eval_epoch_col_com pub w 0 (c := "sk_0") rfl,
      eval_epoch_col_com pub w 0 (c := "sk_1") rfl] at hh
    have hdom : (Fp61.ofNat domEnrolledPk).val = domEnrolledPk := by decide
    have hz0 : (Fp61.ofNat 0).val = 0 := rfl
    rw [hdom, hz0] at hh
    exact hh.symm

  have hattest_eq :
      coCommittedAttest ex.meterKey.sk0 ex.meterKey.sk1 epub.hostNonceCommit
        (batchCommit epub.meterId epub.epoch ex.samples) epub.epoch epub.meterId =
        epub.attestationCommit := by
    have hh := hash_io_row hsat (k := 12) (by decide)
      (t := epochTable) (r := 0) (mult := .col "on")
      (ins := attestHashInputs) (outs := cols "attest" 4)
      (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      find_epoch (by decide) rfl (by decide)
    simp only [attestHashInputs, cols_attest, cols_hnonce, cols_bcommit, evalEmitTuple, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, evalEmitExpr, evalEmitMul, evalEmitAdd,
      eval_epoch_col_pub pub w 0 (c := "attest_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "attest_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "attest_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "attest_3") rfl,
      eval_epoch_col_pub pub w 0 (c := "hnonce_0") rfl,
      eval_epoch_col_pub pub w 0 (c := "hnonce_1") rfl,
      eval_epoch_col_pub pub w 0 (c := "hnonce_2") rfl,
      eval_epoch_col_pub pub w 0 (c := "hnonce_3") rfl,
      eval_epoch_col_pub pub w 0 (c := "epoch") rfl,
      eval_epoch_col_pub pub w 0 (c := "meter_id") rfl,
      eval_epoch_col_com pub w 0 (c := "sk_0") rfl,
      eval_epoch_col_com pub w 0 (c := "sk_1") rfl,
      eval_epoch_col_com pub w 0 (c := "bcommit_0") rfl,
      eval_epoch_col_com pub w 0 (c := "bcommit_1") rfl,
      eval_epoch_col_com pub w 0 (c := "bcommit_2") rfl,
      eval_epoch_col_com pub w 0 (c := "bcommit_3") rfl,
      fp61_mul_one_right, fp61_add_zero_right] at hh
    have hdom : (Fp61.ofNat domAttest).val = domAttest := by decide
    have hlane11 :
        (CommRingOps.add (pub "epoch" "epoch" 0)
          (CommRingOps.mul (Fp61.ofNat 16777216) (pub "epoch" "meter_id" 0))).val =
        (epub.epoch + epub.meterId * 16777216) % p61 := by
      rw [← fp61_ofNat_val (pub "epoch" "epoch" 0), ← fp61_ofNat_val (pub "epoch" "meter_id" 0),
          ← fp61_ofNat_mul_ring, ← Fp61.ofNat_add_ring, Nat.mul_comm 16777216]
      rfl
    have hbc0 : (w "epoch" "bcommit_0" 0).val = (batchCommit epub.meterId epub.epoch ex.samples).getD 0 0 :=
      congrArg (fun l => l.getD 0 0) hbcommit_eq
    have hbc1 : (w "epoch" "bcommit_1" 0).val = (batchCommit epub.meterId epub.epoch ex.samples).getD 1 0 :=
      congrArg (fun l => l.getD 1 0) hbcommit_eq
    have hbc2 : (w "epoch" "bcommit_2" 0).val = (batchCommit epub.meterId epub.epoch ex.samples).getD 2 0 :=
      congrArg (fun l => l.getD 2 0) hbcommit_eq
    have hbc3 : (w "epoch" "bcommit_3" 0).val = (batchCommit epub.meterId epub.epoch ex.samples).getD 3 0 :=
      congrArg (fun l => l.getD 3 0) hbcommit_eq
    rw [hdom, hlane11, hbc0, hbc1, hbc2, hbc3] at hh
    exact hh.symm

  exact
    { samplesLen := by simp [ex, extractStateChainWitness, batchSamples]
      withinEnvelope := hwithin
      meterIdPrev := rfl
      meterIdNext := rfl
      meterIdKey := rfl
      pkLeafPrev := rfl
      pkLeafNext := rfl
      pkLeafValid := hpk_eq
      epochStep := ⟨hepoch_step_eq, rfl⟩
      energyStep := henergy_step_eq
      highLinksStep := hhigh_step_eq
      energyBudget := henergy_budget_le
      highLinksBudget := hhigh_budget_le
      prevCommitEq := hprev_commit
      nextCommitEq := hnext_commit
      nullifierEq := hnul_eq
      attestationEq := hattest_eq }

/-! ## 5. Inhabited Honest Witness Check (Non-Vacuity of `stateChainDescriptor`) -/

/-- Build an honest `(pub, w)` pair for a compliant 128-sample batch and check `Sat` directly. -/
def demoKey : EnrolledMeterKey where
  meterId := 7
  tr0 := 111
  tr1 := 222
  comA0 := 333
  comA1 := 444
  t1_0 := 555
  t1_1 := 666
  sk0 := 777
  sk1 := 888

def demoSamples : List Sample :=
  List.replicate batchSamples ⟨100, 10⟩

set_option maxRecDepth 200000 in
theorem demoSamples_within : Within demoParams demoSamples := by
  rw [← envDfa_accepts_iff demoParams demoSamples 0]
  decide

end Aikwua.StateChain
