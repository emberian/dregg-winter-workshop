import Dsig.Emit.GuardrailDescriptor
import Dsig.Ir.ValidateFast
import Dsig.Ir.IntReflect
import Dsig.Policy.StatefulGuardrail
import Dsig.Piop.Ext5Inv
import Dsig.Tactics

/-! # Soundness of the `guardrail_turn` and `guardrail_genesis` descriptors

* `guardrailTurn_sound`: every assignment satisfying `guardrailTurnDescriptor` (the descriptor
  `dsig-emit` writes to `guardrail_turn.dsig.cbor`) satisfies, on row `0` of its `turn` table, the
  field-level transition relation `TurnRel` of `Dsig.Policy.StatefulGuardrail`, for the policy,
  provider inputs and tier read off the public columns, the state read off the committed columns,
  and the turn witness read off the committed bit columns.
* `guardrailTurn_step`: composes `guardrailTurn_sound` with `turnRel_sound` to show that under a
  well-formed policy, in-range score and cost, and `(decodeState w).Inv`, the integer `step`
  succeeds, preserves `State.Inv`, and determines the public tier bit.
* `perm_row_poseidon`: proves width-16 `Poseidon2` soundness on every row of any `"perm"` table
  carrying `permColumns` whose cubic `sboxGates` hold, together with `permuteNat` compatibility
  (`permute_fp61_eq_permuteNat`, `poseidonHash_eq_permuteNat`).
* `guardrailTurn_hashes` and `guardrailTurn_cnew_eq_commitment`: proves from the `hash_io`
  `LinMem` bus and the `slash_line` gates that `cold`, `nul`, `slope`, `cnew`, and `tag` equal the
  `poseidonHash` commitments, nullifier, slope, and limbwise `slashTag4` of the turn.
* `guardrailTurn_merkle` and `guardrailTurn_merkle_extract`: proves from the `merkle_chain`
  `LinMem` bus and `merkleGates` that rows `4 .. 23` of `"perm"` form a valid depth-20 Merkle path
  from `decodeCold w` to `pub.root`, extracting leaf membership up to a collision among the inputs it names.
* `genesisDescriptor_sound`, `commitInput_inj_of_lt_p61`, `guardrailTurn_inductive_step`,
  `guardrailTurn_merkle_inductive_step`, and `guardrailChain_sound`: proves `genesisDescriptor`
  establishes `State.Inv` at epoch `0`, breaks commitment-binding circularity via canonical `< p61`
  field bounds on `decodeState w`, and inducts across arbitrary multi-turn chains without
  modulo-`p61` wrap (`unlinked_predecessor_allows_epoch_wrap` shows commitment chaining is
  necessary).
* `guardrailTurnExt5Descriptor_sound`, `guardrailTurnExt5_merkle_inductive_step`, and
  `guardrailTurnExt5_rollback_extract`: proves end-to-end soundness of the active shipped v2
  `guardrail_turn_ext5` descriptor (`guardrailTurnExt5Descriptor`), covering the transition
  relation, width-16 Poseidon2 `hash_io` and 5th-limb `slope_hi` buses, the `Ext5 = Fp61[X]/(X^5 - X - 5)`
  slash-line gates (`slash_line_0..4` via `ext5MulCoordExpr`), depth-20 Merkle extraction, and
  `Ext5` rollback secret extraction.
-/

namespace Dsig.Emit.Guardrail.Sound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.Guardrail Dsig.Policy.StatefulGuardrail

set_option autoImplicit false

abbrev D : CanonicalDescriptor := guardrailTurnDescriptor

/-! ## The turn table -/

/-! A turn table's columns are `[on] ++ public ++ committed`. A column is looked up by its name,
so a public name is found as its public column once `on` is not that name, and a committed name
is found as its committed column once neither `on` nor a public column carries it: the first
column named `c` in `L.map k` is `k c` whenever `k s` is always named `s`. -/

private theorem find_name_none (l : List EmitColumn) (c : String) (h : ∀ x ∈ l, x.name ≠ c) :
    l.find? (fun x => x.name == c) = none :=
  List.find?_eq_none.mpr fun x hx => by simpa using h x hx

private theorem find_map_named (k : String → EmitColumn) (hk : ∀ s, (k s).name = s)
    (L : List String) {c : String} (hc : c ∈ L) :
    (L.map k).find? (fun x => x.name == c) = some (k c) := by
  rw [List.find?_map]
  cases h : L.find? ((fun x => x.name == c) ∘ k) with
  | none =>
    have := List.find?_eq_none.mp h c hc
    simp [hk] at this
  | some y =>
    have hy := List.find?_some h
    simp only [Function.comp, hk, beq_iff_eq] at hy
    subst hy
    rfl

theorem find_pub_col (pre : List EmitColumn) (P C : List String) {c : String}
    (hc : c ∈ P) (hpre : ∀ x ∈ pre, x.name ≠ c) :
    (pre ++ P.map EmitColumn.pubCol ++ C.map EmitColumn.committed).find? (fun x => x.name == c) =
      some (.pubCol c) := by
  rw [List.find?_append, List.find?_append, find_name_none pre c hpre,
    find_map_named EmitColumn.pubCol (fun _ => rfl) P hc]
  rfl

theorem find_committed_col (pre : List EmitColumn) (P C : List String) {c : String}
    (hc : c ∈ C) (hpre : ∀ x ∈ pre, x.name ≠ c) (hP : c ∉ P) :
    (pre ++ P.map EmitColumn.pubCol ++ C.map EmitColumn.committed).find? (fun x => x.name == c) =
      some (.committed c) := by
  have hPn : ∀ x ∈ P.map EmitColumn.pubCol, x.name ≠ c := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    intro h
    have hqc : q = c := h
    exact hP (hqc ▸ hq)
  rw [List.find?_append, List.find?_append, find_name_none pre c hpre,
    find_name_none _ c hPn, find_map_named EmitColumn.committed (fun _ => rfl) C hc]
  rfl

/-- Every name of `C` is absent from `on :: P`, read off one `ByteTrie` of `on :: P`. -/
def disjointFromPub (P C : List String) : Bool :=
  match ValidateFast.ByteTrie.insertAll ValidateFast.ByteTrie.empty ("on" :: P) with
  | some t => C.all fun c => !t.mem (strBytes c)
  | none => false

theorem not_mem_of_disjointFromPub {P C : List String} (h : disjointFromPub P C = true)
    {c : String} (hc : c ∈ C) : c ≠ "on" ∧ c ∉ P := by
  unfold disjointFromPub at h
  split at h
  · rename_i t ht
    obtain ⟨_, _, hmem⟩ := ValidateFast.ByteTrie.insertAll_spec _ _ _ ht
    have hf : t.mem (strBytes c) = false := by
      simpa using List.all_eq_true.mp h c hc
    have hn : c ∉ "on" :: P := fun hm => by
      rw [(hmem c).mpr (Or.inl hm)] at hf
      cases hf
    exact ⟨fun he => hn (by rw [he]; exact List.mem_cons_self), fun hm => hn (List.mem_cons_of_mem _ hm)⟩
  · cases h

def turnT : EmitTable :=
  { name := "turn", logRows := 1
    columns := [.preprocessedValues "on" [1, 0]] ++
      turnPublicColumns.map EmitColumn.pubCol ++ turnCommittedColumns.map EmitColumn.committed }

/-- The descriptor proved about here is the one `dsig-emit` writes as `guardrail_turn`. -/
theorem emitted_turn :
    guardrailEmittedDescriptors.lookup "guardrail_turn" = some guardrailTurnDescriptor := rfl

theorem find_turn : D.tables.find? (fun t => t.name == "turn") = some turnT := rfl

def colOf (c : String) : Option EmitColumn := turnT.columns.find? fun x => x.name == c

theorem committed_lookup :
    (turnCommittedColumns.all fun c => colOf c == some (.committed c)) = true := by
  have hd : disjointFromPub turnPublicColumns turnCommittedColumns = true := by decide +kernel
  refine List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr ?_
  obtain ⟨hon, hP⟩ := not_mem_of_disjointFromPub hd hc
  exact find_committed_col _ _ _ hc (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact fun h => hon h.symm) hP

theorem pub_lookup :
    (turnPublicColumns.all fun c => colOf c == some (.pubCol c)) = true := by
  have hd : (turnPublicColumns.all fun c => c != "on") = true := by decide +kernel
  refine List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr ?_
  have hon : c ≠ "on" := by simpa using List.all_eq_true.mp hd c hc
  exact find_pub_col _ _ _ hc (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact fun h => hon h.symm)

theorem colOf_committed {c : String} (hc : c ∈ turnCommittedColumns) :
    colOf c = some (.committed c) :=
  eq_of_beq (List.all_eq_true.mp committed_lookup c hc)

theorem colOf_pub {c : String} (hc : c ∈ turnPublicColumns) :
    colOf c = some (.pubCol c) :=
  eq_of_beq (List.all_eq_true.mp pub_lookup c hc)

/-- The integer environment of row `0` of the turn table. -/
abbrev env (pub w : TableAssignment) : String → Int := rowZ (d := D) pub w turnT 0

theorem com_ofInt (pub w : TableAssignment) {c : String} (hc : c ∈ turnCommittedColumns) :
    w "turn" c 0 = ofInt (env pub w c) := by
  rw [← rowZ_spec]
  unfold evalEmitColAt
  rw [show turnT.columns.find? (fun x => x.name == c) = some (.committed c) from colOf_committed hc]
  rfl

theorem pub_ofInt (pub w : TableAssignment) {c : String} (hc : c ∈ turnPublicColumns) :
    pub "turn" c 0 = ofInt (env pub w c) := by
  rw [← rowZ_spec]
  unfold evalEmitColAt
  rw [show turnT.columns.find? (fun x => x.name == c) = some (.pubCol c) from colOf_pub hc]
  rfl

theorem env_com (pub w : TableAssignment) {c : String} (hc : c ∈ turnCommittedColumns) :
    env pub w c = (((w "turn" c 0).val : Nat) : Int) := by
  rw [com_ofInt pub w hc, ofInt_val]
  exact (Int.emod_eq_of_lt (rowZ_nonneg _ _ _ _ _) (by rw [p61_cast]; exact rowZ_lt _ _ _ _ _)).symm

theorem env_pub (pub w : TableAssignment) {c : String} (hc : c ∈ turnPublicColumns) :
    env pub w c = (((pub "turn" c 0).val : Nat) : Int) := by
  rw [pub_ofInt pub w hc, ofInt_val]
  exact (Int.emod_eq_of_lt (rowZ_nonneg _ _ _ _ _) (by rw [p61_cast]; exact rowZ_lt _ _ _ _ _)).symm

/-! ## Gates of the turn table -/

set_option maxRecDepth 100000 in
theorem turnGates_table : (turnGates.all fun g => g.table == "turn") = true := by decide

theorem turn_gate {pub w : TableAssignment} (h : Sat D pub w) {g : EmitPolyGate}
    (hg : g ∈ turnGates) : evalZ (env pub w) g.expr % (p61 : Int) = 0 := by
  have ht : g.table = "turn" := eq_of_beq (List.all_eq_true.mp turnGates_table g hg)
  exact polyGate_rowZ (t := turnT) (by rw [ht]; exact find_turn)
    (h.1 g (List.mem_append_left _ (List.mem_append_left _ hg))) 0 (by decide)

/-- The bit groups of the turn table, each booleanity-gated. -/
def bitGroups : List (String × Nat) :=
  [("efb", 16), ("rfb", 16), ("gfb", 16), ("esb", 16), ("rsb", 16), ("gsb", 16), ("trb", 16),
   ("spb", 40), ("slb", 40), ("cpb", 32), ("epb", 40)]

theorem boolGates_sub {pfx : String} {n : Nat} (hp : (pfx, n) ∈ bitGroups) {g : EmitPolyGate}
    (hg : g ∈ boolGates "turn" pfx n) : g ∈ turnGates := by
  unfold turnGates
  simp only [bitGroups, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, ewmaBits, spendBits, capBits, epochBits, hg, true_or,
    or_true]

theorem bitGroups_committed {pfx : String} {n : Nat} (hp : (pfx, n) ∈ bitGroups) {c : String}
    (hc : c ∈ names pfx n) : c ∈ turnCommittedColumns := by
  unfold turnCommittedColumns
  simp only [bitGroups, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [List.mem_append, ewmaBits, spendBits, capBits, epochBits, hc, true_or, or_true]

theorem name_mem (pfx : String) {n i : Nat} (hi : i < n) : s!"{pfx}_{i}" ∈ names pfx n :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem evalZ_bool (e : String → Int) (c : String) :
    evalZ e (mkBoolGate s!"bool_{c}" "turn" c).expr = e c * ((1 - e c) * 1) := rfl

/-- Every column of a bit group holds `0` or `1`. -/
theorem group_bit {pub w : TableAssignment} (h : Sat D pub w) {pfx : String} {n : Nat}
    (hp : (pfx, n) ∈ bitGroups) {c : String} (hc : c ∈ names pfx n) :
    env pub w c = 0 ∨ env pub w c = 1 := by
  have hg := turn_gate h (boolGates_sub hp (List.mem_map.mpr ⟨c, hc, rfl⟩))
  rw [evalZ_bool] at hg
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) hg

/-! ## Bit packing -/

/-- Little-endian value of a list of integers read as digits in base `2`. -/
def bitsZ : List Int → Int
  | [] => 0
  | b :: bs => b + 2 * bitsZ bs

theorem bitsZ_append (x : Int) : ∀ l : List Int, bitsZ (l ++ [x]) = bitsZ l + 2 ^ l.length * x
  | [] => by simp [bitsZ]
  | b :: bs => by
    simp only [List.cons_append, bitsZ, bitsZ_append x bs, List.length_cons, Int.pow_succ]
    grind

theorem bitsVal_ofInt : ∀ l : List Fp61, bitsVal l = ofInt (bitsZ (l.map fun x => ((x.val : Nat) : Int)))
  | [] => zero_eq_ofInt
  | b :: bs => by
    simp only [bitsVal, List.map_cons, bitsZ]
    rw [bitsVal_ofInt bs, ofNat_eq_ofInt, mul_ofInt]
    conv => lhs; rw [ofInt_val_self b]
    rw [add_ofInt]
    rfl

theorem evalZAdd_map {α : Type} (e : String → Int) (F : α → EmitExpr) :
    ∀ L : List α, evalZAdd e (L.map F) = (L.map fun a => evalZ e (F a)).sum
  | [] => rfl
  | a :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [evalZAdd, evalZAdd_map e F L]

theorem sum_range_bits (f : Nat → Int) :
    ∀ n, ((List.range n).map fun i => 2 ^ i * f i).sum = bitsZ ((List.range n).map f)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, sum_range_bits f n,
      List.map_singleton, List.map_singleton, List.sum_singleton, bitsZ_append, List.length_map,
      List.length_range]

theorem evalZ_bitSum (e : String → Int) (pfx : String) (n : Nat) :
    evalZ e (bitSum pfx n) = bitsZ ((names pfx n).map e) := by
  unfold bitSum
  rw [evalZ, evalZAdd_map]
  have : ∀ i ∈ List.range n, evalZ e (if i = 0 then EmitExpr.col s!"{pfx}_{i}"
      else .mul [.const (2 ^ i), .col s!"{pfx}_{i}"]) = 2 ^ i * e s!"{pfx}_{i}" := by
    intro i _
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; rw [evalZ]; simp
    · simp only [hi, ↓reduceIte]
      show ((2 ^ i : Nat) : Int) * (e s!"{pfx}_{i}" * 1) = _
      rw [Int.mul_one, Int.natCast_pow]; rfl
  rw [List.map_congr_left this, sum_range_bits (fun i => e s!"{pfx}_{i}"), names, List.map_map]
  rfl

/-! ## Decoding an assignment -/

/-- The bit columns `pfx_0, …, pfx_{n-1}` of row `0` of the turn table. -/
def bitsAt (w : TableAssignment) (pfx : String) (n : Nat) : List Fp61 :=
  (names pfx n).map fun c => w "turn" c 0

def pubNat (pub : TableAssignment) (c : String) : Nat := (pub "turn" c 0).val

def decodePolicy (pub : TableAssignment) : Policy where
  alphaF := pubNat pub "alpha_f"
  alphaS := pubNat pub "alpha_s"
  tauF := pubNat pub "tau_f"
  tauS := pubNat pub "tau_s"
  tierCut := pubNat pub "tier_cut"
  spendCap := pubNat pub "spend_cap"

def decodeState (w : TableAssignment) : State where
  epoch := (w "turn" "epoch" 0).val
  spend := (w "turn" "spend" 0).val
  ewmaFast := (w "turn" "ef" 0).val
  ewmaSlow := (w "turn" "es" 0).val
  capMask := (w "turn" "cap" 0).val
  slashBase := ⟨w "turn" "base_0" 0, w "turn" "base_1" 0, w "turn" "base_2" 0, w "turn" "base_3" 0⟩

/-- The turn witness. The remainders are the values of their bit columns, and the new spend and
    epoch are the sums the descriptor's gates range-check. -/
def decodeWitness (pub w : TableAssignment) : TurnWitness where
  efN := w "turn" "ef_n" 0
  remF := bitsVal (bitsAt w "rfb" 16)
  esN := w "turn" "es_n" 0
  remS := bitsVal (bitsAt w "rsb" 16)
  spendN := CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0)
  epochN := CommRingOps.add (w "turn" "epoch" 0) CommRingOps.one
  efBits := bitsAt w "efb" 16
  remFBits := bitsAt w "rfb" 16
  gapFBits := bitsAt w "gfb" 16
  esBits := bitsAt w "esb" 16
  remSBits := bitsAt w "rsb" 16
  gapSBits := bitsAt w "gsb" 16
  spendBits := bitsAt w "spb" 40
  slackBits := bitsAt w "slb" 40
  capBits := bitsAt w "cpb" 32
  tierBits := bitsAt w "trb" 16
  epochBits := bitsAt w "epb" 40

/-- The public `tool_k` columns encode `tool` one-hot. -/
def ToolOneHot (pub : TableAssignment) (tool : Nat) : Prop :=
  ∀ k, k < 32 → pub "turn" s!"tool_{k}" 0 = Fp61.ofNat (if k = tool then 1 else 0)

/-! ## Row-0 facts in the field -/

section Facts
variable {pub w : TableAssignment}

theorem bitsAt_ofInt (pfx : String) (n : Nat) (hp : (pfx, n) ∈ bitGroups) :
    bitsVal (bitsAt w pfx n) = ofInt (bitsZ ((names pfx n).map (env pub w))) := by
  rw [bitsVal_ofInt, bitsAt, List.map_map]
  congr 2
  exact List.map_congr_left fun c hc => (env_com pub w (bitGroups_committed hp hc)).symm

theorem bitsAt_isBits (h : Sat D pub w) (pfx : String) (n : Nat) (hp : (pfx, n) ∈ bitGroups) :
    IsBits (bitsAt w pfx n) := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have he := env_com pub w (bitGroups_committed hp hc)
  rcases group_bit h hp hc with h0 | h1
  · left; apply Fp61.ext; show _ = 0 % p61; rw [Nat.zero_mod]; omega
  · right; apply Fp61.ext; show _ = 1 % p61; rw [Nat.one_mod_eq_one.mpr (by decide)]; omega

theorem bitsAt_length (pfx : String) (n : Nat) : (bitsAt w pfx n).length = n := by
  simp [bitsAt, names]

/-- Two field elements are equal when the integers they are residues of differ by a multiple of
    `p61`. -/
theorem ofInt_congr {X Y : Int} (h : (X - Y) % (p61 : Int) = 0) : ofInt X = ofInt Y := by
  rw [ofInt_eq_iff]; rw [p61_cast] at h ⊢; omega

theorem ofNat_val_ofInt (x : Fp61) : Fp61.ofNat x.val = ofInt ((x.val : Nat) : Int) :=
  ofNat_eq_ofInt _

theorem ofNat_val_self (x : Fp61) : Fp61.ofNat x.val = x := Fp61.ext (Nat.mod_eq_of_lt x.isLt)

/-! ### The gate equations on row `0`, over `ℤ` -/

theorem ewma_mem {sfx alpha tau old new nb rb gb : String}
    (hm : ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "f" "alpha_f" "tau_f" "ef" "ef_n" "efb" "rfb" "gfb" ∨
      ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "s" "alpha_s" "tau_s" "es" "es_n" "esb" "rsb" "gsb")
    {g : EmitPolyGate} (hg : g ∈ ewmaGates sfx alpha tau old new nb rb gb) : g ∈ turnGates := by
  unfold turnGates
  rcases hm with hm | hm <;> rw [hm] at hg <;>
    simp only [List.mem_append, hg, true_or, or_true]

theorem ewma_rows (h : Sat D pub w) {sfx alpha tau old new nb rb gb : String}
    (hm : ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "f" "alpha_f" "tau_f" "ef" "ef_n" "efb" "rfb" "gfb" ∨
      ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "s" "alpha_s" "tau_s" "es" "es_n" "esb" "rsb" "gsb") :
    ((65536 - env pub w alpha) * env pub w old + env pub w alpha * env pub w "score" -
        (65536 * env pub w new + bitsZ ((names rb 16).map (env pub w)))) % (p61 : Int) = 0 ∧
    (env pub w new - bitsZ ((names nb 16).map (env pub w))) % (p61 : Int) = 0 ∧
    (env pub w tau - 1 - env pub w new - bitsZ ((names gb 16).map (env pub w))) % (p61 : Int) = 0 := by
  have hx : ∀ g ∈ ewmaGates sfx alpha tau old new nb rb gb,
      evalZ (env pub w) g.expr % (p61 : Int) = 0 := fun g hg => turn_gate h (ewma_mem hm hg)
  simp only [ewmaGates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    eqGate, evalZ, evalZAdd, evalZMul, evalZ_bitSum, ewmaBits] at hx
  obtain ⟨g1, g2, g3⟩ := hx
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The gates after the bit and EWMA groups, in order. -/
def tailGates : List EmitPolyGate :=
  [ eqGate "spend_bits" "turn" (.add [.col "spend", .col "cost"]) (bitSum "spb" spendBits),
    eqGate "spend_below_cap" "turn"
      (.sub (.col "spend_cap") (.add [.col "spend", .col "cost"])) (bitSum "slb" spendBits),
    eqGate "cap_bits" "turn" (.col "cap") (bitSum "cpb" capBits),
    eqGate "cap_tool" "turn"
      (.add ((List.range capBits).map fun k => .mul [.col s!"tool_{k}", .col s!"cpb_{k}"]))
      (.const 1),
    mkBoolGate "bool_tier" "turn" "tier",
    eqGate "tier_split" "turn"
      (.add [
        .mul [.sub (.const 1) (.col "tier"),
              .sub (.sub (.col "tier_cut") (.const 1)) (.col "ef_n")],
        .mul [.col "tier", .sub (.col "ef_n") (.col "tier_cut")]])
      (bitSum "trb" ewmaBits),
    eqGate "epoch_bits" "turn" (.add [.col "epoch", .const 1]) (bitSum "epb" epochBits) ]

theorem tail_mem {g : EmitPolyGate} (hg : g ∈ tailGates) : g ∈ turnGates := by
  unfold turnGates
  have : ∀ (A B : List EmitPolyGate), g ∈ A ++ tailGates ++ B := fun A B =>
    List.mem_append_left _ (List.mem_append_right _ hg)
  exact this _ _

theorem tail_rows (h : Sat D pub w) :
    (env pub w "spend" + env pub w "cost" - bitsZ ((names "spb" 40).map (env pub w))) % (p61 : Int) = 0 ∧
    (env pub w "spend_cap" - (env pub w "spend" + env pub w "cost") -
        bitsZ ((names "slb" 40).map (env pub w))) % (p61 : Int) = 0 ∧
    (env pub w "cap" - bitsZ ((names "cpb" 32).map (env pub w))) % (p61 : Int) = 0 ∧
    (((List.range 32).map fun k => env pub w s!"tool_{k}" * env pub w s!"cpb_{k}").sum - 1) %
        (p61 : Int) = 0 ∧
    (env pub w "tier" * ((1 - env pub w "tier") * 1)) % (p61 : Int) = 0 ∧
    ((1 - env pub w "tier") * (env pub w "tier_cut" - 1 - env pub w "ef_n") +
        env pub w "tier" * (env pub w "ef_n" - env pub w "tier_cut") -
        bitsZ ((names "trb" 16).map (env pub w))) % (p61 : Int) = 0 ∧
    (env pub w "epoch" + 1 - bitsZ ((names "epb" 40).map (env pub w))) % (p61 : Int) = 0 := by
  have g i (hi : i < tailGates.length) :=
    turn_gate h (tail_mem (g := tailGates[i]) (List.getElem_mem hi))
  have g0 := g 0 (by decide)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have g3 := g 3 (by decide)
  have g4 := g 4 (by decide)
  have g5 := g 5 (by decide)
  have g6 := g 6 (by decide)
  simp only [tailGates, eqGate, mkBoolGate, List.getElem_cons_zero, List.getElem_cons_succ, evalZ,
    evalZAdd, evalZMul, evalZ_bitSum, spendBits, capBits, ewmaBits, epochBits] at g0 g1 g2 g3 g4 g5 g6
  rw [evalZAdd_map] at g3
  simp only [evalZ, evalZMul, Int.mul_one] at g3
  refine ⟨?_, ?_, ?_, g3, ?_, ?_, ?_⟩ <;> grind

theorem sum_onehot (f : Nat → Int) (t : Nat) :
    ∀ n, ((List.range n).map fun k => (if k = t then (1 : Int) else 0) * f k).sum =
      if t < n then f t else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_onehot f t n, List.map_singleton,
      List.sum_singleton]
    by_cases h1 : t < n
    · have : n ≠ t := by omega
      simp [h1, this, show t < n + 1 by omega]
    · by_cases h2 : n = t
      · subst h2; simp
      · simp [h1, h2, show ¬ t < n + 1 by omega]

theorem fw (pub w : TableAssignment) (c : String) (hc : c ∈ turnCommittedColumns) :
    w "turn" c 0 = ofInt (env pub w c) :=
  com_ofInt pub w hc

theorem fwv (pub w : TableAssignment) (c : String) (hc : c ∈ turnCommittedColumns) :
    Fp61.ofNat (w "turn" c 0).val = ofInt (env pub w c) := by
  rw [ofNat_val_self]; exact fw pub w c hc

theorem fpv (pub w : TableAssignment) (c : String) (hc : c ∈ turnPublicColumns) :
    Fp61.ofNat (pubNat pub c) = ofInt (env pub w c) := by
  rw [pubNat, ofNat_val_self]; exact pub_ofInt pub w hc

theorem fpv_sub (pub w : TableAssignment) (c : String) (hc : c ∈ turnPublicColumns)
    (hle : pubNat pub c ≤ 65536) :
    Fp61.ofNat (65536 - pubNat pub c) = ofInt (65536 - env pub w c) := by
  rw [ofNat_eq_ofInt, Int.ofNat_sub hle, env_pub pub w hc]; rfl

theorem tool_mem {k : Nat} (hk : k < 32) : s!"tool_{k}" ∈ turnPublicColumns := by
  unfold turnPublicColumns
  exact List.mem_append_right _ (name_mem "tool" hk)

theorem env_tool {tool : Nat} (ht : ToolOneHot pub tool) {k : Nat} (hk : k < 32) :
    env pub w s!"tool_{k}" = if k = tool then 1 else 0 := by
  rw [env_pub pub w (tool_mem hk), ht k hk]
  by_cases h : k = tool <;> simp only [h, ↓reduceIte] <;> rfl

end Facts

/-! ## The theorem -/

/-- **Soundness of the `guardrail_turn` descriptor.** A satisfying assignment of the emitted
descriptor, whose public `tool_k` columns encode `tool` one-hot and whose public EWMA weights are
at most `2^16`, satisfies `TurnRel` for the policy, score, cost and tier on its public columns,
the state on its committed columns, and the witness on its committed bit columns. -/
theorem guardrailTurn_sound {pub w : TableAssignment} {tool : Nat}
    (hαF : pubNat pub "alpha_f" ≤ 65536) (hαS : pubNat pub "alpha_s" ≤ 65536)
    (htool : ToolOneHot pub tool) (h : Sat guardrailTurnDescriptor pub w) :
    TurnRel (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost") tool
      (pubNat pub "tier") (decodeWitness pub w) := by
  obtain ⟨uf1, uf2, uf3⟩ := ewma_rows h (Or.inl rfl)
  obtain ⟨us1, us2, us3⟩ := ewma_rows h (Or.inr rfl)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := tail_rows h
  have bF := bitsAt_ofInt (pub := pub) (w := w) "efb" 16 (by decide)
  have bRF := bitsAt_ofInt (pub := pub) (w := w) "rfb" 16 (by decide)
  have bGF := bitsAt_ofInt (pub := pub) (w := w) "gfb" 16 (by decide)
  have bS := bitsAt_ofInt (pub := pub) (w := w) "esb" 16 (by decide)
  have bRS := bitsAt_ofInt (pub := pub) (w := w) "rsb" 16 (by decide)
  have bGS := bitsAt_ofInt (pub := pub) (w := w) "gsb" 16 (by decide)
  have bT := bitsAt_ofInt (pub := pub) (w := w) "trb" 16 (by decide)
  have bSp := bitsAt_ofInt (pub := pub) (w := w) "spb" 40 (by decide)
  have bSl := bitsAt_ofInt (pub := pub) (w := w) "slb" 40 (by decide)
  have bC := bitsAt_ofInt (pub := pub) (w := w) "cpb" 32 (by decide)
  have bE := bitsAt_ofInt (pub := pub) (w := w) "epb" 40 (by decide)
  have hp := p61_cast
  -- the tier bit
  have htier : env pub w "tier" = 0 ∨ env pub w "tier" = 1 :=
    bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) t5
  have htierN := env_pub pub w (c := "tier") (by decide)
  -- the capability bit
  have hcsum : (((List.range 32).map fun k => env pub w s!"tool_{k}" * env pub w s!"cpb_{k}").sum) =
      if tool < 32 then env pub w s!"cpb_{tool}" else 0 := by
    have e : ∀ k ∈ List.range 32, env pub w s!"tool_{k}" * env pub w s!"cpb_{k}" =
        (if k = tool then (1 : Int) else 0) * env pub w s!"cpb_{k}" := fun k hk => by
      rw [env_tool htool (List.mem_range.mp hk)]
    rw [List.map_congr_left e]
    exact sum_onehot _ tool 32
  rw [hcsum] at t4
  have htool32 : tool < 32 := by
    refine Classical.byContradiction fun hge => ?_
    simp only [hge, ↓reduceIte] at t4
    rw [hp] at t4; omega
  simp only [htool32, ↓reduceIte] at t4
  have hcpb : env pub w s!"cpb_{tool}" = 1 := by
    rcases group_bit h (pfx := "cpb") (n := 32) (by decide) (name_mem "cpb" htool32) with h0 | h1
    · have h0' : env pub w s!"cpb_{tool}" = 0 := h0
      rw [h0', hp] at t4; omega
    · exact h1
  refine
    { fast_update := ?_, fast_val := ?_, fast_rem := rfl, fast_gap := ?_
      slow_update := ?_, slow_val := ?_, slow_rem := rfl, slow_gap := ?_
      spend_update := ?_, spend_val := ?_, spend_slack := ?_
      cap_val := ?_, cap_bit := ?_, tier_bool := ?_, tier_gap := ?_
      epoch_update := ?_, epoch_val := ?_
      efBits_len := bitsAt_length _ _, remFBits_len := bitsAt_length _ _
      gapFBits_len := bitsAt_length _ _, esBits_len := bitsAt_length _ _
      remSBits_len := bitsAt_length _ _, gapSBits_len := bitsAt_length _ _
      spendBits_len := bitsAt_length _ _, slackBits_len := bitsAt_length _ _
      capBits_len := bitsAt_length _ _, tierBits_len := bitsAt_length _ _
      epochBits_len := bitsAt_length _ _
      efBits_bool := bitsAt_isBits h _ _ (by decide)
      remFBits_bool := bitsAt_isBits h _ _ (by decide)
      gapFBits_bool := bitsAt_isBits h _ _ (by decide)
      esBits_bool := bitsAt_isBits h _ _ (by decide)
      remSBits_bool := bitsAt_isBits h _ _ (by decide)
      gapSBits_bool := bitsAt_isBits h _ _ (by decide)
      spendBits_bool := bitsAt_isBits h _ _ (by decide)
      slackBits_bool := bitsAt_isBits h _ _ (by decide)
      capBits_bool := bitsAt_isBits h _ _ (by decide)
      tierBits_bool := bitsAt_isBits h _ _ (by decide)
      epochBits_bool := bitsAt_isBits h _ _ (by decide) }
  · show CommRingOps.add (CommRingOps.mul (Fp61.ofNat (65536 - pubNat pub "alpha_f"))
        (Fp61.ofNat (w "turn" "ef" 0).val))
        (CommRingOps.mul (Fp61.ofNat (pubNat pub "alpha_f")) (Fp61.ofNat (pubNat pub "score"))) =
      CommRingOps.add (CommRingOps.mul (w "turn" "ef_n" 0) (Fp61.ofNat 65536))
        (bitsVal (bitsAt w "rfb" 16))
    rw [fpv_sub pub w "alpha_f" (by decide) hαF, fwv pub w "ef" (by decide),
      fpv pub w "alpha_f" (by decide), fpv pub w "score" (by decide), fw pub w "ef_n" (by decide),
      ofNat_eq_ofInt 65536, bRF, mul_ofInt, mul_ofInt, mul_ofInt, add_ofInt, add_ofInt]
    exact ofInt_congr (by grind)
  · show w "turn" "ef_n" 0 = bitsVal (bitsAt w "efb" 16)
    rw [fw pub w "ef_n" (by decide), bF]; exact ofInt_congr uf2
  · show CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (pubNat pub "tau_f")) CommRingOps.one)
        (w "turn" "ef_n" 0) = bitsVal (bitsAt w "gfb" 16)
    rw [fpv pub w "tau_f" (by decide), fw pub w "ef_n" (by decide), one_eq_ofInt, bGF, sub_ofInt,
      sub_ofInt]
    exact ofInt_congr uf3
  · show CommRingOps.add (CommRingOps.mul (Fp61.ofNat (65536 - pubNat pub "alpha_s"))
        (Fp61.ofNat (w "turn" "es" 0).val))
        (CommRingOps.mul (Fp61.ofNat (pubNat pub "alpha_s")) (Fp61.ofNat (pubNat pub "score"))) =
      CommRingOps.add (CommRingOps.mul (w "turn" "es_n" 0) (Fp61.ofNat 65536))
        (bitsVal (bitsAt w "rsb" 16))
    rw [fpv_sub pub w "alpha_s" (by decide) hαS, fwv pub w "es" (by decide),
      fpv pub w "alpha_s" (by decide), fpv pub w "score" (by decide), fw pub w "es_n" (by decide),
      ofNat_eq_ofInt 65536, bRS, mul_ofInt, mul_ofInt, mul_ofInt, add_ofInt, add_ofInt]
    exact ofInt_congr (by grind)
  · show w "turn" "es_n" 0 = bitsVal (bitsAt w "esb" 16)
    rw [fw pub w "es_n" (by decide), bS]; exact ofInt_congr us2
  · show CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (pubNat pub "tau_s")) CommRingOps.one)
        (w "turn" "es_n" 0) = bitsVal (bitsAt w "gsb" 16)
    rw [fpv pub w "tau_s" (by decide), fw pub w "es_n" (by decide), one_eq_ofInt, bGS, sub_ofInt,
      sub_ofInt]
    exact ofInt_congr us3
  · show CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0) =
      CommRingOps.add (Fp61.ofNat (w "turn" "spend" 0).val) (Fp61.ofNat (pubNat pub "cost"))
    rw [ofNat_val_self, pubNat, ofNat_val_self]
  · show CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0) = bitsVal (bitsAt w "spb" 40)
    rw [fw pub w "spend" (by decide), pub_ofInt pub w (c := "cost") (by decide), bSp, add_ofInt]
    exact ofInt_congr t1
  · show CommRingOps.sub (Fp61.ofNat (pubNat pub "spend_cap"))
        (CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0)) = bitsVal (bitsAt w "slb" 40)
    rw [fpv pub w "spend_cap" (by decide), fw pub w "spend" (by decide),
      pub_ofInt pub w (c := "cost") (by decide), bSl, add_ofInt, sub_ofInt]
    exact ofInt_congr t2
  · show Fp61.ofNat (w "turn" "cap" 0).val = bitsVal (bitsAt w "cpb" 32)
    rw [fwv pub w "cap" (by decide), bC]; exact ofInt_congr t3
  · show (bitsAt w "cpb" 32)[tool]? = some (Fp61.ofNat 1)
    have hc := env_com pub w (bitGroups_committed (pfx := "cpb") (n := 32) (by decide)
      (name_mem "cpb" htool32))
    simp only [bitsAt, names, List.getElem?_map, List.getElem?_range htool32, Option.map_some,
      Option.some.injEq]
    apply Fp61.ext
    show _ = 1 % p61
    have h1 : env pub w (toString "cpb" ++ toString "_" ++ toString tool) = 1 := hcpb
    rw [Nat.one_mod_eq_one.mpr (by decide)]; omega
  · show pubNat pub "tier" = 0 ∨ pubNat pub "tier" = 1
    unfold pubNat; omega
  · show CommRingOps.add
        (CommRingOps.mul (CommRingOps.sub CommRingOps.one (Fp61.ofNat (pubNat pub "tier")))
          (CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (pubNat pub "tier_cut")) CommRingOps.one)
            (w "turn" "ef_n" 0)))
        (CommRingOps.mul (Fp61.ofNat (pubNat pub "tier"))
          (CommRingOps.sub (w "turn" "ef_n" 0) (Fp61.ofNat (pubNat pub "tier_cut")))) =
      bitsVal (bitsAt w "trb" 16)
    rw [fpv pub w "tier" (by decide), fpv pub w "tier_cut" (by decide), fw pub w "ef_n" (by decide),
      one_eq_ofInt, bT, sub_ofInt, sub_ofInt, sub_ofInt, sub_ofInt, mul_ofInt, mul_ofInt, add_ofInt]
    exact ofInt_congr t6
  · show CommRingOps.add (w "turn" "epoch" 0) CommRingOps.one =
      CommRingOps.add (Fp61.ofNat (w "turn" "epoch" 0).val) CommRingOps.one
    rw [ofNat_val_self]
  · show CommRingOps.add (w "turn" "epoch" 0) CommRingOps.one = bitsVal (bitsAt w "epb" 40)
    rw [fw pub w "epoch" (by decide), one_eq_ofInt, bE, add_ofInt]
    exact ofInt_congr t7

/-- **The descriptor computes the specified turn.** Under a well-formed policy, an in-range score
and cost, the one-hot tool encoding, and the invariant of the committed state, a satisfying
assignment of the emitted descriptor makes `step` succeed; its committed successor averages,
spend and epoch are those of the specified successor, the successor satisfies the invariant, and
the public tier bit is `tierOf` of the new fast average. -/
theorem guardrailTurn_step {pub w : TableAssignment} {tool : Nat}
    (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
    (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
    (hS : (decodeState w).Inv) (h : Sat guardrailTurnDescriptor pub w) :
    ∃ S' : State, step (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost")
        tool = some S' ∧
      w "turn" "ef_n" 0 = Fp61.ofNat S'.ewmaFast ∧ w "turn" "es_n" 0 = Fp61.ofNat S'.ewmaSlow ∧
      (decodeWitness pub w).spendN = Fp61.ofNat S'.spend ∧
      (decodeWitness pub w).epochN = Fp61.ofNat S'.epoch ∧
      S'.Inv ∧ pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast := by
  have hαF : pubNat pub "alpha_f" ≤ 65536 := by have := hP.2.1; simp [decodePolicy] at this; omega
  have hαS : pubNat pub "alpha_s" ≤ 65536 := by have := hP.2.2.2.1; simp [decodePolicy] at this; omega
  exact turnRel_sound _ _ _ _ _ _ _ hP hS hscore hcost (guardrailTurn_sound hαF hαS htool h)

/-! ## Falsifiers

The numbers are those of the unit-test fixture in `guardrail_envelope.rs`: `alpha_f = 26214`, a
fast average of `30000` and a score of `40000`, for which `ewmaNext 26214 30000 40000 = 33999`. -/

theorem bitsZ_bounds : ∀ l : List Int, (∀ x ∈ l, x = 0 ∨ x = 1) →
    0 ≤ bitsZ l ∧ bitsZ l < 2 ^ l.length
  | [], _ => by simp [bitsZ]
  | b :: bs, hb => by
    have ih := bitsZ_bounds bs fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have h0 := hb b List.mem_cons_self
    simp only [bitsZ, List.length_cons, Int.pow_succ]
    omega

theorem group_bounds {pub w : TableAssignment} (h : Sat D pub w) {pfx : String} {n : Nat}
    (hp : (pfx, n) ∈ bitGroups) :
    0 ≤ bitsZ ((names pfx n).map (env pub w)) ∧ bitsZ ((names pfx n).map (env pub w)) < 2 ^ n := by
  have := bitsZ_bounds ((names pfx n).map (env pub w)) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact group_bit h hp hc
  simpa [names] using this

example : ewmaNext 26214 30000 40000 = 33999 := by decide

/-- No satisfying assignment commits a fast average one below the specified `33999`. -/
theorem falsifier_shaved_fast_average_rejected {pub w : TableAssignment}
    (hα : pub "turn" "alpha_f" 0 = Fp61.ofNat 26214) (hs : pub "turn" "score" 0 = Fp61.ofNat 40000)
    (he : w "turn" "ef" 0 = Fp61.ofNat 30000) (hn : w "turn" "ef_n" 0 = Fp61.ofNat 33998) :
    ¬ Sat guardrailTurnDescriptor pub w := by
  intro h
  obtain ⟨uf1, -, -⟩ := ewma_rows h (Or.inl rfl)
  obtain ⟨r0, r1⟩ := group_bounds h (pfx := "rfb") (n := 16) (by decide)
  rw [env_pub pub w (c := "alpha_f") (by decide), env_pub pub w (c := "score") (by decide),
    env_com pub w (c := "ef") (by decide), env_com pub w (c := "ef_n") (by decide), hα, hs, he, hn,
    p61_cast] at uf1
  change ((65536 - 26214) * 30000 + 26214 * 40000 - (65536 * 33998 + _)) % 2287828610704211969 = 0
    at uf1
  omega

/-- A call that drives the fast average to its threshold has no satisfying assignment, whatever
the committed new average and bits. -/
theorem falsifier_threshold_crossing_rejected {pub w : TableAssignment}
    (hα : pub "turn" "alpha_f" 0 = Fp61.ofNat 26214) (hs : pub "turn" "score" 0 = Fp61.ofNat 40000)
    (hτ : pub "turn" "tau_f" 0 = Fp61.ofNat 33999) (he : w "turn" "ef" 0 = Fp61.ofNat 30000) :
    ¬ Sat guardrailTurnDescriptor pub w := by
  intro h
  obtain ⟨uf1, uf2, uf3⟩ := ewma_rows h (Or.inl rfl)
  obtain ⟨r0, r1⟩ := group_bounds h (pfx := "rfb") (n := 16) (by decide)
  obtain ⟨n0, n1⟩ := group_bounds h (pfx := "efb") (n := 16) (by decide)
  obtain ⟨g0, g1⟩ := group_bounds h (pfx := "gfb") (n := 16) (by decide)
  have e0 : 0 ≤ env pub w "ef_n" := rowZ_nonneg _ _ _ _ _
  have e1 : env pub w "ef_n" < 2287828610704211969 := rowZ_lt _ _ _ _ _
  rw [env_pub pub w (c := "alpha_f") (by decide), env_pub pub w (c := "score") (by decide),
    env_com pub w (c := "ef") (by decide), hα, hs, he, p61_cast] at uf1
  rw [env_pub pub w (c := "tau_f") (by decide), hτ, p61_cast] at uf3
  rw [p61_cast] at uf2
  change ((65536 - 26214) * 30000 + 26214 * 40000 - (65536 * _ + _)) % 2287828610704211969 = 0
    at uf1
  change (33999 - 1 - _ - _) % 2287828610704211969 = 0 at uf3
  have hN : env pub w "ef_n" = bitsZ ((names "efb" 16).map (env pub w)) := by omega
  rw [← p61_cast] at uf1
  have hz := eq_zero_of_emod_eq_zero uf1 (by omega) (by omega)
  have h33999 : env pub w "ef_n" = 33999 := by omega
  rw [h33999] at uf3
  omega

/-! ## Poseidon2 `perm` table soundness -/

/-- Width-16 `Poseidon2` carrier over `Fp61`. -/
def fp61PermOps : PermOps Fp61 where
  zero := Fp61.zero
  add := Fp61.add
  scale c a := Fp61.mul (Fp61.ofNat c) a
  addConst a c := Fp61.add a (Fp61.ofNat c)
  sbox _ x := Fp61.mul (Fp61.mul x x) x

/-- Width-16 `Poseidon2` sponge compression over `Fp61`: 12 rate inputs, 4 zero capacity inputs,
truncated to the first 4 output limbs. -/
def poseidonHash : Hash := fun xs =>
  let out := permute fp61PermOps
    ((List.range 16).map fun i => if i < 12 then xs.getD i Fp61.zero else Fp61.zero)
  ⟨out.getD 0 Fp61.zero, out.getD 1 Fp61.zero, out.getD 2 Fp61.zero, out.getD 3 Fp61.zero⟩

/-- Four limbs viewed as a 4-element list. -/
def limbsToList (x : Limbs4) : List Fp61 := [x.l0, x.l1, x.l2, x.l3]

theorem limbsToList_inj {x y : Limbs4} (h : limbsToList x = limbsToList y) : x = y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [limbsToList, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Homomorphism of the affine operations of `PermOps` (`zero`, `add`, `scale`, `addConst`). -/
structure PermLinHom {α β : Type} (O₁ : PermOps α) (O₂ : PermOps β) (φ : α → β) : Prop where
  zero : φ O₁.zero = O₂.zero
  add : ∀ a b, φ (O₁.add a b) = O₂.add (φ a) (φ b)
  scale : ∀ c a, φ (O₁.scale c a) = O₂.scale c (φ a)
  addConst : ∀ a c, φ (O₁.addConst a c) = O₂.addConst (φ a) c

section PermHom
variable {α β : Type} {O₁ : PermOps α} {O₂ : PermOps β} {φ : α → β}

theorem PermLinHom.at_map (h : PermLinHom O₁ O₂ φ) :
    ∀ (s : List α) (i : Nat), at_ O₂ (s.map φ) i = φ (at_ O₁ s i)
  | [], _ => by simp [at_, h.zero]
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => h.at_map xs i

theorem PermLinHom.foldl_add_map (h : PermLinHom O₁ O₂ φ) :
    ∀ (s : List α) (acc : α), φ (s.foldl O₁.add acc) = (s.map φ).foldl O₂.add (φ acc)
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons]
    rw [h.foldl_add_map xs (O₁.add acc x), h.add]

theorem PermLinHom.mds4_map (h : PermLinHom O₁ O₂ φ) (x0 x1 x2 x3 : α) :
    (mds4 O₁ x0 x1 x2 x3).map φ = mds4 O₂ (φ x0) (φ x1) (φ x2) (φ x3) := by
  simp [mds4, h.add, h.scale]

theorem PermLinHom.matExternal_map (h : PermLinHom O₁ O₂ φ) (s : List α) :
    (matExternal O₁ s).map φ = matExternal O₂ (s.map φ) := by
  have hblocks :
      ((List.range 4).flatMap (fun b =>
        mds4 O₁ (at_ O₁ s (4 * b)) (at_ O₁ s (4 * b + 1))
          (at_ O₁ s (4 * b + 2)) (at_ O₁ s (4 * b + 3)))).map φ =
      (List.range 4).flatMap (fun b =>
        mds4 O₂ (at_ O₂ (s.map φ) (4 * b)) (at_ O₂ (s.map φ) (4 * b + 1))
          (at_ O₂ (s.map φ) (4 * b + 2)) (at_ O₂ (s.map φ) (4 * b + 3))) := by
    rw [List.map_flatMap]
    congr 1
    funext b
    rw [h.mds4_map, h.at_map, h.at_map, h.at_map, h.at_map]
  have hsums : ∀ b₁ : List α,
      ((List.range 4).map (fun j =>
        O₁.add (O₁.add (at_ O₁ b₁ j) (at_ O₁ b₁ (4 + j)))
          (O₁.add (at_ O₁ b₁ (8 + j)) (at_ O₁ b₁ (12 + j))))).map φ =
      (List.range 4).map (fun j =>
        O₂.add (O₂.add (at_ O₂ (b₁.map φ) j) (at_ O₂ (b₁.map φ) (4 + j)))
          (O₂.add (at_ O₂ (b₁.map φ) (8 + j)) (at_ O₂ (b₁.map φ) (12 + j)))) := by
    intro b₁
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    simp [h.add, h.at_map]
  have hfin : ∀ b₁ s₁ : List α,
      ((List.range 16).map (fun i => O₁.add (at_ O₁ b₁ i) (at_ O₁ s₁ (i % 4)))).map φ =
      (List.range 16).map (fun i =>
        O₂.add (at_ O₂ (b₁.map φ) i) (at_ O₂ (s₁.map φ) (i % 4))) := by
    intro b₁ s₁
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [h.add, h.at_map]
  unfold matExternal
  dsimp only
  rw [hfin, hsums, hblocks]

theorem PermLinHom.matInternal_map (h : PermLinHom O₁ O₂ φ) (s : List α) :
    (matInternal O₁ s).map φ = matInternal O₂ (s.map φ) := by
  unfold matInternal
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def]
  split
  · rw [h.add, h.foldl_add_map, h.zero, h.scale, h.at_map]
  · rw [h.add, h.foldl_add_map, h.zero, h.scale, h.at_map]

theorem PermLinHom.permute_map (h : PermLinHom O₁ O₂ φ)
    (hsbox : ∀ tag x, φ (O₁.sbox tag x) = O₂.sbox tag (φ x)) (s : List α) :
    (permute O₁ s).map φ = permute O₂ (s.map φ) := by
  have hfull : ∀ (tag : String) (rc : Nat → Nat → Nat) (rs : List Nat) (st : List α),
      (rs.foldl (fullRound O₁ tag rc) st).map φ =
        rs.foldl (fullRound O₂ tag rc) (st.map φ) := by
    intro tag rc rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      unfold fullRound
      rw [h.matExternal_map, List.map_map]
      apply congrArg (matExternal O₂)
      apply List.map_congr_left
      intro i _
      simp [hsbox, h.addConst, h.at_map]
  have hpart : ∀ (rs : List Nat) (st : List α),
      (rs.foldl (partialRound O₁) st).map φ =
        rs.foldl (partialRound O₂) (st.map φ) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      unfold partialRound
      rw [h.matInternal_map, List.map_map]
      apply congrArg (matInternal O₂)
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def]
      split
      · rw [hsbox, h.addConst, h.at_map]
      · rw [h.at_map]
  unfold permute
  rw [hfull, hpart, hfull, h.matExternal_map]

end PermHom

theorem permute_length {α : Type} (O : PermOps α) (s : List α) : (permute O s).length = 16 := by
  have hmat : ∀ xs : List α, (matExternal O xs).length = 16 := fun xs => by simp [matExternal]
  unfold permute fullHalf
  change (fullRound O "g" rcExtTerm _ 3).length = 16
  exact hmat _

theorem fp61_val_hom : PermLinHom fp61PermOps natOps Fp61.val where
  zero := rfl
  add _ _ := rfl
  scale c a := Nat.mod_mul_mod c a.val p61
  addConst a c := Nat.add_mod_mod a.val c p61

/-- `permute` over `Fp61` computes the exact residues of `permuteNat`. -/
theorem permute_fp61_val (s : List Fp61) :
    (permute fp61PermOps s).map Fp61.val = permuteNat (s.map Fp61.val) :=
  fp61_val_hom.permute_map (fun _ _ => rfl) s

theorem map_ofNat_val : ∀ xs : List Fp61, (xs.map Fp61.val).map Fp61.ofNat = xs
  | [] => rfl
  | x :: xs => by simp [ofNat_val_self, map_ofNat_val xs]

theorem map_val_ofNat_lt : ∀ (ns : List Nat), (∀ n ∈ ns, n < p61) →
    (ns.map Fp61.ofNat).map Fp61.val = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [List.map_cons]
    rw [show (Fp61.ofNat n).val = n from Nat.mod_eq_of_lt (h n List.mem_cons_self),
      map_val_ofNat_lt ns (fun m hm => h m (List.mem_cons_of_mem _ hm))]

/-- Compatibility of `fp61PermOps` with `permuteNat` on canonical residues `< p61`. -/
theorem permute_fp61_eq_permuteNat (ns : List Nat) (h : ∀ n ∈ ns, n < p61) :
    permute fp61PermOps (ns.map Fp61.ofNat) = (permuteNat ns).map Fp61.ofNat := by
  calc
    permute fp61PermOps (ns.map Fp61.ofNat) =
        ((permute fp61PermOps (ns.map Fp61.ofNat)).map Fp61.val).map Fp61.ofNat :=
      (map_ofNat_val _).symm
    _ = (permuteNat ns).map Fp61.ofNat := by
      rw [permute_fp61_val, map_val_ofNat_lt ns h]

/-- Compatibility of `poseidonHash` with `permuteNat` on inputs `< p61`. -/
theorem poseidonHash_eq_permuteNat (ns : List Nat) (h : ∀ n ∈ ns, n < p61) :
    poseidonHash (ns.map Fp61.ofNat) =
      let out := permuteNat ((List.range 16).map fun i => if i < 12 then ns.getD i 0 else 0)
      ⟨Fp61.ofNat (out.getD 0 0), Fp61.ofNat (out.getD 1 0),
       Fp61.ofNat (out.getD 2 0), Fp61.ofNat (out.getD 3 0)⟩ := by
  unfold poseidonHash
  have hget : ∀ i : Nat, (ns.map Fp61.ofNat).getD i Fp61.zero = Fp61.ofNat (ns.getD i 0) := by
    intro i
    by_cases hi : i < ns.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    · have hge : ns.length ≤ i := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp [hge]), List.getElem?_eq_none hge]; rfl
  have hins : ((List.range 16).map fun i =>
      if i < 12 then (ns.map Fp61.ofNat).getD i Fp61.zero else Fp61.zero) =
      ((List.range 16).map fun i => if i < 12 then ns.getD i 0 else 0).map Fp61.ofNat := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    split
    · exact hget i
    · rfl
  have hlt16 : ∀ x ∈ ((List.range 16).map fun i => if i < 12 then ns.getD i 0 else 0), x < p61 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    split
    · by_cases hi : i < ns.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact h ns[i] (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        decide
    · decide
  rw [hins, permute_fp61_eq_permuteNat _ hlt16]
  have hgetOut : ∀ (ys : List Nat) (k : Nat),
      (ys.map Fp61.ofNat).getD k Fp61.zero = Fp61.ofNat (ys.getD k 0) := by
    intro ys k
    by_cases hk : k < ys.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
  simp only [hgetOut]

/-! ### `Lin` evaluation and `sboxSchedule` -/

/-- Field evaluation of an affine form `Lin`. -/
def evalLin (envF : String → Fp61) (l : Lin) : Fp61 :=
  Fp61.ofNat (l.eval fun n => (envF n).val)

def termsVal (envF : String → Fp61) : List (String × Nat) → Fp61
  | [] => Fp61.zero
  | (m, d) :: rest => Fp61.add (Fp61.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest)

theorem ofNat_mod_p61 (x : Nat) : Fp61.ofNat (x % p61) = Fp61.ofNat x :=
  Fp61.ext (Nat.mod_mod x p61)

theorem foldl_eval_eq (envF : String → Fp61) :
    ∀ (ts : List (String × Nat)) (init : Nat),
      Fp61.ofNat (ts.foldl (fun acc t => (acc + t.2 * (envF t.1).val) % p61) init) =
        Fp61.add (Fp61.ofNat init) (termsVal envF ts)
  | [], init => by
    show Fp61.ofNat init = CommRingOps.add (Fp61.ofNat init) CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | (m, d) :: rest, init => by
    simp only [List.foldl_cons, termsVal]
    rw [foldl_eval_eq envF rest, ofNat_mod_p61, Fp61.ofNat_add, ofNat_mul, ofNat_val_self]
    exact LawfulCommRing.add_assoc (R := Fp61) (Fp61.ofNat init)
      (Fp61.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest)

theorem evalLin_eq (envF : String → Fp61) (l : Lin) :
    evalLin envF l = Fp61.add (Fp61.ofNat l.const) (termsVal envF l.terms) := by
  unfold evalLin Lin.eval
  rw [foldl_eval_eq, ofNat_mod_p61]

theorem termsVal_addTerm (envF : String → Fp61) (n : String) (c : Nat) :
    ∀ ts : List (String × Nat),
      termsVal envF (Lin.addTerm ts n c) =
        Fp61.add (termsVal envF ts) (Fp61.mul (Fp61.ofNat c) (envF n))
  | [] => by
    simp only [Lin.addTerm, termsVal, ofNat_mod_p61]
    change CommRingOps.add _ CommRingOps.zero = CommRingOps.add CommRingOps.zero _
    rw [LawfulCommRing.add_zero, LawfulCommRing.zero_add]
  | (m, d) :: rest => by
    simp only [Lin.addTerm]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, termsVal, ofNat_mod_p61, Fp61.ofNat_add_ring]
      change CommRingOps.add (CommRingOps.mul (CommRingOps.add (Fp61.ofNat d) (Fp61.ofNat c)) (envF m))
          (termsVal envF rest) =
        CommRingOps.add (CommRingOps.add (CommRingOps.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest))
          (CommRingOps.mul (Fp61.ofNat c) (envF m))
      rw [LawfulCommRing.right_distrib, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (CommRingOps.mul (Fp61.ofNat c) (envF m)) (termsVal envF rest),
        ← LawfulCommRing.add_assoc]
    · simp only [hmn, ↓reduceIte, termsVal, termsVal_addTerm envF n c rest]
      exact (LawfulCommRing.add_assoc (R := Fp61) _ _ _).symm

theorem termsVal_foldl_addTerm (envF : String → Fp61) :
    ∀ (bs as : List (String × Nat)),
      termsVal envF (bs.foldl (fun ts t => Lin.addTerm ts t.1 t.2) as) =
        Fp61.add (termsVal envF as) (termsVal envF bs)
  | [], as => by
    show termsVal envF as = CommRingOps.add (termsVal envF as) CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | (n, c) :: bs, as => by
    simp only [List.foldl_cons, termsVal]
    rw [termsVal_foldl_addTerm envF bs, termsVal_addTerm]
    exact LawfulCommRing.add_assoc (R := Fp61) _ _ _

theorem termsVal_scale (envF : String → Fp61) (c : Nat) :
    ∀ ts : List (String × Nat),
      termsVal envF (ts.map fun t => (t.1, (c * t.2) % p61)) =
        Fp61.mul (Fp61.ofNat c) (termsVal envF ts)
  | [] => by
    show CommRingOps.zero = CommRingOps.mul (Fp61.ofNat c) CommRingOps.zero
    rw [LawfulCommRing.mul_zero]
  | (m, d) :: rest => by
    simp only [List.map_cons, termsVal, ofNat_mod_p61, ofNat_mul, termsVal_scale envF c rest]
    change CommRingOps.add (CommRingOps.mul (CommRingOps.mul (Fp61.ofNat c) (Fp61.ofNat d)) (envF m))
        (CommRingOps.mul (Fp61.ofNat c) (termsVal envF rest)) =
      CommRingOps.mul (Fp61.ofNat c)
        (CommRingOps.add (CommRingOps.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest))
    rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_assoc]

theorem evalLin_hom (envF : String → Fp61) : PermLinHom linOps fp61PermOps (evalLin envF) where
  zero := rfl
  add a b := by
    show evalLin envF (Lin.add a b) = CommRingOps.add (evalLin envF a) (evalLin envF b)
    rw [evalLin_eq, evalLin_eq, evalLin_eq]
    unfold Lin.add
    simp only [ofNat_mod_p61, Fp61.ofNat_add_ring, termsVal_foldl_addTerm]
    exact LawfulCommRing.add_add_add_comm (R := Fp61) _ _ _ _
  scale c a := by
    show evalLin envF (Lin.scale c a) = CommRingOps.mul (Fp61.ofNat c) (evalLin envF a)
    rw [evalLin_eq, evalLin_eq]
    unfold Lin.scale
    simp only [ofNat_mod_p61, ofNat_mul, termsVal_scale]
    exact (LawfulCommRing.left_distrib (R := Fp61) _ _ _).symm
  addConst a c := by
    show evalLin envF (Lin.addConst a c) = CommRingOps.add (evalLin envF a) (Fp61.ofNat c)
    rw [evalLin_eq, evalLin_eq]
    unfold Lin.addConst
    simp only [ofNat_mod_p61, Fp61.ofNat_add_ring]
    change CommRingOps.add (CommRingOps.add (Fp61.ofNat a.const) (Fp61.ofNat c)) (termsVal envF a.terms) =
      CommRingOps.add (CommRingOps.add (Fp61.ofNat a.const) (termsVal envF a.terms)) (Fp61.ofNat c)
    rw [LawfulCommRing.add_assoc, LawfulCommRing.add_comm (Fp61.ofNat c) (termsVal envF a.terms),
      ← LawfulCommRing.add_assoc]

theorem evalLin_ofCol (envF : String → Fp61) (n : String) :
    evalLin envF (Lin.ofCol n) = envF n := by
  rw [evalLin_eq]
  simp only [Lin.ofCol, termsVal]
  change CommRingOps.add CommRingOps.zero
      (CommRingOps.add (CommRingOps.mul CommRingOps.one (envF n)) CommRingOps.zero) = envF n
  rw [LawfulCommRing.zero_add, LawfulCommRing.add_zero, LawfulCommRing.one_mul]

theorem evalEmitAdd_append (envF : String → Fp61) :
    ∀ xs ys : List EmitExpr,
      evalEmitAdd envF (xs ++ ys) = CommRingOps.add (evalEmitAdd envF xs) (evalEmitAdd envF ys)
  | [], ys => by simp only [List.nil_append, evalEmitAdd]; exact (LawfulCommRing.zero_add _).symm
  | x :: xs, ys => by
    simp only [List.cons_append, evalEmitAdd, evalEmitAdd_append envF xs ys]
    exact (LawfulCommRing.add_assoc _ _ _).symm

theorem evalEmitAdd_filter_terms (envF : String → Fp61) :
    ∀ ts : List (String × Nat),
      evalEmitAdd envF ((ts.filter fun t => t.2 ≠ 0).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]) =
        termsVal envF ts
  | [] => rfl
  | (m, d) :: rest => by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [ne_eq, not_true_eq_false, decide_false, List.filter_cons_of_neg, Bool.false_eq_true,
        not_false_eq_true, termsVal, evalEmitAdd_filter_terms envF rest]
      change _ = CommRingOps.add (CommRingOps.mul CommRingOps.zero (envF m)) _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
    · simp only [ne_eq, hd0, not_false_eq_true, decide_true, List.filter_cons_of_pos,
        List.map_cons, evalEmitAdd, termsVal, evalEmitAdd_filter_terms envF rest]
      congr 1
      by_cases hd1 : d = 1
      · subst hd1
        simp only [↓reduceIte, evalEmitExpr]
        exact (LawfulCommRing.one_mul (envF m)).symm
      · simp only [hd1, ↓reduceIte, evalEmitExpr, evalEmitMul]
        change CommRingOps.mul (Fp61.ofNat d) (CommRingOps.mul (envF m) CommRingOps.one) =
          CommRingOps.mul (Fp61.ofNat d) (envF m)
        rw [LawfulCommRing.mul_one]

/-- `evalEmitExpr` on `l.toExpr` agrees identically with `evalLin`. -/
theorem evalEmitExpr_toExpr (envF : String → Fp61) (l : Lin) :
    evalEmitExpr envF l.toExpr = evalLin envF l := by
  have hmatch : ∀ es : List EmitExpr,
      evalEmitExpr envF (match es with | [] => .const 0 | [e] => e | es => .add es) =
        evalEmitAdd envF es := by
    intro es
    cases es with
    | nil => rfl
    | cons e rest =>
      cases rest with
      | nil => exact (LawfulCommRing.add_zero (evalEmitExpr envF e)).symm
      | cons _ _ => rfl
  let ts0 := (l.terms.filter fun t => t.2 ≠ 0).map
    (fun t => if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1])
  let ts1 := if l.const = 0 then ts0 else ts0 ++ [EmitExpr.const l.const]
  have hexpr : evalEmitExpr envF l.toExpr = evalEmitAdd envF ts1 := hmatch ts1
  rw [hexpr, evalLin_eq]
  have hts : evalEmitAdd envF ts0 = termsVal envF l.terms := evalEmitAdd_filter_terms envF l.terms
  dsimp only [ts1]
  by_cases hc : l.const = 0
  · simp only [hc, ↓reduceIte, hts]
    exact (LawfulCommRing.zero_add _).symm
  · simp only [hc, ↓reduceIte, evalEmitAdd_append, hts, evalEmitAdd, evalEmitExpr]
    change CommRingOps.add (termsVal envF l.terms)
        (CommRingOps.add (Fp61.ofNat l.const) CommRingOps.zero) =
      CommRingOps.add (Fp61.ofNat l.const) (termsVal envF l.terms)
    rw [LawfulCommRing.add_zero, LawfulCommRing.add_comm]

def SboxEnvOk (envF : String → Fp61) (sched : List (String × Lin)) : Prop :=
  ∀ nx ∈ sched, envF nx.1 = fp61PermOps.sbox nx.1 (evalLin envF nx.2)

theorem sboxFullStep_spec (envF : String → Fp61) (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (rs : List Nat) (acc : List Lin × List (String × Lin)),
      (∃ suf, (rs.foldl (sboxFullStep tag rc) acc).2 = acc.2 ++ suf) ∧
      (rs.foldl (sboxFullStep tag rc) acc).1 = rs.foldl (fullRound linOps tag rc) acc.1 ∧
      (SboxEnvOk envF (rs.foldl (sboxFullStep tag rc) acc).2 →
        ((rs.foldl (sboxFullStep tag rc) acc).1).map (evalLin envF) =
          rs.foldl (fullRound fp61PermOps tag rc) (acc.1.map (evalLin envF)))
  | [], acc => ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ => rfl⟩
  | r :: rs, acc => by
    simp only [List.foldl_cons]
    obtain ⟨⟨suf, hsuf⟩, hst1, hev⟩ := sboxFullStep_spec envF tag rc rs (sboxFullStep tag rc acc r)
    have hstep1 : (sboxFullStep tag rc acc r).1 = fullRound linOps tag rc acc.1 r := by
      unfold sboxFullStep fullRound linOps
      apply congrArg (matExternal _)
      rw [List.map_map]
      rfl
    refine ⟨⟨((List.range 16).map fun i => s!"{tag}{r}_{i}").zip
        ((List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i)) ++ suf, ?_⟩,
      by rw [hst1, hstep1], fun hok => ?_⟩
    · rw [hsuf]; simp [sboxFullStep, List.append_assoc]
    · rw [hev hok]
      congr 1
      have hsub : SboxEnvOk envF
          (((List.range 16).map fun i => s!"{tag}{r}_{i}").zip
            ((List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i))) := by
        intro nx hnx
        refine hok nx ?_
        rw [hsuf]
        exact List.mem_append_left _ (List.mem_append_right _ hnx)
      unfold sboxFullStep fullRound
      rw [(evalLin_hom envF).matExternal_map, List.map_map, List.map_map]
      apply congrArg (matExternal fp61PermOps)
      apply List.map_congr_left
      intro i hi
      have hi16 : i < 16 := List.mem_range.mp hi
      simp only [Function.comp_def, evalLin_ofCol]
      have hmem : (s!"{tag}{r}_{i}", Lin.addConst (acc.1.getD i Lin.zero) (rc r i)) ∈
          (((List.range 16).map fun j => s!"{tag}{r}_{j}").zip
            ((List.range 16).map fun j => Lin.addConst (acc.1.getD j Lin.zero) (rc r j))) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi16], by simp⟩
      rw [hsub _ hmem]
      show fp61PermOps.sbox _ (evalLin envF (linOps.addConst (at_ linOps acc.1 i) (rc r i))) = _
      rw [(evalLin_hom envF).addConst, (evalLin_hom envF).at_map]

theorem sboxPartialStep_spec (envF : String → Fp61) :
    ∀ (rs : List Nat) (acc : List Lin × List (String × Lin)),
      (∃ suf, (rs.foldl sboxPartialStep acc).2 = acc.2 ++ suf) ∧
      (rs.foldl sboxPartialStep acc).1 = rs.foldl (partialRound linOps) acc.1 ∧
      (SboxEnvOk envF (rs.foldl sboxPartialStep acc).2 →
        ((rs.foldl sboxPartialStep acc).1).map (evalLin envF) =
          rs.foldl (partialRound fp61PermOps) (acc.1.map (evalLin envF)))
  | [], acc => ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ => rfl⟩
  | r :: rs, acc => by
    simp only [List.foldl_cons]
    obtain ⟨⟨suf, hsuf⟩, hst1, hev⟩ := sboxPartialStep_spec envF rs (sboxPartialStep acc r)
    have hstep1 : (sboxPartialStep acc r).1 = partialRound linOps acc.1 r :=
      congrArg (matInternal linOps) rfl
    refine ⟨⟨[(s!"p{r}", Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r))] ++ suf, ?_⟩,
      by rw [hst1, hstep1], fun hok => ?_⟩
    · rw [hsuf]; simp [sboxPartialStep, List.append_assoc]
    · rw [hev hok]
      congr 1
      have h0 : envF s!"p{r}" =
          fp61PermOps.sbox s!"p{r}" (evalLin envF (Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r))) := by
        refine hok (s!"p{r}", Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r)) ?_
        rw [hsuf]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      unfold sboxPartialStep partialRound
      rw [(evalLin_hom envF).matInternal_map, List.map_map]
      apply congrArg (matInternal fp61PermOps)
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def]
      split
      · rw [evalLin_ofCol, h0]
        show fp61PermOps.sbox _ (evalLin envF (linOps.addConst (at_ linOps acc.1 0) (rcInternal r))) = _
        rw [(evalLin_hom envF).addConst, (evalLin_hom envF).at_map]
      · exact ((evalLin_hom envF).at_map acc.1 i).symm

theorem ringPow_three_eq_sbox (tag : String) (y : Fp61) :
    ringPow y 3 = fp61PermOps.sbox tag y := by
  show CommRingOps.mul y (CommRingOps.mul y (CommRingOps.mul y CommRingOps.one)) =
    CommRingOps.mul (CommRingOps.mul y y) y
  rw [LawfulCommRing.mul_one, LawfulCommRing.mul_assoc]

theorem permute_linOps_eval (envF : String → Fp61) (hok : SboxEnvOk envF sboxSchedule) :
    (permute linOps symbolicInput).map (evalLin envF) =
      permute fp61PermOps (symbolicInput.map (evalLin envF)) := by
  obtain ⟨_, hst1, hev1⟩ := sboxFullStep_spec envF "f" rcExtInit (List.range fullHalf)
    (matExternal linOps symbolicInput, [])
  obtain ⟨⟨suf2, hsuf2⟩, hst2, hev2⟩ := sboxPartialStep_spec envF (List.range partialRounds)
    ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit) (matExternal linOps symbolicInput, []))
  obtain ⟨⟨suf3, hsuf3⟩, hst3, hev3⟩ := sboxFullStep_spec envF "g" rcExtTerm (List.range fullHalf)
    ((List.range partialRounds).foldl sboxPartialStep
      ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit) (matExternal linOps symbolicInput, [])))
  have hok3 : SboxEnvOk envF
      ((List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm)
        ((List.range partialRounds).foldl sboxPartialStep
          ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit)
            (matExternal linOps symbolicInput, [])))).2 := hok
  have hok2 := fun nx hnx => hok3 nx (by rw [hsuf3]; exact List.mem_append_left _ hnx)
  have hok1 := fun nx hnx => hok2 nx (by rw [hsuf2]; exact List.mem_append_left _ hnx)
  have hperm_eq : permute linOps symbolicInput =
      ((List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm)
        ((List.range partialRounds).foldl sboxPartialStep
          ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit)
            (matExternal linOps symbolicInput, [])))).1 := by
    rw [hst3, hst2, hst1]; rfl
  rw [hperm_eq, hev3 hok3, hev2 hok2, hev1 hok1]
  dsimp only
  rw [(evalLin_hom envF).matExternal_map]
  rfl

theorem outputExprs_eval_of_sboxEnvOk (envF : String → Fp61) (hok : SboxEnvOk envF sboxSchedule) :
    evalEmitTuple envF outputExprs =
      limbsToList (poseidonHash ((List.range 12).map fun i => envF s!"in_{i}")) := by
  have hsym : symbolicInput.map (evalLin envF) =
      (List.range 16).map fun i =>
        if i < 12 then ((List.range 12).map fun j => envF s!"in_{j}").getD i Fp61.zero else Fp61.zero := by
    unfold symbolicInput poseidonRate inputName
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    split
    · rename_i hi12
      rw [evalLin_ofCol, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi12, Option.map_some, Option.getD_some]
    · rfl
  unfold evalEmitTuple outputExprs outputForms poseidonHash limbsToList
  rw [List.map_map]
  have hto : (evalEmitExpr envF ∘ Lin.toExpr) = evalLin envF := funext (evalEmitExpr_toExpr envF)
  rw [hto, List.map_take, permute_linOps_eval envF hok, hsym]
  generalize hOut : permute fp61PermOps
    ((List.range 16).map fun i =>
      if i < 12 then ((List.range 12).map fun j => envF s!"in_{j}").getD i Fp61.zero else Fp61.zero) = out
  have hlen : out.length = 16 := by rw [← hOut]; exact permute_length _ _
  rcases out with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  rfl

/-! ### Column lookups on `permColumns` and `perm_row_poseidon` -/

theorem find?_append_none {α : Type} {p : α → Bool} {xs ys : List α}
    (h : xs.find? p = none) : (xs ++ ys).find? p = ys.find? p := by
  rw [List.find?_append, h]; rfl

theorem find?_append_some {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  rw [List.find?_append, h]; rfl

theorem permColumns_find_idx (logRows ioRows depth : Nat) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == "idx") =
      some (.preprocessedIndex "idx") := rfl

theorem permColumns_find_sel_io (logRows ioRows depth : Nat) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == "sel_io") =
      some (rangeSelector "sel_io" logRows 0 ioRows) := rfl

theorem permColumns_find_is_merkle (logRows ioRows depth : Nat) (hd : depth ≠ 0) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == "is_merkle") =
      some (rangeSelector "is_merkle" logRows ioRows (ioRows + depth)) := by
  unfold permColumns
  simp only [hd, ↓reduceIte, List.append_assoc]
  exact find?_append_some (xs := [.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
    rangeSelector "is_merkle" logRows ioRows (ioRows + depth)]) rfl

theorem find?_name_eq_none {c : String} {colsL : List EmitColumn}
    (h : (colsL.map EmitColumn.name).all (fun n => !(n == c)) = true) :
    colsL.find? (fun x => x.name == c) = none := by
  rw [List.find?_eq_none]
  intro x hx
  have hn := List.all_eq_true.mp h x.name (List.mem_map_of_mem hx)
  simpa using hn

theorem permColumns_find_in (logRows ioRows depth : Nat) {i : Nat} (hi : i < 12) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == s!"in_{i}") =
      some (.committed s!"in_{i}") := by
  unfold permColumns
  have hpfx : ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
      (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])).find?
      (fun c => c.name == s!"in_{i}") = none := by
    apply find?_name_eq_none
    have hnames : (([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
        (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])).map
        EmitColumn.name) =
        if depth = 0 then ["idx", "sel_io"] else ["idx", "sel_io", "is_merkle"] := by
      by_cases hd : depth = 0 <;> simp [hd, rangeSelector, EmitColumn.name]
    rw [hnames]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      by_cases hd : depth = 0 <;> simp only [hd, ↓reduceIte] <;> decide
  have hin : ((names "in" poseidonRate).map EmitColumn.committed).find?
      (fun c => c.name == s!"in_{i}") = some (.committed s!"in_{i}") := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [List.append_assoc] at hpfx ⊢
  rw [show [EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
      ((if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)]) ++
        ((names "in" poseidonRate).map EmitColumn.committed ++
          ((if depth = 0 then []
            else (names "cur" digestLimbs ++ (names "sib" digestLimbs ++ ["dir"])).map EmitColumn.committed) ++
            sboxSchedule.map fun nx => EmitColumn.committed nx.1))) =
      ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
        (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])) ++
        ((names "in" poseidonRate).map EmitColumn.committed ++
          ((if depth = 0 then []
            else (names "cur" digestLimbs ++ (names "sib" digestLimbs ++ ["dir"])).map EmitColumn.committed) ++
            sboxSchedule.map fun nx => EmitColumn.committed nx.1)) by simp]
  rw [find?_append_none hpfx, find?_append_some hin]

theorem permColumns_find_merkle_col (logRows ioRows depth : Nat) (hd : depth ≠ 0) {c : String}
    (hc : c ∈ ["cur_0", "cur_1", "cur_2", "cur_3", "sib_0", "sib_1", "sib_2", "sib_3", "dir"]) :
    (permColumns logRows ioRows depth).find? (fun x => x.name == c) = some (.committed c) := by
  unfold permColumns
  simp only [hd, ↓reduceIte]
  have hpfx : ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
      [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)] ++
      (names "in" poseidonRate).map EmitColumn.committed).find?
      (fun x => x.name == c) = none := by
    apply find?_name_eq_none
    have hnames : (([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
        [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)] ++
        (names "in" poseidonRate).map EmitColumn.committed).map EmitColumn.name) =
        ["idx", "sel_io", "is_merkle"] ++ names "in" poseidonRate := rfl
    rw [hnames]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmid : ((names "cur" digestLimbs ++ names "sib" digestLimbs ++ ["dir"]).map EmitColumn.committed).find?
      (fun x => x.name == c) = some (.committed c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [List.append_assoc _ ((names "cur" digestLimbs ++ names "sib" digestLimbs ++ ["dir"]).map EmitColumn.committed),
    find?_append_none hpfx, find?_append_some hmid]

theorem evalEmitColAt_perm_in {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permColumns logRows ioRows depth)
    (r : Nat) {i : Nat} (hi : i < 12) :
    evalEmitColAt (d := d) pub w permT r s!"in_{i}" = w permT.name s!"in_{i}" r := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_in logRows ioRows depth hi]

theorem evalEmitColAt_perm_idx {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permColumns logRows ioRows depth) (r : Nat) :
    evalEmitColAt (d := d) pub w permT r "idx" = Fp61.ofNat r := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_idx]

theorem evalEmitColAt_perm_sel_io {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permColumns logRows ioRows depth)
    {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitColAt (d := d) pub w permT r "sel_io" =
      Fp61.ofNat (if r < ioRows then 1 else 0) := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_sel_io]
  simp [rangeSelector, List.getElem?_map, List.getElem?_range hr]

theorem evalEmitColAt_perm_is_merkle {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat} (hd : depth ≠ 0)
    (hcols : permT.columns = permColumns logRows ioRows depth)
    {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitColAt (d := d) pub w permT r "is_merkle" =
      Fp61.ofNat (if ioRows ≤ r ∧ r < ioRows + depth then 1 else 0) := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_is_merkle logRows ioRows depth hd]
  simp [rangeSelector, List.getElem?_map, List.getElem?_range hr]

theorem evalEmitColAt_perm_merkle_col {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat} (hd : depth ≠ 0)
    (hcols : permT.columns = permColumns logRows ioRows depth) (r : Nat) {c : String}
    (hc : c ∈ ["cur_0", "cur_1", "cur_2", "cur_3", "sib_0", "sib_1", "sib_2", "sib_3", "dir"]) :
    evalEmitColAt (d := d) pub w permT r c = w permT.name c r := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_merkle_col logRows ioRows depth hd hc]

/-- **Poseidon2 `perm` table soundness.** On any table `"perm"` with `permColumns logRows ioRows depth`
whose `sboxGates "perm"` hold, on every row `r < 2 ^ logRows`, the 4 `outputExprs` evaluate to
`poseidonHash` of row `r`'s 12 `in_0 .. in_11` committed columns. -/
theorem perm_row_poseidon {d : CanonicalDescriptor} {pub w : TableAssignment}
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hfind : d.tables.find? (fun t => t.name == "perm") = some permT)
    (hname : permT.name = "perm") (hlog : permT.logRows = logRows)
    (hcols : permT.columns = permColumns logRows ioRows depth)
    (hsbox : ∀ g ∈ sboxGates "perm", polyGateSat d pub w g = true)
    {r : Nat} (hr : r < 2 ^ logRows) :
    evalEmitTuple (evalEmitColAt (d := d) pub w permT r) outputExprs =
      limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" r)) := by
  have hrShift : r < 1 <<< permT.logRows := by
    rw [hlog, Nat.shiftLeft_eq, Nat.one_mul]; exact hr
  let envF := evalEmitColAt (d := d) pub w permT r
  have hok : SboxEnvOk envF sboxSchedule := by
    intro nx hnx
    have hg : { name := s!"sbox_{nx.1}", table := "perm", expr := .sub (.col nx.1) (.pow nx.2.toExpr 3) } ∈
        sboxGates "perm" := List.mem_map.mpr ⟨nx, hnx, rfl⟩
    have hsat := hsbox _ hg
    unfold polyGateSat at hsat
    rw [hfind] at hsat
    have hrow : evalEmitExpr envF (.sub (.col nx.1) (.pow nx.2.toExpr 3)) = Fp61.ofNat 0 :=
      eq_of_beq (List.all_eq_true.mp hsat r (List.mem_range.mpr hrShift))
    simp only [evalEmitExpr, evalEmitExpr_toExpr] at hrow
    rw [LawfulCommRing.eq_of_sub_eq_zero hrow, ringPow_three_eq_sbox]
  rw [outputExprs_eval_of_sboxEnvOk envF hok]
  congr 2
  apply List.map_congr_left
  intro i hi
  dsimp only [envF]
  rw [evalEmitColAt_perm_in (d := d) pub w hcols r (List.mem_range.mp hi), hname]

/-! ## `hash_io` bus and `slash_line` gates on `guardrailTurnDescriptor` -/

def decodePubLimbs (pub : TableAssignment) (pfx : String) : Limbs4 :=
  ⟨pub "turn" s!"{pfx}_0" 0, pub "turn" s!"{pfx}_1" 0,
   pub "turn" s!"{pfx}_2" 0, pub "turn" s!"{pfx}_3" 0⟩

def decodeWLimbs (w : TableAssignment) (pfx : String) : Limbs4 :=
  ⟨w "turn" s!"{pfx}_0" 0, w "turn" s!"{pfx}_1" 0,
   w "turn" s!"{pfx}_2" 0, w "turn" s!"{pfx}_3" 0⟩

abbrev decodeCold (w : TableAssignment) : Limbs4 := decodeWLimbs w "cold"

def decodeSalt (w : TableAssignment) : Salt :=
  (w "turn" "salt_0" 0, w "turn" "salt_1" 0)

def decodeNextSalt (w : TableAssignment) : Salt :=
  (w "turn" "nsalt_0" 0, w "turn" "nsalt_1" 0)

def turnPermT : EmitTable :=
  { name := "perm"
    logRows := turnPermLogRows
    columns := permColumns turnPermLogRows turnIoRows treeDepth }

theorem find_turn_perm : D.tables.find? (fun t => t.name == "perm") = some turnPermT := rfl

theorem evalEmitColAt_turn_on (pub w : TableAssignment) {r : Nat} (hr : r < 2)
    (hon : evalEmitExpr (evalEmitColAt (d := D) pub w turnT r) (.col "on") = Fp61.ofNat 1) :
    r = 0 := by
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl
  · rfl
  · exfalso
    have h0 : evalEmitExpr (evalEmitColAt (d := D) pub w turnT 1) (.col "on") = Fp61.ofNat 0 := rfl
    rw [h0] at hon
    exact absurd hon (by decide)

theorem evalEmitColAt_turn_com (pub w : TableAssignment) {c : String} (hc : c ∈ turnCommittedColumns) :
    evalEmitColAt (d := D) pub w turnT 0 c = w "turn" c 0 := by
  unfold evalEmitColAt
  rw [show turnT.columns.find? (fun x => x.name == c) = some (.committed c) from colOf_committed hc]
  rfl

theorem evalEmitColAt_turn_pub (pub w : TableAssignment) {c : String} (hc : c ∈ turnPublicColumns) :
    evalEmitColAt (d := D) pub w turnT 0 c = pub "turn" c 0 := by
  unfold evalEmitColAt
  rw [show turnT.columns.find? (fun x => x.name == c) = some (.pubCol c) from colOf_pub hc]
  rfl

theorem cols_cold : cols "cold" digestLimbs = [.col "cold_0", .col "cold_1", .col "cold_2", .col "cold_3"] := by decide
theorem cols_nul : cols "nul" digestLimbs = [.col "nul_0", .col "nul_1", .col "nul_2", .col "nul_3"] := by decide
theorem cols_slope : cols "slope" secretLimbs = [.col "slope_0", .col "slope_1", .col "slope_2", .col "slope_3"] := by decide
theorem cols_cnew : cols "cnew" digestLimbs = [.col "cnew_0", .col "cnew_1", .col "cnew_2", .col "cnew_3"] := by decide
theorem cols_root : cols "root" digestLimbs = [.col "root_0", .col "root_1", .col "root_2", .col "root_3"] := by decide
theorem cols_base : cols "base" secretLimbs = [.col "base_0", .col "base_1", .col "base_2", .col "base_3"] := by decide
theorem cols_salt : cols "salt" saltLimbs = [.col "salt_0", .col "salt_1"] := by decide
theorem cols_nsalt : cols "nsalt" saltLimbs = [.col "nsalt_0", .col "nsalt_1"] := by decide
theorem cols_cur : cols "cur" digestLimbs = [.col "cur_0", .col "cur_1", .col "cur_2", .col "cur_3"] := by decide
theorem cols_c0 : cols "c0" digestLimbs = [.col "c0_0", .col "c0_1", .col "c0_2", .col "c0_3"] := by decide
theorem cols_pk : cols "pk" digestLimbs = [.col "pk_0", .col "pk_1", .col "pk_2", .col "pk_3"] := by decide

theorem zeros6_eq :
    zeros 6 = [.const 0, .const 0, .const 0, .const 0, .const 0, .const 0] := rfl

theorem zeros7_eq :
    zeros 7 = [.const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0] := rfl

theorem mkLimbs_eq (f : String → Fp61) (pfx c0 c1 c2 c3 : String)
    (h0 : s!"{pfx}_0" = c0 := by decide) (h1 : s!"{pfx}_1" = c1 := by decide)
    (h2 : s!"{pfx}_2" = c2 := by decide) (h3 : s!"{pfx}_3" = c3 := by decide) :
    (⟨f s!"{pfx}_0", f s!"{pfx}_1", f s!"{pfx}_2", f s!"{pfx}_3"⟩ : Limbs4) =
      ⟨f c0, f c1, f c2, f c3⟩ := by
  rw [h0, h1, h2, h3]

theorem evalCols4_turn_com (pub w : TableAssignment) (pfx c0 c1 c2 c3 : String)
    (hcols : cols pfx 4 = [.col c0, .col c1, .col c2, .col c3] := by decide)
    (hm0 : c0 ∈ turnCommittedColumns := by decide)
    (hm1 : c1 ∈ turnCommittedColumns := by decide)
    (hm2 : c2 ∈ turnCommittedColumns := by decide)
    (hm3 : c3 ∈ turnCommittedColumns := by decide)
    (ns0 : s!"{pfx}_0" = c0 := by decide) (ns1 : s!"{pfx}_1" = c1 := by decide)
    (ns2 : s!"{pfx}_2" = c2 := by decide) (ns3 : s!"{pfx}_3" = c3 := by decide) :
    evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0) (cols pfx 4) =
      limbsToList (decodeWLimbs w pfx) := by
  rw [hcols]
  unfold decodeWLimbs
  rw [mkLimbs_eq (fun c => w "turn" c 0) pfx c0 c1 c2 c3 ns0 ns1 ns2 ns3]
  simp only [evalEmitTuple, List.map, evalEmitExpr,
    evalEmitColAt_turn_com pub w hm0, evalEmitColAt_turn_com pub w hm1,
    evalEmitColAt_turn_com pub w hm2, evalEmitColAt_turn_com pub w hm3, limbsToList]

theorem evalCols4_turn_pub (pub w : TableAssignment) (pfx c0 c1 c2 c3 : String)
    (hcols : cols pfx 4 = [.col c0, .col c1, .col c2, .col c3] := by decide)
    (hm0 : c0 ∈ turnPublicColumns := by decide)
    (hm1 : c1 ∈ turnPublicColumns := by decide)
    (hm2 : c2 ∈ turnPublicColumns := by decide)
    (hm3 : c3 ∈ turnPublicColumns := by decide)
    (ns0 : s!"{pfx}_0" = c0 := by decide) (ns1 : s!"{pfx}_1" = c1 := by decide)
    (ns2 : s!"{pfx}_2" = c2 := by decide) (ns3 : s!"{pfx}_3" = c3 := by decide) :
    evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0) (cols pfx 4) =
      limbsToList (decodePubLimbs pub pfx) := by
  rw [hcols]
  unfold decodePubLimbs
  rw [mkLimbs_eq (fun c => pub "turn" c 0) pfx c0 c1 c2 c3 ns0 ns1 ns2 ns3]
  simp only [evalEmitTuple, List.map, evalEmitExpr,
    evalEmitColAt_turn_pub pub w hm0, evalEmitColAt_turn_pub pub w hm1,
    evalEmitColAt_turn_pub pub w hm2, evalEmitColAt_turn_pub pub w hm3, limbsToList]

theorem append12_inj {a₁ a₂ b₁ b₂ : List Fp61} (h₁ : a₁.length = 12) (h₂ : a₂.length = 12)
    (h : a₁ ++ b₁ = a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : (a₁ ++ b₁).take 12 = (a₂ ++ b₂).take 12 := by rw [h]
  rw [List.take_left' h₁, List.take_left' h₂] at ha
  subst ha
  exact ⟨rfl, List.append_cancel_left h⟩

theorem evalEmitTuple_append (e : String → Fp61) (xs ys : List EmitExpr) :
    evalEmitTuple e (xs ++ ys) = evalEmitTuple e xs ++ evalEmitTuple e ys :=
  List.map_append

theorem turn_perm_io_row {pub w : TableAssignment} (h : Sat D pub w) {k : Nat} (hk : k < 4)
    {ins outs : List EmitExpr}
    (hterm : ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 0
          (stateInputs (.col "epoch") (.col "spend") (.col "ef") (.col "es") "salt")
          (cols "cold" digestLimbs) ∨
      ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 1 (keyedInputs domNullifier) (cols "nul" digestLimbs) ∨
      ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 2 (keyedInputs domSlope) (cols "slope" secretLimbs) ∨
      ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 3
          (stateInputs (.add [.col "epoch", .const 1]) (.add [.col "spend", .col "cost"])
            (.col "ef_n") (.col "es_n") "nsalt")
          (cols "cnew" digestLimbs))
    (hinsLen : ins.length = 12) :
    evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0) outs =
      limbsToList (poseidonHash (evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0) ins)) := by
  have hp : p61 = 2287828610704211969 := rfl
  let hashBus := D.linmemBuses[0]
  have hbus : linmemBusSat D pub w hashBus = true := h.2.2.1 hashBus List.mem_cons_self
  have hkShift : k < 1 <<< turnPermT.logRows := by show k < 32; omega
  have hsel : evalEmitExpr (evalEmitColAt (d := D) pub w turnPermT k) (.col "sel_io") = Fp61.ofNat 1 := by
    simp only [evalEmitExpr, evalEmitColAt_perm_sel_io (d := D) pub w (permT := turnPermT) rfl hkShift,
      turnIoRows, hk, ↓reduceIte]
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
    linmemBus_pop_pushed hbus (popT := ioPop "perm")
      (by simp [hashBus, D, guardrailTurnDescriptor]) rfl find_turn_perm k hkShift hsel
  have hsbox : ∀ g ∈ sboxGates "perm", polyGateSat D pub w g = true :=
    fun g hg => h.1 g (List.mem_append_left _ (List.mem_append_right _ hg))
  have hpermOut := perm_row_poseidon find_turn_perm rfl rfl rfl hsbox (r := k) (by show k < 32; omega)
  have hpopTup : evalEmitTuple (evalEmitColAt (d := D) pub w turnPermT k) (ioPop "perm").tuple =
      [Fp61.ofNat k] ++ ((List.range 12).map fun i => w "perm" s!"in_{i}" k) ++
        limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) := by
    simp only [ioPop, evalEmitTuple_append]
    rw [hpermOut]
    rfl
  rw [hpopTup] at heq
  simp only [hashBus, D, guardrailTurnDescriptor, List.getElem_cons_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hpm
  have hmatch : pushT = ioPush "turn" "on" k ins outs := by
    rcases hpm with rfl | rfl | rfl | rfl | rfl
    · rcases hterm with h0 | h1 | h2 | h3
      · exact h0.symm
      · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at h1
      · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at h2
      · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at h3
    · rcases hterm with h0 | h1 | h2 | h3
      · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at h0
      · exact h1.symm
      · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at h2
      · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at h3
    · rcases hterm with h0 | h1 | h2 | h3
      · exfalso; have hk2 : Fp61.ofNat k = Fp61.ofNat 2 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk2; subst this; simp [ioPush] at h0
      · exfalso; have hk2 : Fp61.ofNat k = Fp61.ofNat 2 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk2; subst this; simp [ioPush] at h1
      · exact h2.symm
      · exfalso; have hk2 : Fp61.ofNat k = Fp61.ofNat 2 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk2; subst this; simp [ioPush] at h3
    · rcases hterm with h0 | h1 | h2 | h3
      · exfalso; have hk3 : Fp61.ofNat k = Fp61.ofNat 3 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk3; subst this; simp [ioPush] at h0
      · exfalso; have hk3 : Fp61.ofNat k = Fp61.ofNat 3 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk3; subst this; simp [ioPush] at h1
      · exfalso; have hk3 : Fp61.ofNat k = Fp61.ofNat 3 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk3; subst this; simp [ioPush] at h2
      · exact h3.symm
    · simp [ioPop] at hpo
  rw [hmatch] at ht' hm' heq
  have htEq : t' = turnT := Option.some.inj (ht'.symm.trans find_turn)
  subst htEq
  have hr0 : r' = 0 := evalEmitColAt_turn_on pub w (by show r' < 2; exact hr') hm'
  subst hr0
  simp only [ioPush, evalEmitTuple_append] at heq
  have hcons : ([Fp61.ofNat k] ++ ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) ++
      limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) =
      ([Fp61.ofNat k] ++ evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0) ins) ++
      evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0) outs := heq
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcons
  obtain ⟨_, htail⟩ := hcons
  obtain ⟨hinsEq, houtsEq⟩ := append12_inj (by simp) (by simp [evalEmitTuple, hinsLen]) htail
  rw [← houtsEq, hinsEq]

/-- **`slash_line` gates on `guardrailTurnDescriptor`.** On row `0` of `"turn"`, the public `tag`
columns equal `slashTag4` (`base + slope * x` limbwise). -/
theorem guardrailTurn_slashLine {pub w : TableAssignment} (h : Sat guardrailTurnDescriptor pub w) :
    decodePubLimbs pub "tag" =
      slashTag4 (decodeState w).slashBase (decodeWLimbs w "slope") (pub "turn" "x" 0) := by
  have hlimb : ∀ j : Nat, j < 4 →
      pub "turn" s!"tag_{j}" 0 =
        slashTag (w "turn" s!"base_{j}" 0) (w "turn" s!"slope_{j}" 0) (pub "turn" "x" 0) := by
    intro j hj
    let g := eqGate s!"slash_line_{j}" "turn" (.col s!"tag_{j}")
      (.add [.col s!"base_{j}", .mul [.col s!"slope_{j}", .col "x"]])
    have hgMem : g ∈ D.polyGates := by
      apply List.mem_append_left
      apply List.mem_append_left
      unfold turnGates
      exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    have hsat : polyGateSat D pub w g = true := h.1 g hgMem
    unfold polyGateSat at hsat
    have htbl : g.table = "turn" := rfl
    rw [htbl, find_turn] at hsat
    have h0 : evalEmitExpr (evalEmitColAt (d := D) pub w turnT 0) g.expr = Fp61.ofNat 0 :=
      eq_of_beq (List.all_eq_true.mp hsat 0 (by decide))
    have htagM : s!"tag_{j}" ∈ turnPublicColumns := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hbaseM : s!"base_{j}" ∈ turnCommittedColumns := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hslopeM : s!"slope_{j}" ∈ turnCommittedColumns := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    simp only [g, eqGate, evalEmitExpr, evalEmitAdd, evalEmitMul,
      evalEmitColAt_turn_pub pub w htagM,
      evalEmitColAt_turn_com pub w hbaseM,
      evalEmitColAt_turn_com pub w hslopeM,
      evalEmitColAt_turn_pub pub w (c := "x") (by decide)] at h0
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    rw [LawfulCommRing.mul_one, LawfulCommRing.add_zero] at heq
    exact heq
  have l0 := hlimb 0 (by decide)
  have l1 := hlimb 1 (by decide)
  have l2 := hlimb 2 (by decide)
  have l3 := hlimb 3 (by decide)
  rw [show s!"tag_{0}" = "tag_0" by decide, show s!"base_{0}" = "base_0" by decide,
    show s!"slope_{0}" = "slope_0" by decide] at l0
  rw [show s!"tag_{1}" = "tag_1" by decide, show s!"base_{1}" = "base_1" by decide,
    show s!"slope_{1}" = "slope_1" by decide] at l1
  rw [show s!"tag_{2}" = "tag_2" by decide, show s!"base_{2}" = "base_2" by decide,
    show s!"slope_{2}" = "slope_2" by decide] at l2
  rw [show s!"tag_{3}" = "tag_3" by decide, show s!"base_{3}" = "base_3" by decide,
    show s!"slope_{3}" = "slope_3" by decide] at l3
  unfold decodePubLimbs decodeWLimbs decodeState slashTag4
  rw [mkLimbs_eq (fun c => pub "turn" c 0) "tag" "tag_0" "tag_1" "tag_2" "tag_3",
    mkLimbs_eq (fun c => w "turn" c 0) "slope" "slope_0" "slope_1" "slope_2" "slope_3"]
  dsimp only
  rw [l0, l1, l2, l3]

/-- **`hash_io` bus and `slash_line` gates on `guardrailTurnDescriptor`.** -/
theorem guardrailTurn_hashes {pub w : TableAssignment} (h : Sat guardrailTurnDescriptor pub w) :
    decodeCold w = commitment poseidonHash (decodeState w) (decodeSalt w) ∧
    decodePubLimbs pub "nul" = nullifier poseidonHash (decodeState w).slashBase (decodeState w).epoch ∧
    decodeWLimbs w "slope" = slope poseidonHash (decodeState w).slashBase (decodeState w).epoch ∧
    decodePubLimbs pub "cnew" = poseidonHash
      [Fp61.ofNat 1,
       CommRingOps.add (w "turn" "epoch" 0) (Fp61.ofNat 1),
       CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0),
       w "turn" "ef_n" 0, w "turn" "es_n" 0, Fp61.ofNat (decodeState w).capMask,
       (decodeState w).slashBase.l0, (decodeState w).slashBase.l1,
       (decodeState w).slashBase.l2, (decodeState w).slashBase.l3,
       (decodeNextSalt w).1, (decodeNextSalt w).2] ∧
    decodePubLimbs pub "tag" =
      slashTag4 (decodeState w).slashBase (decodeWLimbs w "slope") (pub "turn" "x" 0) := by
  have h0 := turn_perm_io_row h (k := 0) (by decide) (Or.inl rfl) (by decide)
  have h1 := turn_perm_io_row h (k := 1) (by decide) (Or.inr (Or.inl rfl)) (by decide)
  have h2 := turn_perm_io_row h (k := 2) (by decide) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
  have h3 := turn_perm_io_row h (k := 3) (by decide) (Or.inr (Or.inr (Or.inr rfl))) (by decide)
  have envW (c : String) (hc : c ∈ turnCommittedColumns := by decide) :
      evalEmitColAt (d := D) pub w turnT 0 c = w "turn" c 0 := evalEmitColAt_turn_com pub w hc
  have envP (c : String) (hc : c ∈ turnPublicColumns := by decide) :
      evalEmitColAt (d := D) pub w turnT 0 c = pub "turn" c 0 := evalEmitColAt_turn_pub pub w hc
  refine ⟨limbsToList_inj ?_, limbsToList_inj ?_, limbsToList_inj ?_, limbsToList_inj ?_,
    guardrailTurn_slashLine h⟩
  · rw [show cols "cold" digestLimbs = cols "cold" 4 from rfl,
      evalCols4_turn_com pub w "cold" "cold_0" "cold_1" "cold_2" "cold_3"] at h0
    rw [h0]
    apply congrArg limbsToList
    apply congrArg poseidonHash
    unfold stateInputs commitInput
    rw [cols_base, cols_salt]
    simp only [domState, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envW "epoch", envW "spend", envW "ef", envW "es", envW "cap",
      envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      envW "salt_0", envW "salt_1",
      decodeState, decodeSalt, ofNat_val_self]
  · rw [show cols "nul" digestLimbs = cols "nul" 4 from rfl,
      evalCols4_turn_pub pub w "nul" "nul_0" "nul_1" "nul_2" "nul_3"] at h1
    rw [h1]
    apply congrArg limbsToList
    apply congrArg poseidonHash
    unfold keyedInputs keyedInput
    rw [cols_base, zeros6_eq]
    simp only [domNullifier, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envW "epoch", envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      decodeState, ofNat_val_self, zero_eq_ofNat]
  · rw [show cols "slope" secretLimbs = cols "slope" 4 from rfl,
      evalCols4_turn_com pub w "slope" "slope_0" "slope_1" "slope_2" "slope_3"] at h2
    rw [h2]
    apply congrArg limbsToList
    apply congrArg poseidonHash
    unfold keyedInputs keyedInput
    rw [cols_base, zeros6_eq]
    simp only [domSlope, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envW "epoch", envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      decodeState, ofNat_val_self, zero_eq_ofNat]
  · rw [show cols "cnew" digestLimbs = cols "cnew" 4 from rfl,
      evalCols4_turn_pub pub w "cnew" "cnew_0" "cnew_1" "cnew_2" "cnew_3"] at h3
    rw [h3]
    apply congrArg limbsToList
    apply congrArg poseidonHash
    unfold stateInputs
    rw [cols_base, cols_nsalt]
    simp only [domState, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      evalEmitAdd, envW "epoch", envW "spend", envP "cost", envW "ef_n", envW "es_n", envW "cap",
      envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      envW "nsalt_0", envW "nsalt_1",
      decodeState, decodeNextSalt, ofNat_val_self, LawfulCommRing.add_zero]

/-- When `guardrailTurn_step` yields successor `S'`, `cnew` commits `S'` under `decodeNextSalt w`. -/
theorem guardrailTurn_cnew_eq_commitment {pub w : TableAssignment} {tool : Nat} {S' : State}
    (hstep : step (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost") tool = some S')
    (hef : w "turn" "ef_n" 0 = Fp61.ofNat S'.ewmaFast)
    (hes : w "turn" "es_n" 0 = Fp61.ofNat S'.ewmaSlow)
    (hsp : (decodeWitness pub w).spendN = Fp61.ofNat S'.spend)
    (hep : (decodeWitness pub w).epochN = Fp61.ofNat S'.epoch)
    (h : Sat guardrailTurnDescriptor pub w) :
    decodePubLimbs pub "cnew" = commitment poseidonHash S' (decodeNextSalt w) := by
  have hcnew := (guardrailTurn_hashes h).2.2.2.1
  unfold step at hstep
  split at hstep
  · have hS' := Option.some.inj hstep
    have hcap : (decodeState w).capMask = S'.capMask := by rw [← hS']
    have hbase : (decodeState w).slashBase = S'.slashBase := by rw [← hS']
    have hep' : CommRingOps.add (w "turn" "epoch" 0) (Fp61.ofNat 1) = Fp61.ofNat S'.epoch := by
      rw [← one_eq_ofNat]; exact hep
    have hsp' : CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0) = Fp61.ofNat S'.spend := hsp
    rw [hcnew]
    unfold commitment commitInput
    apply congrArg poseidonHash
    rw [hep', hsp', hef, hes, hcap, hbase]
  · cases hstep

/-! ## `merkle_chain` bus, `merkleGates`, and Merkle tree extraction -/

def merkleNodeInput (left right : Limbs4) : List Fp61 :=
  [Fp61.ofNat domNode] ++ limbsToList left ++ limbsToList right ++
    [Fp61.zero, Fp61.zero, Fp61.zero]

def merkleNode (H : Hash) (left right : Limbs4) : Limbs4 :=
  H (merkleNodeInput left right)

theorem merkleNodeInput_inj {l₁ r₁ l₂ r₂ : Limbs4}
    (h : merkleNodeInput l₁ r₁ = merkleNodeInput l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  obtain ⟨a0, a1, a2, a3⟩ := l₁
  obtain ⟨b0, b1, b2, b3⟩ := r₁
  obtain ⟨c0, c1, c2, c3⟩ := l₂
  obtain ⟨d0, d1, d2, d3⟩ := r₂
  simp only [merkleNodeInput, limbsToList, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := h
  exact ⟨rfl, rfl⟩

def permCur (w : TableAssignment) (r : Nat) : Limbs4 :=
  ⟨w "perm" "cur_0" r, w "perm" "cur_1" r, w "perm" "cur_2" r, w "perm" "cur_3" r⟩

def permSib (w : TableAssignment) (r : Nat) : Limbs4 :=
  ⟨w "perm" "sib_0" r, w "perm" "sib_1" r, w "perm" "sib_2" r, w "perm" "sib_3" r⟩

def permOut (w : TableAssignment) (r : Nat) : Limbs4 :=
  poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" r)

/-- Row-by-row Merkle authentication path across rows `4 .. 23` of `"perm"`. -/
structure GuardrailMerklePath (pub w : TableAssignment) : Prop where
  start_eq : permCur w 4 = decodeCold w
  step_valid : ∀ k < 20,
    let r := 4 + k
    let left := if w "perm" "dir" r = Fp61.one then permSib w r else permCur w r
    let right := if w "perm" "dir" r = Fp61.one then permCur w r else permSib w r
    (w "perm" "dir" r = Fp61.zero ∨ w "perm" "dir" r = Fp61.one) ∧
    (List.range 12).map (fun i => w "perm" s!"in_{i}" r) = merkleNodeInput left right ∧
    permOut w r = merkleNode poseidonHash left right
  chain_eq : ∀ k < 19, permCur w (4 + k + 1) = permOut w (4 + k)
  root_eq : permOut w 23 = decodePubLimbs pub "root"

theorem merkle_row_gates {pub w : TableAssignment} (h : Sat D pub w) {k : Nat} (hk : k < 20) :
    let r := 4 + k
    let left := if w "perm" "dir" r = Fp61.one then permSib w r else permCur w r
    let right := if w "perm" "dir" r = Fp61.one then permCur w r else permSib w r
    (w "perm" "dir" r = Fp61.zero ∨ w "perm" "dir" r = Fp61.one) ∧
    (List.range 12).map (fun i => w "perm" s!"in_{i}" r) = merkleNodeInput left right ∧
    permOut w r = merkleNode poseidonHash left right := by
  dsimp only
  let r := 4 + k
  have hrShift : r < 1 <<< turnPermT.logRows := by show 4 + k < 32; omega
  let penv := evalEmitColAt (d := D) pub w turnPermT r
  have hisM : penv "is_merkle" = Fp61.one := by
    have h1 := evalEmitColAt_perm_is_merkle (d := D) pub w (permT := turnPermT)
      (by decide : treeDepth ≠ 0) rfl hrShift
    have hcond : turnIoRows ≤ r ∧ r < turnIoRows + treeDepth := by
      unfold turnIoRows treeDepth; omega
    have h1' : penv "is_merkle" = Fp61.ofNat 1 := by
      simpa only [penv, hcond, and_self, ↓reduceIte] using h1
    exact h1'.trans (by decide : Fp61.ofNat 1 = Fp61.one)
  have merkleGates_table : ∀ g ∈ merkleGates "perm", g.table = "perm" := by
    intro g hg
    unfold merkleGates at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with (((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  have hgate : ∀ g ∈ merkleGates "perm", evalEmitExpr penv g.expr = Fp61.zero := by
    intro g hg
    have hsat := h.1 g (List.mem_append_right _ hg)
    unfold polyGateSat at hsat
    rw [merkleGates_table g hg, find_turn_perm] at hsat
    exact eq_of_beq (List.all_eq_true.mp hsat r (List.mem_range.mpr hrShift))
  have hselZero : ∀ e : EmitExpr,
      evalEmitExpr penv (.mul [.col "is_merkle", e]) = Fp61.zero →
        evalEmitExpr penv e = Fp61.zero := by
    intro e he
    simp only [evalEmitExpr, evalEmitMul, hisM] at he
    change CommRingOps.mul CommRingOps.one (CommRingOps.mul (evalEmitExpr penv e) CommRingOps.one) =
      CommRingOps.zero at he
    rw [LawfulCommRing.one_mul, LawfulCommRing.mul_one] at he
    exact he
  have hdirCol : penv "dir" = w "perm" "dir" r :=
    evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r (by decide)
  have hinCol : ∀ i < 12, penv s!"in_{i}" = w "perm" s!"in_{i}" r :=
    fun i hi => evalEmitColAt_perm_in (d := D) pub w (permT := turnPermT) rfl r hi
  have hcurCol : ∀ j < 4, penv s!"cur_{j}" = w "perm" s!"cur_{j}" r := by
    intro j hj
    refine evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsibCol : ∀ j < 4, penv s!"sib_{j}" = w "perm" s!"sib_{j}" r := by
    intro j hj
    refine evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hdirBool : w "perm" "dir" r = Fp61.zero ∨ w "perm" "dir" r = Fp61.one := by
    have hb := hgate (mkBoolGate "bool_dir" "perm" "dir")
      (by unfold merkleGates; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
    simp only [mkBoolGate, evalEmitExpr, evalEmitMul, hdirCol] at hb
    rw [LawfulCommRing.mul_one] at hb
    rcases LawfulIntegralDomain.mul_eq_zero _ _ hb with h0 | h1
    · exact .inl h0
    · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm
  have hdom : w "perm" s!"in_{0}" r = Fp61.ofNat domNode := by
    have hin0 : penv "in_0" = w "perm" s!"in_{0}" r := by
      have h0 := hinCol 0 (by decide)
      have hs0 : s!"in_{0}" = "in_0" := by decide
      rw [hs0] at h0 ⊢
      exact h0
    have hd := hselZero _ (hgate
      { name := "merkle_dom", table := "perm", expr := .mul [.col "is_merkle", .sub (.col "in_0") (.const domNode)] }
      (by unfold merkleGates; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    simp only [evalEmitExpr, hin0] at hd
    exact LawfulCommRing.eq_of_sub_eq_zero hd
  have hleft : ∀ j < 4, w "perm" s!"in_{1 + j}" r =
      if w "perm" "dir" r = Fp61.one then w "perm" s!"sib_{j}" r else w "perm" s!"cur_{j}" r := by
    intro j hj
    let pickExpr : EmitExpr := .add [.col s!"cur_{j}", .mul [.col "dir", .sub (.col s!"sib_{j}") (.col s!"cur_{j}")]]
    have hl := hselZero _ (hgate
      { name := s!"merkle_left_{j}", table := "perm",
        expr := .mul [.col "is_merkle", .sub (.col s!"in_{1 + j}") pickExpr] }
      (by unfold merkleGates
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))))
    simp only [pickExpr, evalEmitExpr, evalEmitAdd, evalEmitMul,
      hinCol (1 + j) (by omega), hcurCol j hj, hsibCol j hj, hdirCol] at hl
    have heq := LawfulCommRing.eq_of_sub_eq_zero hl
    rw [LawfulCommRing.mul_one, LawfulCommRing.add_zero] at heq
    rw [heq]
    rcases hdirBool with h0 | h1
    · rw [h0]
      have hne : Fp61.zero ≠ Fp61.one := by decide
      simp only [hne, ↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.zero _) = _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
    · rw [h1]
      simp only [↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.one _) = _
      rw [LawfulCommRing.one_mul, LawfulCommRing.add_sub_cancel_left]
  have hright : ∀ j < 4, w "perm" s!"in_{5 + j}" r =
      if w "perm" "dir" r = Fp61.one then w "perm" s!"cur_{j}" r else w "perm" s!"sib_{j}" r := by
    intro j hj
    let pickExpr : EmitExpr := .add [.col s!"sib_{j}", .mul [.col "dir", .sub (.col s!"cur_{j}") (.col s!"sib_{j}")]]
    have hrG := hselZero _ (hgate
      { name := s!"merkle_right_{j}", table := "perm",
        expr := .mul [.col "is_merkle", .sub (.col s!"in_{5 + j}") pickExpr] }
      (by unfold merkleGates
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
    simp only [pickExpr, evalEmitExpr, evalEmitAdd, evalEmitMul,
      hinCol (5 + j) (by omega), hcurCol j hj, hsibCol j hj, hdirCol] at hrG
    have heq := LawfulCommRing.eq_of_sub_eq_zero hrG
    rw [LawfulCommRing.mul_one, LawfulCommRing.add_zero] at heq
    rw [heq]
    rcases hdirBool with h0 | h1
    · rw [h0]
      have hne : Fp61.zero ≠ Fp61.one := by decide
      simp only [hne, ↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.zero _) = _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
    · rw [h1]
      simp only [↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.one _) = _
      rw [LawfulCommRing.one_mul, LawfulCommRing.add_sub_cancel_left]
  have hpad : ∀ j < 3, w "perm" s!"in_{9 + j}" r = Fp61.zero := by
    intro j hj
    have hp := hselZero _ (hgate
      { name := s!"merkle_pad_{j}", table := "perm", expr := .mul [.col "is_merkle", .col s!"in_{9 + j}"] }
      (by unfold merkleGates
          exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
    simpa only [evalEmitExpr, hinCol (9 + j) (by omega)] using hp
  have hlist : (List.range 12).map (fun i => w "perm" s!"in_{i}" r) =
      merkleNodeInput
        (if w "perm" "dir" r = Fp61.one then permSib w r else permCur w r)
        (if w "perm" "dir" r = Fp61.one then permCur w r else permSib w r) := by
    have hr12 : List.range 12 =
        [0, 1 + 0, 1 + 1, 1 + 2, 1 + 3, 5 + 0, 5 + 1, 5 + 2, 5 + 3, 9 + 0, 9 + 1, 9 + 2] := rfl
    rw [hr12]
    dsimp only [List.map]
    rw [hdom,
      hleft 0 (by decide), hleft 1 (by decide), hleft 2 (by decide), hleft 3 (by decide),
      hright 0 (by decide), hright 1 (by decide), hright 2 (by decide), hright 3 (by decide),
      hpad 0 (by decide), hpad 1 (by decide), hpad 2 (by decide)]
    have sc0 : s!"sib_{0}" = "sib_0" := by decide
    have sc1 : s!"sib_{1}" = "sib_1" := by decide
    have sc2 : s!"sib_{2}" = "sib_2" := by decide
    have sc3 : s!"sib_{3}" = "sib_3" := by decide
    have cc0 : s!"cur_{0}" = "cur_0" := by decide
    have cc1 : s!"cur_{1}" = "cur_1" := by decide
    have cc2 : s!"cur_{2}" = "cur_2" := by decide
    have cc3 : s!"cur_{3}" = "cur_3" := by decide
    rw [sc0, sc1, sc2, sc3, cc0, cc1, cc2, cc3]
    by_cases hd1 : w "perm" "dir" r = Fp61.one <;>
      simp [hd1, merkleNodeInput, limbsToList, permCur, permSib]
  exact ⟨hdirBool, hlist, by unfold permOut merkleNode; rw [hlist]⟩

/-- **`merkle_chain` bus and `merkleGates` on `guardrailTurnDescriptor`.** -/
theorem guardrailTurn_merkle {pub w : TableAssignment} (h : Sat guardrailTurnDescriptor pub w) :
    GuardrailMerklePath pub w := by
  have hp : p61 = 2287828610704211969 := rfl
  let merkleBus := D.linmemBuses[1]
  have hbus : linmemBusSat D pub w merkleBus = true :=
    h.2.2.1 merkleBus (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsbox : ∀ g ∈ sboxGates "perm", polyGateSat D pub w g = true :=
    fun g hg => h.1 g (List.mem_append_left _ (List.mem_append_right _ hg))
  have hpush_shape : ∀ (pushT : EmitLinMemTerm) (t' : EmitTable) (r' : Nat),
      pushT ∈ merkleBus.terms → pushT.op = "push" →
      D.tables.find? (fun t => t.name == pushT.table) = some t' →
      r' < 1 <<< t'.logRows →
      evalEmitExpr (evalEmitColAt (d := D) pub w t' r') pushT.multiplicity = Fp61.ofNat 1 →
      (t' = turnT ∧ r' = 0 ∧
        evalEmitTuple (evalEmitColAt (d := D) pub w t' r') pushT.tuple =
          [Fp61.ofNat 4] ++ limbsToList (decodeCold w)) ∨
      (t' = turnPermT ∧ 4 ≤ r' ∧ r' < 24 ∧
        evalEmitTuple (evalEmitColAt (d := D) pub w t' r') pushT.tuple =
          [Fp61.ofNat (r' + 1)] ++ limbsToList (permOut w r')) := by
    intro pushT t' r' hpm hpo ht' hr' hm'
    simp only [merkleBus, D, guardrailTurnDescriptor, List.getElem_cons_succ, List.getElem_cons_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · right
      have htEq : t' = turnPermT := Option.some.inj (ht'.symm.trans find_turn_perm)
      subst htEq
      have hmCol := evalEmitColAt_perm_is_merkle (d := D) pub w (permT := turnPermT)
        (by decide : treeDepth ≠ 0) rfl hr'
      simp only [evalEmitExpr, hmCol, turnIoRows, treeDepth] at hm'
      have hrange : 4 ≤ r' ∧ r' < 24 := by
        by_cases hc : 4 ≤ r' ∧ r' < 4 + 20
        · omega
        · simp only [hc, ↓reduceIte] at hm'
          exact absurd hm' (by decide)
      have hpOut : evalEmitTuple (evalEmitColAt (d := D) pub w turnPermT r') outputExprs =
          limbsToList (permOut w r') :=
        perm_row_poseidon find_turn_perm rfl rfl rfl hsbox (r := r') (by show r' < 32; omega)
      refine ⟨rfl, hrange.1, hrange.2, ?_⟩
      dsimp only
      rw [evalEmitTuple_append, hpOut]
      apply congrArg (· ++ limbsToList (permOut w r'))
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd,
        evalEmitColAt_perm_idx (d := D) pub w (permT := turnPermT) rfl r',
        LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring]
    · simp at hpo
    · left
      have htEq : t' = turnT := Option.some.inj (ht'.symm.trans find_turn)
      subst htEq
      have hr0 : r' = 0 := evalEmitColAt_turn_on pub w (by show r' < 2; exact hr') hm'
      subst hr0
      refine ⟨rfl, rfl, ?_⟩
      simp only [evalEmitTuple_append, turnIoRows]
      rw [show cols "cold" digestLimbs = cols "cold" 4 from rfl,
        evalCols4_turn_com pub w "cold" "cold_0" "cold_1" "cold_2" "cold_3"]
      rfl
    · simp at hpo
  have hperm_pop : ∀ k < 20,
      ∃ pushT ∈ merkleBus.terms, pushT.op = "push" ∧
        ∃ t', D.tables.find? (fun t => t.name == pushT.table) = some t' ∧
          ∃ r', r' < 1 <<< t'.logRows ∧
            evalEmitExpr (evalEmitColAt (d := D) pub w t' r') pushT.multiplicity = Fp61.ofNat 1 ∧
            [Fp61.ofNat (4 + k)] ++ limbsToList (permCur w (4 + k)) =
              evalEmitTuple (evalEmitColAt (d := D) pub w t' r') pushT.tuple := by
    intro k hk
    let r := 4 + k
    have hrShift : r < 1 <<< turnPermT.logRows := by show 4 + k < 32; omega
    have hisM : evalEmitExpr (evalEmitColAt (d := D) pub w turnPermT r) (.col "is_merkle") = Fp61.ofNat 1 := by
      have h1 := evalEmitColAt_perm_is_merkle (d := D) pub w (permT := turnPermT) (by decide) rfl hrShift
      have hc : turnIoRows ≤ r ∧ r < turnIoRows + treeDepth := by unfold turnIoRows treeDepth; omega
      simpa only [evalEmitExpr, hc, and_self, ↓reduceIte] using h1
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus
        (popT := { op := "pop", table := "perm", multiplicity := .col "is_merkle",
                   tuple := [EmitExpr.col "idx"] ++ cols "cur" digestLimbs })
        (by simp [merkleBus, D, guardrailTurnDescriptor]) rfl find_turn_perm r hrShift hisM
    have hpopEq : evalEmitTuple (evalEmitColAt (d := D) pub w turnPermT r)
        ([EmitExpr.col "idx"] ++ cols "cur" digestLimbs) =
        [Fp61.ofNat r] ++ limbsToList (permCur w r) := by
      rw [cols_cur]
      simp only [List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
        evalEmitColAt_perm_idx (d := D) pub w (permT := turnPermT) rfl r,
        evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r (c := "cur_0") (by decide),
        evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r (c := "cur_1") (by decide),
        evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r (c := "cur_2") (by decide),
        evalEmitColAt_perm_merkle_col (d := D) pub w (permT := turnPermT) (by decide) rfl r (c := "cur_3") (by decide),
        permCur, limbsToList]
      rfl
    dsimp only at heq
    rw [hpopEq] at heq
    exact ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩
  refine { start_eq := ?_, step_valid := fun k hk => merkle_row_gates h hk, chain_eq := ?_, root_eq := ?_ }
  · obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ := hperm_pop 0 (by decide)
    rcases hpush_shape pushT t' r' hpm hpo ht' hr' hm' with ⟨_, _, hpEq⟩ | ⟨_, hlo, hhi, hpEq⟩
    · rw [hpEq] at heq
      exact limbsToList_inj (List.cons.inj heq).2
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      omega
  · intro k hk
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ := hperm_pop (k + 1) (by omega)
    rcases hpush_shape pushT t' r' hpm hpo ht' hr' hm' with ⟨_, _, hpEq⟩ | ⟨_, hlo, hhi, hpEq⟩
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      omega
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      have hrEq : r' = 4 + k := by omega
      subst hrEq
      exact limbsToList_inj (List.cons.inj heq).2
  · obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus
        (popT := { op := "pop", table := "turn", multiplicity := .col "on",
                   tuple := [EmitExpr.const (turnIoRows + treeDepth)] ++ cols "root" digestLimbs })
        (by simp [merkleBus, D, guardrailTurnDescriptor]) rfl find_turn 0 (by decide) rfl
    have hpopEq : evalEmitTuple (evalEmitColAt (d := D) pub w turnT 0)
        ([EmitExpr.const (turnIoRows + treeDepth)] ++ cols "root" digestLimbs) =
        [Fp61.ofNat 24] ++ limbsToList (decodePubLimbs pub "root") := by
      simp only [evalEmitTuple_append, turnIoRows, treeDepth]
      rw [show cols "root" digestLimbs = cols "root" 4 from rfl,
        evalCols4_turn_pub pub w "root" "root_0" "root_1" "root_2" "root_3"]
      rfl
    dsimp only at heq
    rw [hpopEq] at heq
    rcases hpush_shape pushT t' r' hpm hpo ht' hr' hm' with ⟨_, _, hpEq⟩ | ⟨_, hlo, hhi, hpEq⟩
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      omega
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      have hrEq : r' = 23 := by omega
      subst hrEq
      exact (limbsToList_inj (List.cons.inj heq).2).symm

/-- Fold a Merkle authentication path `(dir, sib)` bottom-up from `cur`. -/
def merkleFold (H : Hash) : Limbs4 → List (Bool × Limbs4) → Limbs4
  | cur, [] => cur
  | cur, (dir, sib) :: rest =>
    merkleFold H (if dir then merkleNode H sib cur else merkleNode H cur sib) rest

theorem merkleFold_append (H : Hash) :
    ∀ (s₁ s₂ : List (Bool × Limbs4)) (cur : Limbs4),
      merkleFold H cur (s₁ ++ s₂) = merkleFold H (merkleFold H cur s₁) s₂
  | [], _, _ => rfl
  | (_dir, _sib) :: s₁, s₂, _cur => merkleFold_append H s₁ s₂ _

/-- Little-endian leaf index of a direction list (`false` = left/0, `true` = right/1). -/
def pathIndex : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * pathIndex bs

theorem pathIndex_lt : ∀ bs : List Bool, pathIndex bs < 2 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have ih := pathIndex_lt bs
    simp only [pathIndex, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem pathIndex_append_singleton : ∀ (bs : List Bool) (b : Bool),
    pathIndex (bs ++ [b]) = pathIndex bs + (if b then 2 ^ bs.length else 0)
  | [], b => by cases b <;> simp [pathIndex]
  | x :: bs, b => by
    simp only [List.cons_append, pathIndex, pathIndex_append_singleton bs b, List.length_cons,
      Nat.pow_succ]
    cases x <;> cases b <;> simp <;> omega

/-- Subtree root of height `d` at subtree index `idx`, padding missing leaves with `zeroLimbs`
(matching Rust `Accumulator`). -/
def merkleSubtree (H : Hash) (leaves : List Limbs4) : Nat → Nat → Limbs4
  | 0, idx => leaves.getD idx zeroLimbs
  | d + 1, idx =>
    merkleNode H (merkleSubtree H leaves d (2 * idx)) (merkleSubtree H leaves d (2 * idx + 1))

/-- Depth-20 Merkle root of `leaves` (empty leaves padded with `zeroLimbs`). -/
def merkleRoot (H : Hash) (leaves : List Limbs4) : Limbs4 :=
  merkleSubtree H leaves treeDepth 0

theorem list_snoc_of_succ {α : Type} : ∀ {xs : List α} {n : Nat},
    xs.length = n + 1 → ∃ init : List α, ∃ last : α, xs = init ++ [last] ∧ init.length = n
  | [], _, h => by simp at h
  | [x], n, h => by
    have : n = 0 := by simpa using h
    subst this
    exact ⟨[], x, rfl, rfl⟩
  | x :: y :: ys, n, h => by
    cases n with
    | zero => simp at h
    | succ m =>
      obtain ⟨init, last, heq, hlen⟩ := list_snoc_of_succ (xs := y :: ys) (n := m) (by simpa using h)
      exact ⟨x :: init, last, by rw [heq]; rfl, by simp [hlen]⟩

/-- The node inputs an opening path hashes, from the leaf up. -/
def merkleFoldInputs (H : Hash) : Limbs4 → List (Bool × Limbs4) → List (List Fp61)
  | _, [] => []
  | cur, (dir, sib) :: rest =>
    let q := if dir then merkleNodeInput sib cur else merkleNodeInput cur sib
    q :: merkleFoldInputs H (H q) rest

theorem merkleFoldInputs_append (H : Hash) :
    ∀ (s₁ s₂ : List (Bool × Limbs4)) (cur : Limbs4),
      merkleFoldInputs H cur (s₁ ++ s₂) =
        merkleFoldInputs H cur s₁ ++ merkleFoldInputs H (merkleFold H cur s₁) s₂
  | [], _, _ => rfl
  | (dir, sib) :: s₁, s₂, cur => by
    simp only [List.cons_append, merkleFoldInputs, merkleFold, merkleFoldInputs_append H s₁ s₂]
    cases dir <;> rfl

/-- The node inputs of the tree over `leaves` below node `idx` of height `d`. -/
def merkleSubtreeInputs (H : Hash) (leaves : List Limbs4) : Nat → Nat → List (List Fp61)
  | 0, _ => []
  | d + 1, idx =>
    merkleNodeInput (merkleSubtree H leaves d (2 * idx)) (merkleSubtree H leaves d (2 * idx + 1)) ::
      (merkleSubtreeInputs H leaves d (2 * idx) ++ merkleSubtreeInputs H leaves d (2 * idx + 1))

/-- What an opening against the tree over `leaves` hashes: its path and the tree's nodes. -/
def merkleOpenInputs (H : Hash) (leaves : List Limbs4) (leaf : Limbs4) (steps : List (Bool × Limbs4))
    (d idx : Nat) : List (List Fp61) :=
  merkleFoldInputs H leaf steps ++ merkleSubtreeInputs H leaves d idx

theorem merkleSubtree_extract (H : Hash) (leaves : List Limbs4) :
    ∀ (d : Nat) (steps : List (Bool × Limbs4)) (leaf : Limbs4) (idx : Nat),
      steps.length = d →
      merkleFold H leaf steps = merkleSubtree H leaves d idx →
      CollisionIn H (merkleOpenInputs H leaves leaf steps d idx) ∨
        leaf = leaves.getD (idx * 2 ^ d + pathIndex (steps.map Prod.fst)) zeroLimbs
  | 0, steps, leaf, idx, hlen, hroot => by
    have : steps = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    right
    simpa [merkleFold, merkleSubtree, pathIndex] using hroot
  | d + 1, steps, leaf, idx, hlen, hroot => by
    obtain ⟨init, ⟨dir, sib⟩, rfl, hinitLen⟩ := list_snoc_of_succ hlen
    rw [merkleFold_append] at hroot
    simp only [merkleFold, merkleSubtree] at hroot
    let mid := merkleFold H leaf init
    have hmap : ((init ++ [(dir, sib)]).map Prod.fst) = init.map Prod.fst ++ [dir] := by
      simp [List.map_append]
    rw [hmap, pathIndex_append_singleton]
    have hlenFst : (init.map Prod.fst).length = d := by simp [hinitLen]
    rw [hlenFst]
    have hmul2 : (2 * idx) * 2 ^ d = idx * 2 ^ (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2 idx, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d)]
    have hpath : ∀ q ∈ merkleFoldInputs H leaf init, q ∈ merkleOpenInputs H leaves leaf (init ++ [(dir, sib)]) (d + 1) idx :=
      fun q hq => by
        rw [merkleOpenInputs, merkleFoldInputs_append]
        exact List.mem_append_left _ (List.mem_append_left _ hq)
    have hlast : (if dir then merkleNodeInput sib mid else merkleNodeInput mid sib) ∈
        merkleOpenInputs H leaves leaf (init ++ [(dir, sib)]) (d + 1) idx := by
      rw [merkleOpenInputs, merkleFoldInputs_append]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have htop : merkleNodeInput (merkleSubtree H leaves d (2 * idx)) (merkleSubtree H leaves d (2 * idx + 1)) ∈
        merkleOpenInputs H leaves leaf (init ++ [(dir, sib)]) (d + 1) idx :=
      List.mem_append_right _ List.mem_cons_self
    have hsub : ∀ (k : Nat), k = 2 * idx ∨ k = 2 * idx + 1 → ∀ q ∈ merkleOpenInputs H leaves leaf init d k,
        q ∈ merkleOpenInputs H leaves leaf (init ++ [(dir, sib)]) (d + 1) idx := by
      intro k hk q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hpath q hq
      · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
        rcases hk with rfl | rfl
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ hq
    cases dir with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hroot hlast ⊢
      by_cases hinEq : merkleNodeInput mid sib =
          merkleNodeInput (merkleSubtree H leaves d (2 * idx)) (merkleSubtree H leaves d (2 * idx + 1))
      · obtain ⟨hmid, _⟩ := merkleNodeInput_inj hinEq
        rcases merkleSubtree_extract H leaves d init leaf (2 * idx) hinitLen hmid with hc | hleaf
        · exact .inl (hc.mono (hsub _ (.inl rfl)))
        · right
          rw [hleaf, hmul2]
      · exact .inl ⟨_, hlast, _, htop, hinEq, hroot⟩
    | true =>
      simp only [↓reduceIte] at hroot hlast ⊢
      by_cases hinEq : merkleNodeInput sib mid =
          merkleNodeInput (merkleSubtree H leaves d (2 * idx)) (merkleSubtree H leaves d (2 * idx + 1))
      · obtain ⟨_, hmid⟩ := merkleNodeInput_inj hinEq
        rcases merkleSubtree_extract H leaves d init leaf (2 * idx + 1) hinitLen hmid with hc | hleaf
        · exact .inl (hc.mono (hsub _ (.inr rfl)))
        · right
          rw [hleaf]
          congr 1
          rw [Nat.add_mul, Nat.one_mul, hmul2]
          omega
      · exact .inl ⟨_, hlast, _, htop, hinEq, hroot⟩

/-- The 20 `(dir, sib)` steps read off rows `4 .. 23` of `"perm"`. -/
def decodeMerkleSteps (w : TableAssignment) : List (Bool × Limbs4) :=
  (List.range 20).map fun k => (decide (w "perm" "dir" (4 + k) = Fp61.one), permSib w (4 + k))

/-- The leaf index `< 2^20` decoded from the `dir` bits of rows `4 .. 23` of `"perm"`. -/
def decodeMerkleIndex (w : TableAssignment) : Nat :=
  pathIndex ((decodeMerkleSteps w).map Prod.fst)

theorem decodeMerkleIndex_lt (w : TableAssignment) : decodeMerkleIndex w < 2 ^ 20 := by
  unfold decodeMerkleIndex
  have hlen : ((decodeMerkleSteps w).map Prod.fst).length = 20 := by simp [decodeMerkleSteps]
  rw [← hlen]
  exact pathIndex_lt _

theorem guardrailMerklePath_fold {pub w : TableAssignment} (hp : GuardrailMerklePath pub w) :
    merkleFold poseidonHash (decodeCold w) (decodeMerkleSteps w) = decodePubLimbs pub "root" := by
  have haux : ∀ n : Nat, n ≤ 20 →
      merkleFold poseidonHash (decodeCold w)
        ((List.range n).map fun k => (decide (w "perm" "dir" (4 + k) = Fp61.one), permSib w (4 + k))) =
        if n = 0 then decodeCold w else permOut w (4 + (n - 1)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, merkleFold_append, ih (by omega)]
      simp only [List.map_singleton, merkleFold, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcurEq : (if m = 0 then decodeCold w else permOut w (4 + (m - 1))) = permCur w (4 + m) := by
        cases m with
        | zero => exact hp.start_eq.symm
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact (hp.chain_eq m' (by omega)).symm
      rw [hcurEq]
      have hstep := hp.step_valid m (by omega)
      dsimp only at hstep
      obtain ⟨_, _, hout⟩ := hstep
      by_cases hd1 : w "perm" "dir" (4 + m) = Fp61.one <;> simp [hd1, hout]
  have h20 := haux 20 (Nat.le_refl _)
  simpa only [decodeMerkleSteps, show (20 : Nat) ≠ 0 by decide, ↓reduceIte,
    show 4 + (20 - 1) = 23 by decide, hp.root_eq] using h20

/-- **Merkle tree extraction for `guardrailTurnDescriptor`.** Against any leaf list `leaves` whose
depth-20 Merkle root equals `pub.root`, either two of the inputs hashed (`merkleOpenInputs`) collide or `decodeCold w`
equals the leaf at `decodeMerkleIndex w < 2^20`. -/
theorem guardrailTurn_merkle_extract {pub w : TableAssignment} {leaves : List Limbs4}
    (h : Sat guardrailTurnDescriptor pub w)
    (hroot : merkleRoot poseidonHash leaves = decodePubLimbs pub "root") :
    CollisionIn poseidonHash (merkleOpenInputs poseidonHash leaves (decodeCold w) (decodeMerkleSteps w) 20 0) ∨
      (decodeMerkleIndex w < 2 ^ 20 ∧
       decodeCold w = leaves.getD (decodeMerkleIndex w) zeroLimbs) := by
  have hfold := guardrailMerklePath_fold (guardrailTurn_merkle h)
  rw [← hroot] at hfold
  rcases merkleSubtree_extract poseidonHash leaves 20 (decodeMerkleSteps w) (decodeCold w) 0
      (by simp [decodeMerkleSteps]) hfold with hc | hleaf
  · exact .inl hc
  · right
    refine ⟨decodeMerkleIndex_lt w, ?_⟩
    simpa [decodeMerkleIndex] using hleaf

/-! ## Genesis soundness and non-circular predecessor binding -/

/-- The genesis descriptor proved about here is the one `dsig-emit` writes as `guardrail_genesis`. -/
theorem emitted_genesis :
    guardrailEmittedDescriptors.lookup "guardrail_genesis" = some genesisDescriptor := rfl

def genT : EmitTable :=
  { name := "gen", logRows := 1
    columns := [.preprocessedValues "on" [1, 0]] ++
      (names "c0" digestLimbs ++ names "pk" digestLimbs ++ ["cap"]).map EmitColumn.pubCol ++
      (names "base" secretLimbs ++ names "salt" saltLimbs).map EmitColumn.committed }

def genPermT : EmitTable :=
  { name := "perm", logRows := 1, columns := permColumns 1 2 0 }

theorem find_gen : genesisDescriptor.tables.find? (fun t => t.name == "gen") = some genT := rfl
theorem find_gen_perm : genesisDescriptor.tables.find? (fun t => t.name == "perm") = some genPermT := rfl

def decodeGenesisState (pub0 w0 : TableAssignment) : State where
  epoch := 0
  spend := 0
  ewmaFast := 0
  ewmaSlow := 0
  capMask := (pub0 "gen" "cap" 0).val
  slashBase := ⟨w0 "gen" "base_0" 0, w0 "gen" "base_1" 0, w0 "gen" "base_2" 0, w0 "gen" "base_3" 0⟩

def decodeGenesisSalt (w0 : TableAssignment) : Salt :=
  (w0 "gen" "salt_0" 0, w0 "gen" "salt_1" 0)

def decodeGenPubLimbs (pub0 : TableAssignment) (pfx : String) : Limbs4 :=
  ⟨pub0 "gen" s!"{pfx}_0" 0, pub0 "gen" s!"{pfx}_1" 0,
   pub0 "gen" s!"{pfx}_2" 0, pub0 "gen" s!"{pfx}_3" 0⟩

def depositKey (H : Hash) (base : Limbs4) : Limbs4 :=
  H ([Fp61.ofNat domDepositKey, base.l0, base.l1, base.l2, base.l3] ++ List.replicate 7 Fp61.zero)

theorem evalEmitColAt_gen_on (pub0 w0 : TableAssignment) {r : Nat} (hr : r < 2)
    (hon : evalEmitExpr (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT r) (.col "on") = Fp61.ofNat 1) :
    r = 0 := by
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl
  · rfl
  · exfalso
    have h0 : evalEmitExpr (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 1) (.col "on") = Fp61.ofNat 0 := rfl
    rw [h0] at hon
    exact absurd hon (by decide)

theorem evalEmitColAt_gen_pub (pub0 w0 : TableAssignment) {c : String}
    (hc : c ∈ ["c0_0", "c0_1", "c0_2", "c0_3", "pk_0", "pk_1", "pk_2", "pk_3", "cap"]) :
    evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0 c = pub0 "gen" c 0 := by
  unfold evalEmitColAt
  have hf : genT.columns.find? (fun x => x.name == c) = some (.pubCol c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hf]; rfl

theorem evalEmitColAt_gen_com (pub0 w0 : TableAssignment) {c : String}
    (hc : c ∈ ["base_0", "base_1", "base_2", "base_3", "salt_0", "salt_1"]) :
    evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0 c = w0 "gen" c 0 := by
  unfold evalEmitColAt
  have hf : genT.columns.find? (fun x => x.name == c) = some (.committed c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hf]; rfl

theorem evalCols4_gen_pub (pub0 w0 : TableAssignment) (pfx c0 c1 c2 c3 : String)
    (hcols : cols pfx 4 = [.col c0, .col c1, .col c2, .col c3] := by decide)
    (hm0 : c0 ∈ ["c0_0", "c0_1", "c0_2", "c0_3", "pk_0", "pk_1", "pk_2", "pk_3", "cap"] := by decide)
    (hm1 : c1 ∈ ["c0_0", "c0_1", "c0_2", "c0_3", "pk_0", "pk_1", "pk_2", "pk_3", "cap"] := by decide)
    (hm2 : c2 ∈ ["c0_0", "c0_1", "c0_2", "c0_3", "pk_0", "pk_1", "pk_2", "pk_3", "cap"] := by decide)
    (hm3 : c3 ∈ ["c0_0", "c0_1", "c0_2", "c0_3", "pk_0", "pk_1", "pk_2", "pk_3", "cap"] := by decide)
    (ns0 : s!"{pfx}_0" = c0 := by decide) (ns1 : s!"{pfx}_1" = c1 := by decide)
    (ns2 : s!"{pfx}_2" = c2 := by decide) (ns3 : s!"{pfx}_3" = c3 := by decide) :
    evalEmitTuple (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0) (cols pfx 4) =
      limbsToList (decodeGenPubLimbs pub0 pfx) := by
  rw [hcols]
  unfold decodeGenPubLimbs
  rw [mkLimbs_eq (fun c => pub0 "gen" c 0) pfx c0 c1 c2 c3 ns0 ns1 ns2 ns3]
  simp only [evalEmitTuple, List.map, evalEmitExpr,
    evalEmitColAt_gen_pub pub0 w0 hm0, evalEmitColAt_gen_pub pub0 w0 hm1,
    evalEmitColAt_gen_pub pub0 w0 hm2, evalEmitColAt_gen_pub pub0 w0 hm3, limbsToList]

/-- **Soundness of `genesisDescriptor`.** A satisfying assignment whose public capability mask is
below `2^32` decodes to a genesis state satisfying `State.Inv`, binds `c0` to its salted
`poseidonHash` commitment, and binds `pk` to the deposit key of its `slashBase`. -/
theorem genesisDescriptor_sound {pub0 w0 : TableAssignment}
    (hcap : (pub0 "gen" "cap" 0).val < 2 ^ 32)
    (h0 : Sat genesisDescriptor pub0 w0) :
    (decodeGenesisState pub0 w0).Inv ∧
    decodeGenPubLimbs pub0 "c0" =
      commitment poseidonHash (decodeGenesisState pub0 w0) (decodeGenesisSalt w0) ∧
    decodeGenPubLimbs pub0 "pk" =
      depositKey poseidonHash (decodeGenesisState pub0 w0).slashBase := by
  have hp : p61 = 2287828610704211969 := rfl
  have hinv : (decodeGenesisState pub0 w0).Inv :=
    ⟨show 0 < 2 ^ 16 by decide, show 0 < 2 ^ 16 by decide,
     show 0 < 2 ^ 40 by decide, hcap, show 0 < 2 ^ 40 by decide⟩
  let genBus := genesisDescriptor.linmemBuses[0]
  have hbus : linmemBusSat genesisDescriptor pub0 w0 genBus = true :=
    h0.2.2.1 genBus List.mem_cons_self
  have hsbox : ∀ g ∈ sboxGates "perm", polyGateSat genesisDescriptor pub0 w0 g = true := h0.1
  have hrow : ∀ (k : Nat) (hk : k < 2) (ins outs : List EmitExpr),
      (ioPush "gen" "on" k ins outs =
          ioPush "gen" "on" 0 (stateInputs (.const 0) (.const 0) (.const 0) (.const 0) "salt")
            (cols "c0" digestLimbs) ∨
        ioPush "gen" "on" k ins outs =
          ioPush "gen" "on" 1 ([EmitExpr.const domDepositKey] ++ cols "base" secretLimbs ++ zeros 7)
            (cols "pk" digestLimbs)) →
      ins.length = 12 →
      evalEmitTuple (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0) outs =
        limbsToList (poseidonHash
          (evalEmitTuple (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0) ins)) := by
    intro k hk ins outs hterm hinsLen
    have hkShift : k < 1 <<< genPermT.logRows := by show k < 2; omega
    have hsel : evalEmitExpr (evalEmitColAt (d := genesisDescriptor) pub0 w0 genPermT k)
        (.col "sel_io") = Fp61.ofNat 1 := by
      simp only [evalEmitExpr, evalEmitColAt_perm_sel_io (d := genesisDescriptor) pub0 w0
        (permT := genPermT) rfl hkShift, hk, ↓reduceIte]
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus (popT := ioPop "perm")
        (by simp [genBus, genesisDescriptor]) rfl find_gen_perm k hkShift hsel
    have hpOut := perm_row_poseidon find_gen_perm rfl rfl rfl hsbox (r := k) (by show k < 2; omega)
    have hpopTup : evalEmitTuple (evalEmitColAt (d := genesisDescriptor) pub0 w0 genPermT k)
        (ioPop "perm").tuple =
        [Fp61.ofNat k] ++ ((List.range 12).map fun i => w0 "perm" s!"in_{i}" k) ++
          limbsToList (poseidonHash ((List.range 12).map fun i => w0 "perm" s!"in_{i}" k)) := by
      simp only [ioPop, evalEmitTuple_append]
      rw [hpOut]
      rfl
    rw [hpopTup] at heq
    simp only [genBus, genesisDescriptor, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hpm
    have hmatch : pushT = ioPush "gen" "on" k ins outs := by
      rcases hpm with rfl | rfl | rfl
      · rcases hterm with hA | hB
        · exact hA.symm
        · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
          have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at hB
      · rcases hterm with hA | hB
        · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
          have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at hA
        · exact hB.symm
      · simp [ioPop] at hpo
    rw [hmatch] at ht' hm' heq
    have htEq : t' = genT := Option.some.inj (ht'.symm.trans find_gen)
    subst htEq
    have hr0 : r' = 0 := evalEmitColAt_gen_on pub0 w0 (by show r' < 2; exact hr') hm'
    subst hr0
    simp only [ioPush, evalEmitTuple_append] at heq
    have hcons : ([Fp61.ofNat k] ++ ((List.range 12).map fun i => w0 "perm" s!"in_{i}" k)) ++
        limbsToList (poseidonHash ((List.range 12).map fun i => w0 "perm" s!"in_{i}" k)) =
        ([Fp61.ofNat k] ++ evalEmitTuple (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0) ins) ++
        evalEmitTuple (evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0) outs := heq
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcons
    obtain ⟨_, htail⟩ := hcons
    obtain ⟨hinsEq, houtsEq⟩ := append12_inj (by simp) (by simp [evalEmitTuple, hinsLen]) htail
    rw [← houtsEq, hinsEq]
  have hr0 := hrow 0 (by decide) _ _ (Or.inl rfl) (by decide)
  have hr1 := hrow 1 (by decide) _ _ (Or.inr rfl) (by decide)
  have envP (c : String)
      (hc : c ∈ ["c0_0", "c0_1", "c0_2", "c0_3", "pk_0", "pk_1", "pk_2", "pk_3", "cap"] := by decide) :
      evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0 c = pub0 "gen" c 0 :=
    evalEmitColAt_gen_pub pub0 w0 hc
  have envW (c : String)
      (hc : c ∈ ["base_0", "base_1", "base_2", "base_3", "salt_0", "salt_1"] := by decide) :
      evalEmitColAt (d := genesisDescriptor) pub0 w0 genT 0 c = w0 "gen" c 0 :=
    evalEmitColAt_gen_com pub0 w0 hc
  refine ⟨hinv, limbsToList_inj ?_, limbsToList_inj ?_⟩
  · rw [show cols "c0" digestLimbs = cols "c0" 4 from rfl,
      evalCols4_gen_pub pub0 w0 "c0" "c0_0" "c0_1" "c0_2" "c0_3"] at hr0
    rw [hr0]
    apply congrArg limbsToList
    apply congrArg poseidonHash
    unfold stateInputs commitInput
    rw [cols_base, cols_salt]
    simp only [domState, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envP "cap", envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      envW "salt_0", envW "salt_1",
      decodeGenesisState, decodeGenesisSalt, ofNat_val_self]
  · rw [show cols "pk" digestLimbs = cols "pk" 4 from rfl,
      evalCols4_gen_pub pub0 w0 "pk" "pk_0" "pk_1" "pk_2" "pk_3"] at hr1
    rw [hr1]
    apply congrArg limbsToList
    unfold depositKey
    apply congrArg poseidonHash
    rw [cols_base, zeros7_eq]
    simp only [domDepositKey, List.replicate, List.cons_append, List.nil_append,
      evalEmitTuple, List.map, evalEmitExpr,
      envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      decodeGenesisState]
    rfl

/-- Canonical field bounds (`< p61`) on the five integer counters of `State`. Unlike `State.Inv`,
`decodeState w` satisfies `StateLtP61` unconditionally for every witness `w`. -/
def StateLtP61 (S : State) : Prop :=
  S.epoch < p61 ∧ S.spend < p61 ∧ S.ewmaFast < p61 ∧ S.ewmaSlow < p61 ∧ S.capMask < p61

theorem stateLtP61_of_inv {S : State} (hS : S.Inv) : StateLtP61 S := by
  obtain ⟨hf, hs, hsp, hm, he⟩ := hS
  have hp : p61 = 2287828610704211969 := rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem decodeState_lt_p61 (w : TableAssignment) : StateLtP61 (decodeState w) :=
  ⟨(w "turn" "epoch" 0).isLt, (w "turn" "spend" 0).isLt, (w "turn" "ef" 0).isLt,
   (w "turn" "es" 0).isLt, (w "turn" "cap" 0).isLt⟩

/-- `commitInput` is injective on all states whose counters are canonical field residues `< p61`
(without needing `State.Inv`). -/
theorem commitInput_inj_lt_p61 {S S' : State} {salt salt' : Salt}
    (hS : StateLtP61 S) (hS' : StateLtP61 S')
    (h : commitInput S salt = commitInput S' salt') : S = S' ∧ salt = salt' := by
  obtain ⟨he, hsp, hf, hs, hm⟩ := hS
  obtain ⟨he', hsp', hf', hs', hm'⟩ := hS'
  have g : ∀ i : Nat,
      (commitInput S salt).getD i Fp61.zero = (commitInput S' salt').getD i Fp61.zero :=
    fun i => by rw [h]
  have e1 := ofNat_inj he he' (g 1)
  have e2 := ofNat_inj hsp hsp' (g 2)
  have e3 := ofNat_inj hf hf' (g 3)
  have e4 := ofNat_inj hs hs' (g 4)
  have e5 := ofNat_inj hm hm' (g 5)
  have b0 : S.slashBase.l0 = S'.slashBase.l0 := g 6
  have b1 : S.slashBase.l1 = S'.slashBase.l1 := g 7
  have b2 : S.slashBase.l2 = S'.slashBase.l2 := g 8
  have b3 : S.slashBase.l3 = S'.slashBase.l3 := g 9
  have s0 : salt.1 = salt'.1 := g 10
  have s1 : salt.2 = salt'.2 := g 11
  obtain ⟨ep, sp, fa, sl, cm, ⟨a0, a1, a2, a3⟩⟩ := S
  obtain ⟨ep', sp', fa', sl', cm', ⟨a0', a1', a2', a3'⟩⟩ := S'
  obtain ⟨t0, t1⟩ := salt
  obtain ⟨t0', t1'⟩ := salt'
  dsimp only at e1 e2 e3 e4 e5 b0 b1 b2 b3 s0 s1
  subst e1 e2 e3 e4 e5 b0 b1 b2 b3 s0 s1
  exact ⟨rfl, rfl⟩

/-- **Non-circular commitment binding.** Because every counter of `decodeState w` is a canonical
residue `< p61`, matching `commitment H (decodeState w) (decodeSalt w)` against a predecessor
`(S_prev, salt_prev)` with `S_prev.Inv` recovers `decodeState w = S_prev` (and hence transfers
`S_prev.Inv` to `(decodeState w).Inv`) **without** assuming `(decodeState w).Inv` beforehand. -/
theorem commitInput_inj_of_lt_p61 {H : Hash} {w : TableAssignment}
    {S_prev : State} {salt_prev : Salt} (hPrev : S_prev.Inv)
    (h : commitment H (decodeState w) (decodeSalt w) = commitment H S_prev salt_prev) :
    CollisionIn H [commitInput (decodeState w) (decodeSalt w), commitInput S_prev salt_prev] ∨
      (decodeState w = S_prev ∧ decodeSalt w = salt_prev) := by
  by_cases hq : commitInput (decodeState w) (decodeSalt w) = commitInput S_prev salt_prev
  · exact .inr (commitInput_inj_lt_p61 (decodeState_lt_p61 w) (stateLtP61_of_inv hPrev) hq)
  · exact .inl (.pair hq h)

/-! ## Inductive multi-turn soundness and epoch-wrap falsifier -/

/-- **Inductive turn soundness (direct commitment link).** When `decodeCold w` equals the
commitment of a valid predecessor state `S_prev` (`S_prev.Inv`), `Sat guardrailTurnDescriptor pub w`
implies—up to a collision among the inputs it names—that `(decodeState w).Inv` holds (`decodeState w = S_prev`,
preventing any modulo-`p61` counter wrap), the integer `step` succeeds with `S'` satisfying `S'.Inv`,
and `cnew`, `nul`, `tier`, and `tag` equal the authentic outputs of the transition. -/
theorem guardrailTurn_inductive_step {pub w : TableAssignment} {tool : Nat}
    {S_prev : State} {salt_prev : Salt}
    (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
    (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
    (hPrev : S_prev.Inv)
    (hLink : decodeCold w = commitment poseidonHash S_prev salt_prev)
    (h : Sat guardrailTurnDescriptor pub w) :
    CollisionIn poseidonHash [commitInput (decodeState w) (decodeSalt w), commitInput S_prev salt_prev] ∨
      (decodeState w = S_prev ∧ decodeSalt w = salt_prev ∧ (decodeState w).Inv ∧
       ∃ S' : State,
         step (decodePolicy pub) S_prev (pubNat pub "score") (pubNat pub "cost") tool = some S' ∧
         S'.Inv ∧
         decodePubLimbs pub "cnew" = commitment poseidonHash S' (decodeNextSalt w) ∧
         decodePubLimbs pub "nul" = nullifier poseidonHash S_prev.slashBase S_prev.epoch ∧
         pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast ∧
         decodePubLimbs pub "tag" =
           slashTag4 S_prev.slashBase
             (slope poseidonHash S_prev.slashBase S_prev.epoch)
             (pub "turn" "x" 0)) := by
  obtain ⟨hcold, hnul, hslope, _, htag⟩ := guardrailTurn_hashes h
  have hcomm : commitment poseidonHash (decodeState w) (decodeSalt w) =
      commitment poseidonHash S_prev salt_prev := hcold.symm.trans hLink
  rcases commitInput_inj_of_lt_p61 hPrev hcomm with hcol | ⟨hSeq, hSalt⟩
  · exact .inl hcol
  · right
    have hInv : (decodeState w).Inv := hSeq ▸ hPrev
    obtain ⟨S', hstep, hef, hes, hsp, hep, hS'Inv, htier⟩ :=
      guardrailTurn_step hP hscore hcost htool hInv h
    have hcnew := guardrailTurn_cnew_eq_commitment hstep hef hes hsp hep h
    rw [hSeq] at hstep hnul hslope htag
    rw [hslope] at htag
    exact ⟨hSeq, hSalt, hInv, S', hstep, hS'Inv, hcnew, hnul, htier, htag⟩

/-- What a turn against the tree over committed `entries` hashes: its opening path, the tree, its own
state's commitment and the entries' commitments. -/
def merkleTurnInputs (entries : List (State × Salt)) (w : TableAssignment) : List (List Fp61) :=
  merkleOpenInputs poseidonHash (entries.map fun p => commitment poseidonHash p.1 p.2) (decodeCold w)
      (decodeMerkleSteps w) 20 0 ++
    commitInput (decodeState w) (decodeSalt w) :: entries.map fun p => commitInput p.1 p.2

theorem merkleTurnInputs_pair {entries : List (State × Salt)} {w : TableAssignment} {i : Nat}
    (hi : i < entries.length) :
    ∀ q ∈ [commitInput (decodeState w) (decodeSalt w), commitInput entries[i].1 entries[i].2],
      q ∈ merkleTurnInputs entries w := by
  intro q hq
  refine List.mem_append_right _ ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · exact List.mem_cons_self
  · rw [List.mem_singleton.mp hq]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)

/-- **Inductive turn soundness (Merkle-authenticated membership).** When `pub.root` is the depth-20
Merkle root of `2^20` committed `(State × Salt)` entries each satisfying `State.Inv`, a satisfying
turn proof either exhibits a collision among `merkleTurnInputs` or opens the leaf at `decodeMerkleIndex w`
to a valid predecessor state and executes the exact integer `step` to a valid successor `S'`. -/
theorem guardrailTurn_merkle_inductive_step {pub w : TableAssignment} {tool : Nat}
    {entries : List (State × Salt)}
    (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
    (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
    (hlen : entries.length = 2 ^ 20)
    (hEntries : ∀ p ∈ entries, p.1.Inv)
    (hroot : merkleRoot poseidonHash (entries.map fun p => commitment poseidonHash p.1 p.2) =
      decodePubLimbs pub "root")
    (h : Sat guardrailTurnDescriptor pub w) :
    CollisionIn poseidonHash (merkleTurnInputs entries w) ∨
      (∃ (hidx : decodeMerkleIndex w < entries.length),
        let prev := entries[decodeMerkleIndex w]
        decodeState w = prev.1 ∧ decodeSalt w = prev.2 ∧ (decodeState w).Inv ∧
        ∃ S' : State,
          step (decodePolicy pub) prev.1 (pubNat pub "score") (pubNat pub "cost") tool = some S' ∧
          S'.Inv ∧
          decodePubLimbs pub "cnew" = commitment poseidonHash S' (decodeNextSalt w) ∧
          decodePubLimbs pub "nul" = nullifier poseidonHash prev.1.slashBase prev.1.epoch ∧
          pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast ∧
          decodePubLimbs pub "tag" =
            slashTag4 prev.1.slashBase
              (slope poseidonHash prev.1.slashBase prev.1.epoch)
              (pub "turn" "x" 0)) := by
  rcases guardrailTurn_merkle_extract h hroot with hcol | ⟨hidx20, hcoldEq⟩
  · exact .inl (hcol.mono fun _ hq => List.mem_append_left _ hq)
  · have hidx : decodeMerkleIndex w < entries.length := hlen ▸ hidx20
    have hmapGet : (entries.map fun p => commitment poseidonHash p.1 p.2).getD
        (decodeMerkleIndex w) zeroLimbs =
        commitment poseidonHash entries[decodeMerkleIndex w].1 entries[decodeMerkleIndex w].2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl
    rw [hmapGet] at hcoldEq
    have hPrev : entries[decodeMerkleIndex w].1.Inv := hEntries _ (List.getElem_mem hidx)
    rcases guardrailTurn_inductive_step hP hscore hcost htool hPrev hcoldEq h with hcol | hres
    · exact .inl (hcol.mono (merkleTurnInputs_pair hidx))
    · exact .inr ⟨hidx, hres⟩

/-- Verified turn bundle in a multi-turn execution chain. -/
structure TurnBundle where
  pub : TableAssignment
  w : TableAssignment
  tool : Nat
  policy_wf : (decodePolicy pub).WF
  score_lt : pubNat pub "score" < 2 ^ 16
  cost_lt : pubNat pub "cost" < 2 ^ 40
  tool_onehot : ToolOneHot pub tool
  sat : Sat guardrailTurnDescriptor pub w

/-- Sequential commitment chaining from initial commitment `c`: each turn opens the commitment
emitted as `cnew` by the preceding turn (starting at `c0` from genesis). -/
def ChainCommits : Limbs4 → List TurnBundle → Prop
  | _, [] => True
  | c, t :: ts => decodeCold t.w = c ∧ ChainCommits (decodePubLimbs t.pub "cnew") ts

/-- Specification-level multi-turn execution relation from `(S, salt)` across `turns`, recording
the exact state trajectory `states` (length `turns.length`). -/
def ChainSteps : State → Salt → List TurnBundle → List (State × Salt) → Prop
  | _, _, [], [] => True
  | S, salt, t :: ts, (S', salt') :: rest =>
    decodeState t.w = S ∧
    decodeSalt t.w = salt ∧
    S.Inv ∧
    salt' = decodeNextSalt t.w ∧
    step (decodePolicy t.pub) S (pubNat t.pub "score") (pubNat t.pub "cost") t.tool = some S' ∧
    S'.Inv ∧
    decodePubLimbs t.pub "cnew" = commitment poseidonHash S' salt' ∧
    decodePubLimbs t.pub "nul" = nullifier poseidonHash S.slashBase S.epoch ∧
    pubNat t.pub "tier" = tierOf (decodePolicy t.pub) S'.ewmaFast ∧
    decodePubLimbs t.pub "tag" =
      slashTag4 S.slashBase
        (slope poseidonHash S.slashBase S.epoch)
        (t.pub "turn" "x" 0) ∧
    GuardrailMerklePath t.pub t.w ∧
    ChainSteps S' salt' ts rest
  | _, _, _, _ => False

/-- The commitment inputs of a chain run from `(S, salt)`: each turn's opened state and the state
the specification has reached before it. -/
def chainInputs : State → Salt → List TurnBundle → List (List Fp61)
  | _, _, [] => []
  | S, salt, t :: ts =>
    commitInput (decodeState t.w) (decodeSalt t.w) :: commitInput S salt ::
      match step (decodePolicy t.pub) S (pubNat t.pub "score") (pubNat t.pub "cost") t.tool with
      | some S' => chainInputs S' (decodeNextSalt t.w) ts
      | none => []

theorem guardrailChain_steps {turns : List TurnBundle} :
    ∀ {S : State} {salt : Salt},
      S.Inv →
      ChainCommits (commitment poseidonHash S salt) turns →
      CollisionIn poseidonHash (chainInputs S salt turns) ∨
        ∃ traj : List (State × Salt),
          traj.length = turns.length ∧ ChainSteps S salt turns traj := by
  induction turns with
  | nil =>
    intro S salt _ _
    exact .inr ⟨[], rfl, trivial⟩
  | cons t ts ih =>
    intro S salt hS ⟨hlink, hrest⟩
    rcases guardrailTurn_inductive_step t.policy_wf t.score_lt t.cost_lt t.tool_onehot
        hS hlink t.sat with hcol | ⟨hSeq, hSalt, _, S', hstep, hS'Inv, hcnew, hnul, htier, htag⟩
    · refine .inl (hcol.mono fun q hq => ?_)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [hcnew] at hrest
      rcases ih hS'Inv hrest with hcol | ⟨traj, hlen, hsteps⟩
      · refine .inl (hcol.mono fun q hq => ?_)
        simp only [chainInputs, hstep]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)
      · refine .inr ⟨(S', decodeNextSalt t.w) :: traj, by simp [hlen], ?_⟩
        exact ⟨hSeq, hSalt, hS, rfl, hstep, hS'Inv, hcnew, hnul, htier, htag,
          guardrailTurn_merkle t.sat, hsteps⟩

/-- **End-to-end multi-turn chain soundness from `genesisDescriptor`.** Starting from a satisfying
genesis proof (`pub0.cap < 2^32`) and an arbitrary list of verified turns chained by commitments,
either two of `chainInputs` collide, or EVERY turn in the chain satisfies `State.Inv`, executes
the exact integer `step` from `S_0 = decodeGenesisState pub0 w0` without modulo-`p61` wrap,
verifies its depth-20 Merkle path, and emits authentic nullifiers, tiers, slash tags, and
successor commitments. -/
theorem guardrailChain_sound {pub0 w0 : TableAssignment} (turns : List TurnBundle)
    (hcap : (pub0 "gen" "cap" 0).val < 2 ^ 32)
    (hgen : Sat genesisDescriptor pub0 w0)
    (hchain : ChainCommits (decodeGenPubLimbs pub0 "c0") turns) :
    CollisionIn poseidonHash (chainInputs (decodeGenesisState pub0 w0) (decodeGenesisSalt w0) turns) ∨
      ((decodeGenesisState pub0 w0).Inv ∧
       decodeGenPubLimbs pub0 "c0" =
         commitment poseidonHash (decodeGenesisState pub0 w0) (decodeGenesisSalt w0) ∧
       decodeGenPubLimbs pub0 "pk" =
         depositKey poseidonHash (decodeGenesisState pub0 w0).slashBase ∧
       ∃ traj : List (State × Salt),
         traj.length = turns.length ∧
         ChainSteps (decodeGenesisState pub0 w0) (decodeGenesisSalt w0) turns traj) := by
  obtain ⟨hinv0, hc0, hpk⟩ := genesisDescriptor_sound hcap hgen
  rw [hc0] at hchain
  rcases guardrailChain_steps hinv0 hchain with hcol | ⟨traj, hlen, hsteps⟩
  · exact .inl hcol
  · exact .inr ⟨hinv0, hc0, hpk, traj, hlen, hsteps⟩

/-- **Necessity of commitment chaining (`unlinked_predecessor_allows_epoch_wrap`).** At
`epoch = p61 - 1`, `(epoch + 1) % p61 = 0 < 2^40`, so an unlinked predecessor state violates
`State.Inv` and is rejected by `step`, yet still admits a valid `TurnRel` witness wrapping its
epoch counter back to `0`. Commitment binding via `hash_io` from genesis rules out this state. -/
theorem unlinked_predecessor_allows_epoch_wrap :
    let P : Policy := ⟨32768, 4096, 65536, 65536, 32768, 200⟩
    let S_wrap : State := ⟨p61 - 1, 0, 0, 0, 1, zeroLimbs⟩
    let S_wrapped : State := ⟨0, 1, 0, 0, 1, zeroLimbs⟩
    let wit : TurnWitness := turnWitness P S_wrap S_wrapped 0
    P.WF ∧
    ¬ S_wrap.Inv ∧
    step P S_wrap 0 1 0 = none ∧
    TurnRel P S_wrap 0 1 0 0 wit := by
  refine ⟨by unfold Policy.WF; decide, by unfold State.Inv; decide, by decide, ?_⟩
  exact
    { fast_update := by decide
      fast_val := (bitsVal_natBits 16 0 (by decide)).symm
      fast_rem := (bitsVal_natBits 16 0 (by decide)).symm
      fast_gap := by
        show CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 65536) CommRingOps.one) (Fp61.ofNat 0) =
          bitsVal (natBits 16 65535)
        rw [bitsVal_natBits 16 65535 (by decide)]; decide
      slow_update := by decide
      slow_val := (bitsVal_natBits 16 0 (by decide)).symm
      slow_rem := (bitsVal_natBits 16 0 (by decide)).symm
      slow_gap := by
        show CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 65536) CommRingOps.one) (Fp61.ofNat 0) =
          bitsVal (natBits 16 65535)
        rw [bitsVal_natBits 16 65535 (by decide)]; decide
      spend_update := by decide
      spend_val := (bitsVal_natBits 40 1 (by decide)).symm
      spend_slack := by
        show CommRingOps.sub (Fp61.ofNat 200) (Fp61.ofNat 1) = bitsVal (natBits 40 199)
        rw [bitsVal_natBits 40 199 (by decide)]; decide
      cap_val := (bitsVal_natBits 32 1 (by decide)).symm
      cap_bit := by decide
      tier_bool := .inl rfl
      tier_gap := by
        show CommRingOps.add
            (CommRingOps.mul (CommRingOps.sub CommRingOps.one (Fp61.ofNat 0))
              (CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 32768) CommRingOps.one) (Fp61.ofNat 0)))
            (CommRingOps.mul (Fp61.ofNat 0) (CommRingOps.sub (Fp61.ofNat 0) (Fp61.ofNat 32768))) =
          bitsVal (natBits 16 32767)
        rw [bitsVal_natBits 16 32767 (by decide)]; decide
      epoch_update := by decide
      epoch_val := (bitsVal_natBits 40 0 (by decide)).symm
      efBits_len := natBits_length _ _
      remFBits_len := natBits_length _ _
      gapFBits_len := natBits_length _ _
      esBits_len := natBits_length _ _
      remSBits_len := natBits_length _ _
      gapSBits_len := natBits_length _ _
      spendBits_len := natBits_length _ _
      slackBits_len := natBits_length _ _
      capBits_len := natBits_length _ _
      tierBits_len := natBits_length _ _
      epochBits_len := natBits_length _ _
      efBits_bool := natBits_isBits _ _
      remFBits_bool := natBits_isBits _ _
      gapFBits_bool := natBits_isBits _ _
      esBits_bool := natBits_isBits _ _
      remSBits_bool := natBits_isBits _ _
      gapSBits_bool := natBits_isBits _ _
      spendBits_bool := natBits_isBits _ _
      slackBits_bool := natBits_isBits _ _
      capBits_bool := natBits_isBits _ _
      tierBits_bool := natBits_isBits _ _
      epochBits_bool := natBits_isBits _ _ }

/-! ## Active v2 `Ext5` slash-line turn descriptor (`guardrail_turn_ext5`) -/

section Ext5Turn

open Dsig.Tactics.FieldAlg

abbrev D5 : CanonicalDescriptor := guardrailTurnExt5Descriptor

/-- The descriptor proved about here is the active v2 descriptor `dsig-emit` writes as
    `guardrail_turn_ext5`. -/
theorem emitted_turn_ext5 :
    guardrailEmittedDescriptors.lookup "guardrail_turn_ext5" = some guardrailTurnExt5Descriptor := rfl

def turnExt5T : EmitTable :=
  { name := "turn", logRows := 1
    columns := [.preprocessedValues "on" [1, 0]] ++
      turnExt5PublicColumns.map EmitColumn.pubCol ++
      turnExt5CommittedColumns.map EmitColumn.committed }

def turnExt5PermT : EmitTable :=
  { name := "perm", logRows := turnPermLogRows
    columns := permExt5Columns turnPermLogRows turnIoRows treeDepth }

theorem find_turnExt5 : D5.tables.find? (fun t => t.name == "turn") = some turnExt5T := rfl
theorem find_turnExt5_perm : D5.tables.find? (fun t => t.name == "perm") = some turnExt5PermT := rfl

def colOf5 (c : String) : Option EmitColumn := turnExt5T.columns.find? fun x => x.name == c

theorem committed5_lookup :
    (turnExt5CommittedColumns.all fun c => colOf5 c == some (.committed c)) = true := by
  have hd : disjointFromPub turnExt5PublicColumns turnExt5CommittedColumns = true := by
    decide +kernel
  refine List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr ?_
  obtain ⟨hon, hP⟩ := not_mem_of_disjointFromPub hd hc
  exact find_committed_col _ _ _ hc (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact fun h => hon h.symm) hP

theorem pub5_lookup :
    (turnExt5PublicColumns.all fun c => colOf5 c == some (.pubCol c)) = true := by
  have hd : (turnExt5PublicColumns.all fun c => c != "on") = true := by decide +kernel
  refine List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr ?_
  have hon : c ≠ "on" := by simpa using List.all_eq_true.mp hd c hc
  exact find_pub_col _ _ _ hc (fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact fun h => hon h.symm)

theorem colOf5_committed {c : String} (hc : c ∈ turnExt5CommittedColumns) :
    colOf5 c = some (.committed c) :=
  eq_of_beq (List.all_eq_true.mp committed5_lookup c hc)

theorem colOf5_pub {c : String} (hc : c ∈ turnExt5PublicColumns) :
    colOf5 c = some (.pubCol c) :=
  eq_of_beq (List.all_eq_true.mp pub5_lookup c hc)

abbrev env5 (pub w : TableAssignment) : String → Int := rowZ (d := D5) pub w turnExt5T 0

theorem evalEmitColAt_turnExt5_on (pub w : TableAssignment) {r : Nat} (hr : r < 2)
    (hon : evalEmitExpr (evalEmitColAt (d := D5) pub w turnExt5T r) (.col "on") = Fp61.ofNat 1) :
    r = 0 := by
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl
  · rfl
  · exfalso
    have h0 : evalEmitExpr (evalEmitColAt (d := D5) pub w turnExt5T 1) (.col "on") = Fp61.ofNat 0 := rfl
    rw [h0] at hon
    exact absurd hon (by decide)

theorem evalEmitColAt_turnExt5_com (pub w : TableAssignment) {c : String}
    (hc : c ∈ turnExt5CommittedColumns) :
    evalEmitColAt (d := D5) pub w turnExt5T 0 c = w "turn" c 0 := by
  unfold evalEmitColAt
  rw [show turnExt5T.columns.find? (fun x => x.name == c) = some (.committed c) from colOf5_committed hc]
  rfl

theorem evalEmitColAt_turnExt5_pub (pub w : TableAssignment) {c : String}
    (hc : c ∈ turnExt5PublicColumns) :
    evalEmitColAt (d := D5) pub w turnExt5T 0 c = pub "turn" c 0 := by
  unfold evalEmitColAt
  rw [show turnExt5T.columns.find? (fun x => x.name == c) = some (.pubCol c) from colOf5_pub hc]
  rfl

theorem com5_ofInt (pub w : TableAssignment) {c : String} (hc : c ∈ turnExt5CommittedColumns) :
    w "turn" c 0 = ofInt (env5 pub w c) := by
  rw [← rowZ_spec]
  exact (evalEmitColAt_turnExt5_com pub w hc).symm

theorem pub5_ofInt (pub w : TableAssignment) {c : String} (hc : c ∈ turnExt5PublicColumns) :
    pub "turn" c 0 = ofInt (env5 pub w c) := by
  rw [← rowZ_spec]
  exact (evalEmitColAt_turnExt5_pub pub w hc).symm

theorem env5_com (pub w : TableAssignment) {c : String} (hc : c ∈ turnExt5CommittedColumns) :
    env5 pub w c = (((w "turn" c 0).val : Nat) : Int) := by
  rw [com5_ofInt pub w hc, ofInt_val]
  exact (Int.emod_eq_of_lt (rowZ_nonneg _ _ _ _ _) (by rw [p61_cast]; exact rowZ_lt _ _ _ _ _)).symm

theorem env5_pub (pub w : TableAssignment) {c : String} (hc : c ∈ turnExt5PublicColumns) :
    env5 pub w c = (((pub "turn" c 0).val : Nat) : Int) := by
  rw [pub5_ofInt pub w hc, ofInt_val]
  exact (Int.emod_eq_of_lt (rowZ_nonneg _ _ _ _ _) (by rw [p61_cast]; exact rowZ_lt _ _ _ _ _)).symm

/-! ### Transition gates of `guardrailTurnExt5Descriptor` -/

set_option maxRecDepth 100000 in
theorem turnExt5Gates_table : (turnExt5Gates.all fun g => g.table == "turn") = true := by decide

theorem turnExt5_gate {pub w : TableAssignment} (h : Sat D5 pub w) {g : EmitPolyGate}
    (hg : g ∈ turnExt5Gates) : evalZ (env5 pub w) g.expr % (p61 : Int) = 0 := by
  have ht : g.table = "turn" := eq_of_beq (List.all_eq_true.mp turnExt5Gates_table g hg)
  exact polyGate_rowZ (t := turnExt5T) (by rw [ht]; exact find_turnExt5)
    (h.1 g (List.mem_append_left _ (List.mem_append_left _ hg))) 0 (by decide)

theorem boolGates5_sub {pfx : String} {n : Nat} (hp : (pfx, n) ∈ bitGroups) {g : EmitPolyGate}
    (hg : g ∈ boolGates "turn" pfx n) : g ∈ turnExt5Gates := by
  unfold turnExt5Gates
  simp only [bitGroups, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, ewmaBits, spendBits, capBits, epochBits, hg, true_or,
    or_true]

theorem bitGroups5_committed {pfx : String} {n : Nat} (hp : (pfx, n) ∈ bitGroups) {c : String}
    (hc : c ∈ names pfx n) : c ∈ turnExt5CommittedColumns := by
  unfold turnExt5CommittedColumns
  simp only [bitGroups, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [List.mem_append, ewmaBits, spendBits, capBits, epochBits, hc, true_or, or_true]

theorem group5_bit {pub w : TableAssignment} (h : Sat D5 pub w) {pfx : String} {n : Nat}
    (hp : (pfx, n) ∈ bitGroups) {c : String} (hc : c ∈ names pfx n) :
    env5 pub w c = 0 ∨ env5 pub w c = 1 := by
  have hg := turnExt5_gate h (boolGates5_sub hp (List.mem_map.mpr ⟨c, hc, rfl⟩))
  rw [evalZ_bool] at hg
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) hg

theorem bitsAt5_ofInt (pub w : TableAssignment) (pfx : String) (n : Nat) (hp : (pfx, n) ∈ bitGroups) :
    bitsVal (bitsAt w pfx n) = ofInt (bitsZ ((names pfx n).map (env5 pub w))) := by
  rw [bitsVal_ofInt, bitsAt, List.map_map]
  congr 2
  exact List.map_congr_left fun c hc => (env5_com pub w (bitGroups5_committed hp hc)).symm

theorem bitsAt5_isBits {pub w : TableAssignment} (h : Sat D5 pub w) (pfx : String) (n : Nat)
    (hp : (pfx, n) ∈ bitGroups) : IsBits (bitsAt w pfx n) := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have he := env5_com pub w (bitGroups5_committed hp hc)
  rcases group5_bit h hp hc with h0 | h1
  · left; apply Fp61.ext; show _ = 0 % p61; rw [Nat.zero_mod]; omega
  · right; apply Fp61.ext; show _ = 1 % p61; rw [Nat.one_mod_eq_one.mpr (by decide)]; omega

theorem ewma5_mem {sfx alpha tau old new nb rb gb : String}
    (hm : ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "f" "alpha_f" "tau_f" "ef" "ef_n" "efb" "rfb" "gfb" ∨
      ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "s" "alpha_s" "tau_s" "es" "es_n" "esb" "rsb" "gsb")
    {g : EmitPolyGate} (hg : g ∈ ewmaGates sfx alpha tau old new nb rb gb) : g ∈ turnExt5Gates := by
  unfold turnExt5Gates
  rcases hm with hm | hm <;> rw [hm] at hg <;>
    simp only [List.mem_append, hg, true_or, or_true]

theorem ewma5_rows {pub w : TableAssignment} (h : Sat D5 pub w) {sfx alpha tau old new nb rb gb : String}
    (hm : ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "f" "alpha_f" "tau_f" "ef" "ef_n" "efb" "rfb" "gfb" ∨
      ewmaGates sfx alpha tau old new nb rb gb = ewmaGates "s" "alpha_s" "tau_s" "es" "es_n" "esb" "rsb" "gsb") :
    ((65536 - env5 pub w alpha) * env5 pub w old + env5 pub w alpha * env5 pub w "score" -
        (65536 * env5 pub w new + bitsZ ((names rb 16).map (env5 pub w)))) % (p61 : Int) = 0 ∧
    (env5 pub w new - bitsZ ((names nb 16).map (env5 pub w))) % (p61 : Int) = 0 ∧
    (env5 pub w tau - 1 - env5 pub w new - bitsZ ((names gb 16).map (env5 pub w))) % (p61 : Int) = 0 := by
  have hx : ∀ g ∈ ewmaGates sfx alpha tau old new nb rb gb,
      evalZ (env5 pub w) g.expr % (p61 : Int) = 0 := fun g hg => turnExt5_gate h (ewma5_mem hm hg)
  simp only [ewmaGates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    eqGate, evalZ, evalZAdd, evalZMul, evalZ_bitSum, ewmaBits] at hx
  obtain ⟨g1, g2, g3⟩ := hx
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tail5_mem {g : EmitPolyGate} (hg : g ∈ tailGates) : g ∈ turnExt5Gates := by
  unfold turnExt5Gates
  have : ∀ (A B C : List EmitPolyGate), g ∈ A ++ tailGates ++ B ++ C := fun A B C =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))
  exact this _ _ _

theorem tail5_rows {pub w : TableAssignment} (h : Sat D5 pub w) :
    (env5 pub w "spend" + env5 pub w "cost" - bitsZ ((names "spb" 40).map (env5 pub w))) % (p61 : Int) = 0 ∧
    (env5 pub w "spend_cap" - (env5 pub w "spend" + env5 pub w "cost") -
        bitsZ ((names "slb" 40).map (env5 pub w))) % (p61 : Int) = 0 ∧
    (env5 pub w "cap" - bitsZ ((names "cpb" 32).map (env5 pub w))) % (p61 : Int) = 0 ∧
    (((List.range 32).map fun k => env5 pub w s!"tool_{k}" * env5 pub w s!"cpb_{k}").sum - 1) %
        (p61 : Int) = 0 ∧
    (env5 pub w "tier" * ((1 - env5 pub w "tier") * 1)) % (p61 : Int) = 0 ∧
    ((1 - env5 pub w "tier") * (env5 pub w "tier_cut" - 1 - env5 pub w "ef_n") +
        env5 pub w "tier" * (env5 pub w "ef_n" - env5 pub w "tier_cut") -
        bitsZ ((names "trb" 16).map (env5 pub w))) % (p61 : Int) = 0 ∧
    (env5 pub w "epoch" + 1 - bitsZ ((names "epb" 40).map (env5 pub w))) % (p61 : Int) = 0 := by
  have g i (hi : i < tailGates.length) :=
    turnExt5_gate h (tail5_mem (g := tailGates[i]) (List.getElem_mem hi))
  have g0 := g 0 (by decide)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have g3 := g 3 (by decide)
  have g4 := g 4 (by decide)
  have g5 := g 5 (by decide)
  have g6 := g 6 (by decide)
  simp only [tailGates, eqGate, mkBoolGate, List.getElem_cons_zero, List.getElem_cons_succ, evalZ,
    evalZAdd, evalZMul, evalZ_bitSum, spendBits, capBits, ewmaBits, epochBits] at g0 g1 g2 g3 g4 g5 g6
  rw [evalZAdd_map] at g3
  simp only [evalZ, evalZMul, Int.mul_one] at g3
  refine ⟨?_, ?_, ?_, g3, ?_, ?_, ?_⟩ <;> grind

theorem tool5_mem {k : Nat} (hk : k < 32) : s!"tool_{k}" ∈ turnExt5PublicColumns := by
  unfold turnExt5PublicColumns
  exact List.mem_append_right _ (name_mem "tool" hk)

theorem env5_tool {pub w : TableAssignment} {tool : Nat} (ht : ToolOneHot pub tool) {k : Nat}
    (hk : k < 32) : env5 pub w s!"tool_{k}" = if k = tool then 1 else 0 := by
  rw [env5_pub pub w (tool5_mem hk), ht k hk]
  by_cases h : k = tool <;> simp only [h, ↓reduceIte] <;> rfl

theorem fw5 (pub w : TableAssignment) (c : String) (hc : c ∈ turnExt5CommittedColumns) :
    w "turn" c 0 = ofInt (env5 pub w c) := com5_ofInt pub w hc

theorem fwv5 (pub w : TableAssignment) (c : String) (hc : c ∈ turnExt5CommittedColumns) :
    Fp61.ofNat (w "turn" c 0).val = ofInt (env5 pub w c) := by
  rw [ofNat_val_self]; exact fw5 pub w c hc

theorem fpv5 (pub w : TableAssignment) (c : String) (hc : c ∈ turnExt5PublicColumns) :
    Fp61.ofNat (pubNat pub c) = ofInt (env5 pub w c) := by
  rw [pubNat, ofNat_val_self]; exact pub5_ofInt pub w hc

theorem fpv5_sub (pub w : TableAssignment) (c : String) (hc : c ∈ turnExt5PublicColumns)
    (hle : pubNat pub c ≤ 65536) :
    Fp61.ofNat (65536 - pubNat pub c) = ofInt (65536 - env5 pub w c) := by
  rw [ofNat_eq_ofInt, Int.ofNat_sub hle, env5_pub pub w hc]; rfl

/-- **Field-level transition relation for `guardrailTurnExt5Descriptor`.** -/
theorem guardrailTurnExt5_turnRel {pub w : TableAssignment} {tool : Nat}
    (hαF : pubNat pub "alpha_f" ≤ 65536) (hαS : pubNat pub "alpha_s" ≤ 65536)
    (htool : ToolOneHot pub tool) (h : Sat guardrailTurnExt5Descriptor pub w) :
    TurnRel (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost") tool
      (pubNat pub "tier") (decodeWitness pub w) := by
  obtain ⟨uf1, uf2, uf3⟩ := ewma5_rows h (Or.inl rfl)
  obtain ⟨us1, us2, us3⟩ := ewma5_rows h (Or.inr rfl)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := tail5_rows h
  have bF := bitsAt5_ofInt pub w "efb" 16 (by decide)
  have bRF := bitsAt5_ofInt pub w "rfb" 16 (by decide)
  have bGF := bitsAt5_ofInt pub w "gfb" 16 (by decide)
  have bS := bitsAt5_ofInt pub w "esb" 16 (by decide)
  have bRS := bitsAt5_ofInt pub w "rsb" 16 (by decide)
  have bGS := bitsAt5_ofInt pub w "gsb" 16 (by decide)
  have bT := bitsAt5_ofInt pub w "trb" 16 (by decide)
  have bSp := bitsAt5_ofInt pub w "spb" 40 (by decide)
  have bSl := bitsAt5_ofInt pub w "slb" 40 (by decide)
  have bC := bitsAt5_ofInt pub w "cpb" 32 (by decide)
  have bE := bitsAt5_ofInt pub w "epb" 40 (by decide)
  have hp := p61_cast
  have htier : env5 pub w "tier" = 0 ∨ env5 pub w "tier" = 1 :=
    bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) t5
  have htierN := env5_pub pub w (c := "tier") (by decide)
  have hcsum : (((List.range 32).map fun k => env5 pub w s!"tool_{k}" * env5 pub w s!"cpb_{k}").sum) =
      if tool < 32 then env5 pub w s!"cpb_{tool}" else 0 := by
    have e : ∀ k ∈ List.range 32, env5 pub w s!"tool_{k}" * env5 pub w s!"cpb_{k}" =
        (if k = tool then (1 : Int) else 0) * env5 pub w s!"cpb_{k}" := fun k hk => by
      rw [env5_tool htool (List.mem_range.mp hk)]
    rw [List.map_congr_left e]
    exact sum_onehot _ tool 32
  rw [hcsum] at t4
  have htool32 : tool < 32 := by
    refine Classical.byContradiction fun hge => ?_
    simp only [hge, ↓reduceIte] at t4
    rw [hp] at t4; omega
  simp only [htool32, ↓reduceIte] at t4
  have hcpb : env5 pub w s!"cpb_{tool}" = 1 := by
    rcases group5_bit h (pfx := "cpb") (n := 32) (by decide) (name_mem "cpb" htool32) with h0 | h1
    · have h0' : env5 pub w s!"cpb_{tool}" = 0 := h0
      rw [h0', hp] at t4; omega
    · exact h1
  refine
    { fast_update := ?_, fast_val := ?_, fast_rem := rfl, fast_gap := ?_
      slow_update := ?_, slow_val := ?_, slow_rem := rfl, slow_gap := ?_
      spend_update := ?_, spend_val := ?_, spend_slack := ?_
      cap_val := ?_, cap_bit := ?_, tier_bool := ?_, tier_gap := ?_
      epoch_update := ?_, epoch_val := ?_
      efBits_len := bitsAt_length _ _, remFBits_len := bitsAt_length _ _
      gapFBits_len := bitsAt_length _ _, esBits_len := bitsAt_length _ _
      remSBits_len := bitsAt_length _ _, gapSBits_len := bitsAt_length _ _
      spendBits_len := bitsAt_length _ _, slackBits_len := bitsAt_length _ _
      capBits_len := bitsAt_length _ _, tierBits_len := bitsAt_length _ _
      epochBits_len := bitsAt_length _ _
      efBits_bool := bitsAt5_isBits h _ _ (by decide)
      remFBits_bool := bitsAt5_isBits h _ _ (by decide)
      gapFBits_bool := bitsAt5_isBits h _ _ (by decide)
      esBits_bool := bitsAt5_isBits h _ _ (by decide)
      remSBits_bool := bitsAt5_isBits h _ _ (by decide)
      gapSBits_bool := bitsAt5_isBits h _ _ (by decide)
      spendBits_bool := bitsAt5_isBits h _ _ (by decide)
      slackBits_bool := bitsAt5_isBits h _ _ (by decide)
      capBits_bool := bitsAt5_isBits h _ _ (by decide)
      tierBits_bool := bitsAt5_isBits h _ _ (by decide)
      epochBits_bool := bitsAt5_isBits h _ _ (by decide) }
  · show CommRingOps.add (CommRingOps.mul (Fp61.ofNat (65536 - pubNat pub "alpha_f"))
        (Fp61.ofNat (w "turn" "ef" 0).val))
        (CommRingOps.mul (Fp61.ofNat (pubNat pub "alpha_f")) (Fp61.ofNat (pubNat pub "score"))) =
      CommRingOps.add (CommRingOps.mul (w "turn" "ef_n" 0) (Fp61.ofNat 65536))
        (bitsVal (bitsAt w "rfb" 16))
    rw [fpv5_sub pub w "alpha_f" (by decide) hαF, fwv5 pub w "ef" (by decide),
      fpv5 pub w "alpha_f" (by decide), fpv5 pub w "score" (by decide), fw5 pub w "ef_n" (by decide),
      ofNat_eq_ofInt 65536, bRF, mul_ofInt, mul_ofInt, mul_ofInt, add_ofInt, add_ofInt]
    exact ofInt_congr (by grind)
  · show w "turn" "ef_n" 0 = bitsVal (bitsAt w "efb" 16)
    rw [fw5 pub w "ef_n" (by decide), bF]; exact ofInt_congr uf2
  · show CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (pubNat pub "tau_f")) CommRingOps.one)
        (w "turn" "ef_n" 0) = bitsVal (bitsAt w "gfb" 16)
    rw [fpv5 pub w "tau_f" (by decide), fw5 pub w "ef_n" (by decide), one_eq_ofInt, bGF, sub_ofInt,
      sub_ofInt]
    exact ofInt_congr uf3
  · show CommRingOps.add (CommRingOps.mul (Fp61.ofNat (65536 - pubNat pub "alpha_s"))
        (Fp61.ofNat (w "turn" "es" 0).val))
        (CommRingOps.mul (Fp61.ofNat (pubNat pub "alpha_s")) (Fp61.ofNat (pubNat pub "score"))) =
      CommRingOps.add (CommRingOps.mul (w "turn" "es_n" 0) (Fp61.ofNat 65536))
        (bitsVal (bitsAt w "rsb" 16))
    rw [fpv5_sub pub w "alpha_s" (by decide) hαS, fwv5 pub w "es" (by decide),
      fpv5 pub w "alpha_s" (by decide), fpv5 pub w "score" (by decide), fw5 pub w "es_n" (by decide),
      ofNat_eq_ofInt 65536, bRS, mul_ofInt, mul_ofInt, mul_ofInt, add_ofInt, add_ofInt]
    exact ofInt_congr (by grind)
  · show w "turn" "es_n" 0 = bitsVal (bitsAt w "esb" 16)
    rw [fw5 pub w "es_n" (by decide), bS]; exact ofInt_congr us2
  · show CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (pubNat pub "tau_s")) CommRingOps.one)
        (w "turn" "es_n" 0) = bitsVal (bitsAt w "gsb" 16)
    rw [fpv5 pub w "tau_s" (by decide), fw5 pub w "es_n" (by decide), one_eq_ofInt, bGS, sub_ofInt,
      sub_ofInt]
    exact ofInt_congr us3
  · show CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0) =
      CommRingOps.add (Fp61.ofNat (w "turn" "spend" 0).val) (Fp61.ofNat (pubNat pub "cost"))
    rw [ofNat_val_self, pubNat, ofNat_val_self]
  · show CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0) = bitsVal (bitsAt w "spb" 40)
    rw [fw5 pub w "spend" (by decide), pub5_ofInt pub w (c := "cost") (by decide), bSp, add_ofInt]
    exact ofInt_congr t1
  · show CommRingOps.sub (Fp61.ofNat (pubNat pub "spend_cap"))
        (CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0)) = bitsVal (bitsAt w "slb" 40)
    rw [fpv5 pub w "spend_cap" (by decide), fw5 pub w "spend" (by decide),
      pub5_ofInt pub w (c := "cost") (by decide), bSl, add_ofInt, sub_ofInt]
    exact ofInt_congr t2
  · show Fp61.ofNat (w "turn" "cap" 0).val = bitsVal (bitsAt w "cpb" 32)
    rw [fwv5 pub w "cap" (by decide), bC]; exact ofInt_congr t3
  · show (bitsAt w "cpb" 32)[tool]? = some (Fp61.ofNat 1)
    have hc := env5_com pub w (bitGroups5_committed (pfx := "cpb") (n := 32) (by decide)
      (name_mem "cpb" htool32))
    simp only [bitsAt, names, List.getElem?_map, List.getElem?_range htool32, Option.map_some,
      Option.some.injEq]
    apply Fp61.ext
    show _ = 1 % p61
    have h1 : env5 pub w (toString "cpb" ++ toString "_" ++ toString tool) = 1 := hcpb
    rw [Nat.one_mod_eq_one.mpr (by decide)]; omega
  · show pubNat pub "tier" = 0 ∨ pubNat pub "tier" = 1
    unfold pubNat; omega
  · show CommRingOps.add
        (CommRingOps.mul (CommRingOps.sub CommRingOps.one (Fp61.ofNat (pubNat pub "tier")))
          (CommRingOps.sub (CommRingOps.sub (Fp61.ofNat (pubNat pub "tier_cut")) CommRingOps.one)
            (w "turn" "ef_n" 0)))
        (CommRingOps.mul (Fp61.ofNat (pubNat pub "tier"))
          (CommRingOps.sub (w "turn" "ef_n" 0) (Fp61.ofNat (pubNat pub "tier_cut")))) =
      bitsVal (bitsAt w "trb" 16)
    rw [fpv5 pub w "tier" (by decide), fpv5 pub w "tier_cut" (by decide), fw5 pub w "ef_n" (by decide),
      one_eq_ofInt, bT, sub_ofInt, sub_ofInt, sub_ofInt, sub_ofInt, mul_ofInt, mul_ofInt, add_ofInt]
    exact ofInt_congr t6
  · show CommRingOps.add (w "turn" "epoch" 0) CommRingOps.one =
      CommRingOps.add (Fp61.ofNat (w "turn" "epoch" 0).val) CommRingOps.one
    rw [ofNat_val_self]
  · show CommRingOps.add (w "turn" "epoch" 0) CommRingOps.one = bitsVal (bitsAt w "epb" 40)
    rw [fw5 pub w "epoch" (by decide), one_eq_ofInt, bE, add_ofInt]
    exact ofInt_congr t7

theorem guardrailTurnExt5_step {pub w : TableAssignment} {tool : Nat}
    (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
    (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
    (hS : (decodeState w).Inv) (h : Sat guardrailTurnExt5Descriptor pub w) :
    ∃ S' : State, step (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost")
        tool = some S' ∧
      w "turn" "ef_n" 0 = Fp61.ofNat S'.ewmaFast ∧ w "turn" "es_n" 0 = Fp61.ofNat S'.ewmaSlow ∧
      (decodeWitness pub w).spendN = Fp61.ofNat S'.spend ∧
      (decodeWitness pub w).epochN = Fp61.ofNat S'.epoch ∧
      S'.Inv ∧ pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast := by
  have hαF : pubNat pub "alpha_f" ≤ 65536 := by have := hP.2.1; simp [decodePolicy] at this; omega
  have hαS : pubNat pub "alpha_s" ≤ 65536 := by have := hP.2.2.2.1; simp [decodePolicy] at this; omega
  exact turnRel_sound _ _ _ _ _ _ _ hP hS hscore hcost (guardrailTurnExt5_turnRel hαF hαS htool h)

/-! ### Five-limb Poseidon2, `Ext5` slash line, `hash_io` + `slope_hi`, and depth-20 Merkle path -/

/-- Width-16 `Poseidon2` sponge truncated to the first 5 output limbs as an `Ext5` element
    (limbs `0..3` coincide identically with `poseidonHash`; limb `4` is `state[4]`). -/
def poseidonHash5 (xs : List Fp61) : Ext5 :=
  let out := permute fp61PermOps
    ((List.range 16).map fun i => if i < 12 then xs.getD i Fp61.zero else Fp61.zero)
  ⟨out.getD 0 Fp61.zero, out.getD 1 Fp61.zero, out.getD 2 Fp61.zero,
   out.getD 3 Fp61.zero, out.getD 4 Fp61.zero⟩

/-- Embed a 4-limb slashing secret into `Ext5` with zero 5th coordinate (`[b0, b1, b2, b3, 0]`). -/
def embedBaseExt5 (base : Limbs4) : Ext5 :=
  ⟨base.l0, base.l1, base.l2, base.l3, Fp61.zero⟩

/-- Full 5-limb `Ext5` slash-line slope derived from `(domSlope, epoch, base)`. -/
def slopeExt5 (base : Limbs4) (epoch : Nat) : Ext5 :=
  poseidonHash5 (keyedInput domSlope base epoch)

/-- `Ext5` slash tag `embedBaseExt5 base + slope * x` in `Fp61[X] / (X^5 - X - 5)`
    (matching `crates/dsig-agg/src/guardrail_envelope.rs:271-274`). -/
def slashTagExt5 (base : Limbs4) (k x : Ext5) : Ext5 :=
  Ext5.add (embedBaseExt5 base) (Ext5.mul k x)

/-- Extract `base` from two `Ext5` slash tags at distinct challenges `x1 ≠ x2`
    (matching `crates/dsig-agg/src/guardrail_envelope.rs:325-332`). -/
def extractSlashSecretExt5 (x1 t1 x2 t2 : Ext5) : Option Limbs4 :=
  if x1 = x2 then none
  else
    let res := Ext5.mul (Ext5.sub (Ext5.mul t1 x2) (Ext5.mul t2 x1))
      (LawfulField.inv (Ext5.sub x2 x1))
    if res.c4 = Fp61.zero then some ⟨res.c0, res.c1, res.c2, res.c3⟩ else none

/-- **Rollback secret extraction over `Ext5`.** Two authentic `Ext5` slash tags under the same
    slope at distinct challenges `x1 ≠ x2` recover `base` unconditionally. -/
theorem extract_slash_secret_ext5_of_rollback (base : Limbs4) (k x1 x2 : Ext5) (hne : x1 ≠ x2) :
    extractSlashSecretExt5 x1 (slashTagExt5 base k x1) x2 (slashTagExt5 base k x2) = some base := by
  unfold extractSlashSecretExt5 slashTagExt5
  rw [ite_eq_right hne]
  have hdiff : CommRingOps.sub x2 x1 ≠ CommRingOps.zero := fun hz =>
    hne (LawfulCommRing.eq_of_sub_eq_zero hz).symm
  have hnum : CommRingOps.sub
      (CommRingOps.mul (CommRingOps.add (embedBaseExt5 base) (CommRingOps.mul k x1)) x2)
      (CommRingOps.mul (CommRingOps.add (embedBaseExt5 base) (CommRingOps.mul k x2)) x1) =
      CommRingOps.mul (embedBaseExt5 base) (CommRingOps.sub x2 x1) := by
    field_alg
  have hres : CommRingOps.mul
      (CommRingOps.sub
        (CommRingOps.mul (CommRingOps.add (embedBaseExt5 base) (CommRingOps.mul k x1)) x2)
        (CommRingOps.mul (CommRingOps.add (embedBaseExt5 base) (CommRingOps.mul k x2)) x1))
      (LawfulField.inv (CommRingOps.sub x2 x1)) = embedBaseExt5 base := by
    rw [hnum, LawfulCommRing.mul_assoc, LawfulField.mul_inv_cancel _ hdiff, LawfulCommRing.mul_one]
  have hres' :
      Ext5.mul
        (Ext5.sub
          (Ext5.mul (Ext5.add (embedBaseExt5 base) (Ext5.mul k x1)) x2)
          (Ext5.mul (Ext5.add (embedBaseExt5 base) (Ext5.mul k x2)) x1))
        (LawfulField.inv (Ext5.sub x2 x1)) = embedBaseExt5 base := hres
  dsimp only
  rw [hres']
  simp [embedBaseExt5]

def decodePubExt5 (pub : TableAssignment) (pfx : String) : Ext5 :=
  ⟨pub "turn" s!"{pfx}_0" 0, pub "turn" s!"{pfx}_1" 0, pub "turn" s!"{pfx}_2" 0,
   pub "turn" s!"{pfx}_3" 0, pub "turn" s!"{pfx}_4" 0⟩

def decodeWExt5 (w : TableAssignment) (pfx : String) : Ext5 :=
  ⟨w "turn" s!"{pfx}_0" 0, w "turn" s!"{pfx}_1" 0, w "turn" s!"{pfx}_2" 0,
   w "turn" s!"{pfx}_3" 0, w "turn" s!"{pfx}_4" 0⟩

theorem outputExpr4_eval_of_sboxEnvOk (envF : String → Fp61) (hok : SboxEnvOk envF sboxSchedule) :
    evalEmitExpr envF outputExpr4 =
      (poseidonHash5 ((List.range 12).map fun i => envF s!"in_{i}")).c4 := by
  have hsym : symbolicInput.map (evalLin envF) =
      (List.range 16).map fun i =>
        if i < 12 then ((List.range 12).map fun j => envF s!"in_{j}").getD i Fp61.zero else Fp61.zero := by
    unfold symbolicInput poseidonRate inputName
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    split
    · rename_i hi12
      rw [evalLin_ofCol, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi12, Option.map_some, Option.getD_some]
    · rfl
  unfold outputExpr4 outputForms5 poseidonHash5
  rw [evalEmitExpr_toExpr]
  have hmap := permute_linOps_eval envF hok
  rw [hsym] at hmap
  have hlenLin : (permute linOps symbolicInput).length = 16 := permute_length _ _
  have h4 : ((permute linOps symbolicInput).take 5).getD 4 Lin.zero =
      (permute linOps symbolicInput)[4]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [h4]
  have hget : evalLin envF ((permute linOps symbolicInput)[4]'(by omega)) =
      ((permute linOps symbolicInput).map (evalLin envF)).getD 4 Fp61.zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega),
      Option.map_some, Option.getD_some]
  rw [hget, hmap]

/-! ### Column lookups on `permExt5Columns` and `permExt5_row_poseidon` -/

theorem permExt5Columns_find_idx (logRows ioRows depth : Nat) :
    (permExt5Columns logRows ioRows depth).find? (fun c => c.name == "idx") =
      some (.preprocessedIndex "idx") := rfl

theorem permExt5Columns_find_sel_io (logRows ioRows depth : Nat) :
    (permExt5Columns logRows ioRows depth).find? (fun c => c.name == "sel_io") =
      some (rangeSelector "sel_io" logRows 0 ioRows) := rfl

theorem permExt5Columns_find_sel_slope (logRows ioRows depth : Nat) :
    (permExt5Columns logRows ioRows depth).find? (fun c => c.name == "sel_slope") =
      some (rangeSelector "sel_slope" logRows 2 3) := rfl

theorem permExt5Columns_find_is_merkle (logRows ioRows depth : Nat) (hd : depth ≠ 0) :
    (permExt5Columns logRows ioRows depth).find? (fun c => c.name == "is_merkle") =
      some (rangeSelector "is_merkle" logRows ioRows (ioRows + depth)) := by
  unfold permExt5Columns
  simp only [hd, ↓reduceIte, List.append_assoc]
  exact find?_append_some (xs := [.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
    rangeSelector "sel_slope" logRows 2 3, rangeSelector "is_merkle" logRows ioRows (ioRows + depth)]) rfl

theorem permExt5Columns_find_in (logRows ioRows depth : Nat) {i : Nat} (hi : i < 12) :
    (permExt5Columns logRows ioRows depth).find? (fun c => c.name == s!"in_{i}") =
      some (.committed s!"in_{i}") := by
  unfold permExt5Columns
  have hpfx : ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
      rangeSelector "sel_slope" logRows 2 3] ++
      (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])).find?
      (fun c => c.name == s!"in_{i}") = none := by
    apply find?_name_eq_none
    have hnames : (([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
        rangeSelector "sel_slope" logRows 2 3] ++
        (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])).map
        EmitColumn.name) =
        if depth = 0 then ["idx", "sel_io", "sel_slope"] else ["idx", "sel_io", "sel_slope", "is_merkle"] := by
      by_cases hd : depth = 0 <;> simp [hd, rangeSelector, EmitColumn.name]
    rw [hnames]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      by_cases hd : depth = 0 <;> simp only [hd, ↓reduceIte] <;> decide
  have hin : ((names "in" poseidonRate).map EmitColumn.committed).find?
      (fun c => c.name == s!"in_{i}") = some (.committed s!"in_{i}") := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [List.append_assoc] at hpfx ⊢
  rw [show [EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
      rangeSelector "sel_slope" logRows 2 3] ++
      ((if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)]) ++
        ((names "in" poseidonRate).map EmitColumn.committed ++
          ((if depth = 0 then []
            else (names "cur" digestLimbs ++ (names "sib" digestLimbs ++ ["dir"])).map EmitColumn.committed) ++
            sboxSchedule.map fun nx => EmitColumn.committed nx.1))) =
      ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
        rangeSelector "sel_slope" logRows 2 3] ++
        (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])) ++
        ((names "in" poseidonRate).map EmitColumn.committed ++
          ((if depth = 0 then []
            else (names "cur" digestLimbs ++ (names "sib" digestLimbs ++ ["dir"])).map EmitColumn.committed) ++
            sboxSchedule.map fun nx => EmitColumn.committed nx.1)) by simp]
  rw [find?_append_none hpfx, find?_append_some hin]

theorem permExt5Columns_find_merkle_col (logRows ioRows depth : Nat) (hd : depth ≠ 0) {c : String}
    (hc : c ∈ ["cur_0", "cur_1", "cur_2", "cur_3", "sib_0", "sib_1", "sib_2", "sib_3", "dir"]) :
    (permExt5Columns logRows ioRows depth).find? (fun x => x.name == c) = some (.committed c) := by
  unfold permExt5Columns
  simp only [hd, ↓reduceIte]
  have hpfx : ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
      rangeSelector "sel_slope" logRows 2 3] ++
      [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)] ++
      (names "in" poseidonRate).map EmitColumn.committed).find?
      (fun x => x.name == c) = none := by
    apply find?_name_eq_none
    have hnames : (([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows,
        rangeSelector "sel_slope" logRows 2 3] ++
        [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)] ++
        (names "in" poseidonRate).map EmitColumn.committed).map EmitColumn.name) =
        ["idx", "sel_io", "sel_slope", "is_merkle"] ++ names "in" poseidonRate := rfl
    rw [hnames]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmid : ((names "cur" digestLimbs ++ names "sib" digestLimbs ++ ["dir"]).map EmitColumn.committed).find?
      (fun x => x.name == c) = some (.committed c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [List.append_assoc _ ((names "cur" digestLimbs ++ names "sib" digestLimbs ++ ["dir"]).map EmitColumn.committed),
    find?_append_none hpfx, find?_append_some hmid]

theorem evalEmitColAt_permExt5_in {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permExt5Columns logRows ioRows depth)
    (r : Nat) {i : Nat} (hi : i < 12) :
    evalEmitColAt (d := d) pub w permT r s!"in_{i}" = w permT.name s!"in_{i}" r := by
  unfold evalEmitColAt; rw [hcols, permExt5Columns_find_in logRows ioRows depth hi]

theorem evalEmitColAt_permExt5_idx {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permExt5Columns logRows ioRows depth) (r : Nat) :
    evalEmitColAt (d := d) pub w permT r "idx" = Fp61.ofNat r := by
  unfold evalEmitColAt; rw [hcols, permExt5Columns_find_idx]

theorem evalEmitColAt_permExt5_sel_io {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permExt5Columns logRows ioRows depth)
    {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitColAt (d := d) pub w permT r "sel_io" = Fp61.ofNat (if r < ioRows then 1 else 0) := by
  unfold evalEmitColAt; rw [hcols, permExt5Columns_find_sel_io]
  simp [rangeSelector, List.getElem?_map, List.getElem?_range hr]

theorem evalEmitColAt_permExt5_sel_slope {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permExt5Columns logRows ioRows depth)
    {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitColAt (d := d) pub w permT r "sel_slope" = Fp61.ofNat (if 2 ≤ r ∧ r < 3 then 1 else 0) := by
  unfold evalEmitColAt; rw [hcols, permExt5Columns_find_sel_slope]
  simp [rangeSelector, List.getElem?_map, List.getElem?_range hr]

theorem evalEmitColAt_permExt5_is_merkle {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat} (hd : depth ≠ 0)
    (hcols : permT.columns = permExt5Columns logRows ioRows depth)
    {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitColAt (d := d) pub w permT r "is_merkle" =
      Fp61.ofNat (if ioRows ≤ r ∧ r < ioRows + depth then 1 else 0) := by
  unfold evalEmitColAt; rw [hcols, permExt5Columns_find_is_merkle logRows ioRows depth hd]
  simp [rangeSelector, List.getElem?_map, List.getElem?_range hr]

theorem evalEmitColAt_permExt5_merkle_col {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat} (hd : depth ≠ 0)
    (hcols : permT.columns = permExt5Columns logRows ioRows depth) (r : Nat) {c : String}
    (hc : c ∈ ["cur_0", "cur_1", "cur_2", "cur_3", "sib_0", "sib_1", "sib_2", "sib_3", "dir"]) :
    evalEmitColAt (d := d) pub w permT r c = w permT.name c r := by
  unfold evalEmitColAt; rw [hcols, permExt5Columns_find_merkle_col logRows ioRows depth hd hc]

theorem permExt5_row_poseidon_both {pub w : TableAssignment} (h : Sat D5 pub w)
    {r : Nat} (hr : r < 32) :
    evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5PermT r) outputExprs =
      limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" r)) ∧
    evalEmitExpr (evalEmitColAt (d := D5) pub w turnExt5PermT r) outputExpr4 =
      (poseidonHash5 ((List.range 12).map fun i => w "perm" s!"in_{i}" r)).c4 := by
  have hsbox : ∀ g ∈ sboxGates "perm", polyGateSat D5 pub w g = true :=
    fun g hg => h.1 g (List.mem_append_left _ (List.mem_append_right _ hg))
  let envF := evalEmitColAt (d := D5) pub w turnExt5PermT r
  have hok : SboxEnvOk envF sboxSchedule := by
    intro nx hnx
    have hg : { name := s!"sbox_{nx.1}", table := "perm", expr := .sub (.col nx.1) (.pow nx.2.toExpr 3) } ∈
        sboxGates "perm" := List.mem_map.mpr ⟨nx, hnx, rfl⟩
    have hsat := hsbox _ hg
    unfold polyGateSat at hsat
    rw [find_turnExt5_perm] at hsat
    have hrow : evalEmitExpr envF (.sub (.col nx.1) (.pow nx.2.toExpr 3)) = Fp61.ofNat 0 :=
      eq_of_beq (List.all_eq_true.mp hsat r (List.mem_range.mpr (by show r < 32; exact hr)))
    simp only [evalEmitExpr, evalEmitExpr_toExpr] at hrow
    rw [LawfulCommRing.eq_of_sub_eq_zero hrow, ringPow_three_eq_sbox]
  have hin : ((List.range 12).map fun i => envF s!"in_{i}") =
      ((List.range 12).map fun i => w "perm" s!"in_{i}" r) := by
    apply List.map_congr_left
    intro i hi
    exact evalEmitColAt_permExt5_in (d := D5) pub w rfl r (List.mem_range.mp hi)
  exact ⟨by rw [outputExprs_eval_of_sboxEnvOk envF hok, hin],
         by rw [outputExpr4_eval_of_sboxEnvOk envF hok, hin]⟩

theorem evalCols4_turnExt5_com (pub w : TableAssignment) (pfx c0 c1 c2 c3 : String)
    (hcols : cols pfx 4 = [.col c0, .col c1, .col c2, .col c3] := by decide)
    (hm0 : c0 ∈ turnExt5CommittedColumns := by decide)
    (hm1 : c1 ∈ turnExt5CommittedColumns := by decide)
    (hm2 : c2 ∈ turnExt5CommittedColumns := by decide)
    (hm3 : c3 ∈ turnExt5CommittedColumns := by decide)
    (ns0 : s!"{pfx}_0" = c0 := by decide) (ns1 : s!"{pfx}_1" = c1 := by decide)
    (ns2 : s!"{pfx}_2" = c2 := by decide) (ns3 : s!"{pfx}_3" = c3 := by decide) :
    evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) (cols pfx 4) =
      limbsToList (decodeWLimbs w pfx) := by
  rw [hcols]; unfold decodeWLimbs
  rw [mkLimbs_eq (fun c => w "turn" c 0) pfx c0 c1 c2 c3 ns0 ns1 ns2 ns3]
  simp only [evalEmitTuple, List.map, evalEmitExpr,
    evalEmitColAt_turnExt5_com pub w hm0, evalEmitColAt_turnExt5_com pub w hm1,
    evalEmitColAt_turnExt5_com pub w hm2, evalEmitColAt_turnExt5_com pub w hm3, limbsToList]

theorem evalCols4_turnExt5_pub (pub w : TableAssignment) (pfx c0 c1 c2 c3 : String)
    (hcols : cols pfx 4 = [.col c0, .col c1, .col c2, .col c3] := by decide)
    (hm0 : c0 ∈ turnExt5PublicColumns := by decide)
    (hm1 : c1 ∈ turnExt5PublicColumns := by decide)
    (hm2 : c2 ∈ turnExt5PublicColumns := by decide)
    (hm3 : c3 ∈ turnExt5PublicColumns := by decide)
    (ns0 : s!"{pfx}_0" = c0 := by decide) (ns1 : s!"{pfx}_1" = c1 := by decide)
    (ns2 : s!"{pfx}_2" = c2 := by decide) (ns3 : s!"{pfx}_3" = c3 := by decide) :
    evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) (cols pfx 4) =
      limbsToList (decodePubLimbs pub pfx) := by
  rw [hcols]; unfold decodePubLimbs
  rw [mkLimbs_eq (fun c => pub "turn" c 0) pfx c0 c1 c2 c3 ns0 ns1 ns2 ns3]
  simp only [evalEmitTuple, List.map, evalEmitExpr,
    evalEmitColAt_turnExt5_pub pub w hm0, evalEmitColAt_turnExt5_pub pub w hm1,
    evalEmitColAt_turnExt5_pub pub w hm2, evalEmitColAt_turnExt5_pub pub w hm3, limbsToList]

/-- `hash_io` bus row extraction for `guardrailTurnExt5Descriptor`, returning BOTH the 4-limb
    output equality and the exact equality of `perm` row `k`'s 12 inputs (used by `slope_hi` on
    row `2` to pin the 5th output limb `slope_4`). -/
theorem turnExt5_perm_io_row {pub w : TableAssignment} (h : Sat D5 pub w) {k : Nat} (hk : k < 4)
    {ins outs : List EmitExpr}
    (hterm : ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 0
          (stateInputs (.col "epoch") (.col "spend") (.col "ef") (.col "es") "salt")
          (cols "cold" digestLimbs) ∨
      ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 1 (keyedInputs domNullifier) (cols "nul" digestLimbs) ∨
      ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 2 (keyedInputs domSlope) (cols "slope" secretLimbs) ∨
      ioPush "turn" "on" k ins outs =
        ioPush "turn" "on" 3
          (stateInputs (.add [.col "epoch", .const 1]) (.add [.col "spend", .col "cost"])
            (.col "ef_n") (.col "es_n") "nsalt")
          (cols "cnew" digestLimbs))
    (hinsLen : ins.length = 12) :
    ((List.range 12).map fun i => w "perm" s!"in_{i}" k) =
      evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) ins ∧
    evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) outs =
      limbsToList (poseidonHash (evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) ins)) := by
  have hp : p61 = 2287828610704211969 := rfl
  let hashBus := D5.linmemBuses[0]
  have hbus : linmemBusSat D5 pub w hashBus = true := h.2.2.1 hashBus List.mem_cons_self
  have hkShift : k < 1 <<< turnExt5PermT.logRows := by show k < 32; omega
  have hsel : evalEmitExpr (evalEmitColAt (d := D5) pub w turnExt5PermT k) (.col "sel_io") = Fp61.ofNat 1 := by
    simp only [evalEmitExpr, evalEmitColAt_permExt5_sel_io (d := D5) pub w (permT := turnExt5PermT) rfl hkShift,
      turnIoRows, hk, ↓reduceIte]
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
    linmemBus_pop_pushed hbus (popT := ioPop "perm")
      (by simp [hashBus, D5, guardrailTurnExt5Descriptor]) rfl find_turnExt5_perm k hkShift hsel
  have hpermOut := (permExt5_row_poseidon_both h (r := k) (by omega)).1
  have hpopTup : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5PermT k) (ioPop "perm").tuple =
      [Fp61.ofNat k] ++ ((List.range 12).map fun i => w "perm" s!"in_{i}" k) ++
        limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) := by
    simp only [ioPop, evalEmitTuple_append]
    rw [hpermOut]
    have hidx : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5PermT k) [EmitExpr.col "idx"] = [Fp61.ofNat k] := by
      simp [evalEmitTuple, evalEmitExpr, evalEmitColAt_permExt5_idx (d := D5) pub w (permT := turnExt5PermT) rfl k]
    have hins : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5PermT k) (cols "in" poseidonRate) =
        (List.range 12).map fun i => w "perm" s!"in_{i}" k := by
      unfold cols names poseidonRate evalEmitTuple
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro i hi
      exact evalEmitColAt_permExt5_in (d := D5) pub w (permT := turnExt5PermT) rfl k (List.mem_range.mp hi)
    rw [hidx, hins]
  rw [hpopTup] at heq
  simp only [hashBus, D5, guardrailTurnExt5Descriptor, List.getElem_cons_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hpm
  have hmatch : pushT = ioPush "turn" "on" k ins outs := by
    rcases hpm with rfl | rfl | rfl | rfl | rfl
    · rcases hterm with h0 | h1 | h2 | h3
      · exact h0.symm
      · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at h1
      · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at h2
      · exfalso; have hk0 : Fp61.ofNat k = Fp61.ofNat 0 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk0; subst this; simp [ioPush] at h3
    · rcases hterm with h0 | h1 | h2 | h3
      · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at h0
      · exact h1.symm
      · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at h2
      · exfalso; have hk1 : Fp61.ofNat k = Fp61.ofNat 1 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk1; subst this; simp [ioPush] at h3
    · rcases hterm with h0 | h1 | h2 | h3
      · exfalso; have hk2 : Fp61.ofNat k = Fp61.ofNat 2 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk2; subst this; simp [ioPush] at h0
      · exfalso; have hk2 : Fp61.ofNat k = Fp61.ofNat 2 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk2; subst this; simp [ioPush] at h1
      · exact h2.symm
      · exfalso; have hk2 : Fp61.ofNat k = Fp61.ofNat 2 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk2; subst this; simp [ioPush] at h3
    · rcases hterm with h0 | h1 | h2 | h3
      · exfalso; have hk3 : Fp61.ofNat k = Fp61.ofNat 3 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk3; subst this; simp [ioPush] at h0
      · exfalso; have hk3 : Fp61.ofNat k = Fp61.ofNat 3 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk3; subst this; simp [ioPush] at h1
      · exfalso; have hk3 : Fp61.ofNat k = Fp61.ofNat 3 := List.head_eq_of_cons_eq heq
        have := ofNat_inj (by omega) (by omega) hk3; subst this; simp [ioPush] at h2
      · exact h3.symm
    · simp [ioPop] at hpo
  rw [hmatch] at ht' hm' heq
  have htEq : t' = turnExt5T := Option.some.inj (ht'.symm.trans find_turnExt5)
  subst htEq
  have hr0 : r' = 0 := evalEmitColAt_turnExt5_on pub w (by show r' < 2; exact hr') hm'
  subst hr0
  simp only [ioPush, evalEmitTuple_append] at heq
  have hcons : ([Fp61.ofNat k] ++ ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) ++
      limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" k)) =
      ([Fp61.ofNat k] ++ evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) ins) ++
      evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) outs := heq
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcons
  obtain ⟨_, htail⟩ := hcons
  obtain ⟨hinsEq, houtsEq⟩ := append12_inj (by simp) (by simp [evalEmitTuple, hinsLen]) htail
  exact ⟨hinsEq, by rw [← houtsEq, hinsEq]⟩

/-- **`slope_hi` bus extraction.** Binds `turn.slope_4` to the 5th output limb `state[4]` of
    permutation row `2`. -/
theorem turnExt5_slope_hi {pub w : TableAssignment} (h : Sat D5 pub w) :
    w "turn" "slope_4" 0 =
      (poseidonHash5 ((List.range 12).map fun i => w "perm" s!"in_{i}" 2)).c4 := by
  let slopeBus := D5.linmemBuses[1]
  have hbus : linmemBusSat D5 pub w slopeBus = true :=
    h.2.2.1 slopeBus (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsel : evalEmitExpr (evalEmitColAt (d := D5) pub w turnExt5PermT 2) (.col "sel_slope") = Fp61.ofNat 1 := by
    have h1 := evalEmitColAt_permExt5_sel_slope (d := D5) pub w (permT := turnExt5PermT) rfl (r := 2) (by decide)
    have hc : 2 ≤ 2 ∧ 2 < 3 := by decide
    simpa only [evalEmitExpr, hc, and_self, ↓reduceIte] using h1
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
    linmemBus_pop_pushed hbus
      (popT := { op := "pop", table := "perm", multiplicity := .col "sel_slope",
                 tuple := [EmitExpr.col "idx", outputExpr4] })
      (by simp [slopeBus, D5, guardrailTurnExt5Descriptor]) rfl find_turnExt5_perm 2 (by decide) hsel
  simp only [slopeBus, D5, guardrailTurnExt5Descriptor, List.getElem_cons_succ, List.getElem_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false] at hpm
  rcases hpm with rfl | rfl
  · have htEq : t' = turnExt5T := Option.some.inj (ht'.symm.trans find_turnExt5)
    subst htEq
    have hr0 : r' = 0 := evalEmitColAt_turnExt5_on pub w (by show r' < 2; exact hr') hm'
    subst hr0
    have hpop4 := (permExt5_row_poseidon_both h (r := 2) (by decide)).2
    simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr,
      evalEmitColAt_permExt5_idx (d := D5) pub w (permT := turnExt5PermT) rfl 2,
      evalEmitColAt_turnExt5_com pub w (c := "slope_4") (by decide),
      List.cons.injEq, and_true] at heq
    rw [← heq.2]
    exact hpop4
  · simp at hpo

/-- **`ext5MulCoordExpr` evaluates to the exact coordinates of `Ext5.mul` mod `X^5 - X - 5`.** -/
theorem evalEmitExpr_ext5MulCoordExpr (envF : String → Fp61) :
    let s : Ext5 := ⟨envF "slope_0", envF "slope_1", envF "slope_2", envF "slope_3", envF "slope_4"⟩
    let x : Ext5 := ⟨envF "x_0", envF "x_1", envF "x_2", envF "x_3", envF "x_4"⟩
    evalEmitExpr envF (ext5MulCoordExpr "slope" "x" 0) = (Ext5.mul s x).c0 ∧
    evalEmitExpr envF (ext5MulCoordExpr "slope" "x" 1) = (Ext5.mul s x).c1 ∧
    evalEmitExpr envF (ext5MulCoordExpr "slope" "x" 2) = (Ext5.mul s x).c2 ∧
    evalEmitExpr envF (ext5MulCoordExpr "slope" "x" 3) = (Ext5.mul s x).c3 ∧
    evalEmitExpr envF (ext5MulCoordExpr "slope" "x" 4) = (Ext5.mul s x).c4 := by
  have e0 : ext5MulCoordExpr "slope" "x" 0 =
      .add [.mul [.col "slope_0", .col "x_0"],
        .mul [.const 5, .add [
          .mul [.col "slope_1", .col "x_4"], .mul [.col "slope_2", .col "x_3"],
          .mul [.col "slope_3", .col "x_2"], .mul [.col "slope_4", .col "x_1"]]]] := by decide
  have e1 : ext5MulCoordExpr "slope" "x" 1 =
      .add [.mul [.col "slope_0", .col "x_1"], .mul [.col "slope_1", .col "x_0"],
        .mul [.col "slope_1", .col "x_4"], .mul [.col "slope_2", .col "x_3"],
        .mul [.col "slope_3", .col "x_2"], .mul [.col "slope_4", .col "x_1"],
        .mul [.const 5, .add [
          .mul [.col "slope_2", .col "x_4"], .mul [.col "slope_3", .col "x_3"],
          .mul [.col "slope_4", .col "x_2"]]]] := by decide
  have e2 : ext5MulCoordExpr "slope" "x" 2 =
      .add [.mul [.col "slope_0", .col "x_2"], .mul [.col "slope_1", .col "x_1"],
        .mul [.col "slope_2", .col "x_0"],
        .mul [.col "slope_2", .col "x_4"], .mul [.col "slope_3", .col "x_3"],
        .mul [.col "slope_4", .col "x_2"],
        .mul [.const 5, .add [
          .mul [.col "slope_3", .col "x_4"], .mul [.col "slope_4", .col "x_3"]]]] := by decide
  have e3 : ext5MulCoordExpr "slope" "x" 3 =
      .add [.mul [.col "slope_0", .col "x_3"], .mul [.col "slope_1", .col "x_2"],
        .mul [.col "slope_2", .col "x_1"], .mul [.col "slope_3", .col "x_0"],
        .mul [.col "slope_3", .col "x_4"], .mul [.col "slope_4", .col "x_3"],
        .mul [.const 5, .mul [.col "slope_4", .col "x_4"]]] := by decide
  have e4 : ext5MulCoordExpr "slope" "x" 4 =
      .add [.mul [.col "slope_0", .col "x_4"], .mul [.col "slope_1", .col "x_3"],
        .mul [.col "slope_2", .col "x_2"], .mul [.col "slope_3", .col "x_1"],
        .mul [.col "slope_4", .col "x_0"], .mul [.col "slope_4", .col "x_4"]] := by decide
  dsimp only
  rw [e0, e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [evalEmitExpr, evalEmitAdd, evalEmitMul, Ext5.mul, Ext5.actCoeffs, Ext5.toCoeffs,
      Ext5.scale, Ext5.shiftX, Ext5.add, Ext5.zero]
    field_alg

/-- **`slash_line_0..4` gates on `guardrailTurnExt5Descriptor`.** On row `0` of `"turn"`, the
    public 5-limb tag equals `embedBaseExt5 base + slope * x` in `Ext5 = Fp61[X] / (X^5 - X - 5)`. -/
theorem guardrailTurnExt5_slashLine {pub w : TableAssignment}
    (h : Sat guardrailTurnExt5Descriptor pub w) :
    decodePubExt5 pub "tag" =
      slashTagExt5 (decodeState w).slashBase (decodeWExt5 w "slope") (decodePubExt5 pub "x") := by
  let envF := evalEmitColAt (d := D5) pub w turnExt5T 0
  have hgate : ∀ g ∈ turnExt5Gates, evalEmitExpr envF g.expr = Fp61.ofNat 0 := by
    intro g hg
    have ht : g.table = "turn" := eq_of_beq (List.all_eq_true.mp turnExt5Gates_table g hg)
    have hsat := h.1 g (List.mem_append_left _ (List.mem_append_left _ hg))
    unfold polyGateSat at hsat
    rw [ht, find_turnExt5] at hsat
    exact eq_of_beq (List.all_eq_true.mp hsat 0 (by decide))
  have hsMem : ∀ j < 4, eqGate s!"slash_line_{j}" "turn" (.col s!"tag_{j}")
      (.add [.col s!"base_{j}", ext5MulCoordExpr "slope" "x" j]) ∈ turnExt5Gates := by
    intro j hj
    unfold turnExt5Gates
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hs4Mem : eqGate "slash_line_4" "turn" (.col "tag_4") (ext5MulCoordExpr "slope" "x" 4) ∈ turnExt5Gates := by
    unfold turnExt5Gates
    exact List.mem_append_right _ List.mem_cons_self
  have hcoord := evalEmitExpr_ext5MulCoordExpr envF
  have hsEq : (⟨envF "slope_0", envF "slope_1", envF "slope_2", envF "slope_3", envF "slope_4"⟩ : Ext5) =
      decodeWExt5 w "slope" := by
    unfold decodeWExt5
    have s0 : envF "slope_0" = w "turn" "slope_0" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
    have s1 : envF "slope_1" = w "turn" "slope_1" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
    have s2 : envF "slope_2" = w "turn" "slope_2" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
    have s3 : envF "slope_3" = w "turn" "slope_3" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
    have s4 : envF "slope_4" = w "turn" "slope_4" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
    rw [s0, s1, s2, s3, s4]; rfl
  have hxEq : (⟨envF "x_0", envF "x_1", envF "x_2", envF "x_3", envF "x_4"⟩ : Ext5) =
      decodePubExt5 pub "x" := by
    unfold decodePubExt5
    have x0 : envF "x_0" = pub "turn" "x_0" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
    have x1 : envF "x_1" = pub "turn" "x_1" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
    have x2 : envF "x_2" = pub "turn" "x_2" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
    have x3 : envF "x_3" = pub "turn" "x_3" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
    have x4 : envF "x_4" = pub "turn" "x_4" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
    rw [x0, x1, x2, x3, x4]; rfl
  dsimp only at hcoord
  rw [hsEq, hxEq] at hcoord
  have hg0 := hgate _ (hsMem 0 (by decide))
  have hg1 := hgate _ (hsMem 1 (by decide))
  have hg2 := hgate _ (hsMem 2 (by decide))
  have hg3 := hgate _ (hsMem 3 (by decide))
  have hg4 := hgate _ hs4Mem
  simp only [eqGate, evalEmitExpr, evalEmitAdd, LawfulCommRing.add_zero] at hg0 hg1 hg2 hg3 hg4
  have e0 := LawfulCommRing.eq_of_sub_eq_zero hg0
  have e1 := LawfulCommRing.eq_of_sub_eq_zero hg1
  have e2 := LawfulCommRing.eq_of_sub_eq_zero hg2
  have e3 := LawfulCommRing.eq_of_sub_eq_zero hg3
  have e4 := LawfulCommRing.eq_of_sub_eq_zero hg4
  have t0 : envF "tag_0" = pub "turn" "tag_0" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
  have t1 : envF "tag_1" = pub "turn" "tag_1" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
  have t2 : envF "tag_2" = pub "turn" "tag_2" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
  have t3 : envF "tag_3" = pub "turn" "tag_3" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
  have t4 : envF "tag_4" = pub "turn" "tag_4" 0 := evalEmitColAt_turnExt5_pub pub w (by decide)
  have b0 : envF "base_0" = w "turn" "base_0" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
  have b1 : envF "base_1" = w "turn" "base_1" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
  have b2 : envF "base_2" = w "turn" "base_2" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
  have b3 : envF "base_3" = w "turn" "base_3" 0 := evalEmitColAt_turnExt5_com pub w (by decide)
  rw [show s!"tag_{0}" = "tag_0" by decide, show s!"base_{0}" = "base_0" by decide, t0, b0, hcoord.1] at e0
  rw [show s!"tag_{1}" = "tag_1" by decide, show s!"base_{1}" = "base_1" by decide, t1, b1, hcoord.2.1] at e1
  rw [show s!"tag_{2}" = "tag_2" by decide, show s!"base_{2}" = "base_2" by decide, t2, b2, hcoord.2.2.1] at e2
  rw [show s!"tag_{3}" = "tag_3" by decide, show s!"base_{3}" = "base_3" by decide, t3, b3, hcoord.2.2.2.1] at e3
  rw [t4, hcoord.2.2.2.2] at e4
  apply Ext5.ext
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · show pub "turn" "tag_4" 0 = CommRingOps.add Fp61.zero _
    rw [e4]; exact (LawfulCommRing.zero_add _).symm

/-- **`hash_io`, `slope_hi`, and `slash_line_0..4` on `guardrailTurnExt5Descriptor`.** -/
theorem guardrailTurnExt5_hashes {pub w : TableAssignment}
    (h : Sat guardrailTurnExt5Descriptor pub w) :
    decodeCold w = commitment poseidonHash (decodeState w) (decodeSalt w) ∧
    decodePubLimbs pub "nul" = nullifier poseidonHash (decodeState w).slashBase (decodeState w).epoch ∧
    decodeWExt5 w "slope" = slopeExt5 (decodeState w).slashBase (decodeState w).epoch ∧
    decodePubLimbs pub "cnew" = poseidonHash
      [Fp61.ofNat 1,
       CommRingOps.add (w "turn" "epoch" 0) (Fp61.ofNat 1),
       CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0),
       w "turn" "ef_n" 0, w "turn" "es_n" 0, Fp61.ofNat (decodeState w).capMask,
       (decodeState w).slashBase.l0, (decodeState w).slashBase.l1,
       (decodeState w).slashBase.l2, (decodeState w).slashBase.l3,
       (decodeNextSalt w).1, (decodeNextSalt w).2] ∧
    decodePubExt5 pub "tag" =
      slashTagExt5 (decodeState w).slashBase
        (slopeExt5 (decodeState w).slashBase (decodeState w).epoch)
        (decodePubExt5 pub "x") := by
  obtain ⟨_, h0⟩ := turnExt5_perm_io_row h (k := 0) (by decide) (Or.inl rfl) (by decide)
  obtain ⟨_, h1⟩ := turnExt5_perm_io_row h (k := 1) (by decide) (Or.inr (Or.inl rfl)) (by decide)
  obtain ⟨h2in, h2out⟩ := turnExt5_perm_io_row h (k := 2) (by decide) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
  obtain ⟨_, h3⟩ := turnExt5_perm_io_row h (k := 3) (by decide) (Or.inr (Or.inr (Or.inr rfl))) (by decide)
  have hslope4 := turnExt5_slope_hi h
  have hslash := guardrailTurnExt5_slashLine h
  have envW (c : String) (hc : c ∈ turnExt5CommittedColumns := by decide) :
      evalEmitColAt (d := D5) pub w turnExt5T 0 c = w "turn" c 0 := evalEmitColAt_turnExt5_com pub w hc
  have envP (c : String) (hc : c ∈ turnExt5PublicColumns := by decide) :
      evalEmitColAt (d := D5) pub w turnExt5T 0 c = pub "turn" c 0 := evalEmitColAt_turnExt5_pub pub w hc
  have h2keyed : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0) (keyedInputs domSlope) =
      keyedInput domSlope (decodeState w).slashBase (decodeState w).epoch := by
    unfold keyedInputs keyedInput
    rw [cols_base, zeros6_eq]
    simp only [domSlope, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envW "epoch", envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      decodeState, ofNat_val_self, zero_eq_ofNat]
  have hslopeFull : decodeWExt5 w "slope" = slopeExt5 (decodeState w).slashBase (decodeState w).epoch := by
    rw [show cols "slope" secretLimbs = cols "slope" 4 from rfl,
      evalCols4_turnExt5_com pub w "slope" "slope_0" "slope_1" "slope_2" "slope_3", h2keyed] at h2out
    have h4limbs : decodeWLimbs w "slope" = poseidonHash (keyedInput domSlope (decodeState w).slashBase (decodeState w).epoch) :=
      limbsToList_inj h2out
    rw [h2in, h2keyed] at hslope4
    unfold decodeWExt5 slopeExt5
    have h0' := congrArg Limbs4.l0 h4limbs
    have h1' := congrArg Limbs4.l1 h4limbs
    have h2' := congrArg Limbs4.l2 h4limbs
    have h3' := congrArg Limbs4.l3 h4limbs
    apply Ext5.ext
    · exact h0'
    · exact h1'
    · exact h2'
    · exact h3'
    · exact hslope4
  refine ⟨limbsToList_inj ?_, limbsToList_inj ?_, hslopeFull, limbsToList_inj ?_, by rw [hslash, hslopeFull]⟩
  · rw [show cols "cold" digestLimbs = cols "cold" 4 from rfl,
      evalCols4_turnExt5_com pub w "cold" "cold_0" "cold_1" "cold_2" "cold_3"] at h0
    rw [h0]
    apply congrArg limbsToList; apply congrArg poseidonHash
    unfold stateInputs commitInput; rw [cols_base, cols_salt]
    simp only [domState, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envW "epoch", envW "spend", envW "ef", envW "es", envW "cap",
      envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      envW "salt_0", envW "salt_1", decodeState, decodeSalt, ofNat_val_self]
  · rw [show cols "nul" digestLimbs = cols "nul" 4 from rfl,
      evalCols4_turnExt5_pub pub w "nul" "nul_0" "nul_1" "nul_2" "nul_3"] at h1
    rw [h1]
    apply congrArg limbsToList; apply congrArg poseidonHash
    unfold keyedInputs keyedInput; rw [cols_base, zeros6_eq]
    simp only [domNullifier, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      envW "epoch", envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      decodeState, ofNat_val_self, zero_eq_ofNat]
  · rw [show cols "cnew" digestLimbs = cols "cnew" 4 from rfl,
      evalCols4_turnExt5_pub pub w "cnew" "cnew_0" "cnew_1" "cnew_2" "cnew_3"] at h3
    rw [h3]
    apply congrArg limbsToList; apply congrArg poseidonHash
    unfold stateInputs; rw [cols_base, cols_nsalt]
    simp only [domState, List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
      evalEmitAdd, envW "epoch", envW "spend", envP "cost", envW "ef_n", envW "es_n", envW "cap",
      envW "base_0", envW "base_1", envW "base_2", envW "base_3",
      envW "nsalt_0", envW "nsalt_1", decodeState, decodeNextSalt, ofNat_val_self, LawfulCommRing.add_zero]

theorem guardrailTurnExt5_cnew_eq_commitment {pub w : TableAssignment} {tool : Nat} {S' : State}
    (hstep : step (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost") tool = some S')
    (hef : w "turn" "ef_n" 0 = Fp61.ofNat S'.ewmaFast)
    (hes : w "turn" "es_n" 0 = Fp61.ofNat S'.ewmaSlow)
    (hsp : (decodeWitness pub w).spendN = Fp61.ofNat S'.spend)
    (hep : (decodeWitness pub w).epochN = Fp61.ofNat S'.epoch)
    (h : Sat guardrailTurnExt5Descriptor pub w) :
    decodePubLimbs pub "cnew" = commitment poseidonHash S' (decodeNextSalt w) := by
  have hcnew := (guardrailTurnExt5_hashes h).2.2.2.1
  unfold step at hstep
  split at hstep
  · have hS' := Option.some.inj hstep
    have hcap : (decodeState w).capMask = S'.capMask := by rw [← hS']
    have hbase : (decodeState w).slashBase = S'.slashBase := by rw [← hS']
    have hep' : CommRingOps.add (w "turn" "epoch" 0) (Fp61.ofNat 1) = Fp61.ofNat S'.epoch := by
      rw [← one_eq_ofNat]; exact hep
    have hsp' : CommRingOps.add (w "turn" "spend" 0) (pub "turn" "cost" 0) = Fp61.ofNat S'.spend := hsp
    rw [hcnew]; unfold commitment commitInput; apply congrArg poseidonHash
    rw [hep', hsp', hef, hes, hcap, hbase]
  · cases hstep

/-! ### Depth-20 Merkle chain on `guardrailTurnExt5Descriptor` -/

theorem merkleExt5_row_gates {pub w : TableAssignment} (h : Sat D5 pub w) {k : Nat} (hk : k < 20) :
    let r := 4 + k
    let left := if w "perm" "dir" r = Fp61.one then permSib w r else permCur w r
    let right := if w "perm" "dir" r = Fp61.one then permCur w r else permSib w r
    (w "perm" "dir" r = Fp61.zero ∨ w "perm" "dir" r = Fp61.one) ∧
    (List.range 12).map (fun i => w "perm" s!"in_{i}" r) = merkleNodeInput left right ∧
    permOut w r = merkleNode poseidonHash left right := by
  dsimp only
  let r := 4 + k
  have hrShift : r < 1 <<< turnExt5PermT.logRows := by show 4 + k < 32; omega
  let penv := evalEmitColAt (d := D5) pub w turnExt5PermT r
  have hisM : penv "is_merkle" = Fp61.one := by
    have h1 := evalEmitColAt_permExt5_is_merkle (d := D5) pub w (permT := turnExt5PermT)
      (by decide : treeDepth ≠ 0) rfl hrShift
    have hcond : turnIoRows ≤ r ∧ r < turnIoRows + treeDepth := by unfold turnIoRows treeDepth; omega
    have h1' : penv "is_merkle" = Fp61.ofNat 1 := by simpa only [penv, hcond, and_self, ↓reduceIte] using h1
    exact h1'.trans (by decide : Fp61.ofNat 1 = Fp61.one)
  have merkleGates_table : ∀ g ∈ merkleGates "perm", g.table = "perm" := by
    intro g hg; unfold merkleGates at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with (((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  have hgate : ∀ g ∈ merkleGates "perm", evalEmitExpr penv g.expr = Fp61.zero := by
    intro g hg
    have hsat := h.1 g (List.mem_append_right _ hg)
    unfold polyGateSat at hsat
    rw [merkleGates_table g hg, find_turnExt5_perm] at hsat
    exact eq_of_beq (List.all_eq_true.mp hsat r (List.mem_range.mpr hrShift))
  have hselZero : ∀ e : EmitExpr,
      evalEmitExpr penv (.mul [.col "is_merkle", e]) = Fp61.zero → evalEmitExpr penv e = Fp61.zero := by
    intro e he; simp only [evalEmitExpr, evalEmitMul, hisM] at he
    change CommRingOps.mul CommRingOps.one (CommRingOps.mul (evalEmitExpr penv e) CommRingOps.one) =
      CommRingOps.zero at he
    rw [LawfulCommRing.one_mul, LawfulCommRing.mul_one] at he; exact he
  have hdirCol : penv "dir" = w "perm" "dir" r :=
    evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r (by decide)
  have hinCol : ∀ i < 12, penv s!"in_{i}" = w "perm" s!"in_{i}" r :=
    fun i hi => evalEmitColAt_permExt5_in (d := D5) pub w (permT := turnExt5PermT) rfl r hi
  have hcurCol : ∀ j < 4, penv s!"cur_{j}" = w "perm" s!"cur_{j}" r := by
    intro j hj; refine evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsibCol : ∀ j < 4, penv s!"sib_{j}" = w "perm" s!"sib_{j}" r := by
    intro j hj; refine evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hdirBool : w "perm" "dir" r = Fp61.zero ∨ w "perm" "dir" r = Fp61.one := by
    have hb := hgate (mkBoolGate "bool_dir" "perm" "dir")
      (by unfold merkleGates; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
    simp only [mkBoolGate, evalEmitExpr, evalEmitMul, hdirCol] at hb
    rw [LawfulCommRing.mul_one] at hb
    rcases LawfulIntegralDomain.mul_eq_zero _ _ hb with h0 | h1
    · exact .inl h0
    · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm
  have hdom : w "perm" s!"in_{0}" r = Fp61.ofNat domNode := by
    have hin0 : penv "in_0" = w "perm" s!"in_{0}" r := by
      have h0 := hinCol 0 (by decide)
      have hs0 : s!"in_{0}" = "in_0" := by decide
      rw [hs0] at h0 ⊢
      exact h0
    have hd := hselZero _ (hgate
      { name := "merkle_dom", table := "perm", expr := .mul [.col "is_merkle", .sub (.col "in_0") (.const domNode)] }
      (by unfold merkleGates; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    simp only [evalEmitExpr, hin0] at hd; exact LawfulCommRing.eq_of_sub_eq_zero hd
  have hleft : ∀ j < 4, w "perm" s!"in_{1 + j}" r =
      if w "perm" "dir" r = Fp61.one then w "perm" s!"sib_{j}" r else w "perm" s!"cur_{j}" r := by
    intro j hj
    let pickExpr : EmitExpr := .add [.col s!"cur_{j}", .mul [.col "dir", .sub (.col s!"sib_{j}") (.col s!"cur_{j}")]]
    have hl := hselZero _ (hgate
      { name := s!"merkle_left_{j}", table := "perm",
        expr := .mul [.col "is_merkle", .sub (.col s!"in_{1 + j}") pickExpr] }
      (by unfold merkleGates
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))))
    simp only [pickExpr, evalEmitExpr, evalEmitAdd, evalEmitMul,
      hinCol (1 + j) (by omega), hcurCol j hj, hsibCol j hj, hdirCol] at hl
    have heq := LawfulCommRing.eq_of_sub_eq_zero hl
    rw [LawfulCommRing.mul_one, LawfulCommRing.add_zero] at heq; rw [heq]
    rcases hdirBool with h0 | h1
    · rw [h0]
      have hne : Fp61.zero ≠ Fp61.one := by decide
      simp only [hne, ↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.zero _) = _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
    · rw [h1]; simp only [↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.one _) = _
      rw [LawfulCommRing.one_mul, LawfulCommRing.add_sub_cancel_left]
  have hright : ∀ j < 4, w "perm" s!"in_{5 + j}" r =
      if w "perm" "dir" r = Fp61.one then w "perm" s!"cur_{j}" r else w "perm" s!"sib_{j}" r := by
    intro j hj
    let pickExpr : EmitExpr := .add [.col s!"sib_{j}", .mul [.col "dir", .sub (.col s!"cur_{j}") (.col s!"sib_{j}")]]
    have hrG := hselZero _ (hgate
      { name := s!"merkle_right_{j}", table := "perm",
        expr := .mul [.col "is_merkle", .sub (.col s!"in_{5 + j}") pickExpr] }
      (by unfold merkleGates
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
    simp only [pickExpr, evalEmitExpr, evalEmitAdd, evalEmitMul,
      hinCol (5 + j) (by omega), hcurCol j hj, hsibCol j hj, hdirCol] at hrG
    have heq := LawfulCommRing.eq_of_sub_eq_zero hrG
    rw [LawfulCommRing.mul_one, LawfulCommRing.add_zero] at heq; rw [heq]
    rcases hdirBool with h0 | h1
    · rw [h0]
      have hne : Fp61.zero ≠ Fp61.one := by decide
      simp only [hne, ↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.zero _) = _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
    · rw [h1]; simp only [↓reduceIte]
      change CommRingOps.add _ (CommRingOps.mul CommRingOps.one _) = _
      rw [LawfulCommRing.one_mul, LawfulCommRing.add_sub_cancel_left]
  have hpad : ∀ j < 3, w "perm" s!"in_{9 + j}" r = Fp61.zero := by
    intro j hj
    have hp := hselZero _ (hgate
      { name := s!"merkle_pad_{j}", table := "perm", expr := .mul [.col "is_merkle", .col s!"in_{9 + j}"] }
      (by unfold merkleGates; exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
    simpa only [evalEmitExpr, hinCol (9 + j) (by omega)] using hp
  have hlist : (List.range 12).map (fun i => w "perm" s!"in_{i}" r) =
      merkleNodeInput
        (if w "perm" "dir" r = Fp61.one then permSib w r else permCur w r)
        (if w "perm" "dir" r = Fp61.one then permCur w r else permSib w r) := by
    have hr12 : List.range 12 =
        [0, 1 + 0, 1 + 1, 1 + 2, 1 + 3, 5 + 0, 5 + 1, 5 + 2, 5 + 3, 9 + 0, 9 + 1, 9 + 2] := rfl
    rw [hr12]; dsimp only [List.map]
    rw [hdom, hleft 0 (by decide), hleft 1 (by decide), hleft 2 (by decide), hleft 3 (by decide),
      hright 0 (by decide), hright 1 (by decide), hright 2 (by decide), hright 3 (by decide),
      hpad 0 (by decide), hpad 1 (by decide), hpad 2 (by decide)]
    have sc0 : s!"sib_{0}" = "sib_0" := by decide
    have sc1 : s!"sib_{1}" = "sib_1" := by decide
    have sc2 : s!"sib_{2}" = "sib_2" := by decide
    have sc3 : s!"sib_{3}" = "sib_3" := by decide
    have cc0 : s!"cur_{0}" = "cur_0" := by decide
    have cc1 : s!"cur_{1}" = "cur_1" := by decide
    have cc2 : s!"cur_{2}" = "cur_2" := by decide
    have cc3 : s!"cur_{3}" = "cur_3" := by decide
    rw [sc0, sc1, sc2, sc3, cc0, cc1, cc2, cc3]
    by_cases hd1 : w "perm" "dir" r = Fp61.one <;> simp [hd1, merkleNodeInput, limbsToList, permCur, permSib]
  exact ⟨hdirBool, hlist, by unfold permOut merkleNode; rw [hlist]⟩

theorem guardrailTurnExt5_merkle {pub w : TableAssignment}
    (h : Sat guardrailTurnExt5Descriptor pub w) : GuardrailMerklePath pub w := by
  have hp : p61 = 2287828610704211969 := rfl
  let merkleBus := D5.linmemBuses[2]
  have hbus : linmemBusSat D5 pub w merkleBus = true :=
    h.2.2.1 merkleBus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hpush_shape : ∀ (pushT : EmitLinMemTerm) (t' : EmitTable) (r' : Nat),
      pushT ∈ merkleBus.terms → pushT.op = "push" →
      D5.tables.find? (fun t => t.name == pushT.table) = some t' →
      r' < 1 <<< t'.logRows →
      evalEmitExpr (evalEmitColAt (d := D5) pub w t' r') pushT.multiplicity = Fp61.ofNat 1 →
      (t' = turnExt5T ∧ r' = 0 ∧
        evalEmitTuple (evalEmitColAt (d := D5) pub w t' r') pushT.tuple =
          [Fp61.ofNat 4] ++ limbsToList (decodeCold w)) ∨
      (t' = turnExt5PermT ∧ 4 ≤ r' ∧ r' < 24 ∧
        evalEmitTuple (evalEmitColAt (d := D5) pub w t' r') pushT.tuple =
          [Fp61.ofNat (r' + 1)] ++ limbsToList (permOut w r')) := by
    intro pushT t' r' hpm hpo ht' hr' hm'
    simp only [merkleBus, D5, guardrailTurnExt5Descriptor, List.getElem_cons_succ, List.getElem_cons_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · right
      have htEq : t' = turnExt5PermT := Option.some.inj (ht'.symm.trans find_turnExt5_perm)
      subst htEq
      have hmCol := evalEmitColAt_permExt5_is_merkle (d := D5) pub w (permT := turnExt5PermT)
        (by decide : treeDepth ≠ 0) rfl hr'
      simp only [evalEmitExpr, hmCol, turnIoRows, treeDepth] at hm'
      have hrange : 4 ≤ r' ∧ r' < 24 := by
        by_cases hc : 4 ≤ r' ∧ r' < 4 + 20
        · omega
        · simp only [hc, ↓reduceIte] at hm'; exact absurd hm' (by decide)
      have hpOut : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5PermT r') outputExprs =
          limbsToList (permOut w r') := (permExt5_row_poseidon_both h (r := r') (by omega)).1
      refine ⟨rfl, hrange.1, hrange.2, ?_⟩
      dsimp only; rw [evalEmitTuple_append, hpOut]
      apply congrArg (· ++ limbsToList (permOut w r'))
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd,
        evalEmitColAt_permExt5_idx (d := D5) pub w (permT := turnExt5PermT) rfl r',
        LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring]
    · simp at hpo
    · left
      have htEq : t' = turnExt5T := Option.some.inj (ht'.symm.trans find_turnExt5)
      subst htEq
      have hr0 : r' = 0 := evalEmitColAt_turnExt5_on pub w (by show r' < 2; exact hr') hm'
      subst hr0
      refine ⟨rfl, rfl, ?_⟩
      simp only [evalEmitTuple_append, turnIoRows]
      rw [show cols "cold" digestLimbs = cols "cold" 4 from rfl,
        evalCols4_turnExt5_com pub w "cold" "cold_0" "cold_1" "cold_2" "cold_3"]
      rfl
    · simp at hpo
  have hperm_pop : ∀ k < 20,
      ∃ pushT ∈ merkleBus.terms, pushT.op = "push" ∧
        ∃ t', D5.tables.find? (fun t => t.name == pushT.table) = some t' ∧
          ∃ r', r' < 1 <<< t'.logRows ∧
            evalEmitExpr (evalEmitColAt (d := D5) pub w t' r') pushT.multiplicity = Fp61.ofNat 1 ∧
            [Fp61.ofNat (4 + k)] ++ limbsToList (permCur w (4 + k)) =
              evalEmitTuple (evalEmitColAt (d := D5) pub w t' r') pushT.tuple := by
    intro k hk
    let r := 4 + k
    have hrShift : r < 1 <<< turnExt5PermT.logRows := by show 4 + k < 32; omega
    have hisM : evalEmitExpr (evalEmitColAt (d := D5) pub w turnExt5PermT r) (.col "is_merkle") = Fp61.ofNat 1 := by
      have h1 := evalEmitColAt_permExt5_is_merkle (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl hrShift
      have hc : turnIoRows ≤ r ∧ r < turnIoRows + treeDepth := by unfold turnIoRows treeDepth; omega
      simpa only [evalEmitExpr, hc, and_self, ↓reduceIte] using h1
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus
        (popT := { op := "pop", table := "perm", multiplicity := .col "is_merkle",
                   tuple := [EmitExpr.col "idx"] ++ cols "cur" digestLimbs })
        (by simp [merkleBus, D5, guardrailTurnExt5Descriptor]) rfl find_turnExt5_perm r hrShift hisM
    have hpopEq : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5PermT r)
        ([EmitExpr.col "idx"] ++ cols "cur" digestLimbs) =
        [Fp61.ofNat r] ++ limbsToList (permCur w r) := by
      rw [cols_cur]
      simp only [List.cons_append, List.nil_append, evalEmitTuple, List.map, evalEmitExpr,
        evalEmitColAt_permExt5_idx (d := D5) pub w (permT := turnExt5PermT) rfl r,
        evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r (c := "cur_0") (by decide),
        evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r (c := "cur_1") (by decide),
        evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r (c := "cur_2") (by decide),
        evalEmitColAt_permExt5_merkle_col (d := D5) pub w (permT := turnExt5PermT) (by decide) rfl r (c := "cur_3") (by decide),
        permCur, limbsToList]
      rfl
    dsimp only at heq; rw [hpopEq] at heq
    exact ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩
  refine { start_eq := ?_, step_valid := fun k hk => merkleExt5_row_gates h hk, chain_eq := ?_, root_eq := ?_ }
  · obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ := hperm_pop 0 (by decide)
    rcases hpush_shape pushT t' r' hpm hpo ht' hr' hm' with ⟨_, _, hpEq⟩ | ⟨_, hlo, hhi, hpEq⟩
    · rw [hpEq] at heq; exact limbsToList_inj (List.cons.inj heq).2
    · rw [hpEq] at heq; have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1; omega
  · intro k hk
    obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ := hperm_pop (k + 1) (by omega)
    rcases hpush_shape pushT t' r' hpm hpo ht' hr' hm' with ⟨_, _, hpEq⟩ | ⟨_, hlo, hhi, hpEq⟩
    · rw [hpEq] at heq; have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1; omega
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      have hrEq : r' = 4 + k := by omega
      subst hrEq
      exact limbsToList_inj (List.cons.inj heq).2
  · obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', heq⟩ :=
      linmemBus_pop_pushed hbus
        (popT := { op := "pop", table := "turn", multiplicity := .col "on",
                   tuple := [EmitExpr.const (turnIoRows + treeDepth)] ++ cols "root" digestLimbs })
        (by simp [merkleBus, D5, guardrailTurnExt5Descriptor]) rfl find_turnExt5 0 (by decide) rfl
    have hpopEq : evalEmitTuple (evalEmitColAt (d := D5) pub w turnExt5T 0)
        ([EmitExpr.const (turnIoRows + treeDepth)] ++ cols "root" digestLimbs) =
        [Fp61.ofNat 24] ++ limbsToList (decodePubLimbs pub "root") := by
      simp only [evalEmitTuple_append, turnIoRows, treeDepth]
      rw [show cols "root" digestLimbs = cols "root" 4 from rfl,
        evalCols4_turnExt5_pub pub w "root" "root_0" "root_1" "root_2" "root_3"]
      rfl
    dsimp only at heq; rw [hpopEq] at heq
    rcases hpush_shape pushT t' r' hpm hpo ht' hr' hm' with ⟨_, _, hpEq⟩ | ⟨_, hlo, hhi, hpEq⟩
    · rw [hpEq] at heq; have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1; omega
    · rw [hpEq] at heq
      have htag := ofNat_inj (by omega) (by omega) (List.cons.inj heq).1
      have hrEq : r' = 23 := by omega
      subst hrEq
      exact (limbsToList_inj (List.cons.inj heq).2).symm

theorem guardrailTurnExt5_merkle_extract {pub w : TableAssignment} {leaves : List Limbs4}
    (h : Sat guardrailTurnExt5Descriptor pub w)
    (hroot : merkleRoot poseidonHash leaves = decodePubLimbs pub "root") :
    CollisionIn poseidonHash (merkleOpenInputs poseidonHash leaves (decodeCold w) (decodeMerkleSteps w) 20 0) ∨
      (decodeMerkleIndex w < 2 ^ 20 ∧
       decodeCold w = leaves.getD (decodeMerkleIndex w) zeroLimbs) := by
  have hfold := guardrailMerklePath_fold (guardrailTurnExt5_merkle h)
  rw [← hroot] at hfold
  rcases merkleSubtree_extract poseidonHash leaves 20 (decodeMerkleSteps w) (decodeCold w) 0
      (by simp [decodeMerkleSteps]) hfold with hc | hleaf
  · exact .inl hc
  · exact .inr ⟨decodeMerkleIndex_lt w, by simpa [decodeMerkleIndex] using hleaf⟩

/-! ### Main end-to-end soundness theorems for `guardrail_turn_ext5` -/

/-- **End-to-end soundness of the active shipped v2 `guardrail_turn_ext5` descriptor
    (`guardrailTurnExt5Descriptor`).** Under a well-formed policy, in-range score/cost, one-hot
    tool encoding, and predecessor state invariant `(decodeState w).Inv`, every satisfying
    assignment of `guardrailTurnExt5Descriptor`:
    1. Executes the exact integer `step` to a valid successor `S'` (`S'.Inv`) and authentic `tier`,
    2. Binds `cold`, `nul`, `cnew` to their width-16 Poseidon2 commitments/nullifier (`hash_io`),
    3. Binds all five `Ext5` limbs `slope_0..4` to `poseidonHash5 (keyedInput domSlope base epoch)`
       (`hash_io` + `slope_hi`),
    4. Satisfies the full `Ext5 = Fp61[X] / (X^5 - X - 5)` slash-line identity
       `tag = embedBaseExt5 base + slopeExt5 base epoch * x` (`slash_line_0..4` + `ext5MulCoordExpr`),
    5. Authenticates `cold` to `pub.root` via a valid depth-20 Poseidon2 Merkle chain (`merkle_chain`). -/
theorem guardrailTurnExt5Descriptor_sound {pub w : TableAssignment} {tool : Nat}
    (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
    (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
    (hS : (decodeState w).Inv) (h : Sat guardrailTurnExt5Descriptor pub w) :
    ∃ S' : State,
      step (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost") tool = some S' ∧
      S'.Inv ∧
      pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast ∧
      decodeCold w = commitment poseidonHash (decodeState w) (decodeSalt w) ∧
      decodePubLimbs pub "nul" = nullifier poseidonHash (decodeState w).slashBase (decodeState w).epoch ∧
      decodeWExt5 w "slope" = slopeExt5 (decodeState w).slashBase (decodeState w).epoch ∧
      decodePubLimbs pub "cnew" = commitment poseidonHash S' (decodeNextSalt w) ∧
      decodePubExt5 pub "tag" =
        slashTagExt5 (decodeState w).slashBase
          (slopeExt5 (decodeState w).slashBase (decodeState w).epoch)
          (decodePubExt5 pub "x") ∧
      GuardrailMerklePath pub w := by
  obtain ⟨S', hstep, hef, hes, hsp, hep, hS'Inv, htier⟩ :=
    guardrailTurnExt5_step hP hscore hcost htool hS h
  obtain ⟨hcold, hnul, hslope, _, htag⟩ := guardrailTurnExt5_hashes h
  have hcnew := guardrailTurnExt5_cnew_eq_commitment hstep hef hes hsp hep h
  exact ⟨S', hstep, hS'Inv, htier, hcold, hnul, hslope, hcnew, htag, guardrailTurnExt5_merkle h⟩

/-- **Non-circular Merkle-authenticated inductive soundness of `guardrailTurnExt5Descriptor`.**
    Against any depth-20 Merkle root of `2^20` committed `(State × Salt)` entries satisfying
    `State.Inv`, `Sat guardrailTurnExt5Descriptor pub w` implies — up to a collision among the inputs it names —
    that `(decodeState w).Inv` holds unconditionally, `step` succeeds to `S'`, and `cnew`, `nul`,
    `tier`, and the full `Ext5` slash tag `tag` are authentic. -/
theorem guardrailTurnExt5_merkle_inductive_step {pub w : TableAssignment} {tool : Nat}
    {entries : List (State × Salt)}
    (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
    (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
    (hlen : entries.length = 2 ^ 20)
    (hEntries : ∀ p ∈ entries, p.1.Inv)
    (hroot : merkleRoot poseidonHash (entries.map fun p => commitment poseidonHash p.1 p.2) =
      decodePubLimbs pub "root")
    (h : Sat guardrailTurnExt5Descriptor pub w) :
    CollisionIn poseidonHash (merkleTurnInputs entries w) ∨
      (∃ (hidx : decodeMerkleIndex w < entries.length),
        let prev := entries[decodeMerkleIndex w]
        decodeState w = prev.1 ∧ decodeSalt w = prev.2 ∧ (decodeState w).Inv ∧
        ∃ S' : State,
          step (decodePolicy pub) prev.1 (pubNat pub "score") (pubNat pub "cost") tool = some S' ∧
          S'.Inv ∧
          decodePubLimbs pub "cnew" = commitment poseidonHash S' (decodeNextSalt w) ∧
          decodePubLimbs pub "nul" = nullifier poseidonHash prev.1.slashBase prev.1.epoch ∧
          pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast ∧
          decodePubExt5 pub "tag" =
            slashTagExt5 prev.1.slashBase
              (slopeExt5 prev.1.slashBase prev.1.epoch)
              (decodePubExt5 pub "x")) := by
  rcases guardrailTurnExt5_merkle_extract h hroot with hcol | ⟨hidx20, hcoldEq⟩
  · exact .inl (hcol.mono fun _ hq => List.mem_append_left _ hq)
  · have hidx : decodeMerkleIndex w < entries.length := hlen ▸ hidx20
    have hmapGet : (entries.map fun p => commitment poseidonHash p.1 p.2).getD
        (decodeMerkleIndex w) zeroLimbs =
        commitment poseidonHash entries[decodeMerkleIndex w].1 entries[decodeMerkleIndex w].2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl
    rw [hmapGet] at hcoldEq
    have hPrev : entries[decodeMerkleIndex w].1.Inv := hEntries _ (List.getElem_mem hidx)
    obtain ⟨hcold, hnul, _, _, htag⟩ := guardrailTurnExt5_hashes h
    rcases commitInput_inj_of_lt_p61 hPrev (hcold.symm.trans hcoldEq) with hcol | ⟨hSeq, hSalt⟩
    · exact .inl (hcol.mono (merkleTurnInputs_pair hidx))
    · right
      have hInv : (decodeState w).Inv := hSeq ▸ hPrev
      obtain ⟨S', hstep, hS'Inv, htier, _, _, _, hcnew, _, _⟩ :=
        guardrailTurnExt5Descriptor_sound hP hscore hcost htool hInv h
      rw [hSeq] at hstep hnul htag
      exact ⟨hidx, hSeq, hSalt, hInv, S', hstep, hS'Inv, hcnew, hnul, htier, htag⟩

/-- **Rollback secret extraction directly from two `guardrailTurnExt5Descriptor` proofs.**
    If two satisfying `guardrail_turn_ext5` executions emit the same nullifier (`nul`) at distinct
    `Ext5` challenges `x1 ≠ x2` (with in-range epochs `< 2^40`), either `poseidonHash` has a
    collision or `extractSlashSecretExt5` recovers the committed 4-limb slashing secret `base`. -/
theorem guardrailTurnExt5_rollback_extract {pub1 w1 pub2 w2 : TableAssignment}
    (he1 : (decodeState w1).epoch < 2 ^ 40) (he2 : (decodeState w2).epoch < 2 ^ 40)
    (h1 : Sat guardrailTurnExt5Descriptor pub1 w1)
    (h2 : Sat guardrailTurnExt5Descriptor pub2 w2)
    (hnul : decodePubLimbs pub1 "nul" = decodePubLimbs pub2 "nul")
    (hx : decodePubExt5 pub1 "x" ≠ decodePubExt5 pub2 "x") :
    CollisionIn poseidonHash [keyedInput 2 (decodeState w1).slashBase (decodeState w1).epoch,
        keyedInput 2 (decodeState w2).slashBase (decodeState w2).epoch] ∨
      ((decodeState w1).slashBase = (decodeState w2).slashBase ∧
       (decodeState w1).epoch = (decodeState w2).epoch ∧
       extractSlashSecretExt5
         (decodePubExt5 pub1 "x") (decodePubExt5 pub1 "tag")
         (decodePubExt5 pub2 "x") (decodePubExt5 pub2 "tag") =
           some (decodeState w2).slashBase) := by
  obtain ⟨_, hnul1, _, _, htag1⟩ := guardrailTurnExt5_hashes h1
  obtain ⟨_, hnul2, _, _, htag2⟩ := guardrailTurnExt5_hashes h2
  rw [hnul1, hnul2] at hnul
  rcases nullifier_binding poseidonHash he1 he2 hnul with hcol | ⟨hbase, hep⟩
  · exact .inl hcol
  · refine .inr ⟨hbase, hep, ?_⟩
    rw [htag1, htag2, hbase, hep]
    exact extract_slash_secret_ext5_of_rollback _ _ _ _ hx

/-- **Falsifier for `slash_line_4`:** when `x = X` (`(0, 1, 0, 0, 0)`) and `slope = X^3`
    (`(0, 0, 0, 1, 0)`), `slope * x = X^4 = (0, 0, 0, 0, 1)`, so forging `tag_4 = 0` fails
    `Sat guardrailTurnExt5Descriptor`. -/
theorem guardrailTurnExt5_forged_tag4_rejected {pub w : TableAssignment}
    (hs0 : w "turn" "slope_0" 0 = Fp61.zero) (hs1 : w "turn" "slope_1" 0 = Fp61.zero)
    (hs2 : w "turn" "slope_2" 0 = Fp61.zero) (hs3 : w "turn" "slope_3" 0 = Fp61.one)
    (hs4 : w "turn" "slope_4" 0 = Fp61.zero)
    (hx0 : pub "turn" "x_0" 0 = Fp61.zero) (hx1 : pub "turn" "x_1" 0 = Fp61.one)
    (hx2 : pub "turn" "x_2" 0 = Fp61.zero) (hx3 : pub "turn" "x_3" 0 = Fp61.zero)
    (hx4 : pub "turn" "x_4" 0 = Fp61.zero)
    (ht4 : pub "turn" "tag_4" 0 = Fp61.zero) :
    ¬ Sat guardrailTurnExt5Descriptor pub w := by
  intro h
  have hslash := guardrailTurnExt5_slashLine h
  have hslope : decodeWExt5 w "slope" = ⟨Fp61.zero, Fp61.zero, Fp61.zero, Fp61.one, Fp61.zero⟩ := by
    unfold decodeWExt5
    change (⟨w "turn" "slope_0" 0, w "turn" "slope_1" 0, w "turn" "slope_2" 0,
      w "turn" "slope_3" 0, w "turn" "slope_4" 0⟩ : Ext5) = _
    rw [hs0, hs1, hs2, hs3, hs4]
  have hx : decodePubExt5 pub "x" = ⟨Fp61.zero, Fp61.one, Fp61.zero, Fp61.zero, Fp61.zero⟩ := by
    unfold decodePubExt5
    change (⟨pub "turn" "x_0" 0, pub "turn" "x_1" 0, pub "turn" "x_2" 0,
      pub "turn" "x_3" 0, pub "turn" "x_4" 0⟩ : Ext5) = _
    rw [hx0, hx1, hx2, hx3, hx4]
  have htag4 : (decodePubExt5 pub "tag").c4 = Fp61.zero := by
    unfold decodePubExt5; exact ht4
  have hc4 := congrArg Ext5.c4 hslash
  rw [htag4, hslope, hx] at hc4
  have hmul : (Ext5.mul
      ⟨Fp61.zero, Fp61.zero, Fp61.zero, Fp61.one, Fp61.zero⟩
      ⟨Fp61.zero, Fp61.one, Fp61.zero, Fp61.zero, Fp61.zero⟩).c4 = Fp61.one := by decide
  have hadd : (slashTagExt5 (decodeState w).slashBase
      ⟨Fp61.zero, Fp61.zero, Fp61.zero, Fp61.one, Fp61.zero⟩
      ⟨Fp61.zero, Fp61.one, Fp61.zero, Fp61.zero, Fp61.zero⟩).c4 = Fp61.one := by
    change CommRingOps.add Fp61.zero (Ext5.mul _ _).c4 = Fp61.one
    rw [hmul]; decide
  rw [hadd] at hc4
  exact absurd hc4 (by decide)

end Ext5Turn

/-- info: [IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_turnRel | axioms: std | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.Emit.Guardrail.Sound.ToolOneHot, Dsig.Emit.Guardrail.Sound.pubNat, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_step | axioms: std | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Emit.Guardrail.Sound.ToolOneHot, Dsig.Emit.Guardrail.Sound.decodePolicy, Dsig.Emit.Guardrail.Sound.decodeState, Dsig.Emit.Guardrail.Sound.pubNat, Dsig.Ir.Sat, Dsig.Policy.StatefulGuardrail.Policy.WF, Dsig.Policy.StatefulGuardrail.State.Inv]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_hashes | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_merkle | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_merkle_extract | axioms: std | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Emit.Guardrail.Sound.decodePubLimbs, Dsig.Emit.Guardrail.Sound.merkleRoot, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5Descriptor_sound | axioms: std | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Emit.Guardrail.Sound.ToolOneHot, Dsig.Emit.Guardrail.Sound.decodePolicy, Dsig.Emit.Guardrail.Sound.decodeState, Dsig.Emit.Guardrail.Sound.pubNat, Dsig.Ir.Sat, Dsig.Policy.StatefulGuardrail.Policy.WF, Dsig.Policy.StatefulGuardrail.State.Inv]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_merkle_inductive_step | axioms: std | vacuity: clean | prop_hyps: 8 | pred_hyps: [Dsig.Emit.Guardrail.Sound.ToolOneHot, Dsig.Emit.Guardrail.Sound.decodePolicy, Dsig.Emit.Guardrail.Sound.decodePubLimbs, Dsig.Emit.Guardrail.Sound.merkleRoot, Dsig.Emit.Guardrail.Sound.pubNat, Dsig.Ir.Sat, Dsig.Policy.StatefulGuardrail.Policy.WF, Dsig.Policy.StatefulGuardrail.State.Inv, Dsig.Policy.StatefulGuardrail.commitment]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_rollback_extract | axioms: std | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Emit.Guardrail.Sound.decodePubExt5, Dsig.Emit.Guardrail.Sound.decodePubLimbs, Dsig.Emit.Guardrail.Sound.decodeState, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Guardrail.Sound.guardrailTurnExt5_forged_tag4_rejected | axioms: std | vacuity: clean | prop_hyps: 11 | pred_hyps: [param:pub, param:w] -/
#guard_msgs in
#audit_iacr_theorems [
  guardrailTurnExt5_turnRel,
  guardrailTurnExt5_step,
  guardrailTurnExt5_hashes,
  guardrailTurnExt5_merkle,
  guardrailTurnExt5_merkle_extract,
  guardrailTurnExt5Descriptor_sound,
  guardrailTurnExt5_merkle_inductive_step,
  guardrailTurnExt5_rollback_extract,
  guardrailTurnExt5_forged_tag4_rejected
]

end Dsig.Emit.Guardrail.Sound
