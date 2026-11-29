import Dsig.Emit.GuardrailDescriptor
import Dsig.Ir.IntReflect
import Dsig.Policy.StatefulGuardrail

/-! # Soundness of the `guardrail_turn` descriptor

`guardrailTurn_sound`: every assignment satisfying `guardrailTurnDescriptor` (the descriptor
`dsig-emit` writes to `guardrail_turn.dsig.cbor`) satisfies, on row `0` of its `turn` table, the
field-level transition relation `TurnRel` of `Dsig.Policy.StatefulGuardrail`, for the policy,
provider inputs and tier read off the public columns, the state read off the committed columns,
and the turn witness read off the committed bit columns. The hypotheses besides `Sat` are the
two facts about public inputs that the verifier establishes before it checks a proof: the EWMA
weights are at most `2^16`, and the `tool_k` columns are the one-hot encoding of the requested
tool.

`guardrailTurn_step` composes this with `turnRel_sound`: under a well-formed policy, an in-range
score and cost and the state invariant, the integer `step` succeeds, the successor committed by
the descriptor is the specified one, and the public tier bit is `tierOf` of the new fast
average. The state invariant is a hypothesis: the turn gates range-check the successor's
averages, spend and epoch but not the committed predecessor's, so a lone satisfying assignment
may commit, say, `epoch = p61 - 1` (then `epoch + 1` wraps to `0` and `TurnRel` still holds).
The invariant reaches a turn's predecessor only through the state commitment: genesis commits
zero counters, and this theorem shows each turn's successor satisfies it. Carrying that across
turns needs the `hash_io` bus and the binding of the commitment, which this file does not prove.

Not covered here: the `perm` table (that each hash row computes `permute`), the `hash_io` and
`merkle_chain` buses (that the committed, nullifier, slope and successor values are those
`Poseidon2` answers and that the old commitment is a leaf under the public root), and the slash
line. `TurnRel` does not mention them.

Teeth: `tooth_shaved_fast_average_rejected` (no satisfying assignment commits a fast average one
below the specified value, whatever its bits) and `tooth_threshold_crossing_rejected` (a call that drives the fast average to its threshold has
no satisfying assignment whatever the witness).
-/

namespace Dsig.Emit.Guardrail.Sound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.Guardrail Dsig.Policy.StatefulGuardrail

set_option autoImplicit false

abbrev D : CanonicalDescriptor := guardrailTurnDescriptor

/-! ## The turn table -/

def turnT : EmitTable :=
  { name := "turn", logRows := 1
    columns := [.preprocessedValues "on" [1, 0]] ++
      turnPublicColumns.map EmitColumn.pubCol ++ turnCommittedColumns.map EmitColumn.committed }

/-- The descriptor proved about here is the one `dsig-emit` writes as `guardrail_turn`. -/
theorem emitted_turn :
    guardrailEmittedDescriptors.lookup "guardrail_turn" = some guardrailTurnDescriptor := rfl

theorem find_turn : D.tables.find? (fun t => t.name == "turn") = some turnT := rfl

def colOf (c : String) : Option EmitColumn := turnT.columns.find? fun x => x.name == c

set_option maxRecDepth 100000 in
theorem committed_lookup :
    (turnCommittedColumns.all fun c => colOf c == some (.committed c)) = true := by decide

set_option maxRecDepth 100000 in
theorem pub_lookup :
    (turnPublicColumns.all fun c => colOf c == some (.pubCol c)) = true := by decide

theorem colOf_committed {c : String} (hc : c ∈ turnCommittedColumns) :
    colOf c = some (.committed c) :=
  eq_of_beq (List.all_eq_true.mp committed_lookup c hc)

theorem colOf_pub {c : String} (hc : c ∈ turnPublicColumns) : colOf c = some (.pubCol c) :=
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

/-! ## Teeth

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
theorem tooth_shaved_fast_average_rejected {pub w : TableAssignment}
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
theorem tooth_threshold_crossing_rejected {pub w : TableAssignment}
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

end Dsig.Emit.Guardrail.Sound
