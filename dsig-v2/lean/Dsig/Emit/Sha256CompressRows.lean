import Dsig.Emit.Sha256CompressTable

/-!
# Row facts of a satisfying `sha256_compress` assignment

What `Sat sha256CompressDescriptor pub wit` says about the rows, as statements over `ℤ`:
every bit column holds a bit (`env_bit`), each gate is a congruence between the integer values
of its two sides (`roundE_row`, `roundA_row`, `sched_row`, `fin_row`), the `sha_state` bus makes
row `t + 1` pop what row `t` pushed and row `0` pop the public `hin` (`state_chain`, `state_seed`),
and the `sha_sched` bus hands row `t` the schedule word of row `t - k` (`sched_pop`).
-/

namespace Dsig.Emit.RealCrypto.Sound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto Dsig.Emit.RealCrypto.Words

set_option autoImplicit false

section
variable {pub wit : TableAssignment}

theorem polyGates_eq :
    desc.polyGates = boolGates ++ [roundEGate, roundAGate, schedGate] ++ finGates := rfl

theorem gate_row (hsat : Sat desc pub wit) {g : EmitPolyGate} (hg : g ∈ desc.polyGates)
    (ht : g.table = "round") (r : Nat) (hr : r < 128) :
    evalZ (env pub wit r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := roundT) (by rw [ht]; exact find_round) (hsat.1 g hg) r hr

/-! ## Bits and words -/

theorem bitCol_mem {w : String} (hw : w ∈ bitWords) {j : Nat} (hj : j < 32) :
    bitCol w j ∈ bitColumns :=
  List.mem_append_left _
    (List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩)

theorem carryCol_mem {c : String} {n : Nat} (hc : (c, n) ∈ carryCols) {j : Nat} (hj : j < n) :
    bitCol c j ∈ bitColumns :=
  List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(c, n), hc, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩)

theorem env_bit01 (hsat : Sat desc pub wit) {c : String} (hc : c ∈ bitColumns) (r : Nat)
    (hr : r < 128) : env pub wit r c = 0 ∨ env pub wit r c = 1 := by
  have hg : mkBoolGate s!"bool_{c}" tbl c ∈ desc.polyGates := by
    rw [polyGates_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  have h := gate_row hsat hg rfl r hr
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) h

/-- The bit a bit column holds on row `r`. -/
def bitAt (pub wit : TableAssignment) (r : Nat) (c : String) : Bool := decide (env pub wit r c = 1)

theorem env_bit (hsat : Sat desc pub wit) {c : String} (hc : c ∈ bitColumns) (r : Nat)
    (hr : r < 128) : env pub wit r c = bz (bitAt pub wit r c) :=
  eq_bz_of_bit (env_bit01 hsat hc r hr)

/-- The word a bit-decomposed column group holds on row `r`. -/
def wordAt (pub wit : TableAssignment) (r : Nat) (w : String) : UInt32 :=
  ofBits fun j => bitAt pub wit r (bitCol w j)

/-- Its value as an integer. -/
abbrev wz (pub wit : TableAssignment) (r : Nat) (w : String) : Int :=
  (((wordAt pub wit r w).toNat : Nat) : Int)

theorem word_bits (hsat : Sat desc pub wit) {w : String} (hw : w ∈ bitWords) (r : Nat)
    (hr : r < 128) :
    ∀ j, j < 32 → env pub wit r (bitCol w j) = bz (bitAt pub wit r (bitCol w j)) :=
  fun _ hj => env_bit hsat (bitCol_mem hw hj) r hr

theorem evalZ_pack (hsat : Sat desc pub wit) {w : String} (hw : w ∈ bitWords) (r : Nat)
    (hr : r < 128) : evalZ (env pub wit r) (packE w) = wz pub wit r w :=
  evalZ_packE _ w _ (word_bits hsat hw r hr)

theorem wz_nonneg (r : Nat) (w : String) : 0 ≤ wz pub wit r w := Int.natCast_nonneg _

theorem wz_lt (r : Nat) (w : String) : wz pub wit r w < 4294967296 :=
  Int.ofNat_lt.mpr (toNat_lt _)

theorem env_nonneg (r : Nat) (c : String) : 0 ≤ env pub wit r c := rowZ_nonneg _ _ _ _ _

theorem env_lt (r : Nat) (c : String) : env pub wit r c < 2287828610704211969 := rowZ_lt _ _ _ _ _

/-! ## Carries -/

theorem evalZ_carry3 (e : String → Int) (c : String) :
    evalZ e (carryE c 3) =
      e (bitCol c 0) + (2 * (e (bitCol c 1) * 1) + (4 * (e (bitCol c 2) * 1) + 0)) := by rfl

theorem evalZ_carry2 (e : String → Int) (c : String) :
    evalZ e (carryE c 2) = e (bitCol c 0) + (2 * (e (bitCol c 1) * 1) + 0) := by rfl

theorem carry3_bounds (hsat : Sat desc pub wit) {c : String} (hc : (c, 3) ∈ carryCols) (r : Nat)
    (hr : r < 128) :
    0 ≤ evalZ (env pub wit r) (carryE c 3) ∧ evalZ (env pub wit r) (carryE c 3) ≤ 7 := by
  rw [evalZ_carry3]
  have h0 := env_bit01 hsat (carryCol_mem hc (j := 0) (by decide)) r hr
  have h1 := env_bit01 hsat (carryCol_mem hc (j := 1) (by decide)) r hr
  have h2 := env_bit01 hsat (carryCol_mem hc (j := 2) (by decide)) r hr
  omega

theorem carry2_bounds (hsat : Sat desc pub wit) {c : String} (hc : (c, 2) ∈ carryCols) (r : Nat)
    (hr : r < 128) :
    0 ≤ evalZ (env pub wit r) (carryE c 2) ∧ evalZ (env pub wit r) (carryE c 2) ≤ 3 := by
  rw [evalZ_carry2]
  have h0 := env_bit01 hsat (carryCol_mem hc (j := 0) (by decide)) r hr
  have h1 := env_bit01 hsat (carryCol_mem hc (j := 1) (by decide)) r hr
  omega

/-! ## Gates as congruences -/

theorem mem_roundE : roundEGate ∈ desc.polyGates := by
  rw [polyGates_eq]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
theorem mem_roundA : roundAGate ∈ desc.polyGates := by
  rw [polyGates_eq]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
theorem mem_sched : schedGate ∈ desc.polyGates := by
  rw [polyGates_eq]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
theorem mem_fin (i : Nat) (hi : i < 8) : finGate i ∈ desc.polyGates := by
  rw [polyGates_eq]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem evalZ_roundE (e : String → Int) : evalZ e roundEGate.expr =
    e "rnd" * ((e "d" + (e "h" + (evalZ e (bigSigmaE "e" 6 11 25) + (evalZ e (chE "e" "f" "g") +
      (e "k" + (evalZ e (packE "w") + 0))))) -
      (e "enew" + (4294967296 * (evalZ e (carryE "ce" 3) * 1) + 0))) * 1) := rfl

theorem evalZ_roundA (e : String → Int) : evalZ e roundAGate.expr =
    e "rnd" * ((e "enew" + (4294967296 * (evalZ e (carryE "ce" 3) * 1) +
      (evalZ e (bigSigmaE "a" 2 13 22) + (evalZ e (majE "a" "b" "c") + 0))) -
      (e "anew" + (4294967296 * (evalZ e (carryE "ca" 3) * 1) + (e "d" + 0)))) * 1) := rfl

theorem evalZ_sched (e : String → Int) : evalZ e schedGate.expr =
    e "sched" * ((evalZ e (smallSigmaE "wm2" 17 19 10) + (e "wm7" +
      (evalZ e (smallSigmaE "wm15" 7 18 3) + (e "wm16" + 0))) -
      (evalZ e (packE "w") + (4294967296 * (evalZ e (carryE "cw" 2) * 1) + 0))) * 1) := rfl

theorem evalZ_fin (e : String → Int) (i : Nat) : evalZ e (finGate i).expr =
    e "fin" * ((e s!"hin{i}" + (evalZ e (stateWord i) + 0) -
      (e s!"hout{i}" + (4294967296 * (e (bitCol "cf" i) * 1) + 0))) * 1) := rfl

/-! ## Multiplicities and buses -/

theorem mult_iff (r : Nat) (hr : r < 128) {c : String} {p : Nat → Bool}
    (h : colOf c = some (.preprocessedValues c (mask 128 p))) :
    evalEmitExpr (evalEmitColAt (d := desc) pub wit roundT r) (.col c) = Fp61.ofNat 1 ↔
      p r = true := by
  have h1 : evalEmitExpr (evalEmitColAt (d := desc) pub wit roundT r) (.col c) =
      evalEmitColAt (d := desc) pub wit roundT r c := by rw [evalEmitExpr]
  rw [h1, evalCol_pre pub wit r h, mask_get 128 p r hr]
  by_cases hp : p r = true
  · simp [hp]
  · simp only [hp]
    constructor
    · intro h0
      exact absurd (fp61_ofNat_inj_lt (by decide) (by decide) h0) (by decide)
    · intro h0; exact absurd h0 (by simp)

theorem sat_stateBus (hsat : Sat desc pub wit) : linmemBusSat desc pub wit stateBus = true :=
  hsat.2.2.1 stateBus (by show stateBus ∈ [stateBus, schedBus]; simp)

theorem sat_schedBus (hsat : Sat desc pub wit) : linmemBusSat desc pub wit schedBus = true :=
  hsat.2.2.1 schedBus (by show schedBus ∈ [stateBus, schedBus]; simp)

theorem statePop_tuple : statePop.tuple =
    [.col "i", packE "a", packE "b", packE "c", .col "d", packE "e", packE "f", packE "g",
      .col "h"] := rfl

theorem statePush_tuple : statePush.tuple =
    [.add [.col "i", .const 1], .col "anew", packE "a", packE "b", packE "c", .col "enew",
      packE "e", packE "f", packE "g"] := rfl

theorem stateSeed_tuple : stateSeed.tuple =
    [.const 0, .col "hin0", .col "hin1", .col "hin2", .col "hin3", .col "hin4", .col "hin5",
      .col "hin6", .col "hin7"] := rfl

/-- Field tuples of two rows agree iff the residues of their integer evaluations agree. -/
theorem tuple_int {r r' : Nat} {tp tq : List EmitExpr}
    (h : evalEmitTuple (evalEmitColAt (d := desc) pub wit roundT r) tp =
      evalEmitTuple (evalEmitColAt (d := desc) pub wit roundT r') tq) :
    (tp.map fun e => ofInt (evalZ (env pub wit r) e)) =
      tq.map fun e => ofInt (evalZ (env pub wit r') e) := by
  rw [evalEmitTuple_row, evalEmitTuple_row] at h
  exact h

theorem emod_inj {a b : Int} (h : a % (p61 : Int) = b % (p61 : Int)) (ha0 : 0 ≤ a)
    (ha : a < 2287828610704211969) (hb0 : 0 ≤ b) (hb : b < 2287828610704211969) : a = b :=
  eq_of_emod_eq h (by omega) (by omega)

/-- Row `r ≤ 64` pops from `sha_state` the push of a round row, or the seed of row `64`. -/
theorem state_pop (hsat : Sat desc pub wit) (r : Nat) (hr : r ≤ 64) :
    (∃ r', r' < 64 ∧
      (statePop.tuple.map fun e => ofInt (evalZ (env pub wit r) e)) =
        statePush.tuple.map fun e => ofInt (evalZ (env pub wit r') e)) ∨
    ((statePop.tuple.map fun e => ofInt (evalZ (env pub wit r) e)) =
      stateSeed.tuple.map fun e => ofInt (evalZ (env pub wit 64) e)) := by
  have hr' : r < 128 := by omega
  have hm : evalEmitExpr (evalEmitColAt (d := desc) pub wit roundT r) statePop.multiplicity =
      Fp61.ofNat 1 := (mult_iff r hr' colOf_live).mpr (by simpa using hr)
  obtain ⟨pushT, hmem, hop, t', ht', r', hr1, hm', he⟩ :=
    linmemBus_pop_pushed (sat_stateBus hsat) (popT := statePop)
      (by show statePop ∈ [statePop, statePush, stateSeed]; simp) rfl find_round r hr' hm
  have hcases : pushT = statePop ∨ pushT = statePush ∨ pushT = stateSeed := by
    have : pushT ∈ [statePop, statePush, stateSeed] := hmem
    simpa using this
  rcases hcases with rfl | rfl | rfl
  · exact absurd hop (by decide)
  · have e : t' = roundT := by
      have : some roundT = some t' := by rw [← ht']; exact find_round.symm
      injection this with this; exact this.symm
    subst e
    have hlt : r' < 64 := by simpa using (mult_iff r' hr1 colOf_rnd).mp hm'
    exact Or.inl ⟨r', hlt, tuple_int he⟩
  · have e : t' = roundT := by
      have : some roundT = some t' := by rw [← ht']; exact find_round.symm
      injection this with this; exact this.symm
    subst e
    have h64 : r' = 64 := by simpa using (mult_iff r' hr1 colOf_fin).mp hm'
    subst h64
    exact Or.inr (tuple_int he)

theorem mem_bitWords_a : "a" ∈ bitWords := by decide
theorem mem_bitWords_b : "b" ∈ bitWords := by decide
theorem mem_bitWords_c : "c" ∈ bitWords := by decide
theorem mem_bitWords_e : "e" ∈ bitWords := by decide
theorem mem_bitWords_f : "f" ∈ bitWords := by decide
theorem mem_bitWords_g : "g" ∈ bitWords := by decide
theorem mem_bitWords_w : "w" ∈ bitWords := by decide
theorem mem_bitWords_wm2 : "wm2" ∈ bitWords := by decide
theorem mem_bitWords_wm15 : "wm15" ∈ bitWords := by decide

/-- **`sha_state` chains the rows.** The working variables entering row `t + 1` are the ones row
`t` pushed. -/
theorem state_chain (hsat : Sat desc pub wit) (t : Nat) (ht : t < 64) :
    wz pub wit (t + 1) "a" = env pub wit t "anew" ∧ wz pub wit (t + 1) "b" = wz pub wit t "a" ∧
    wz pub wit (t + 1) "c" = wz pub wit t "b" ∧ env pub wit (t + 1) "d" = wz pub wit t "c" ∧
    wz pub wit (t + 1) "e" = env pub wit t "enew" ∧ wz pub wit (t + 1) "f" = wz pub wit t "e" ∧
    wz pub wit (t + 1) "g" = wz pub wit t "f" ∧ env pub wit (t + 1) "h" = wz pub wit t "g" := by
  have hr : t + 1 < 128 := by omega
  rcases state_pop hsat (t + 1) (by omega) with ⟨r', hr', h⟩ | h
  · rw [statePop_tuple, statePush_tuple] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, evalZ,
      evalZAdd] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have hr2 : r' < 128 := by omega
    rw [env_i pub wit (t + 1) hr, env_i pub wit r' hr2] at h0
    have e : r' = t := by
      have := emod_inj h0 (by omega) (by omega) (by omega) (by omega)
      omega
    subst e
    simp only [evalZ_pack hsat mem_bitWords_a (r' + 1) hr, evalZ_pack hsat mem_bitWords_a r' hr2,
      evalZ_pack hsat mem_bitWords_b (r' + 1) hr, evalZ_pack hsat mem_bitWords_b r' hr2,
      evalZ_pack hsat mem_bitWords_c (r' + 1) hr, evalZ_pack hsat mem_bitWords_c r' hr2,
      evalZ_pack hsat mem_bitWords_e (r' + 1) hr, evalZ_pack hsat mem_bitWords_e r' hr2,
      evalZ_pack hsat mem_bitWords_f (r' + 1) hr, evalZ_pack hsat mem_bitWords_f r' hr2,
      evalZ_pack hsat mem_bitWords_g (r' + 1) hr, evalZ_pack hsat mem_bitWords_g r' hr2]
      at h1 h2 h3 h4 h5 h6 h7 h8
    have wl := fun r w => wz_lt (pub := pub) (wit := wit) r w
    have wn := fun r w => wz_nonneg (pub := pub) (wit := wit) r w
    have el := fun r c => env_lt (pub := pub) (wit := wit) r c
    have en := fun r c => env_nonneg (pub := pub) (wit := wit) r c
    refine ⟨emod_inj h1 (wn _ _) ?_ (en _ _) (el _ _), emod_inj h2 (wn _ _) ?_ (wn _ _) ?_,
      emod_inj h3 (wn _ _) ?_ (wn _ _) ?_, emod_inj h4 (en _ _) (el _ _) (wn _ _) ?_,
      emod_inj h5 (wn _ _) ?_ (en _ _) (el _ _), emod_inj h6 (wn _ _) ?_ (wn _ _) ?_,
      emod_inj h7 (wn _ _) ?_ (wn _ _) ?_, emod_inj h8 (en _ _) (el _ _) (wn _ _) ?_⟩ <;>
      first
        | exact Int.lt_trans (wl _ _) (by decide)
  · rw [statePop_tuple, stateSeed_tuple] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, evalZ] at h
    have h0 := h.1
    rw [env_i pub wit (t + 1) hr, p61_cast] at h0
    omega

/-- **`sha_state` seeds row `0` with the public chaining value.** -/
theorem state_seed (hsat : Sat desc pub wit) :
    wz pub wit 0 "a" = env pub wit 64 "hin0" ∧ wz pub wit 0 "b" = env pub wit 64 "hin1" ∧
    wz pub wit 0 "c" = env pub wit 64 "hin2" ∧ env pub wit 0 "d" = env pub wit 64 "hin3" ∧
    wz pub wit 0 "e" = env pub wit 64 "hin4" ∧ wz pub wit 0 "f" = env pub wit 64 "hin5" ∧
    wz pub wit 0 "g" = env pub wit 64 "hin6" ∧ env pub wit 0 "h" = env pub wit 64 "hin7" := by
  have hr : 0 < 128 := by decide
  rcases state_pop hsat 0 (by omega) with ⟨r', hr', h⟩ | h
  · rw [statePop_tuple, statePush_tuple] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, evalZ,
      evalZAdd] at h
    have h0 := h.1
    rw [env_i pub wit 0 hr, env_i pub wit r' (by omega), p61_cast] at h0
    omega
  · rw [statePop_tuple, stateSeed_tuple] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, evalZ] at h
    obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    rw [evalZ_pack hsat mem_bitWords_a _ hr] at h1
    rw [evalZ_pack hsat mem_bitWords_b _ hr] at h2
    rw [evalZ_pack hsat mem_bitWords_c _ hr] at h3
    rw [evalZ_pack hsat mem_bitWords_e _ hr] at h5
    rw [evalZ_pack hsat mem_bitWords_f _ hr] at h6
    rw [evalZ_pack hsat mem_bitWords_g _ hr] at h7
    have wl := fun r w => wz_lt (pub := pub) (wit := wit) r w
    have wn := fun r w => wz_nonneg (pub := pub) (wit := wit) r w
    have el := fun r c => env_lt (pub := pub) (wit := wit) r c
    have en := fun r c => env_nonneg (pub := pub) (wit := wit) r c
    refine ⟨emod_inj h1 (wn _ _) ?_ (en _ _) (el _ _), emod_inj h2 (wn _ _) ?_ (en _ _) (el _ _),
      emod_inj h3 (wn _ _) ?_ (en _ _) (el _ _), emod_inj h4 (en _ _) (el _ _) (en _ _) (el _ _),
      emod_inj h5 (wn _ _) ?_ (en _ _) (el _ _), emod_inj h6 (wn _ _) ?_ (en _ _) (el _ _),
      emod_inj h7 (wn _ _) ?_ (en _ _) (el _ _), emod_inj h8 (en _ _) (el _ _) (en _ _) (el _ _)⟩ <;>
      exact Int.lt_trans (wl _ _) (by decide)

theorem schedBus_terms : schedBus.terms =
    [schedPush "pw2", schedPush "pw7", schedPush "pw15", schedPush "pw16",
      schedPop 2 (packE "wm2"), schedPop 7 (.col "wm7"), schedPop 15 (packE "wm15"),
      schedPop 16 (.col "wm16")] := rfl

/-- **`sha_sched` delivers earlier schedule words.** On a schedule row `t`, the value popped at
offset `k` is the schedule word of row `t - k`. -/
theorem sched_pop (hsat : Sat desc pub wit) (t : Nat) (h16 : 16 ≤ t) (ht : t < 64) (k : Nat)
    (v : EmitExpr) (hmem : schedPop k v ∈ schedBus.terms) (hk : k ≤ 16) :
    evalZ (env pub wit t) v % (p61 : Int) = wz pub wit (t - k) "w" % (p61 : Int) := by
  have hr : t < 128 := by omega
  have hm : evalEmitExpr (evalEmitColAt (d := desc) pub wit roundT t) (schedPop k v).multiplicity =
      Fp61.ofNat 1 := (mult_iff t hr colOf_sched).mpr (by simp; omega)
  obtain ⟨pushT, hpm, hop, t', ht', r', hr1, _, he⟩ :=
    linmemBus_pop_pushed (sat_schedBus hsat) hmem rfl find_round t hr hm
  have hshape : pushT.table = "round" ∧ pushT.tuple = [.col "i", packE "w"] := by
    rw [schedBus_terms] at hpm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hop (by decide)
    · exact absurd hop (by decide)
    · exact absurd hop (by decide)
    · exact absurd hop (by decide)
  have e : t' = roundT := by
    rw [hshape.1] at ht'
    have : some roundT = some t' := by rw [← ht']; exact find_round.symm
    injection this with this; exact this.symm
  subst e
  have hr2 : r' < 128 := hr1
  have h := tuple_int he
  rw [hshape.2] at h
  have hpopT : (schedPop k v).tuple = [.sub (.col "i") (.const k), v] := rfl
  rw [hpopT] at h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, evalZ] at h
  obtain ⟨h0, h1⟩ := h
  rw [env_i pub wit t hr, env_i pub wit r' hr2] at h0
  have e2 : r' = t - k := by
    have := emod_inj h0 (by omega) (by omega) (by omega) (by omega)
    omega
  subst e2
  rw [evalZ_pack hsat mem_bitWords_w _ hr2] at h1
  exact h1

/-! ## Gate equations over `ℤ` -/

theorem evalZ_sig1 (hsat : Sat desc pub wit) (t : Nat) (hr : t < 128) :
    evalZ (env pub wit t) (bigSigmaE "e" 6 11 25) =
      (((bigSigma1 (wordAt pub wit t "e")).toNat : Nat) : Int) := by
  rw [evalZ_bigSigmaE _ "e" 6 11 25 _ (word_bits hsat mem_bitWords_e t hr), ← bigSigma1_ofBits]
  rfl

theorem evalZ_sig0 (hsat : Sat desc pub wit) (t : Nat) (hr : t < 128) :
    evalZ (env pub wit t) (bigSigmaE "a" 2 13 22) =
      (((bigSigma0 (wordAt pub wit t "a")).toNat : Nat) : Int) := by
  rw [evalZ_bigSigmaE _ "a" 2 13 22 _ (word_bits hsat mem_bitWords_a t hr), ← bigSigma0_ofBits]
  rfl

theorem evalZ_ch (hsat : Sat desc pub wit) (t : Nat) (hr : t < 128) :
    evalZ (env pub wit t) (chE "e" "f" "g") =
      (((chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g")).toNat : Nat) : Int) := by
  rw [evalZ_chE _ "e" "f" "g" _ _ _ (word_bits hsat mem_bitWords_e t hr)
    (word_bits hsat mem_bitWords_f t hr) (word_bits hsat mem_bitWords_g t hr), ← chF_ofBits]
  rfl

theorem evalZ_maj (hsat : Sat desc pub wit) (t : Nat) (hr : t < 128) :
    evalZ (env pub wit t) (majE "a" "b" "c") =
      (((majF (wordAt pub wit t "a") (wordAt pub wit t "b") (wordAt pub wit t "c")).toNat : Nat) : Int) := by
  rw [evalZ_majE _ "a" "b" "c" _ _ _ (word_bits hsat mem_bitWords_a t hr)
    (word_bits hsat mem_bitWords_b t hr) (word_bits hsat mem_bitWords_c t hr), ← majF_ofBits]
  rfl

theorem evalZ_ssig1 (hsat : Sat desc pub wit) (t : Nat) (hr : t < 128) :
    evalZ (env pub wit t) (smallSigmaE "wm2" 17 19 10) =
      (((smallSigma1 (wordAt pub wit t "wm2")).toNat : Nat) : Int) := by
  rw [evalZ_smallSigmaE _ "wm2" 17 19 10 _ (word_bits hsat mem_bitWords_wm2 t hr),
    ← smallSigma1_ofBits]
  rfl

theorem evalZ_ssig0 (hsat : Sat desc pub wit) (t : Nat) (hr : t < 128) :
    evalZ (env pub wit t) (smallSigmaE "wm15" 7 18 3) =
      (((smallSigma0 (wordAt pub wit t "wm15")).toNat : Nat) : Int) := by
  rw [evalZ_smallSigmaE _ "wm15" 7 18 3 _ (word_bits hsat mem_bitWords_wm15 t hr),
    ← smallSigma0_ofBits]
  rfl

theorem u32z_lt (x : UInt32) : (((x.toNat : Nat) : Int)) < 4294967296 := Int.ofNat_lt.mpr (toNat_lt x)
theorem u32z_nonneg (x : UInt32) : 0 ≤ (((x.toNat : Nat) : Int)) := Int.natCast_nonneg _

/-- **The round gates.** On a round row whose field-valued columns are below `2^32`, the two
round gates hold over `ℤ`, with carries `ce`, `ca` in `[0, 7]`. -/
theorem round_row (hsat : Sat desc pub wit) (t : Nat) (ht : t < 64)
    (hd : env pub wit t "d" < 4294967296) (hh : env pub wit t "h" < 4294967296)
    (he : env pub wit t "enew" < 4294967296) (ha : env pub wit t "anew" < 4294967296) :
    ∃ ce ca : Int, 0 ≤ ce ∧ ce ≤ 7 ∧ 0 ≤ ca ∧ ca ≤ 7 ∧
      env pub wit t "d" + env pub wit t "h" + (((bigSigma1 (wordAt pub wit t "e")).toNat : Nat) : Int) +
        (((chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g")).toNat : Nat) : Int) +
        ((shaK.getD t 0 : Nat) : Int) + wz pub wit t "w" =
          env pub wit t "enew" + 4294967296 * ce ∧
      env pub wit t "enew" + 4294967296 * ce + (((bigSigma0 (wordAt pub wit t "a")).toNat : Nat) : Int) +
        (((majF (wordAt pub wit t "a") (wordAt pub wit t "b") (wordAt pub wit t "c")).toNat : Nat) : Int) =
          env pub wit t "anew" + 4294967296 * ca + env pub wit t "d" := by
  have hr : t < 128 := by omega
  have hE := gate_row hsat mem_roundE rfl t hr
  have hA := gate_row hsat mem_roundA rfl t hr
  have hrnd : env pub wit t "rnd" = 1 := by rw [env_mask pub wit t hr colOf_rnd]; simp [ht]
  rw [evalZ_roundE, hrnd, env_k pub wit t ht, evalZ_sig1 hsat t hr, evalZ_ch hsat t hr,
    evalZ_pack hsat mem_bitWords_w t hr, p61_cast] at hE
  rw [evalZ_roundA, hrnd, evalZ_sig0 hsat t hr, evalZ_maj hsat t hr, p61_cast] at hA
  obtain ⟨c0, c1⟩ := carry3_bounds hsat (c := "ce") (by decide) t hr
  obtain ⟨a0, a1⟩ := carry3_bounds hsat (c := "ca") (by decide) t hr
  have b1 := u32z_lt (bigSigma1 (wordAt pub wit t "e"))
  have b2 := u32z_lt (chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g"))
  have b3 := u32z_lt (bigSigma0 (wordAt pub wit t "a"))
  have b4 := u32z_lt (majF (wordAt pub wit t "a") (wordAt pub wit t "b") (wordAt pub wit t "c"))
  have b5 := wz_lt (pub := pub) (wit := wit) t "w"
  have n1 := u32z_nonneg (bigSigma1 (wordAt pub wit t "e"))
  have n2 := u32z_nonneg (chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g"))
  have n3 := u32z_nonneg (bigSigma0 (wordAt pub wit t "a"))
  have n4 := u32z_nonneg (majF (wordAt pub wit t "a") (wordAt pub wit t "b") (wordAt pub wit t "c"))
  have n5 := wz_nonneg (pub := pub) (wit := wit) t "w"
  have hk : ((shaK.getD t 0 : Nat) : Int) < 4294967296 := Int.ofNat_lt.mpr (shaK_lt t ht)
  have hk0 : 0 ≤ ((shaK.getD t 0 : Nat) : Int) := Int.natCast_nonneg _
  have d0 := env_nonneg (pub := pub) (wit := wit) t "d"
  have h0 := env_nonneg (pub := pub) (wit := wit) t "h"
  have e0 := env_nonneg (pub := pub) (wit := wit) t "enew"
  have an0 := env_nonneg (pub := pub) (wit := wit) t "anew"
  refine ⟨evalZ (env pub wit t) (carryE "ce" 3), evalZ (env pub wit t) (carryE "ca" 3), c0, c1, a0, a1,
    ?_, ?_⟩ <;> omega

/-- **The schedule gate** on a row `16 ≤ t < 64` whose field-valued schedule columns are below
`2^32`. -/
theorem sched_row (hsat : Sat desc pub wit) (t : Nat) (h16 : 16 ≤ t) (ht : t < 64)
    (h7 : env pub wit t "wm7" < 4294967296) (h16' : env pub wit t "wm16" < 4294967296) :
    ∃ cw : Int, 0 ≤ cw ∧ cw ≤ 3 ∧
      (((smallSigma1 (wordAt pub wit t "wm2")).toNat : Nat) : Int) + env pub wit t "wm7" +
        (((smallSigma0 (wordAt pub wit t "wm15")).toNat : Nat) : Int) + env pub wit t "wm16" =
          wz pub wit t "w" + 4294967296 * cw := by
  have hr : t < 128 := by omega
  have hS := gate_row hsat mem_sched rfl t hr
  have hsel : env pub wit t "sched" = 1 := by
    rw [env_mask pub wit t hr colOf_sched]
    have : (decide (16 ≤ t) && decide (t < 64)) = true := by simp; omega
    simp [this]
  rw [evalZ_sched, hsel, evalZ_ssig1 hsat t hr, evalZ_ssig0 hsat t hr,
    evalZ_pack hsat mem_bitWords_w t hr, p61_cast] at hS
  obtain ⟨c0, c1⟩ := carry2_bounds hsat (c := "cw") (by decide) t hr
  have b1 := u32z_lt (smallSigma1 (wordAt pub wit t "wm2"))
  have b2 := u32z_lt (smallSigma0 (wordAt pub wit t "wm15"))
  have b5 := wz_lt (pub := pub) (wit := wit) t "w"
  have n1 := u32z_nonneg (smallSigma1 (wordAt pub wit t "wm2"))
  have n2 := u32z_nonneg (smallSigma0 (wordAt pub wit t "wm15"))
  have n5 := wz_nonneg (pub := pub) (wit := wit) t "w"
  have w70 := env_nonneg (pub := pub) (wit := wit) t "wm7"
  have w160 := env_nonneg (pub := pub) (wit := wit) t "wm16"
  refine ⟨evalZ (env pub wit t) (carryE "cw" 2), c0, c1, ?_⟩
  omega

/-- The `i`-th working variable of row `r` as an integer. -/
def stateVal (pub wit : TableAssignment) (r : Nat) : Nat → Int
  | 0 => wz pub wit r "a"
  | 1 => wz pub wit r "b"
  | 2 => wz pub wit r "c"
  | 3 => env pub wit r "d"
  | 4 => wz pub wit r "e"
  | 5 => wz pub wit r "f"
  | 6 => wz pub wit r "g"
  | _ => env pub wit r "h"

theorem evalZ_stateWord (hsat : Sat desc pub wit) (r : Nat) (hr : r < 128) :
    ∀ i : Nat, evalZ (env pub wit r) (stateWord i) = stateVal pub wit r i
  | 0 => evalZ_pack hsat mem_bitWords_a r hr
  | 1 => evalZ_pack hsat mem_bitWords_b r hr
  | 2 => evalZ_pack hsat mem_bitWords_c r hr
  | 3 => rfl
  | 4 => evalZ_pack hsat mem_bitWords_e r hr
  | 5 => evalZ_pack hsat mem_bitWords_f r hr
  | 6 => evalZ_pack hsat mem_bitWords_g r hr
  | _ + 7 => rfl

/-- **The feed-forward gates** on row `64`. -/
theorem fin_row (hsat : Sat desc pub wit) (i : Nat) (hi : i < 8)
    (hin : env pub wit 64 s!"hin{i}" < 4294967296) (hout : env pub wit 64 s!"hout{i}" < 4294967296)
    (hsv : stateVal pub wit 64 i < 4294967296) (hsv0 : 0 ≤ stateVal pub wit 64 i) :
    ∃ cf : Int, 0 ≤ cf ∧ cf ≤ 1 ∧
      env pub wit 64 s!"hin{i}" + stateVal pub wit 64 i =
        env pub wit 64 s!"hout{i}" + 4294967296 * cf := by
  have hr : 64 < 128 := by decide
  have hF := gate_row hsat (mem_fin i hi) rfl 64 hr
  have hsel : env pub wit 64 "fin" = 1 := by rw [env_mask pub wit 64 hr colOf_fin]; rfl
  rw [evalZ_fin, hsel, evalZ_stateWord hsat 64 hr i, p61_cast] at hF
  have hb := env_bit01 hsat (carryCol_mem (c := "cf") (n := 8) (by decide) hi) 64 hr
  have i0 := env_nonneg (pub := pub) (wit := wit) 64 s!"hin{i}"
  have o0 := env_nonneg (pub := pub) (wit := wit) 64 s!"hout{i}"
  refine ⟨env pub wit 64 (bitCol "cf" i), ?_, ?_, ?_⟩ <;> omega

end

end Dsig.Emit.RealCrypto.Sound
