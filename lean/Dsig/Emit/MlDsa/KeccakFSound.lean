import Dsig.Emit.MlDsa.KeccakF
import Dsig.Emit.MlDsa.Tables
import Dsig.Emit.MlDsa.SoundSponge
import Dsig.Emit.MlDsa.Parts

/-! # Soundness of the Keccak-f tables of `mldsa65_verify`

From `Sat` of the Keccak-f part `DK` (`Dsig.Emit.MlDsa.Parts`, contained in `mlDsa65DescriptorK`
and `mlDsa65ResidueDescriptor`): every live row of `kf` computes one Keccak-f round of its input
bits (`kf_round`), the rounds of a permutation are chained (`kf_chain`), round `0` reads the `kin`
state and round `23` writes the `kout` state (`kf_input`, `kf_output`). Together they give
`keccakPermutationRelation_of_sat`: every `kout` instance is Keccak-f[1600] of its `kin` instance,
which is `KeccakPermutationRelation`, the hypothesis `hkeccak` of `mlDsa65_sound_witness`.
-/
namespace Dsig.Emit.MlDsa.KF

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.MlDsa

set_option autoImplicit false

abbrev K : CanonicalDescriptor := mlDsa65DescriptorK

/-! ## Tables -/

theorem find_kf : DK.tables.find? (fun t => t.name == "kf") = some kfTable := rfl
theorem find_kpin : DK.tables.find? (fun t => t.name == "kpin") = some kpinTable := rfl
theorem find_kpout : DK.tables.find? (fun t => t.name == "kpout") = some kpoutTable := rfl
theorem find_kin : DK.tables.find? (fun t => t.name == "kin") = some kinTable := rfl
theorem find_kout : DK.tables.find? (fun t => t.name == "kout") = some koutTable := rfl

/-- The integer value of column `c` of row `r` of table `t`. -/
abbrev kv (pub wit : TableAssignment) (t : EmitTable) (r : Nat) (c : String) : Int :=
  rowZ (d := DK) pub wit t r c

/-- The bit it holds. -/
def kb (pub wit : TableAssignment) (t : EmitTable) (r : Nat) (c : String) : Bool :=
  decide (kv pub wit t r c = 1)

def zb (b : Bool) : Int := if b then 1 else 0

theorem zb_of_bit {z : Int} (h : z = 0 ∨ z = 1) : z = zb (decide (z = 1)) := by
  rcases h with h | h <;> subst h <;> rfl

theorem p61_gt : (2 ^ 40 : Int) < (p61 : Int) := by rw [p61_cast]; decide

section
variable {pub wit : TableAssignment}

/-! ## Preprocessed columns -/

theorem kf_i (r : Nat) (hr : r < 256) : kv pub wit kfTable r "i" = r :=
  rowZ_idx (t := kfTable) rfl r (by unfold p61; omega)

theorem kp_i (name : String) (r : Nat) (hr : r < 1024) : kv pub wit (kpTable name) r "i" = r :=
  rowZ_idx (t := kpTable name) rfl r (by unfold p61; omega)

theorem kin_i (r : Nat) (hr : r < 32768) : kv pub wit kinTable r "i" = r :=
  rowZ_idx (t := kinTable) rfl r (by unfold p61; omega)

theorem kout_i (r : Nat) (hr : r < 32768) : kv pub wit koutTable r "i" = r :=
  rowZ_idx (t := koutTable) rfl r (by unfold p61; omega)

theorem b2n_lt (b : Bool) : b2n b < p61 := by cases b <;> decide

theorem kf_live (t : Nat) (ht : t < 256) : kv pub wit kfTable t "live" = b2n (t < kfLive) :=
  rowZ_pre (d := DK) (t := kfTable) (T := kfRowsN) (f := fun t => b2n (t < kfLive)) rfl t ht (b2n_lt _)

theorem kf_pp (t : Nat) (ht : t < 256) : kv pub wit kfTable t "pp" = ((if t < kfLive then t / 24 else 0 : Nat) : Int) :=
  rowZ_pre (d := DK) (t := kfTable) (T := kfRowsN) (f := fun t => if t < kfLive then t / 24 else 0) rfl t ht
    (by split <;> (unfold p61; omega))

theorem kp_wl (name : String) (r : Nat) (hr : r < 1024) :
    kv pub wit (kpTable name) r "wl" = b2n (r < kpLive && r % 64 < 50) :=
  rowZ_pre (d := DK) (t := kpTable name) (T := kpRowsN) (f := fun r => b2n (r < kpLive && r % 64 < 50)) rfl r hr (b2n_lt _)

/-- The `rc` columns, read from the round constants. -/
theorem find_rc : ∀ z, z < 64 →
    kfTable.columns.find? (fun x => x.name == rcCol z) =
      some (pre kfRowsN (rcCol z) fun t => if t < kfLive then rcBit (t % 24) z else 0) := by
  set_option maxRecDepth 100000 in decide +kernel

theorem rcBit_lt (r z : Nat) : rcBit r z < p61 := b2n_lt _

theorem kf_rc (t z : Nat) (ht : t < kfLive) (hz : z < 64) :
    kv pub wit kfTable t (rcCol z) = rcBit (t % 24) z := by
  have h := rowZ_pre (d := DK) (pub := pub) (wit := wit) (find_rc z hz) t (by unfold kfRowsN kfLive at *; omega)
    (by split <;> first | exact rcBit_lt _ _ | (unfold p61; omega))
  show rowZ (d := DK) pub wit kfTable t (rcCol z) = _
  rw [h]; simp [ht]

/-- A preprocessed `0/1` column with value `1` makes the row active. -/
theorem act_kf {c : String} {f : Nat → Nat}
    (h : kfTable.columns.find? (fun x => x.name == c) = some (.preprocessedValues c ((List.range kfRowsN).map f)))
    (t : Nat) (ht : t < 256) (h1 : f t = 1) :
    evalEmitExpr (evalEmitColAt (d := DK) pub wit kfTable t) (.col c) = Fp61.ofNat 1 :=
  act_of_pre h t ht h1

/-- A preprocessed `0/1` multiplicity that is `1` on a row: its defining predicate holds there. -/
theorem pre_one {t : EmitTable} {c : String} {T : Nat} {f : Nat → Nat}
    (h : t.columns.find? (fun x => x.name == c) = some (.preprocessedValues c ((List.range T).map f)))
    (r : Nat) (hr : r < T) (hf : f r < p61)
    (h1 : evalEmitExpr (evalEmitColAt (d := DK) pub wit t r) (.col c) = Fp61.ofNat 1) : f r = 1 := by
  simp only [evalEmitExpr, evalEmitColAt, h, getD_map_range_list T f r hr] at h1
  exact fp61_ofNat_inj_lt hf (by decide) h1

end

/-! ## Bits and gates of `kf` -/

section
variable {pub wit : TableAssignment}

theorem mem_kfGates {g : EmitPolyGate} (h : g ∈ kfGates) : g ∈ DK.polyGates := h

theorem kf_gate (hsat : Sat DK pub wit) {g : EmitPolyGate} (hg : g ∈ kfGates) (ht : g.table = "kf")
    (r : Nat) (hr : r < 256) : evalZ (rowZ (d := DK) pub wit kfTable r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := kfTable) (by rw [ht]; exact find_kf) (hsat.1 g (mem_kfGates hg)) r (by
    show r < 1 <<< 8; exact hr)

theorem a_mem (n : Nat) (hn : n < 1600) : aCol n ∈ kfBitCols :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))

theorem o_mem (n : Nat) (hn : n < 1600) : oCol n ∈ kfBitCols :=
  List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

theorem cd_mem (x z : Nat) (hx : x < 5) (hz : z < 64) : cCol x z ∈ kfBitCols ∧ dCol x z ∈ kfBitCols := by
  have h : ∀ q ∈ [cCol x z, dCol x z], q ∈ parCols := fun q hq =>
    List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, List.mem_flatMap.mpr ⟨z, List.mem_range.mpr hz, hq⟩⟩
  exact ⟨List.mem_append_left _ (List.mem_append_right _ (h _ (by simp))),
    List.mem_append_left _ (List.mem_append_right _ (h _ (by simp)))⟩

theorem kf_bit (hsat : Sat DK pub wit) {c : String} (hc : c ∈ kfBitCols) (r : Nat) (hr : r < 256) :
    kv pub wit kfTable r c = zb (kb pub wit kfTable r c) := by
  have hg : mkBoolGate s!"kfb_{c}" "kf" c ∈ kfGates :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))))
  have h := kf_gate hsat hg rfl r hr
  exact zb_of_bit (bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) h)

/-! ### Expressions on bits -/

theorem evalZ_xor2K (e : String → Int) {x y : EmitExpr} {p q : Bool}
    (hx : evalZ e x = zb p) (hy : evalZ e y = zb q) : evalZ e (xor2K x y) = zb (p ^^ q) := by
  simp only [xor2K, evalZ, evalZAdd, evalZMul, hx, hy]
  cases p <;> cases q <;> rfl

theorem evalZ_chiK (e : String → Int) {x y z : EmitExpr} {p q r : Bool}
    (hx : evalZ e x = zb p) (hy : evalZ e y = zb q) (hz : evalZ e z = zb r) :
    evalZ e (chiK x y z) = zb (p ^^ (!q && r)) := by
  simp only [chiK, evalZ, evalZAdd, evalZMul, hx, hy, hz]
  cases p <;> cases q <;> cases r <;> rfl

theorem zb_inj {p q : Bool} (h : zb p = zb q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

/-- A live gate `live * (X - E)` with `X` and `E` bits gives `X = E`. -/
theorem live_eq (e : String → Int) (hl : e "live" = 1) {X : String} {E : EmitExpr} {p q : Bool}
    (h : evalZ e (.mul [c "live", .sub (.col X) E]) % (p61 : Int) = 0)
    (hX : e X = zb p) (hE : evalZ e E = zb q) : p = q := by
  simp only [evalZ, evalZMul, c, hl, hX, hE, Int.one_mul, Int.mul_one] at h
  rw [p61_cast] at h
  apply zb_inj
  cases p <;> cases q <;> simp_all [zb] <;> omega

/-! ### One round -/

/-- The input bits of row `t`. -/
def A (pub wit : TableAssignment) (t : Nat) (n : Nat) : Bool := kb pub wit kfTable t (aCol n)

theorem live_one (t : Nat) (ht : t < kfLive) : kv pub wit kfTable t "live" = 1 := by
  rw [kf_live t (by unfold kfLive at ht; omega)]; simp [b2n, ht]

theorem ev_a (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (n : Nat) (hn : n < 1600) :
    evalZ (rowZ (d := DK) pub wit kfTable t) (.col (aCol n)) = zb (A pub wit t n) :=
  kf_bit hsat (a_mem n hn) t (by unfold kfLive at ht; omega)

theorem kf_c (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (x z : Nat) (hx : x < 5) (hz : z < 64) :
    kb pub wit kfTable t (cCol x z) = parB (A pub wit t) x z := by
  have hg : kfParGate x z ∈ kfGates :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx,
        List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩⟩)))))
  have h := kf_gate hsat hg rfl t (by unfold kfLive at ht; omega)
  have ea := fun y (hy : y < 5) => ev_a hsat t ht (kn (x + 5 * y) z) (by unfold kn; omega)
  refine live_eq _ (live_one t ht) h (kf_bit hsat (cd_mem x z hx hz).1 t (by unfold kfLive at ht; omega)) ?_
  exact evalZ_xor2K _ (evalZ_xor2K _ (evalZ_xor2K _ (evalZ_xor2K _ (ea 0 (by decide)) (ea 1 (by decide)))
    (ea 2 (by decide))) (ea 3 (by decide))) (ea 4 (by decide))

theorem kf_d (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (x z : Nat) (hx : x < 5) (hz : z < 64) :
    kb pub wit kfTable t (dCol x z) = dB (A pub wit t) x z := by
  have hg : kfDGate x z ∈ kfGates :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩⟩))))
  have h := kf_gate hsat hg rfl t (by unfold kfLive at ht; omega)
  have tl : t < 256 := by unfold kfLive at ht; omega
  have ec := fun x' z' (hx' : x' < 5) (hz' : z' < 64) =>
    (show evalZ (rowZ (d := DK) pub wit kfTable t) (.col (cCol x' z')) = zb (parB (A pub wit t) x' z') by
      rw [show evalZ (rowZ (d := DK) pub wit kfTable t) (.col (cCol x' z')) = kv pub wit kfTable t (cCol x' z') from rfl,
        kf_bit hsat (cd_mem x' z' hx' hz').1 t tl, kf_c hsat t ht x' z' hx' hz'])
  refine live_eq _ (live_one t ht) h (kf_bit hsat (cd_mem x z hx hz).2 t tl) ?_
  exact evalZ_xor2K _ (ec _ _ (by omega) hz) (ec _ _ (by omega) (by omega))

theorem piSrc_lt (i : Nat) : piSrc i < 25 := by unfold piSrc; omega
theorem rhoSrc_lt (l z : Nat) : rhoSrc l z < 64 := by unfold rhoSrc; omega

theorem ev_theta (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    evalZ (rowZ (d := DK) pub wit kfTable t) (thetaK l z) = zb (thB (A pub wit t) l z) := by
  have tl : t < 256 := by unfold kfLive at ht; omega
  have hd : evalZ (rowZ (d := DK) pub wit kfTable t) (.col (dCol (l % 5) z)) = zb (dB (A pub wit t) (l % 5) z) := by
    rw [show evalZ (rowZ (d := DK) pub wit kfTable t) (.col (dCol (l % 5) z)) = kv pub wit kfTable t (dCol (l % 5) z) from rfl,
      kf_bit hsat (cd_mem _ z (by omega) hz).2 t tl, kf_d hsat t ht _ z (by omega) hz]
  exact evalZ_xor2K _ (ev_a hsat t ht (kn l z) (by unfold kn; omega)) hd

theorem ev_e (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (i z : Nat) :
    evalZ (rowZ (d := DK) pub wit kfTable t) (eK i z) = zb (eB (A pub wit t) i z) :=
  ev_theta hsat t ht _ _ (piSrc_lt i) (rhoSrc_lt _ z)

theorem cast_b2n (b : Bool) : ((b2n b : Nat) : Int) = zb b := by cases b <;> rfl

/-- **A live row computes one round.** The output bits of row `t` are `roundB` of its input bits
with the round constant of round `t mod 24`. -/
theorem kf_round (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (n : Nat) (hn : n < 1600) :
    kb pub wit kfTable t (oCol n) = roundB (A pub wit t) (keccakRC.getD (t % 24) 0) n := by
  have tl : t < 256 := by unfold kfLive at ht; omega
  have hg : kfOutGate n ∈ kfGates :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)))
  have h := kf_gate hsat hg rfl t tl
  refine live_eq _ (live_one t ht) h (kf_bit hsat (o_mem n hn) t tl) ?_
  have ech := evalZ_chiK (rowZ (d := DK) pub wit kfTable t) (ev_e hsat t ht (n / 64) (n % 64))
    (ev_e hsat t ht ((n / 64 + 1) % 5 + 5 * (n / 64 / 5)) (n % 64))
    (ev_e hsat t ht ((n / 64 + 2) % 5 + 5 * (n / 64 / 5)) (n % 64))
  unfold outK roundB
  by_cases h0 : n / 64 = 0
  · simp only [h0, ite_true]
    simp only [h0] at ech
    refine evalZ_xor2K _ ech ?_
    show kv pub wit kfTable t (rcCol (n % 64)) = _
    rw [kf_rc t (n % 64) ht (by omega), rcBit, cast_b2n]
  · simp only [h0, ite_false]
    exact ech

end

/-! ## Buses -/

section
variable {pub wit : TableAssignment}

theorem evalZAdd_append (e : String → Int) : ∀ xs ys : List EmitExpr,
    evalZAdd e (xs ++ ys) = evalZAdd e xs + evalZAdd e ys
  | [], ys => by simp [evalZAdd]
  | x :: xs, ys => by
    simp only [List.cons_append, evalZAdd, evalZAdd_append e xs ys]; omega

/-- A packed word of bits is `natOfBits` of them. -/
theorem evalZ_pack (e : String → Int) (col : Nat → String) (g : Nat → Bool)
    (hg : ∀ j, j < 32 → e (col j) = zb (g j)) : ∀ k, k ≤ 32 →
    evalZAdd e ((List.range k).map fun j => .mul [.const (2 ^ j), .col (col j)]) = (natOfBits g k : Int)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, evalZAdd_append, evalZ_pack e col g hg k (by omega)]
    simp only [List.map_cons, List.map_nil, evalZAdd, evalZ, evalZMul, hg k (by omega), natOfBits]
    cases g k <;> simp [zb]

theorem natOfBits_inj {g h : Nat → Bool} (e : natOfBits g 32 = natOfBits h 32) (j : Nat) (hj : j < 32) :
    g j = h j := by
  have := congrArg (fun v => Nat.testBit v j) e
  simpa [natOfBits_testBit, hj] using this

theorem ofInt_small {a b : Int} (h : ofInt a = ofInt b) (ha0 : 0 ≤ a) (ha : a < 2 ^ 40)
    (hb0 : 0 ≤ b) (hb : b < 2 ^ 40) : a = b :=
  eq_of_emod_eq ((ofInt_eq_iff a b).mp h) (by omega) (by omega)

theorem pair_eq {a b a' b' : Int} (h : [ofInt a, ofInt b] = [ofInt a', ofInt b']) :
    ofInt a = ofInt a' ∧ ofInt b = ofInt b' := by
  simp only [List.cons.injEq, and_true] at h; exact h

theorem kfBus_sat (hsat : Sat DK pub wit) {b : EmitLinMemBus} (hb : b ∈ kfBuses) :
    linmemBusSat DK pub wit b = true :=
  hsat.2.2.1 b hb

theorem rowZ_canon (t : EmitTable) (r : Nat) (c : String) :
    0 ≤ rowZ (d := DK) pub wit t r c ∧ rowZ (d := DK) pub wit t r c < (p61 : Int) :=
  ⟨rowZ_nonneg _ _ _ _ _, by rw [p61_cast]; exact rowZ_lt _ _ _ _ _⟩

/-- Two canonical values whose residues agree are equal. -/
theorem canon_eq {a b : Int} (h : ofInt a = ofInt b) (ha : 0 ≤ a ∧ a < (p61 : Int)) (hb : 0 ≤ b ∧ b < (p61 : Int)) :
    a = b :=
  eq_of_emod_eq ((ofInt_eq_iff a b).mp h) (by rw [p61_cast] at ha hb; omega) (by rw [p61_cast] at ha hb; omega)

/-- **`kf_bin`, `kf_bout`.** Bit `j` of row `r` of `kpin` / `kpout` is the bit of row `32 r + j`
of `kin` / `kout`. -/
theorem kp_link (hsat : Sat DK pub wit) (bn name src : String) (srcT : EmitTable)
    (hb : kfBitBus bn src name ∈ kfBuses)
    (hfind : DK.tables.find? (fun t => t.name == name) = some (kpTable name))
    (hsrc : DK.tables.find? (fun t => t.name == src) = some srcT) (hsl : srcT.logRows = 15)
    (hsi : ∀ r, r < 32768 → kv pub wit srcT r "i" = r)
    (r : Nat) (hr : r < 1024) (j : Nat) (hj : j < 32) :
    kv pub wit (kpTable name) r (pbCol j) = kv pub wit srcT (32 * r + j) "bit" := by
  have hmem : term "pop" name (k 1) [.add [.mul [k 32, c "i"], k j], .col (pbCol j)] ∈
      (kfBitBus bn src name).terms :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', _, htup⟩ :=
    linmemBus_pop_pushed (kfBus_sat hsat hb) hmem rfl hfind r (by show r < 1 <<< 10; exact hr) rfl
  rcases List.mem_cons.mp hpm with rfl | hpm
  · change DK.tables.find? (fun t => t.name == src) = some t' at ht'
    rw [hsrc] at ht'
    injection ht' with ht'
    subst ht'
    rw [hsl] at hr'
    have hr'' : r' < 32768 := hr'
    rw [evalEmitTuple_row, evalEmitTuple_row] at htup
    simp only [term, List.map_cons, List.map_nil] at htup
    obtain ⟨h1, h2⟩ := pair_eq htup
    simp only [evalZ, evalZAdd, evalZMul, c, k] at h1 h2
    have hi1 : rowZ (d := DK) pub wit (kpTable name) r "i" = r := kp_i name r hr
    have hi2 : rowZ (d := DK) pub wit srcT r' "i" = r' := hsi r' hr''
    rw [hi1, hi2] at h1
    have e1 := ofInt_small h1 (by omega) (by omega) (by omega) (by omega)
    have e2 := canon_eq h2 (rowZ_canon _ _ _) (rowZ_canon _ _ _)
    have : r' = 32 * r + j := by omega
    subst this
    exact e2
  · obtain ⟨j', _, rfl⟩ := List.mem_map.mp hpm
    exact absurd hpo (by simp [term])

theorem kpin_link (hsat : Sat DK pub wit) (r : Nat) (hr : r < 1024) (j : Nat) (hj : j < 32) :
    kv pub wit kpinTable r (pbCol j) = kv pub wit kinTable (32 * r + j) "bit" :=
  kp_link hsat "kf_bin" "kpin" "kin" kinTable (List.mem_cons_of_mem _ List.mem_cons_self) find_kpin find_kin rfl
    (fun r hr => kin_i r hr) r hr j hj

theorem kpout_link (hsat : Sat DK pub wit) (r : Nat) (hr : r < 1024) (j : Nat) (hj : j < 32) :
    kv pub wit kpoutTable r (pbCol j) = kv pub wit koutTable (32 * r + j) "bit" :=
  kp_link hsat "kf_bout" "kpout" "kout" koutTable
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) find_kpout find_kout rfl
    (fun r hr => kout_i r hr) r hr j hj

end

section
variable {pub wit : TableAssignment}

theorem kp_bit (hsat : Sat DK pub wit) (name : String)
    (hfind : DK.tables.find? (fun t => t.name == name) = some (kpTable name))
    (hg : ∀ j, j < 32 → mkBoolGate s!"{name}b_{pbCol j}" name (pbCol j) ∈ kfGates)
    (r : Nat) (hr : r < 1024) (j : Nat) (hj : j < 32) :
    kv pub wit (kpTable name) r (pbCol j) = zb (kb pub wit (kpTable name) r (pbCol j)) := by
  have h := polyGate_rowZ (t := kpTable name) hfind (hsat.1 _ (mem_kfGates (hg j hj))) r
    (by show r < 1 <<< 10; exact hr)
  exact zb_of_bit (bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) h)

theorem kpin_bit (hsat : Sat DK pub wit) (r : Nat) (hr : r < 1024) (j : Nat) (hj : j < 32) :
    kv pub wit kpinTable r (pbCol j) = zb (kb pub wit kpinTable r (pbCol j)) :=
  kp_bit hsat "kpin" find_kpin (fun j hj => List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨pbCol j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩))) r hr j hj

theorem kpout_bit (hsat : Sat DK pub wit) (r : Nat) (hr : r < 1024) (j : Nat) (hj : j < 32) :
    kv pub wit kpoutTable r (pbCol j) = zb (kb pub wit kpoutTable r (pbCol j)) :=
  kp_bit hsat "kpout" find_kpout (fun j hj => List.mem_append_right _
    (List.mem_map.mpr ⟨pbCol j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩)) r hr j hj

theorem natOfBits_lt40 (g : Nat → Bool) : (natOfBits g 32 : Int) < 2 ^ 40 := by
  have := natOfBits_lt g 32; omega

theorem ev_word_a (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (w : Nat) (hw : w < 50) :
    evalZ (rowZ (d := DK) pub wit kfTable t) (wordK aCol w) = (natOfBits (fun j => A pub wit t (32 * w + j)) 32 : Int) :=
  evalZ_pack _ (fun j => aCol (32 * w + j)) _ (fun j hj => ev_a hsat t ht _ (by omega)) 32 (Nat.le_refl _)

theorem ev_word_o (hsat : Sat DK pub wit) (t : Nat) (ht : t < 256) (w : Nat) (hw : w < 50) :
    evalZ (rowZ (d := DK) pub wit kfTable t) (wordK oCol w) =
      (natOfBits (fun j => kb pub wit kfTable t (oCol (32 * w + j))) 32 : Int) :=
  evalZ_pack _ (fun j => oCol (32 * w + j)) _ (fun j hj => kf_bit hsat (o_mem _ (by omega)) t ht) 32 (Nat.le_refl _)

theorem ev_pack {tb : EmitTable} {r : Nat} (bit : ∀ j, j < 32 → kv pub wit tb r (pbCol j) = zb (kb pub wit tb r (pbCol j))) :
    evalZ (rowZ (d := DK) pub wit tb r) packK = (natOfBits (fun j => kb pub wit tb r (pbCol j)) 32 : Int) :=
  evalZ_pack _ pbCol _ bit 32 (Nat.le_refl _)

/-- **`kf_win`.** Round `0` of permutation `p` reads its input words from `kpin`. -/
theorem kf_in (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) (w : Nat) (hw : w < 50) (j : Nat) (hj : j < 32) :
    A pub wit (24 * p) (32 * w + j) = kb pub wit kpinTable (64 * p + w) (pbCol j) := by
  have hlive : 24 * p < kfLive := by unfold kfLive; omega
  have hmem : term "pop" "kf" (c "fst") [.add [.mul [k 64, c "pp"], k w], wordK aCol w] ∈ kfWinBus.terms :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩)
  have hact := act_kf (pub := pub) (wit := wit) (c := "fst") (f := fun t => b2n (t < kfLive && t % 24 == 0)) rfl
    (24 * p) (by omega) (by unfold kfLive; simp [b2n]; omega)
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', _, htup⟩ :=
    linmemBus_pop_pushed (kfBus_sat hsat (b := kfWinBus) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hmem rfl find_kf (24 * p)
      (by show 24 * p < 1 <<< 8; omega) hact
  rcases List.mem_cons.mp hpm with rfl | hpm
  · change DK.tables.find? (fun t => t.name == "kpin") = some t' at ht'
    rw [find_kpin] at ht'
    obtain rfl : t' = kpinTable := (Option.some.inj ht').symm
    have hr'' : r' < 1024 := hr'
    rw [evalEmitTuple_row, evalEmitTuple_row] at htup
    simp only [term, List.map_cons, List.map_nil] at htup
    obtain ⟨h1, h2⟩ := pair_eq htup
    have hpp : rowZ (d := DK) pub wit kfTable (24 * p) "pp" = p := by
      rw [show rowZ (d := DK) pub wit kfTable (24 * p) "pp" = kv pub wit kfTable (24 * p) "pp" from rfl,
        kf_pp (24 * p) (by omega)]; simp [hlive]
    have hi : rowZ (d := DK) pub wit kpinTable r' "i" = r' := kp_i "kpin" r' hr''
    simp only [evalZ, evalZAdd, evalZMul, c, k, hpp, hi] at h1
    have e1 := ofInt_small h1 (by omega) (by omega) (by omega) (by omega)
    rw [ev_word_a hsat _ hlive w hw, ev_pack (kpin_bit hsat r' hr'')] at h2
    have e2 := ofInt_small h2 (by omega) (natOfBits_lt40 _) (by omega) (natOfBits_lt40 _)
    have hr2 : r' = 64 * p + w := by omega
    have hb := natOfBits_inj (g := fun j => A pub wit (24 * p) (32 * w + j))
      (h := fun j => kb pub wit kpinTable r' (pbCol j)) (by exact_mod_cast e2) j hj
    rw [hr2] at hb
    exact hb
  · obtain ⟨w', _, rfl⟩ := List.mem_map.mp hpm
    exact absurd hpo (by simp [term])

/-- **`kf_wout`.** Round `23` of permutation `p` writes its output words to `kpout`. -/
theorem kf_out (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) (w : Nat) (hw : w < 50) (j : Nat) (hj : j < 32) :
    kb pub wit kpoutTable (64 * p + w) (pbCol j) = kb pub wit kfTable (24 * p + 23) (oCol (32 * w + j)) := by
  have hrl : 64 * p + w < 1024 := by omega
  have hmem : term "pop" "kpout" (c "wl") [c "i", packK] ∈ kfWoutBus.terms := List.mem_cons_self
  have hact := act_of_pre (d := DK) (pub := pub) (wit := wit) (t := kpoutTable) (c := "wl") (T := kpRowsN)
    (f := fun r => b2n (r < kpLive && r % 64 < 50)) rfl (64 * p + w) hrl
    (by unfold kpLive; simp [b2n]; omega)
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', htup⟩ :=
    linmemBus_pop_pushed (kfBus_sat hsat (b := kfWoutBus) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) hmem rfl find_kpout
      (64 * p + w) (by show 64 * p + w < 1 <<< 10; exact hrl) hact
  rcases List.mem_cons.mp hpm with rfl | hpm
  · exact absurd hpo (by simp [term])
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hpm
    have hw'' : w' < 50 := List.mem_range.mp hw'
    change DK.tables.find? (fun t => t.name == "kf") = some t' at ht'
    rw [find_kf] at ht'
    obtain rfl : t' = kfTable := (Option.some.inj ht').symm
    have hr'' : r' < 256 := hr'
    have hl := pre_one (t := kfTable) (c := "lst") (T := kfRowsN) (f := fun t => b2n (t < kfLive && t % 24 == 23))
      rfl r' hr'' (b2n_lt _) hm'
    have hl' : r' < kfLive ∧ r' % 24 = 23 := by
      simp only [b2n] at hl; split at hl <;> simp_all
    rw [evalEmitTuple_row, evalEmitTuple_row] at htup
    simp only [term, List.map_cons, List.map_nil] at htup
    obtain ⟨h1, h2⟩ := pair_eq htup
    have hpp : rowZ (d := DK) pub wit kfTable r' "pp" = (r' / 24 : Nat) := by
      rw [show rowZ (d := DK) pub wit kfTable r' "pp" = kv pub wit kfTable r' "pp" from rfl,
        kf_pp r' hr'']; simp [hl'.1]
    have hi : rowZ (d := DK) pub wit kpoutTable (64 * p + w) "i" = (64 * p + w : Nat) := kp_i "kpout" _ hrl
    simp only [evalZ, evalZAdd, evalZMul, c, k, hpp, hi] at h1
    have e1 := ofInt_small h1 (by omega) (by omega) (by omega) (by have := hl'.1; unfold kfLive at this; omega)
    have hq : r' / 24 = p ∧ w' = w := by unfold kfLive at hl'; omega
    have hrow : r' = 24 * p + 23 := by have := hl'.2; omega
    rw [hq.2, ev_pack (kpout_bit hsat _ hrl), ev_word_o hsat _ hr'' w hw] at h2
    have e2 := ofInt_small h2 (by omega) (natOfBits_lt40 _) (by omega) (natOfBits_lt40 _)
    have hb := natOfBits_inj (g := fun j => kb pub wit kpoutTable (64 * p + w) (pbCol j))
      (h := fun j => kb pub wit kfTable r' (oCol (32 * w + j))) (by exact_mod_cast e2) j hj
    rw [hrow] at hb
    exact hb

/-- **`kf_chain`.** A round other than the first reads the output of the round before it. -/
theorem kf_chain (hsat : Sat DK pub wit) (t : Nat) (ht : t < kfLive) (h0 : t % 24 ≠ 0) (n : Nat) (hn : n < 1600) :
    A pub wit t n = kb pub wit kfTable (t - 1) (oCol n) := by
  have tl : t < 256 := by unfold kfLive at ht; omega
  have hmem : term "pop" "kf" (c "nfst") (c "i" :: (List.range 50).map (wordK aCol)) ∈ kfChainBus.terms :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hact := act_kf (pub := pub) (wit := wit) (c := "nfst") (f := fun t => b2n (t < kfLive && t % 24 != 0)) rfl
    t tl (by simp [b2n, ht, h0])
  obtain ⟨pushT, hpm, hpo, t', ht', r', hr', hm', htup⟩ :=
    linmemBus_pop_pushed (kfBus_sat hsat (b := kfChainBus) List.mem_cons_self) hmem rfl find_kf t
      (by show t < 1 <<< 8; exact tl) hact
  rcases List.mem_cons.mp hpm with rfl | hpm
  · change DK.tables.find? (fun t => t.name == "kf") = some t' at ht'
    rw [find_kf] at ht'
    obtain rfl : t' = kfTable := (Option.some.inj ht').symm
    have hr'' : r' < 256 := hr'
    have hl := pre_one (t := kfTable) (c := "nlst") (T := kfRowsN) (f := fun t => b2n (t < kfLive && t % 24 != 23))
      rfl r' hr'' (b2n_lt _) hm'
    have hl' : r' < kfLive := by simp only [b2n] at hl; split at hl <;> simp_all
    rw [evalEmitTuple_row, evalEmitTuple_row] at htup
    simp only [term] at htup
    have hhead := congrArg (fun l => l[0]?) htup
    simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
    have hi1 : rowZ (d := DK) pub wit kfTable t "i" = t := kf_i t tl
    have hi2 : rowZ (d := DK) pub wit kfTable r' "i" = r' := kf_i r' hr''
    simp only [evalZ, evalZAdd, c, k, hi1, hi2] at hhead
    have e1 := ofInt_small hhead (by omega) (by unfold kfLive at ht; omega) (by omega) (by unfold kfLive at hl'; omega)
    have hw := congrArg (fun l => l[n / 32 + 1]?) htup
    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_range (show n / 32 < 50 by omega), Option.map_some, Option.some.injEq] at hw
    rw [ev_word_a hsat t ht (n / 32) (by omega), ev_word_o hsat r' hr'' (n / 32) (by omega)] at hw
    have e2 := ofInt_small hw (by omega) (natOfBits_lt40 _) (by omega) (natOfBits_lt40 _)
    have hb := natOfBits_inj (by exact_mod_cast e2) (n % 32) (by omega)
    have hn' : 32 * (n / 32) + n % 32 = n := by omega
    have hr2 : r' = t - 1 := by omega
    simp only [hn'] at hb
    rw [hr2] at hb
    exact hb
  · rcases List.mem_cons.mp hpm with rfl | hpm
    · exact absurd hpo (by simp [term])
    · exact absurd hpm List.not_mem_nil

end

/-! ## The permutations -/

section
variable {pub wit : TableAssignment}

/-- The state entering round `r` of permutation `p`. -/
def S (pub wit : TableAssignment) (p r : Nat) : Array UInt64 := ofBits (A pub wit (24 * p + r))

/-- The bits leaving round `23` of permutation `p`. -/
def Out (pub wit : TableAssignment) (p : Nat) (n : Nat) : Bool := kb pub wit kfTable (24 * p + 23) (oCol n)

theorem round_out (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) (r : Nat) (hr : r < 24) :
    keccakRound (S pub wit p r) (keccakRC.getD r 0) = ofBits (fun n => kb pub wit kfTable (24 * p + r) (oCol n)) := by
  rw [S, keccakRound_ofBits]
  apply ofBits_congr
  intro n hn
  rw [kf_round hsat (24 * p + r) (by unfold kfLive; omega) n hn, show (24 * p + r) % 24 = r by omega]

theorem kf_step (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) (r : Nat) (hr : r < 23) :
    S pub wit p (r + 1) = keccakRound (S pub wit p r) (keccakRC.getD r 0) := by
  rw [round_out hsat p hp r (by omega), S]
  apply ofBits_congr
  intro n hn
  rw [kf_chain hsat (24 * p + (r + 1)) (by unfold kfLive; omega) (by omega) n hn,
    show 24 * p + (r + 1) - 1 = 24 * p + r by omega]

theorem keccakRC_toList : keccakRC.toList = (List.range 24).map fun r => keccakRC.getD r 0 := by decide

theorem keccakF_range (a : Array UInt64) :
    keccakF a = (List.range 24).foldl (fun s r => keccakRound s (keccakRC.getD r 0)) a := by
  unfold keccakF
  rw [← Array.foldl_toList, keccakRC_toList, List.foldl_map]

theorem fold_rounds (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) : ∀ m, m ≤ 23 →
    (List.range m).foldl (fun s r => keccakRound s (keccakRC.getD r 0)) (S pub wit p 0) = S pub wit p m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.foldl_append, fold_rounds hsat p hp m (by omega), List.foldl_cons, List.foldl_nil,
      kf_step hsat p hp m (by omega)]

/-- **The permutation.** Keccak-f[1600] of the state entering round `0` is the state leaving
round `23`. -/
theorem kf_perm (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) :
    keccakF (S pub wit p 0) = ofBits (Out pub wit p) := by
  rw [keccakF_range, List.range_succ, List.foldl_append, fold_rounds hsat p hp 23 (Nat.le_refl _),
    List.foldl_cons, List.foldl_nil, round_out hsat p hp 23 (by decide)]
  rfl

theorem kb_eq_of_kv {t t' : EmitTable} {r r' : Nat} {cl cl' : String}
    (h : kv pub wit t r cl = kv pub wit t' r' cl') : kb pub wit t r cl = kb pub wit t' r' cl' := by
  simp only [kb, h]

/-- Round `0` of permutation `p` starts from the `kin` state. -/
theorem kf_kin (hsat : Sat DK pub wit) (p : Nat) (hp : p < 9) : S pub wit p 0 = kinState pub wit p := by
  unfold S kinState
  apply ofBits_congr
  intro n hn
  have h1 := kf_in hsat p hp (n / 32) (by omega) (n % 32) (by omega)
  rw [show 32 * (n / 32) + n % 32 = n by omega] at h1
  rw [Nat.add_zero, h1, kb_eq_of_kv (kpin_link hsat (64 * p + n / 32) (by omega) (n % 32) (by omega)),
    show 32 * (64 * p + n / 32) + n % 32 = 2048 * p + n by omega]
  rfl

theorem zb_ite (b : Bool) : zb b = if b then 1 else 0 := rfl

/-- **The Keccak relation of the old `keccak24` call**, from `Sat` of the Keccak-f tables. -/
theorem keccakPermutationRelation_of_sat (hsat : Sat DK pub wit) : KeccakPermutationRelation pub wit := by
  intro p hp n hn
  have hl := kpout_link hsat (64 * p + n / 32) (by omega) (n % 32) (by omega)
  rw [show 32 * (64 * p + n / 32) + n % 32 = 2048 * p + n by omega] at hl
  have hb := kpout_bit hsat (64 * p + n / 32) (by omega) (n % 32) (by omega)
  have ho := kf_out hsat p hp (n / 32) (by omega) (n % 32) (by omega)
  rw [show 32 * (n / 32) + n % 32 = n by omega] at ho
  rw [← kf_kin hsat p hp, kf_perm hsat p hp, laneBit_ofBits _ n hn]
  show kv pub wit koutTable (2048 * p + n) "bit" = _
  rw [← hl, hb, ho, zb_ite]
  rfl

/-! ## The old descriptor's relation -/

def oldNames : List String := ["m", "h", "kin", "kout", "st", "sp", "sb"]

set_option maxRecDepth 100000 in
theorem gates_old : (mlDsa65Descriptor.polyGates.all fun g => oldNames.contains g.table) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pulls_old :
    (mlDsa65Descriptor.logupPulls.all fun p =>
      oldNames.contains p.source && oldNames.contains p.target && p.extraSources.isEmpty) = true := by
  decide +kernel

theorem names_found : (oldNames.all fun s => (mlDsa65Descriptor.tables.find? (fun t => t.name == s)).isSome) = true := by
  decide +kernel

theorem find_old {s : String} (hs : oldNames.contains s = true) :
    K.tables.find? (fun t => t.name == s) = mlDsa65Descriptor.tables.find? (fun t => t.name == s) := by
  have h := List.all_eq_true.mp names_found s (List.elem_iff.mp hs)
  show (mlDsa65Descriptor.tables ++ [kfTable, kpinTable, kpoutTable]).find? _ = _
  rw [List.find?_append]
  cases hf : mlDsa65Descriptor.tables.find? (fun t => t.name == s) with
  | none => rw [hf] at h; cases h
  | some t => rfl

/-- **`Sat` of the extended descriptor implies `Sat` of the old one**, on the same assignment. -/
theorem sat_base (hsat : Sat K pub wit) : Sat mlDsa65Descriptor pub wit := by
  refine ⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun bb hbb => ?_⟩
  · have h := hsat.1 g (List.mem_append_left _ hg)
    have hs := List.all_eq_true.mp gates_old g hg
    unfold polyGateSat at h ⊢
    rw [find_old hs] at h
    exact h
  · have h := hsat.2.1 p hp
    have hs := List.all_eq_true.mp pulls_old p hp
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    rw [logupPullSat_congr_tables (fun s hs' => by
      simp only [EmitLogUpPull.sources, hs.2, List.mem_singleton] at hs'
      subst hs'; exact find_old hs.1.1) (find_old hs.1.2)] at h
    exact h
  · exact absurd hb List.not_mem_nil
  · exact absurd hbb List.not_mem_nil

end

end Dsig.Emit.MlDsa.KF
