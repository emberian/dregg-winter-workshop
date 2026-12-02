import Dsig.Emit.MlDsa.SoundHint
import Dsig.Tactics.AxiomAudit

/-! # SampleInBall in `mldsa65_verify`

`st` runs the rejection loop of Algorithm 29 over the 264 index candidates of the first two SHAKE256
blocks (rows `0..263`, with done padding rows `264..511`): on row `t`, with `cur` the index being
filled, the byte `B_t` is accepted iff `B_t ≤ cur ≤ 255` (`st_row`), and `cur` advances by one on
acceptance. `sp` row `k` holds the byte `j_k` and sign `s_k` of the `k`-th accepted step, and
`sp_byte` ties `j_k` to the unique accepted `st` row with `cur = 207 + k` (`sp_j`).

The emitted 2-block descriptor connects `st`'s 8 byte-bit columns `b0..b7` to `kout` via the eight
LogUp pulls `st_b0..st_b7` (`st_byte_bit`), and `sp`'s sign column `s` to `kout` via `p_sp_sign`
(`sp_sign_bit`). `sib_fold_from_kout` closes the entire 2-block SampleInBall fold directly from
`Sat DS pub wit` and the `kout` output bits without assuming `st`/`sp` rows match the stream.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

theorem find_st : DS.tables.find? (fun t => t.name == "st") = some stTable := rfl
theorem find_sp : DS.tables.find? (fun t => t.name == "sp") = some spTable := rfl
theorem find_kout : DS.tables.find? (fun t => t.name == "kout") = some koutTable := rfl

theorem stGate_mem {g : EmitPolyGate} (hg : g ∈ stGates) : g ∈ DS.polyGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))

theorem stPull_mem {p : EmitLogUpPull} (hp : p ∈ stPulls) : p ∈ DS.logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))

theorem spPull_mem {p : EmitLogUpPull} (hp : p ∈ spPulls) : p ∈ DS.logupPulls :=
  List.mem_append_left _ (List.mem_append_right _ hp)

theorem spGate_mem {g : EmitPolyGate} (hg : g ∈ spGates) : g ∈ DS.polyGates :=
  List.mem_append_left _ (List.mem_append_right _ hg)

theorem find_st_first : stTable.columns.find? (fun x => x.name == "first") =
    some (.preprocessedValues "first" ((List.range stRowsN).map fun t => b2n (t == 0))) := rfl
theorem find_st_nf : stTable.columns.find? (fun x => x.name == "nf") =
    some (.preprocessedValues "nf" ((List.range stRowsN).map fun t => b2n (1 ≤ t))) := rfl
theorem find_st_last : stTable.columns.find? (fun x => x.name == "last") =
    some (.preprocessedValues "last" ((List.range stRowsN).map fun t => b2n (t == stLive - 1))) := rfl
theorem find_st_i : stTable.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i") := rfl

theorem find_sp_live : spTable.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range 64).map fun i => b2n (i < tau))) := rfl
theorem find_sp_tag : spTable.columns.find? (fun x => x.name == "tag") =
    some (.preprocessedValues "tag" ((List.range 64).map fun i => if i < tau then 256 - tau + i else 0)) :=
  rfl

theorem find_st_ba (b : Nat) (hb : b < 8) : stTable.columns.find? (fun x => x.name == s!"ba{b}") =
    some (.preprocessedValues s!"ba{b}" ((List.range stRowsN).map fun t =>
      if t < stLive then sibOutRow (64 + 8 * t + b) else 0)) := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem find_sp_sa : spTable.columns.find? (fun x => x.name == "sa") =
    some (.preprocessedValues "sa" ((List.range 64).map fun i => if i < tau then sibOutRow i else 0)) := rfl

private theorem find_kout_i_sib : koutTable.columns.find? (fun x => x.name == "i") =
    some (.preprocessedIndex "i") := rfl

/-! ## Packed bits -/

/-- `Σ_j 2^j [e c_j = 1]`. -/
def packNat (e : String → Int) : List String → Nat
  | [] => 0
  | c :: cs => (if e c = 1 then 1 else 0) + 2 * packNat e cs

theorem packFrom_eval (e : String → Int) : ∀ (cs : List String) (s : Nat),
    (∀ c ∈ cs, e c = 0 ∨ e c = 1) → evalZAdd e (packFrom s cs) = ((2 ^ s * packNat e cs : Nat) : Int)
  | [], s, _ => by simp [packFrom, evalZAdd, packNat]
  | c :: cs, s, h => by
    have ih := packFrom_eval e cs (s + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    simp only [packFrom, evalZAdd, evalZ, evalZMul, Int.mul_one, ih, packNat]
    rcases h c (List.mem_cons_self ..) with hc | hc <;> simp [hc, Nat.pow_succ] <;> push_cast <;>
      simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

theorem packL_eval (e : String → Int) (cs : List String) (h : ∀ c ∈ cs, e c = 0 ∨ e c = 1) :
    evalZ e (packL cs) = (packNat e cs : Int) := by
  simp only [packL, evalZ, packFrom_eval e cs 0 h, Nat.pow_zero, Nat.one_mul]

theorem packNat_testBit (e : String → Int) : ∀ (cs : List String) (j : Nat),
    (packNat e cs).testBit j = (decide (j < cs.length) && decide (e (cs.getD j "") = 1))
  | [], j => by simp [packNat, Nat.zero_testBit]
  | c :: cs, j => by
    have ih := packNat_testBit e cs
    have e2 : packNat e (c :: cs) = 2 ^ 1 * packNat e cs + (if e c = 1 then 1 else 0) := by
      simp only [packNat]; omega
    rw [e2, Nat.testBit_two_pow_mul_add _ (by split <;> decide)]
    cases j with
    | zero => by_cases hc : e c = 1 <;> simp [hc]
    | succ j => simp [ih]

theorem eq_of_testBit_lt {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ j, j < n → a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact h j hj
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem packNat_lt (e : String → Int) : ∀ cs : List String, packNat e cs < 2 ^ cs.length
  | [] => by simp [packNat]
  | c :: cs => by
    have := packNat_lt e cs
    simp only [packNat, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem stBytes_getD (j : Nat) (hj : j < 8) : stBytes.getD j "" = s!"b{j}" := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem stBytes_length : stBytes.length = 8 := by decide

/-- The `k`-th step of SampleInBall the prover claims: `c[207 + k] ← c[j]`, `c[j] ← ±1`. -/
def sibApply (c : Poly) (k j : Nat) (sgn : Bool) : Poly :=
  tab fun x => if x = j then (if sgn then q - 1 else 1) else if x = 256 - tau + k then c.getD j 0
    else c.getD x 0

/-- `c` after the first `k` steps of `sp`. -/
def sibSeq (pub wit : TableAssignment) : Nat → Poly
  | 0 => tab fun _ => 0
  | k + 1 => sibApply (sibSeq pub wit k) k (rowZ (d := DS) pub wit spTable k "j").toNat
      (decide (rowZ (d := DS) pub wit spTable k "s" = 1))

section
variable {pub wit : TableAssignment} (hsat : Sat DS pub wit)
include hsat

theorem st_gate {g : EmitPolyGate} (hg : g ∈ stGates) (ht : g.table = "st") (t : Nat) (htl : t < 512) :
    evalZ (rowZ (d := DS) pub wit stTable t) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := stTable) (by rw [ht]; exact find_st) (hsat.1 g (stGate_mem hg)) t htl

theorem st_bit {c : String} (hc : c ∈ stBytes ++ stDl ++ stDd ++ ["le", "dn", "acc"]) (t : Nat)
    (htl : t < 512) : rowZ (d := DS) pub wit stTable t c = 0 ∨ rowZ (d := DS) pub wit stTable t c = 1 :=
  bit_col hsat (n := s!"stb_{c}")
    (stGate_mem (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))) find_st t htl

theorem st_pack {cs : List String} (hcs : ∀ c ∈ cs, c ∈ stBytes ++ stDl ++ stDd ++ ["le", "dn", "acc"])
    (t : Nat) (htl : t < 512) :
    0 ≤ evalZ (rowZ (d := DS) pub wit stTable t) (packL cs) ∧
      evalZ (rowZ (d := DS) pub wit stTable t) (packL cs) < ((2 ^ cs.length : Nat) : Int) :=
  packL_bounds _ cs fun c hc => st_bit hsat (hcs c hc) t htl

/-- The integer facts of row `t` of `st`, given `207 ≤ cur ≤ 256`. -/
theorem st_row (t : Nat) (htl : t < 512)
    (hcur : 207 ≤ rowZ (d := DS) pub wit stTable t "cur" ∧ rowZ (d := DS) pub wit stTable t "cur" ≤ 256) :
    (rowZ (d := DS) pub wit stTable t "acc" = 1 ↔
      (evalZ (rowZ (d := DS) pub wit stTable t) (packL stBytes) ≤ rowZ (d := DS) pub wit stTable t "cur" ∧
        rowZ (d := DS) pub wit stTable t "cur" ≤ 255)) ∧
    (rowZ (d := DS) pub wit stTable t "acc" = 0 ∨ rowZ (d := DS) pub wit stTable t "acc" = 1) ∧
    rowZ (d := DS) pub wit stTable t "nxt" =
      rowZ (d := DS) pub wit stTable t "cur" + rowZ (d := DS) pub wit stTable t "acc" ∧
    rowZ (d := DS) pub wit stTable t "itag" =
      rowZ (d := DS) pub wit stTable t "acc" * rowZ (d := DS) pub wit stTable t "cur" := by
  have pB := st_pack hsat (cs := stBytes) (by decide) t htl
  have pDl := st_pack hsat (cs := stDl) (by decide) t htl
  have pDd := st_pack hsat (cs := stDd) (by decide) t htl
  rw [show stBytes.length = 8 by decide] at pB
  rw [show stDl.length = 9 by decide] at pDl
  rw [show stDd.length = 6 by decide] at pDd
  have bLe := st_bit hsat (c := "le") (by decide) t htl
  have bDn := st_bit hsat (c := "dn") (by decide) t htl
  have bAcc := st_bit hsat (c := "acc") (by decide) t htl
  have gLe := st_gate hsat (g := g_st_le) (by simp [stGates]) rfl t htl
  have gDn := st_gate hsat (g := g_st_dn) (by simp [stGates]) rfl t htl
  have gLive := st_gate hsat (g := g_st_live) (by simp [stGates]) rfl t htl
  have gAcc := st_gate hsat (g := g_st_acc) (by simp [stGates]) rfl t htl
  have gNxt := st_gate hsat (g := g_st_nxt) (by simp [stGates]) rfl t htl
  have gTag := st_gate hsat (g := g_st_tag) (by simp [stGates]) rfl t htl
  simp only [g_st_le, g_st_dn, g_st_live, g_st_acc, g_st_nxt, g_st_tag, gate, c, k, one_minus,
    evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at gLe gDn gLive gAcc gNxt gTag
  have n0 := rowZ_nonneg (d := DS) pub wit stTable t "nxt"
  have n1 := rowZ_lt (d := DS) pub wit stTable t "nxt"
  have i0 := rowZ_nonneg (d := DS) pub wit stTable t "itag"
  have i1 := rowZ_lt (d := DS) pub wit stTable t "itag"
  generalize evalZ (rowZ (d := DS) pub wit stTable t) (packL stBytes) = B at *
  generalize evalZ (rowZ (d := DS) pub wit stTable t) (packL stDl) = DL at *
  generalize evalZ (rowZ (d := DS) pub wit stTable t) (packL stDd) = DD at *
  generalize rowZ (d := DS) pub wit stTable t "cur" = C at *
  generalize rowZ (d := DS) pub wit stTable t "nxt" = N at *
  generalize rowZ (d := DS) pub wit stTable t "itag" = I at *
  generalize rowZ (d := DS) pub wit stTable t "le" = LE at *
  generalize rowZ (d := DS) pub wit stTable t "dn" = DN at *
  generalize rowZ (d := DS) pub wit stTable t "acc" = AC at *
  rcases bLe with rfl | rfl <;> rcases bDn with rfl | rfl <;> rcases bAcc with rfl | rfl <;>
  · try simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.sub_zero, Int.zero_add, Int.add_zero,
      Int.mul_zero, Int.sub_self] at gLe gDn gLive gAcc gNxt gTag
    have e1 := gate_zero gLe (by constructor <;> omega)
    have e2 := gate_zero gDn (by constructor <;> omega)
    have e3 := gate_zero gLive (by constructor <;> omega)
    have e4 := gate_zero gAcc (by constructor <;> omega)
    have e5 := eq_zero_of_emod_eq_zero gNxt (by omega) (by omega)
    have e6 := eq_zero_of_emod_eq_zero gTag (by omega) (by omega)
    omega

theorem st_cur0 : rowZ (d := DS) pub wit stTable 0 "cur" = 207 := by
  have g := st_gate hsat (g := g_st_first) (by simp [stGates]) rfl 0 (by decide)
  simp only [g_st_first, gate, c, k, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at g
  rw [rowZ_pre find_st_first 0 (by decide) (b2n_lt _)] at g
  have := rowZ_nonneg (d := DS) pub wit stTable 0 "cur"
  have := rowZ_lt (d := DS) pub wit stTable 0 "cur"
  have := eq_zero_of_emod_eq_zero (by simpa [b2n, tau] using g) (by omega) (by omega)
  omega

theorem st_chain (t : Nat) (ht : t + 1 < 512) :
    rowZ (d := DS) pub wit stTable (t + 1) "cur" = rowZ (d := DS) pub wit stTable t "nxt" := by
  have h := pull_idx (p := p_st_chain) find_st find_st (shift_lt 9 (by decide))
    (shift_lt 9 (by decide)) (hsat.2.1 _ (stPull_mem (by simp [stPulls]))) find_st_i rfl rfl
    (t + 1) ht (act_of_pre find_st_nf (t + 1) ht (by simp [b2n])) (a := t)
    (by
      simp only [k, c, evalZ]
      rw [rowZ_idx find_st_i (t + 1) (by unfold p61; omega)]
      simp)
    (show t < 512 by omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  exact (rowZ_eq_of_ofInt h).symm

theorem st_bounds : ∀ t, t < 512 →
    207 ≤ rowZ (d := DS) pub wit stTable t "cur" ∧ rowZ (d := DS) pub wit stTable t "cur" ≤ 256
  | 0, _ => by rw [st_cur0 hsat]; decide
  | t + 1, ht => by
    have ih := st_bounds t (by omega)
    obtain ⟨hacc, hb, hn, _⟩ := st_row hsat t (by omega) ih
    rw [st_chain hsat t ht, hn]
    omega

theorem st_done : rowZ (d := DS) pub wit stTable 263 "nxt" = 256 := by
  have g := st_gate hsat (g := g_st_done) (by simp [stGates]) rfl 263 (by decide)
  simp only [g_st_done, gate, c, k, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at g
  rw [rowZ_pre find_st_last 263 (by decide) (b2n_lt _)] at g
  have := rowZ_nonneg (d := DS) pub wit stTable 263 "nxt"
  have := rowZ_lt (d := DS) pub wit stTable 263 "nxt"
  have := eq_zero_of_emod_eq_zero (by simpa [b2n, stLive] using g) (by omega) (by omega)
  omega

/-- `cur` never decreases, and strictly increases past an accepted row. -/
theorem st_mono (t : Nat) : ∀ u, t + u < 512 →
    rowZ (d := DS) pub wit stTable t "cur" + (if u = 0 then 0 else rowZ (d := DS) pub wit stTable t "acc")
      ≤ rowZ (d := DS) pub wit stTable (t + u) "cur"
  | 0, _ => by simp
  | u + 1, h => by
    have ih := st_mono t u (by omega)
    have hb := st_bounds hsat (t + u) (by omega)
    obtain ⟨_, hacc, hn, _⟩ := st_row hsat (t + u) (by omega) hb
    rw [show t + (u + 1) = t + u + 1 by omega, st_chain hsat (t + u) (by omega), hn]
    have hb0 := st_bounds hsat t (by omega)
    obtain ⟨_, hacc0, _, _⟩ := st_row hsat t (by omega) hb0
    by_cases hu : u = 0
    · subst hu; simp at ih ⊢; try omega
    · simp only [hu, ite_false, Nat.add_one_ne_zero] at ih ⊢; omega

/-- Step `k` of `sp` is the byte of an accepted `st` row whose `cur` is `207 + k`. -/
theorem sp_byte_row (k : Nat) (hk : k < tau) :
    ∃ t', t' < 512 ∧ rowZ (d := DS) pub wit stTable t' "acc" = 1 ∧
      rowZ (d := DS) pub wit stTable t' "cur" = 256 - tau + k ∧
      rowZ (d := DS) pub wit spTable k "j" = evalZ (rowZ (d := DS) pub wit stTable t') (packL stBytes) := by
  have hmem :
      ({ name := "sp_byte", source := "sp", target := "st", selector := c "live",
         multiplicity := "mst", sourceTuple := [c "tag", c "j"],
         targetTuple := [c "itag", packL stBytes] } : EmitLogUpPull) ∈ DS.logupPulls :=
    spPull_mem (by simp [spPulls])
  have hkl : k < 64 := by unfold tau at hk; omega
  obtain ⟨t', ht', htup, _⟩ := logupPullSat_sound_row (src := spTable) (tgt := stTable) find_sp find_st
    (shift_lt 6 (by decide)) (hsat.2.1 _ hmem) k hkl
    (act_of_pre find_sp_live k hkl (by simp [b2n, hk]))
  rw [evalEmitTuple_row, evalEmitTuple_row] at htup
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at htup
  obtain ⟨h1, h2⟩ := htup
  rw [rowZ_pre find_sp_tag k hkl (by simp only [hk, ite_true]; unfold tau p61; omega)] at h1
  simp only [hk, ite_true] at h1
  change t' < 512 at ht'
  have hb' := st_bounds hsat t' ht'
  obtain ⟨_, hacc', _, htag'⟩ := st_row hsat t' ht' hb'
  rw [htag'] at h1
  have hp := p61_cast
  have hcur' : rowZ (d := DS) pub wit stTable t' "acc" = 1 ∧
      rowZ (d := DS) pub wit stTable t' "cur" = 256 - tau + k := by
    unfold tau at *
    rw [hp] at h1
    rcases hacc' with ha | ha <;> rw [ha] at h1 ⊢ <;> simp at h1 ⊢ <;> omega
  have pB := st_pack hsat (cs := stBytes) (by decide) t' ht'
  rw [show stBytes.length = 8 by decide] at pB
  have := rowZ_nonneg (d := DS) pub wit spTable k "j"
  have := rowZ_lt (d := DS) pub wit spTable k "j"
  exact ⟨t', ht', hcur'.1, hcur'.2, (eq_of_emod_eq h2 (by omega) (by omega)).symm⟩

theorem sp_j_lt (k : Nat) (hk : k < tau) :
    0 ≤ rowZ (d := DS) pub wit spTable k "j" ∧ rowZ (d := DS) pub wit spTable k "j" < 256 := by
  obtain ⟨t', ht', _, _, hj⟩ := sp_byte_row hsat k hk
  have pB := st_pack hsat (cs := stBytes) (by decide) t' ht'
  rw [show stBytes.length = 8 by decide] at pB
  rw [hj]; exact ⟨pB.1, by simpa using pB.2⟩

/-- **The accepted bytes.** The `k`-th step of `sp` is the byte of the accepted `st` row whose
    `cur` is `207 + k`; there is only one such row. -/
theorem sp_j (t : Nat) (htl : t < 512) (hacc : rowZ (d := DS) pub wit stTable t "acc" = 1)
    (k : Nat) (hk : k < tau) (hcur : rowZ (d := DS) pub wit stTable t "cur" = 256 - tau + k) :
    rowZ (d := DS) pub wit spTable k "j" = evalZ (rowZ (d := DS) pub wit stTable t) (packL stBytes) := by
  obtain ⟨t', ht', hacc', hcur', hj⟩ := sp_byte_row hsat k hk
  have htt : t' = t := by
    rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
    · have := st_mono hsat t (t' - t) (by omega)
      rw [show t + (t' - t) = t' by omega] at this
      simp only [show t' - t ≠ 0 by omega, ite_false] at this
      omega
    · exact heq.symm
    · have := st_mono hsat t' (t - t') (by omega)
      rw [show t' + (t - t') = t by omega] at this
      simp only [show t - t' ≠ 0 by omega, ite_false] at this
      omega
  subst htt
  exact hj

/-- One candidate byte: the FIPS step on the circuit's state is the circuit's next state. -/
theorem sib_step (signs : Nat → Bool) (b : Nat) (t : Nat) (htl : t < 512)
    (hB : evalZ (rowZ (d := DS) pub wit stTable t) (packL stBytes) = (b : Int))
    (hS : ∀ k, k < tau → (rowZ (d := DS) pub wit spTable k "s" = 1 ↔ signs k = true)) :
    sibStep signs ⟨(rowZ (d := DS) pub wit stTable t "cur").toNat,
        sibSeq pub wit ((rowZ (d := DS) pub wit stTable t "cur").toNat - (256 - tau))⟩ b =
      ⟨(rowZ (d := DS) pub wit stTable t "nxt").toNat,
        sibSeq pub wit ((rowZ (d := DS) pub wit stTable t "nxt").toNat - (256 - tau))⟩ := by
  have hb := st_bounds hsat t htl
  obtain ⟨hacc, hab, hn, _⟩ := st_row hsat t htl hb
  rw [hn]
  rcases hab with h0 | h1
  · rw [h0, Int.add_zero]
    have hrej : ¬ ((rowZ (d := DS) pub wit stTable t "cur").toNat ≤ 255 ∧
        b ≤ (rowZ (d := DS) pub wit stTable t "cur").toNat) := by
      intro ⟨h1, h2⟩
      have := hacc.mpr ⟨by omega, by omega⟩
      omega
    simp only [sibStep, hrej, ite_false]
  · rw [h1]
    obtain ⟨hle, hcur⟩ := hacc.mp h1
    have hacc' : (rowZ (d := DS) pub wit stTable t "cur").toNat ≤ 255 ∧
        b ≤ (rowZ (d := DS) pub wit stTable t "cur").toNat := ⟨by omega, by omega⟩
    simp only [sibStep, hacc', and_self, ite_true]
    generalize hk : (rowZ (d := DS) pub wit stTable t "cur").toNat - (256 - tau) = k
    have hkt : k < tau := by unfold tau at *; omega
    have hcurk : (rowZ (d := DS) pub wit stTable t "cur") = ((256 - tau + k : Nat) : Int) := by
      unfold tau at *; omega
    have hj := sp_j hsat t htl h1 k hkt (by rw [hcurk]; push_cast; rfl)
    rw [hB] at hj
    have e1 : (rowZ (d := DS) pub wit stTable t "cur" + 1).toNat = (rowZ (d := DS) pub wit stTable t "cur").toNat + 1 := by
      omega
    have e2 : (rowZ (d := DS) pub wit stTable t "cur").toNat + 1 - (256 - tau) = k + 1 := by
      unfold tau at *; omega
    rw [e1, e2]
    simp only [sibSeq, sibApply]
    have hjk : (rowZ (d := DS) pub wit spTable k "j").toNat = b := by omega
    have hsk : decide (rowZ (d := DS) pub wit spTable k "s" = 1) =
        signs ((rowZ (d := DS) pub wit stTable t "cur").toNat + tau - 256) := by
      have : (rowZ (d := DS) pub wit stTable t "cur").toNat + tau - 256 = k := by unfold tau at *; omega
      rw [this]
      by_cases hs : signs k = true
      · simp [(hS k hkt).mpr hs, hs]
      · have : ¬ rowZ (d := DS) pub wit spTable k "s" = 1 := fun h => hs ((hS k hkt).mp h)
        simp [this, hs]
    rw [hjk, hsk, show 256 - tau + k = (rowZ (d := DS) pub wit stTable t "cur").toNat by
      unfold tau at *; omega]

/-- **SampleInBall.** With `bytes` the 264 candidate bytes the first 264 `st` rows hold and `signs`
    the sign bits `sp` holds, the FIPS loop accepts exactly the steps of `sp`. -/
theorem sib_fold (bytes : List UInt8) (hlen : bytes.length = 264) (signs : Nat → Bool)
    (hB : ∀ t, t < 264 →
      evalZ (rowZ (d := DS) pub wit stTable t) (packL stBytes) = ((bytes.getD t 0).toNat : Int))
    (hS : ∀ k, k < tau → (rowZ (d := DS) pub wit spTable k "s" = 1 ↔ signs k = true)) :
    bytes.foldl (fun st b => sibStep signs st b.toNat) ⟨256 - tau, tab fun _ => 0⟩ =
      ⟨256, sibSeq pub wit tau⟩ := by
  have key : ∀ t, t < 264 →
      (bytes.take (t + 1)).foldl (fun st b => sibStep signs st b.toNat) ⟨256 - tau, tab fun _ => 0⟩ =
        ⟨(rowZ (d := DS) pub wit stTable t "nxt").toNat,
          sibSeq pub wit ((rowZ (d := DS) pub wit stTable t "nxt").toNat - (256 - tau))⟩ := by
    intro t
    induction t with
    | zero =>
      intro h0
      have hc := st_cur0 hsat
      have hs := sib_step hsat signs _ 0 (by omega) (hB 0 h0) hS
      rw [hc] at hs
      rw [← hs]
      cases bytes with
      | nil => simp at hlen
      | cons b rest => simp [List.getD, tau, sibSeq]
    | succ t ih =>
      intro ht
      have hs := sib_step hsat signs _ (t + 1) (by omega) (hB (t + 1) ht) hS
      rw [st_chain hsat t (by omega)] at hs
      rw [← hs, List.take_add_one, List.foldl_append, ih (by omega)]
      have hget : bytes[t + 1]? = some (bytes.getD (t + 1) 0) := by
        simp [List.getD, List.getElem?_eq_getElem (show t + 1 < bytes.length by omega)]
      rw [hget]
      simp
  have h263 := key 263 (by decide)
  rw [List.take_of_length_le (by omega), st_done hsat] at h263
  rw [h263]
  rfl

/-! ## Closing `SampleInBall` directly from the emitted `st_b0..7` and `p_sp_sign` pulls -/

/-- Bit `b` of candidate byte `t` of `st` equals output bit `sibOutRow (64 + 8 t + b)` of `kout`,
    enforced by the emitted LogUp pull `st_b{b}`. -/
theorem st_byte_bit (t : Nat) (ht : t < stLive) (b : Nat) (hb : b < 8) :
    rowZ (d := DS) pub wit stTable t s!"b{b}" =
      rowZ (d := DS) pub wit koutTable (sibOutRow (64 + 8 * t + b)) "bit" := by
  have ht512 : t < 512 := by unfold stLive at ht; omega
  have hmem :
      ({ name := s!"st_b{b}", source := "st", target := "kout", selector := .const 1,
         multiplicity := s!"mb{b}", sourceTuple := [c s!"ba{b}", c s!"b{b}"],
         targetTuple := [c "i", c "bit"] } : EmitLogUpPull) ∈ DS.logupPulls :=
    stPull_mem (List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩))
  have h := pull_idx (src := stTable) (tgt := koutTable) find_st find_kout (shift_lt 9 (by decide))
    (shift_lt 15 (by decide)) (hsat.2.1 _ hmem) find_kout_i_sib rfl rfl t ht512 rfl
    (a := sibOutRow (64 + 8 * t + b))
    (by
      show rowZ (d := DS) pub wit stTable t s!"ba{b}" = _
      rw [rowZ_pre (find_st_ba b hb) t ht512 (by
        simp only [ht, ite_true]; unfold sibOutRow stLive p61 at *; split <;> omega)]
      simp [ht])
    (by unfold sibOutRow stLive at *; show _ < 32768; split <;> omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  exact (rowZ_eq_of_ofInt h).symm

/-- The sign bit of step `k` equals output bit `sibOutRow k` of `kout` (block 0 of permutation 7),
    enforced by the emitted LogUp pull `p_sp_sign`. -/
theorem sp_sign_bit (k : Nat) (hk : k < tau) :
    rowZ (d := DS) pub wit spTable k "s" = rowZ (d := DS) pub wit koutTable (sibOutRow k) "bit" := by
  have hkl : k < 64 := by unfold tau at hk; omega
  have h := pull_idx (p := p_sp_sign) find_sp find_kout (shift_lt 6 (by decide)) (shift_lt 15 (by decide))
    (hsat.2.1 _ (spPull_mem (by simp [spPulls]))) find_kout_i_sib rfl rfl k hkl
    (act_of_pre find_sp_live k hkl (by simp [b2n, hk])) (a := sibOutRow k)
    (by
      show rowZ (d := DS) pub wit spTable k "sa" = _
      rw [rowZ_pre find_sp_sa k hkl (by simp only [hk, ite_true]; unfold sibOutRow tau p61 at *; split <;> omega)]
      simp [hk])
    (by unfold sibOutRow tau at *; show _ < 32768; split <;> omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  exact (rowZ_eq_of_ofInt h).symm

/-- Candidate byte `t` of `st` equals byte `8 + t` of the 2-block SHAKE256 stream `s`, derived
    directly from the `st_b0..7` pulls and `kout`. -/
theorem st_byte_val (s : List UInt8)
    (hbit : ∀ k b, k < 272 → b < 8 → ((s.getD k 0).toNat.testBit b) =
      decide (rowZ (d := DS) pub wit koutTable (sibOutRow (8 * k + b)) "bit" = 1))
    (t : Nat) (ht : t < 264) :
    evalZ (rowZ (d := DS) pub wit stTable t) (packL stBytes) = (((s.drop 8).getD t 0).toNat : Int) := by
  have hbits : ∀ c ∈ stBytes, rowZ (d := DS) pub wit stTable t c = 0 ∨
      rowZ (d := DS) pub wit stTable t c = 1 := fun c hc =>
    st_bit hsat (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))) t (by omega)
  rw [packL_eval _ _ hbits]
  have hd : (s.drop 8).getD t 0 = s.getD (8 + t) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hd]
  have hpl := packNat_lt (rowZ (d := DS) pub wit stTable t) stBytes
  rw [stBytes_length] at hpl
  have heq : packNat (rowZ (d := DS) pub wit stTable t) stBytes = (s.getD (8 + t) 0).toNat := by
    apply eq_of_testBit_lt (n := 8) hpl (UInt8.toNat_lt _)
    intro j hj
    rw [packNat_testBit, hbit (8 + t) j (by omega) hj, stBytes_length, stBytes_getD j hj,
      st_byte_bit hsat t ht j hj]
    have : sibOutRow (64 + 8 * t + j) = sibOutRow (8 * (8 + t) + j) := congrArg sibOutRow (by omega)
    rw [this]
    simp [hj]
  rw [heq]

/-- The sign of step `k` equals bit `k` of the 2-block SHAKE256 stream `s`, derived directly from
    the `p_sp_sign` pull and `kout`. -/
theorem sp_sign_val (s : List UInt8)
    (hbit : ∀ k b, k < 272 → b < 8 → ((s.getD k 0).toNat.testBit b) =
      decide (rowZ (d := DS) pub wit koutTable (sibOutRow (8 * k + b)) "bit" = 1))
    (k : Nat) (hk : k < tau) : (rowZ (d := DS) pub wit spTable k "s" = 1 ↔ byteBit s k = true) := by
  rw [sp_sign_bit hsat k hk]
  have hk8 : k / 8 < 272 := by unfold tau at hk; omega
  have h := hbit (k / 8) (k % 8) hk8 (Nat.mod_lt _ (by decide))
  rw [show sibOutRow (8 * (k / 8) + k % 8) = sibOutRow k by exact congrArg sibOutRow (by omega)] at h
  unfold byteBit
  rw [show ((s.getD (k / 8) 0).toNat >>> (k % 8) % 2 == 1) = (s.getD (k / 8) 0).toNat.testBit (k % 8) by
    simp only [Nat.testBit, Nat.one_and_eq_mod_two]
    generalize (s.getD (k / 8) 0).toNat >>> (k % 8) = v
    rcases Nat.mod_two_eq_zero_or_one v with h2 | h2 <;> simp [h2], h]
  simp

/-- **Closed 2-block `SampleInBall` fold from `kout`.** Applies the actual emitted `st_b0..7` and
    `p_sp_sign` LogUp pulls of the 2-block ML-DSA-65 descriptor to discharge `hB` and `hS` directly
    from `Sat DS pub wit` and the 272-byte `kout` bit stream. -/
theorem sib_fold_from_kout (s : List UInt8) (hlen : s.length = 272)
    (hbit : ∀ k b, k < 272 → b < 8 → ((s.getD k 0).toNat.testBit b) =
      decide (rowZ (d := DS) pub wit koutTable (sibOutRow (8 * k + b)) "bit" = 1)) :
    (s.drop 8).foldl (fun st b => sibStep (byteBit s) st b.toNat) ⟨256 - tau, tab fun _ => 0⟩ =
      ⟨256, sibSeq pub wit tau⟩ := by
  have hd : (s.drop 8).length = 264 := by rw [List.length_drop, hlen]
  exact sib_fold hsat (s.drop 8) hd (byteBit s) (st_byte_val hsat s hbit) (sp_sign_val hsat s hbit)

end

/-- Concrete falsifier: flipping sign bit `0` (byte 0, bit 0) of a 2-block SHAKE256 stream flips
    coefficient `0` of the first accepted `SampleInBall` step from `1` to `q - 1`, so omitting the
    `p_sp_sign` pull lets a prover forge the challenge polynomial. -/
theorem sib_omitted_sign_pull_changes_challenge :
    let s0 : List UInt8 := List.replicate 272 0
    let s1 : List UInt8 := (1 : UInt8) :: List.replicate 271 0
    let r0 := sibStep (byteBit s0) ⟨256 - tau, tab fun _ => 0⟩ 0
    let r1 := sibStep (byteBit s1) ⟨256 - tau, tab fun _ => 0⟩ 0
    r0.1 = 256 - tau + 1 ∧ r1.1 = 256 - tau + 1 ∧ r0.2.getD 0 0 = 1 ∧ r1.2.getD 0 0 = q - 1 := by
  have hb0 : byteBit (List.replicate 272 (0 : UInt8)) 0 = false := rfl
  have hb1 : byteBit ((1 : UInt8) :: List.replicate 271 0) 0 = true := rfl
  have hcond : (256 - 49 ≤ 255 ∧ 0 ≤ 256 - 49) = True := eq_true (by decide)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [sibStep, tau, hb0, hcond, ite_true, tab_getD _ (by decide : 0 < 256)]; decide
  · simp only [sibStep, tau, hb1, hcond, ite_true, tab_getD _ (by decide : 0 < 256)]

/--
info: [IACR-AUDIT PASS] Dsig.Emit.MlDsa.st_byte_bit | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sp_sign_bit | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.st_byte_val | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Emit.MlDsa.sibOutRow, Dsig.Ir.IntReflect.rowZ, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sp_sign_val | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Emit.MlDsa.sibOutRow, Dsig.Ir.IntReflect.rowZ, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sib_fold_from_kout | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Emit.MlDsa.sibOutRow, Dsig.Ir.IntReflect.rowZ, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sib_omitted_sign_pull_changes_challenge | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  st_byte_bit,
  sp_sign_bit,
  st_byte_val,
  sp_sign_val,
  sib_fold_from_kout,
  sib_omitted_sign_pull_changes_challenge
]

end Dsig.Emit.MlDsa
