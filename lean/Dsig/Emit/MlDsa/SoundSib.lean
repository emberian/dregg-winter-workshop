import Dsig.Emit.MlDsa.SoundHint

/-! # SampleInBall in `mldsa65_verify`

`st` runs the rejection loop of Algorithm 29 over the 264 index candidates of the first two SHAKE256
blocks (rows `0..263`, with done padding rows `264..511`): on row `t`, with `cur` the index being
filled, the byte `B_t` is accepted iff `B_t ≤ cur ≤ 255` (`st_row`), and `cur` advances by one on
acceptance. `sp` row `k` holds the byte `j_k` and sign `s_k` of the `k`-th accepted step, and
`sp_byte` ties `j_k` to the unique accepted `st` row with `cur = 207 + k` (`sp_j`). `sib_fold`: the
FIPS fold over the stream is `⟨256, sibSeq 49⟩`, where `sibSeq` applies the steps `(j_k, s_k)` of
`sp`.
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
      rw [← hs, List.take_succ, List.foldl_append, ih (by omega)]
      have hget : bytes[t + 1]? = some (bytes.getD (t + 1) 0) := by
        simp [List.getD, List.getElem?_eq_getElem (show t + 1 < bytes.length by omega)]
      rw [hget]
      simp
  have h263 := key 263 (by decide)
  rw [List.take_of_length_le (by omega), st_done hsat] at h263
  rw [h263]
  rfl

end

end Dsig.Emit.MlDsa
