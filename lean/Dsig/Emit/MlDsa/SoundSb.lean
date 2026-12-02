import Dsig.Emit.MlDsa.SoundSib

/-! # The challenge polynomial `c` in `mldsa65_verify`

`sb` row `256 k + x` holds, as one-hot bits `(pl, mi)` for the values `1` and `q - 1`, coefficient
`x` of `c` before (`plp, mip`) and after (`pl, mi`) step `k` of `sp` (`sb_block`); block `48`
holds `sibSeq 49` (`sb_last`). These are facts about the shared tables `DS`. In
`mlDsa65Descriptor`, block `48` is copied into the rows `cplAddr x`, `cmiAddr x` of `m` that the
NTT of `c` starts from, so the layer-0 row `x` of operand `5` is coefficient `x` of `sibSeq 49`
mod `q` (`c_rows`).
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

theorem find_sb : DS.tables.find? (fun t => t.name == "sb") = some sbTable := rfl

theorem sbGate_mem {g : EmitPolyGate} (hg : g ∈ sbGates) : g ∈ DS.polyGates :=
  List.mem_append_right _ hg

theorem sbPull_mem {p : EmitLogUpPull} (hp : p ∈ sbPulls.take 2) : p ∈ DS.logupPulls :=
  List.mem_append_right _ hp

theorem find_sb_i : sbTable.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i") := rfl
theorem find_sp_i : spTable.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i") := rfl

theorem find_sb_live : sbTable.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range sbRowsN).map fun r => b2n (r < sbLive))) := rfl
theorem find_sb_dsel : sbTable.columns.find? (fun x => x.name == "dsel") =
    some (.preprocessedValues "dsel" ((List.range sbRowsN).map fun r =>
      b2n (r < sbLive && r % 256 == 256 - tau + r / 256))) := rfl
theorem find_sb_xc : sbTable.columns.find? (fun x => x.name == "xc") =
    some (.preprocessedValues "xc" ((List.range sbRowsN).map fun r => r % 256)) := rfl
theorem find_sb_blk : sbTable.columns.find? (fun x => x.name == "blk") =
    some (.preprocessedValues "blk" ((List.range sbRowsN).map fun r =>
      if r < sbLive then r / 256 else 0)) := rfl
theorem find_sb_nfb : sbTable.columns.find? (fun x => x.name == "nfb") =
    some (.preprocessedValues "nfb" ((List.range sbRowsN).map fun r =>
      b2n (256 ≤ r && r < sbLive))) := rfl
theorem find_sb_fb : sbTable.columns.find? (fun x => x.name == "fb") =
    some (.preprocessedValues "fb" ((List.range sbRowsN).map fun r => b2n (r < 256))) := rfl
theorem find_sb_lastb : sbTable.columns.find? (fun x => x.name == "lastb") =
    some (.preprocessedValues "lastb" ((List.range sbRowsN).map fun r =>
      b2n (sbLive - 256 ≤ r && r < sbLive))) := rfl
theorem find_sb_pa : sbTable.columns.find? (fun x => x.name == "pa") =
    some (.preprocessedValues "pa" ((List.range sbRowsN).map fun r =>
      if 256 ≤ r && r < sbLive then r - 256 else 0)) := rfl
theorem find_sb_mpa : sbTable.columns.find? (fun x => x.name == "mpa") =
    some (.preprocessedValues "mpa" ((List.range sbRowsN).map fun r => cplAddr (r % 256))) := rfl
theorem find_sb_mma : sbTable.columns.find? (fun x => x.name == "mma") =
    some (.preprocessedValues "mma" ((List.range sbRowsN).map fun r => cmiAddr (r % 256))) := rfl
theorem find_sp_base : spTable.columns.find? (fun x => x.name == "base") =
    some (.preprocessedValues "base" ((List.range 64).map fun i => if i < tau then 256 * i else 0)) := rfl

/-- The one-hot encoding of a coefficient in `{0, 1, q - 1}`. -/
def encP (v : Nat) : Int := if v = 1 then 1 else 0
def encM (v : Nat) : Int := if v = q - 1 then 1 else 0

theorem sibApply_vals (c : Poly) (hc : ∀ x, c.getD x 0 = 0 ∨ c.getD x 0 = 1 ∨ c.getD x 0 = q - 1)
    (k j : Nat) (sg : Bool) (x : Nat) :
    (sibApply c k j sg).getD x 0 = 0 ∨ (sibApply c k j sg).getD x 0 = 1 ∨
      (sibApply c k j sg).getD x 0 = q - 1 := by
  by_cases hx : x < 256
  · unfold sibApply
    rw [tab_getD _ hx]
    split
    · split <;> simp
    · split
      · exact hc j
      · exact hc x
  · left
    simp [sibApply, tab, Array.getD, hx]

theorem sibSeq_vals (pub wit : TableAssignment) : ∀ k x, (sibSeq pub wit k).getD x 0 = 0 ∨
    (sibSeq pub wit k).getD x 0 = 1 ∨ (sibSeq pub wit k).getD x 0 = q - 1
  | 0, x => by
    by_cases hx : x < 256
    · left; simp only [sibSeq]; rw [tab_getD _ hx]
    · left; simp [sibSeq, tab, Array.getD, hx]
  | k + 1, x => sibApply_vals _ (sibSeq_vals pub wit k) _ _ _ x

theorem encP_bit (v : Nat) : encP v = 0 ∨ encP v = 1 := by unfold encP; split <;> simp
theorem encM_bit (v : Nat) : encM v = 0 ∨ encM v = 1 := by unfold encM; split <;> simp

theorem enc_val (v : Nat) (h : v = 0 ∨ v = 1 ∨ v = q - 1) :
    ((v : Int) % (q : Int)) = (encP v + ((q : Int) - 1) * encM v) % (q : Int) := by
  unfold encP encM
  rcases h with rfl | rfl | rfl <;> simp [q]

section
variable {pub wit : TableAssignment} (hsat : Sat DS pub wit)
include hsat

theorem sb_bit {c : String} (hc : c ∈ ["pl", "mi", "plp", "mip", "e", "s"]) (r : Nat) (hr : r < 16384) :
    rowZ (d := DS) pub wit sbTable r c = 0 ∨ rowZ (d := DS) pub wit sbTable r c = 1 :=
  bit_col hsat (n := s!"sbb_{c}") (sbGate_mem (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    find_sb r hr

theorem sb_gate {g : EmitPolyGate} (hg : g ∈ sbGates) (ht : g.table = "sb") (r : Nat) (hr : r < 16384) :
    evalZ (rowZ (d := DS) pub wit sbTable r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := sbTable) (by rw [ht]; exact find_sb) (hsat.1 g (sbGate_mem hg)) r hr

theorem sb_step_row (r : Nat) (hr : r < sbLive) :
    rowZ (d := DS) pub wit sbTable r "j" = rowZ (d := DS) pub wit spTable (r / 256) "j" ∧ rowZ (d := DS) pub wit sbTable r "s" = rowZ (d := DS) pub wit spTable (r / 256) "s" ∧
      rowZ (d := DS) pub wit sbTable r "rvp" = rowZ (d := DS) pub wit spTable (r / 256) "rvp" ∧ rowZ (d := DS) pub wit sbTable r "rvm" = rowZ (d := DS) pub wit spTable (r / 256) "rvm" := by
  have hrl : r < 16384 := by unfold sbLive tau at hr; omega
  have h := pull_idx (p := p_sb_step) find_sb find_sp (shift_lt 14 (by decide)) (shift_lt 6 (by decide))
    (hsat.2.1 _ (sbPull_mem (by simp [sbPulls]))) find_sp_i rfl rfl r hrl
    (act_of_pre find_sb_live r hrl (by simp [b2n, hr])) (a := r / 256)
    (by
      show rowZ (d := DS) pub wit sbTable r "blk" = _
      rw [rowZ_pre find_sb_blk r hrl (by simp only [hr, ite_true]; unfold p61; omega)]
      simp [hr])
    (show r / 256 < 64 by unfold sbLive tau at hr; omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(rowZ_eq_of_ofInt h1).symm, (rowZ_eq_of_ofInt h2).symm, (rowZ_eq_of_ofInt h3).symm,
    (rowZ_eq_of_ofInt h4).symm⟩

theorem sp_read_row (k : Nat) (hk : k < tau) :
    rowZ (d := DS) pub wit spTable k "rvp" = rowZ (d := DS) pub wit sbTable (256 * k + (rowZ (d := DS) pub wit spTable k "j").toNat) "plp" ∧
      rowZ (d := DS) pub wit spTable k "rvm" = rowZ (d := DS) pub wit sbTable (256 * k + (rowZ (d := DS) pub wit spTable k "j").toNat) "mip" := by
  have hkl : k < 64 := by unfold tau at hk; omega
  have hj := sp_j_lt hsat k hk
  have h := pull_idx (p := p_sp_read) find_sp find_sb (shift_lt 6 (by decide)) (shift_lt 14 (by decide))
    (hsat.2.1 _ (spPull_mem (by simp [spPulls]))) find_sb_i rfl rfl k hkl
    (act_of_pre find_sp_live k hkl (by simp [b2n, hk])) (a := 256 * k + (rowZ (d := DS) pub wit spTable k "j").toNat)
    (by
      have hbase : rowZ (d := DS) pub wit spTable k "base" = ((256 * k : Nat) : Int) := by
        rw [rowZ_pre find_sp_base k hkl (by simp only [hk, ite_true]; unfold p61; omega)]
        simp only [hk, ite_true]
      simp only [c, evalZ, evalZAdd, hbase, Int.add_zero]
      omega)
    (show 256 * k + (rowZ (d := DS) pub wit spTable k "j").toNat < 16384 by unfold tau at hk; omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨(rowZ_eq_of_ofInt h1).symm, (rowZ_eq_of_ofInt h2).symm⟩

theorem sb_prev_row (r : Nat) (hr1 : 256 ≤ r) (hr : r < sbLive) :
    rowZ (d := DS) pub wit sbTable r "plp" = rowZ (d := DS) pub wit sbTable (r - 256) "pl" ∧ rowZ (d := DS) pub wit sbTable r "mip" = rowZ (d := DS) pub wit sbTable (r - 256) "mi" := by
  have hrl : r < 16384 := by unfold sbLive tau at hr; omega
  have h := pull_idx (p := p_sb_prev) find_sb find_sb (shift_lt 14 (by decide)) (shift_lt 14 (by decide))
    (hsat.2.1 _ (sbPull_mem (by simp [sbPulls]))) find_sb_i rfl rfl r hrl
    (act_of_pre find_sb_nfb r hrl (by simp [b2n, hr, hr1])) (a := r - 256)
    (by
      have hpa : rowZ (d := DS) pub wit sbTable r "pa" = ((r - 256 : Nat) : Int) := by
        have hv : (if 256 ≤ r && r < sbLive then r - 256 else 0) = r - 256 := by simp [hr, hr1]
        rw [rowZ_pre find_sb_pa r hrl (by rw [hv]; unfold p61; omega), hv]
      exact hpa)
    (show r - 256 < 16384 by omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨(rowZ_eq_of_ofInt h1).symm, (rowZ_eq_of_ofInt h2).symm⟩

theorem sb_init (x : Nat) (hx : x < 256) : rowZ (d := DS) pub wit sbTable x "plp" = 0 ∧ rowZ (d := DS) pub wit sbTable x "mip" = 0 := by
  have g1 := sb_gate hsat (g := g_sb_init_pl) (by simp [sbGates]) rfl x (by omega)
  have g2 := sb_gate hsat (g := g_sb_init_mi) (by simp [sbGates]) rfl x (by omega)
  simp only [g_sb_init_pl, g_sb_init_mi, gate, c, evalZ, evalZMul, Int.mul_one] at g1 g2
  rw [rowZ_pre find_sb_fb x (by unfold sbRowsN; omega) (b2n_lt _)] at g1 g2
  simp only [b2n, hx, decide_true, ite_true, Int.ofNat_one, Int.one_mul] at g1 g2
  have := rowZ_nonneg (d := DS) pub wit sbTable x "plp"
  have := rowZ_lt (d := DS) pub wit sbTable x "plp"
  have := rowZ_nonneg (d := DS) pub wit sbTable x "mip"
  have := rowZ_lt (d := DS) pub wit sbTable x "mip"
  exact ⟨eq_zero_of_emod_eq_zero g1 (by omega) (by omega),
    eq_zero_of_emod_eq_zero g2 (by omega) (by omega)⟩

/-- One row of block `k`: the gates are steps 10 and 11 of Algorithm 29 at position `x`. -/
theorem sb_row (k x : Nat) (hk : k < tau) (hx : x < 256)
    (hprev : ∀ y, y < 256 → rowZ (d := DS) pub wit sbTable (256 * k + y) "plp" = encP ((sibSeq pub wit k).getD y 0) ∧
      rowZ (d := DS) pub wit sbTable (256 * k + y) "mip" = encM ((sibSeq pub wit k).getD y 0)) :
    rowZ (d := DS) pub wit sbTable (256 * k + x) "pl" = encP ((sibSeq pub wit (k + 1)).getD x 0) ∧
      rowZ (d := DS) pub wit sbTable (256 * k + x) "mi" = encM ((sibSeq pub wit (k + 1)).getD x 0) := by
  have hr : 256 * k + x < sbLive := by unfold sbLive tau at *; omega
  have hrl : 256 * k + x < 16384 := by unfold sbLive tau at *; omega
  have hdiv : (256 * k + x) / 256 = k := by omega
  have hmod : (256 * k + x) % 256 = x := by omega
  obtain ⟨sj, ss, srp, srm⟩ := sb_step_row hsat (256 * k + x) hr
  rw [hdiv] at sj ss srp srm
  obtain ⟨rp, rm⟩ := sp_read_row hsat k hk
  have hjl := sp_j_lt hsat k hk
  obtain ⟨hpj, hmj⟩ := hprev (rowZ (d := DS) pub wit spTable k "j").toNat (by omega)
  obtain ⟨hpx, hmx⟩ := hprev x hx
  have gEq := sb_gate hsat (g := g_sb_eq) (by simp [sbGates]) rfl _ hrl
  have gNe := sb_gate hsat (g := g_sb_ne) (by simp [sbGates]) rfl _ hrl
  have gPl := sb_gate hsat (g := g_sb_pl) (by simp [sbGates]) rfl _ hrl
  have gMi := sb_gate hsat (g := g_sb_mi) (by simp [sbGates]) rfl _ hrl
  simp only [g_sb_eq, g_sb_ne, g_sb_pl, g_sb_mi, sbNext, gate, live, c, Dsig.Emit.MlDsa.k, one_minus, evalZ, evalZAdd,
    evalZMul, Int.mul_one, Int.add_zero] at gEq gNe gPl gMi
  have hlive : rowZ (d := DS) pub wit sbTable (256 * k + x) "live" = 1 := by
    rw [rowZ_pre find_sb_live _ (by unfold sbRowsN; omega) (b2n_lt _)]; simp [b2n, hr]
  have hxc : rowZ (d := DS) pub wit sbTable (256 * k + x) "xc" = x := by
    rw [rowZ_pre find_sb_xc _ (by unfold sbRowsN; omega) (by unfold p61; omega), hmod]
  have hds : rowZ (d := DS) pub wit sbTable (256 * k + x) "dsel" = if x = 256 - tau + k then 1 else 0 := by
    rw [rowZ_pre find_sb_dsel _ (by unfold sbRowsN; omega) (b2n_lt _)]
    simp only [b2n, hr, decide_true, Bool.true_and, hmod, hdiv, beq_iff_eq]
    split <;> simp_all
  simp only [hlive, hxc, hds, Int.one_mul] at gEq gNe gPl gMi
  rw [sj] at gEq gNe
  rw [ss, srp] at gPl
  rw [ss, srm] at gMi
  rw [rp, hpj] at gPl
  rw [rm, hmj] at gMi
  rw [hpx] at gPl
  rw [hmx] at gMi
  have be := sb_bit hsat (c := "e") (by decide) _ hrl
  have bs := sb_bit hsat (c := "s") (by decide) _ hrl
  rw [ss] at bs
  have hnext : (sibSeq pub wit (k + 1)).getD x 0 =
      if x = (rowZ (d := DS) pub wit spTable k "j").toNat then
        (if rowZ (d := DS) pub wit spTable k "s" = 1 then q - 1 else 1)
      else if x = 256 - tau + k then (sibSeq pub wit k).getD (rowZ (d := DS) pub wit spTable k "j").toNat 0
      else (sibSeq pub wit k).getD x 0 := by
    simp only [sibSeq, sibApply]; rw [tab_getD _ hx]; simp
  rw [hnext]
  have bpl := sb_bit hsat (c := "pl") (by decide) _ hrl
  have bmi := sb_bit hsat (c := "mi") (by decide) _ hrl
  have hjl' := hjl
  have hp := p61_cast
  generalize hJ : rowZ (d := DS) pub wit spTable k "j" = J at *
  generalize rowZ (d := DS) pub wit spTable k "s" = S at *
  have ePJ := encP_bit ((sibSeq pub wit k).getD J.toNat 0)
  have eMJ := encM_bit ((sibSeq pub wit k).getD J.toNat 0)
  have ePX := encP_bit ((sibSeq pub wit k).getD x 0)
  have eMX := encM_bit ((sibSeq pub wit k).getD x 0)
  generalize rowZ (d := DS) pub wit sbTable (256 * k + x) "e" = E at *
  generalize rowZ (d := DS) pub wit sbTable (256 * k + x) "pl" = PL at *
  generalize rowZ (d := DS) pub wit sbTable (256 * k + x) "mi" = MI at *
  generalize rowZ (d := DS) pub wit sbTable (256 * k + x) "inv" = INV at *
  have hE : (E = 1 ↔ x = J.toNat) := by
    constructor
    · intro he; subst he
      simp only [Int.one_mul] at gEq
      have := eq_zero_of_emod_eq_zero gEq (by omega) (by omega); omega
    · intro hxj
      rcases be with he | he
      · subst he
        have : (x : Int) - J = 0 := by omega
        rw [this] at gNe
        simp at gNe
        rw [hp] at gNe; omega
      · exact he
  by_cases hxj : x = J.toNat
  · have he := hE.mpr hxj
    subst he
    simp only [hxj, ite_true]
    try simp only [Int.one_mul, Int.sub_self, Int.zero_mul, Int.add_zero] at gPl gMi
    rcases bs with hs | hs <;> subst hs
    · simp only [show ¬ ((0 : Int) = 1) by decide, ite_false]
      unfold encP encM
      simp only [show (1 : Nat) ≠ q - 1 by decide, ite_true, ite_false]
      simp only [Int.sub_zero] at gPl gMi
      exact ⟨by have := eq_zero_of_emod_eq_zero gPl (by omega) (by omega); omega,
        by have := eq_zero_of_emod_eq_zero gMi (by omega) (by omega); omega⟩
    · simp only [ite_true]
      unfold encP encM
      simp only [show q - 1 ≠ 1 by decide, ite_true, ite_false]
      try simp only [Int.sub_self] at gPl gMi
      exact ⟨by have := eq_zero_of_emod_eq_zero gPl (by omega) (by omega); omega,
        by have := eq_zero_of_emod_eq_zero gMi (by omega) (by omega); omega⟩
  · have he : E = 0 := by rcases be with h | h; exact h; exact absurd (hE.mp h) hxj
    subst he
    simp only [hxj, ite_false]
    simp only [Int.zero_mul, Int.zero_add, Int.sub_zero, Int.one_mul] at gPl gMi
    by_cases hxd : x = 256 - tau + k
    · simp only [hxd, ite_true] at gPl gMi ⊢
      simp only [Int.one_mul, Int.sub_self, Int.zero_mul, Int.add_zero] at gPl gMi
      exact ⟨by have := eq_zero_of_emod_eq_zero gPl (by omega) (by omega); omega,
        by have := eq_zero_of_emod_eq_zero gMi (by omega) (by omega); omega⟩
    · simp only [hxd, ite_false] at gPl gMi ⊢
      simp only [Int.zero_mul, Int.zero_add, Int.sub_zero, Int.one_mul] at gPl gMi
      exact ⟨by have := eq_zero_of_emod_eq_zero gPl (by omega) (by omega); omega,
        by have := eq_zero_of_emod_eq_zero gMi (by omega) (by omega); omega⟩

theorem sb_block : ∀ k, k < tau → ∀ x, x < 256 →
    rowZ (d := DS) pub wit sbTable (256 * k + x) "plp" = encP ((sibSeq pub wit k).getD x 0) ∧
      rowZ (d := DS) pub wit sbTable (256 * k + x) "mip" = encM ((sibSeq pub wit k).getD x 0)
  | 0, _, x, hx => by
    obtain ⟨h1, h2⟩ := sb_init hsat x hx
    simp only [Nat.mul_zero, Nat.zero_add, h1, h2, sibSeq]
    rw [tab_getD _ hx]
    simp [encP, encM, q]
  | k + 1, hk, x, hx => by
    have ih := sb_block k (by omega)
    obtain ⟨hp1, hp2⟩ := sb_prev_row hsat (256 * (k + 1) + x) (by omega)
      (by unfold sbLive tau at *; omega)
    rw [show 256 * (k + 1) + x - 256 = 256 * k + x by omega] at hp1 hp2
    obtain ⟨hr1, hr2⟩ := sb_row hsat k x (by omega) hx ih
    exact ⟨hp1.trans hr1, hp2.trans hr2⟩

/-- **The challenge in the last block.** Row `256 · 48 + x` of `sb` holds coefficient `x` of
    `sibSeq 49`, the challenge after the last SampleInBall step, one-hot in `(pl, mi)`. -/
theorem sb_last (x : Nat) (hx : x < 256) :
    rowZ (d := DS) pub wit sbTable (256 * 48 + x) "pl" = encP ((sibSeq pub wit tau).getD x 0) ∧
      rowZ (d := DS) pub wit sbTable (256 * 48 + x) "mi" = encM ((sibSeq pub wit tau).getD x 0) :=
  sb_row hsat 48 x (by decide) hx (sb_block hsat 48 (by decide))

end

/-! ## The pulls into the row machine -/

section
variable {pub wit : TableAssignment} (hsat : Sat D pub wit)
include hsat

theorem sb_out (x : Nat) (hx : x < 256) :
    (mv pub wit (cplAddr x) : Int) = encP ((sibSeq pub wit tau).getD x 0) ∧
      (mv pub wit (cmiAddr x) : Int) = encM ((sibSeq pub wit tau).getD x 0) := by
  have hr : 256 * 48 + x < sbLive := by unfold sbLive tau; omega
  have hrl : 256 * 48 + x < 16384 := by omega
  obtain ⟨pl, mi⟩ := sb_last (sharedPart_of_base hsat) x hx
  have hlast : (sbLive - 256 ≤ 256 * 48 + x && 256 * 48 + x < sbLive) = true := by
    unfold sbLive tau; simp; omega
  have go : ∀ (p : EmitLogUpPull) (col pre : String) (addr : Nat → Nat),
      p ∈ sbPulls → p.extraSources = [] → p.source = "sb" → p.target = "m" → p.selector = c "lastb" →
      p.sourceTuple = [c pre, c col] → p.targetTuple = [c "i", valE] →
      sbTable.columns.find? (fun y => y.name == pre) =
        some (.preprocessedValues pre ((List.range sbRowsN).map fun r => addr (r % 256))) →
      addr x < 65536 →
      (mv pub wit (addr x) : Int) = rowZ (d := D) pub wit sbTable (256 * 48 + x) col := by
    intro p col pre addr hp hone hs ht hsel hst htt hpre ha
    have h := pull_idx (p := p) (src := sbTable) (tgt := memTable memLog mlProg)
      (by rw [hs]; rfl) (by rw [ht]; exact find_m)
      (shift_lt 14 (by decide)) (shift_lt 16 (by decide)) (hsat.2.1 _ (List.mem_append_right _ hp)) find_m_i
      hst htt (256 * 48 + x) hrl
      (by rw [hsel]; exact act_of_pre find_sb_lastb _ hrl (by simp only [b2n, hlast, ite_true]))
      (a := addr x)
      (by
        show rowZ (d := D) pub wit sbTable _ pre = _
        rw [rowZ_pre hpre _ hrl (by rw [show (256 * 48 + x) % 256 = x by omega]; unfold p61; omega),
          show (256 * 48 + x) % 256 = x by omega])
      ha hone
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    have hv := val_bounds hasMem hsat _ ha
    have hc := memVal_cast hasMem hsat _ ha
    simp only [menv] at hv hc
    rw [ofInt_eq_iff] at h
    simp only [c, evalZ] at h
    have := rowZ_nonneg (d := D) pub wit sbTable (256 * 48 + x) col
    have := rowZ_lt (d := D) pub wit sbTable (256 * 48 + x) col
    rw [hc]
    exact eq_of_emod_eq h (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [go p_sb_out_pl "pl" "mpa" cplAddr (by simp [sbPulls]) rfl rfl rfl rfl rfl rfl find_sb_mpa
      (by unfold cplAddr; omega)]
    exact pl
  · rw [go p_sb_out_mi "mi" "mma" cmiAddr (by simp [sbPulls]) rfl rfl rfl rfl rfl rfl find_sb_mma
      (by unfold cmiAddr; omega)]
    exact mi

/-- **The challenge.** NTT operand `5` starts from `sibSeq 49`, the result of the SampleInBall
    steps of `sp`. -/
theorem c_rows (x : Nat) (hx : x < 256) :
    mv pub wit (nttAddr 5 0 x) % q = (sibSeq pub wit tau).getD x 0 % q := by
  rw [layer0_c hsat x hx]
  obtain ⟨h1, h2⟩ := sb_out hsat x hx
  have hv := sibSeq_vals pub wit tau x
  generalize (sibSeq pub wit tau).getD x 0 = v at *
  generalize mv pub wit (cplAddr x) = a at *
  generalize mv pub wit (cmiAddr x) = b at *
  simp only [encP, encM] at h1 h2
  unfold q at *
  rcases hv with rfl | rfl | rfl <;> simp at h1 h2 <;> omega

end

end Dsig.Emit.MlDsa
