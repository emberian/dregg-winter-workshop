-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Decode
import PanZk.Zkvm.SbpfChipletDecode

/-!
# `PanZk.Zkvm.SbpfChipletSound.OpTab`: the opcode cells hold `ctlOf`

`opTab_lane`: over a heap and a public table that answer its reads, a lane of `sbpf_op_table` for
row `i` that does not trap shows that cell `tab + i` holds `ctlOf ver i`, and calls the lane of
row `i + 1` until row 255.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

theorem opTable_norm : normTbl 4 opTable = opTable := by decide +kernel

theorem opTable_row : ∀ i < 256, ∀ v < 4, (opTable.getD i []).getD v 0#64 = BitVec.ofNat 64 (ctlOf v i) := by
  decide +kernel

theorem opTable_length : opTable.length = 256 := by simp [opTable]

section
variable {V : Nat → B64} {g : W .mask} {n : Nat} {es : ESt}

/-- An enabled read of a public table of four words. -/
theorem wp_treadW4 {key : W .u64} {tbl : List (List B64)} {pos : StaticAt} (hk : key.id < n) :
    SemWP V g true n es (treadW key tbl pos 4) (fun row n' es' =>
      n < n' ∧ row = [⟨n⟩, ⟨n + 1⟩, ⟨n + 2⟩, ⟨n + 3⟩] ∧ n + 3 < n' ∧ ∃ r : Reply,
        es'.log = es.log ++ [(.table (normTbl 4 tbl) (V key.id), r)] ∧ ∀ k < 4, V (n + k) = r.getD k 0#64) := ⟨by
  intro hlen hg hgVal hAg hSt
  let op := SOp.tread g.id key.id tbl pos 4
  let es' := estep es op
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hx := estep_vals_len_and_extends es op rfl
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hl' : es'.vals.length = n + 4 := by rw [hx.1, hlen]; rfl
  have look : ∀ i < n, es.v i = V i := fun i hi => by
    obtain ⟨t, ht⟩ := hx.2
    rw [hAg i (by omega)]
    show es.vals.getD i 0#64 = es'.vals.getD i 0#64
    rw [show es'.vals = es.vals ++ t from ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have hruns : es.runs (es.v g.id) = true := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, look g.id hg, hgVal]
  have hes : es' = (es.ask (.table (normTbl 4 tbl) (V key.id))).pushAll
      ((List.range 4).map fun i => es.reply.getD i 0#64) := by
    simp only [es', op, estep, treadOp, hruns, ↓reduceIte, look key.id hk]
  refine ⟨by show n < n + 4; omega, rfl, by show n + 3 < n + 4; omega, es.reply, ?_, ?_⟩
  · change es'.log = _; rw [hes]; rfl
  · intro k hk'
    rw [hAg (n + k) (by omega), hes]
    simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    match k, hk' with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl⟩

end

/-- What a lane of the opcode table that does not trap has read. -/
def OpTabSpec (i ver tab : B64) (log : List (Query × Reply)) : Prop :=
  ∃ (row cell : Reply) (rest : List (Query × Reply)),
    log = [(.table opTable i, row), (.read (tab + i), cell)] ++ rest ∧
    cell.getD 0 0#64 = row.getD (if ver.getLsbD 1 then (if ver.getLsbD 0 then 3 else 2)
      else (if ver.getLsbD 0 then 1 else 0)) 0#64 ∧
    (i.toNat < 255 → ∃ (fuel : B64) (r : Reply),
      rest = [(.call (BitVec.ofNat 64 rOpTab) (i + 1#64) ver fuel [tab], r)])

theorem opTab_wp {V : Nat → B64} {es : ESt} {i ver tab : B64} (h0 : V 0 = i) (h1 : V 1 = ver) (ht : V 2 = tab)
    (hl : es.log = []) :
    SemWP V ⟨3⟩ true 4 es opTabProg (fun _ _ es' => OpTabSpec i ver tab es'.log) := by
  unfold opTabProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (wp_treadW4 (key := ⟨0⟩) (by decide)).step ?_
  intro row n1 e1 _ ⟨a1, hrow, b1, r, l1, v1⟩
  subst hrow
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine (wp_constW _).step ?_; intro z n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_flagW (d := ⟨1⟩) (k := 0) (by decide) (by show 1 < n2; omega)).step ?_; intro f0 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_flagW (d := ⟨1⟩) (k := 1) (by decide) (by show 1 < n3; omega)).step ?_; intro f1 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_muxW (c := f0) (by omega) (by show 4 + 1 < n4; omega) (by show 4 < n4; omega)).step ?_
  intro lo n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (c := f0) (by omega) (by show 4 + 3 < n5; omega) (by show 4 + 2 < n5; omega)).step ?_
  intro hi n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_muxW (c := f1) (by omega) (by omega) (by omega)).step ?_; intro ctl n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_addW (a := ⟨2⟩) (b := ⟨0⟩) (by show 2 < n7; omega) (by show 0 < n7; omega)).step ?_
  intro p n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_consReadW (p := p.toConsPtr) b8).step ?_
  intro ⟨hv, junk⟩ n9 e9 _ ⟨a9, b9, _, h9, _⟩
  obtain ⟨l9, x9, _⟩ := h9 rfl
  dsimp only at b9 x9 ⊢
  refine (wp_requireEqW (a := hv) (b := ctl) (by omega) (by omega)).step ?_; intro _ n10 e10 _ ⟨a10, l10, v10⟩
  refine (wp_constW _).step ?_; intro k n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_ltW (a := ⟨0⟩) (b := k) (by show 0 < n11; omega) (by omega)).step ?_; intro more n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_constW _).step ?_; intro self n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_addKW (a := ⟨0⟩) (by show 0 < n13; omega)).step ?_; intro i1 n14 e14 _ ⟨a14, b14, l14, v14⟩
  have hbit : (V more.id).getLsbD 0 = decide (i.toNat < 255) := by
    rw [v12, maskOf_getLsbD_zero, v11, h0]; rfl
  have hq : V p.toConsPtr.id = tab + i := v8.trans (by rw [h0, ht])
  have hlog : e14.log = [(.table opTable i, r), (.read (tab + i), e8.reply)] := by
    rw [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1, hl, hq, opTable_norm, h0]
    simp only [List.nil_append, List.cons_append]
  have hc : V hv.id = V ctl.id := v10 rfl
  have hval : e8.reply.getD 0 0#64 = r.getD (if ver.getLsbD 1 then (if ver.getLsbD 0 then 3 else 2)
      else (if ver.getLsbD 0 then 1 else 0)) 0#64 := by
    rw [← x9, hc, v7, v4, v5, v6, v3, maskOf_getLsbD_zero, maskOf_getLsbD_zero, h1]
    have k0 := v1 0 (by decide); have k1 := v1 1 (by decide); have k2 := v1 2 (by decide); have k3 := v1 3 (by decide)
    cases ver.getLsbD 0 <;> cases ver.getLsbD 1
    · exact k0
    · exact k2
    · exact k1
    · exact k3
  refine (wp_chainEnd (carry := [⟨2⟩]) (a1 := ⟨1⟩) (by omega) (by omega) b14 (by show 1 < n14; omega) ?_ hbit).weaken ?_
  · intro w hw
    rcases List.mem_singleton.1 hw with rfl
    show 2 < n14; omega
  intro _ _ es' _ ⟨rest, lr, hr⟩
  refine ⟨r, e8.reply, rest, by rw [lr, hlog], hval, fun hlt => ?_⟩
  obtain ⟨fuel, q, hrest⟩ := hr (by simpa using hlt)
  refine ⟨fuel, q, ?_⟩
  rw [hrest, v13, v14, h0, h1]
  simp only [List.map_cons, List.map_nil]
  rw [ht]

theorem two_bits : ∀ v < 4,
    (if v.testBit 1 then (if v.testBit 0 then 3 else 2) else (if v.testBit 0 then 1 else 0)) = v := by decide

/-- **A cell of the opcode table.** -/
theorem opTab_lane {heap : B64 → B64 × B64} {sponge : List B64 → Prop} (i ver tab fuel : B64) (rs : List Reply)
    (hver : ver.toNat < 4)
    (hok : (evalSrc (SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg) i ver fuel [tab] rs).status = 0#64)
    (hr : ∀ q ∈ (evalSrc (SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg) i ver fuel [tab] rs).log,
      ReplyOk heap sponge q) :
    i.toNat < 256 ∧ (heap (tab + i)).1 = BitVec.ofNat 64 (ctlOf ver.toNat i.toNat) ∧
      (i.toNat < 255 → ∃ (fuel' : B64) (r : Reply),
        (.call (BitVec.ofNat 64 rOpTab) (i + 1#64) ver fuel' [tab], r) ∈
          (evalSrc (SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg) i ver fuel [tab] rs).log) := by
  have h := (SemM.evalSrcC_wp rOpTab "sbpf_op_table" 1 1 opTabProg i ver fuel [tab] rfl rs
    (fun _ log => OpTabSpec i ver tab log)
    (fun _ _ h0 h1 hc hl => opTab_wp h0 h1 (hc 0 (by decide)) hl) hok).2
  obtain ⟨row, cell, rest, hlog, hv, hcall⟩ := h
  rw [hlog] at hr ⊢
  obtain ⟨j, hj, hij, hrow⟩ := hr (.table opTable i, row) (by simp)
  have hcell : cell = [(heap (tab + i)).1, (heap (tab + i)).2] := hr (.read (tab + i), cell) (by simp)
  rw [opTable_length] at hj
  have hi : i.toNat = j := by rw [hij, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, ?_, fun hlt => ?_⟩
  · have hsel : (if ver.getLsbD 1 then (if ver.getLsbD 0 then 3 else 2) else (if ver.getLsbD 0 then 1 else 0)) =
        ver.toNat := by
      rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
      exact two_bits _ hver
    have hc0 : (heap (tab + i)).1 = cell.getD 0 0#64 := by rw [hcell]; rfl
    rw [hc0, hv, hsel, hrow, opTable_row j hj ver.toNat hver, hi]
  · obtain ⟨f, q, hrest⟩ := hcall hlt
    exact ⟨f, q, by rw [hrest]; simp⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.wp_treadW4
  PanZk.Zkvm.SbpfChipletSound.opTable_row
  PanZk.Zkvm.SbpfChipletSound.opTable_norm
  PanZk.Zkvm.SbpfChipletSound.opTab_lane
