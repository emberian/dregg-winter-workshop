-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Statement

/-!
# `PanZk.Zkvm.SbpfChipletSound.Tables`: the opcode table and the decoded table hold what they should

`opTab_all`: an execution of `sbpf_op_table` from row `0` shows every row's cell. `decode_all`: one of
`sbpf_decode` from slot `0` shows every slot's cell. `slots_of_tables`: together they are `SlotsAt`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem (Cfg)

set_option autoImplicit false

abbrev opTabSrc : SemSrc := SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg
abbrev decodeSrc : SemSrc := SemM.regionC rDecode "sbpf_decode" 1 3 decodeProg

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel}

/-- A call in a lane's log is an execution of the book. -/
theorem runs_of_log {K : Nat} {log : List (Query × Reply)}
    (hq : ∀ q ∈ log, EnvLogOk mem sponge (Enters b mem sponge K) q ∧ CallGood K q) {k a0 a1 f : B64} {cs : List B64}
    {r : Reply} (h : (.call k a0 a1 f cs, r) ∈ log) : RunsTo b mem sponge K k a0 a1 cs (r.getD 0 0#64) := by
  obtain ⟨⟨_, h1⟩, h2⟩ := hq _ h
  have h1 := h1 _ rfl
  rw [show r.getD 2 0#64 = 0#64 from h2.2] at h1
  exact .of_call h1

private theorem opTab_from (hb : IsRegion b opTabSrc) {ver tab : B64} (hv : ver.toNat < 4) : ∀ {K : Nat} {i ret : B64},
    RunsTo b mem sponge K (BitVec.ofNat 64 rOpTab) i ver [tab] ret → ∀ j : B64, i.toNat ≤ j.toNat → j.toNat < 256 →
      (mem (tab + j)).1 = BitVec.ofNat 64 (ctlOf ver.toNat j.toNat)
  | 0, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, i, ret, h => by
    intro j h1 h2
    rw [← (regionC_id rOpTab "sbpf_op_table" 1 opTabProg).1] at h
    obtain ⟨_, fi, rs, _, _, e3, hq⟩ := h.inv hb
    obtain ⟨_, g2, g3⟩ := opTab_lane i ver tab fi rs hv e3 (fun q h => (hq q h).1.1)
    by_cases e : i = j
    · rw [← e]; exact g2
    · have hne : i.toNat ≠ j.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      obtain ⟨f, r, hc⟩ := g3 (by omega)
      have e1 : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      exact opTab_from hb hv (runs_of_log hq hc) j (by omega) h2

/-- **The opcode table.** -/
theorem opTab_all (hb : IsRegion b opTabSrc) {K : Nat} {ver tab ret : B64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rOpTab) 0#64 ver [tab] ret) (hv : ver.toNat < 4) (j : B64) (hj : j.toNat < 256) :
    (mem (tab + j)).1 = BitVec.ofNat 64 (ctlOf ver.toNat j.toNat) :=
  opTab_from hb hv h j (Nat.zero_le _) hj

/-- Slot `j` of the code in the cells from `codeBase`, two slots to a cell. -/
def codeAt (mem : Heap) (codeBase j : B64) : B64 :=
  if j.getLsbD 0 then (mem (codeBase + j >>> 1)).2 else (mem (codeBase + j >>> 1)).1

private theorem decode_from (hb : IsRegion b decodeSrc) {n codeBase tab dec : B64} : ∀ {K : Nat} {i ret : B64}, i.toNat < n.toNat →
    RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) i n [codeBase, tab, dec] ret → ∀ j : B64, i.toNat ≤ j.toNat →
      j.toNat < n.toNat → mem (dec + j) =
        slotD (routeD (mem (tab + (codeAt mem codeBase j &&& 0xFF#64))).1 (codeAt mem codeBase j)) (codeAt mem codeBase j)
          (codeAt mem codeBase (j + 1#64)) j n dec
  | 0, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, i, ret, hi, h => by
    intro j h1 h2
    rw [← (regionC_id rDecode "sbpf_decode" 3 decodeProg).1] at h
    obtain ⟨_, fi, rs, _, _, e3, hq⟩ := h.inv hb
    obtain ⟨cw, cw', ct, cell, rest, hlog, hs, hrest⟩ := decode_pins i n codeBase tab dec fi rs e3
    rw [hlog] at hq
    have r1 : cw = _ := (hq _ (.head _)).1.1
    have r2 : cw' = _ := (hq _ (.tail _ (.head _))).1.1
    have r3 : ct = _ := (hq _ (.tail _ (.tail _ (.head _)))).1.1
    have r4 : cell = _ := (hq _ (.tail _ (.tail _ (.tail _ (.head _))))).1.1
    have w1 : half cw i = codeAt mem codeBase i := by rw [r1]; rfl
    have w2 : half cw' (i + 1#64) = codeAt mem codeBase (i + 1#64) := by rw [r2]; rfl
    rw [w1, w2, r3, r4, w1] at hs
    by_cases e : i = j
    · rw [← e]; exact hs
    · have hne : i.toNat ≠ j.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      have hn := n.isLt
      have e1 : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨f, r, hc⟩ := hrest (by omega)
      rw [hc] at hq
      exact decode_from hb (by omega) (runs_of_log hq (List.mem_append_right _ List.mem_cons_self)) j (by omega) h2

/-- **The decoded table.** -/
theorem decode_all (hb : IsRegion b decodeSrc) {K : Nat} {n codeBase tab dec ret : B64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) 0#64 n [codeBase, tab, dec] ret) (hn : 0 < n.toNat) (i : B64)
    (hi : i < n) : mem (dec + i) =
      slotD (routeD (mem (tab + (codeAt mem codeBase i &&& 0xFF#64))).1 (codeAt mem codeBase i)) (codeAt mem codeBase i)
        (codeAt mem codeBase (i + 1#64)) i n dec :=
  decode_from hb (i := 0#64) hn h i (Nat.zero_le _) hi

/-- **The two tables are the decoded code.** -/
theorem slots_of_tables (hb1 : IsRegion b opTabSrc) (hb2 : IsRegion b decodeSrc) {K K' : Nat} {ver codeBase tab dec r1 r2 : B64}
    {cfg : Cfg} {code : B64 → B64} (h1 : RunsTo b mem sponge K (BitVec.ofNat 64 rOpTab) 0#64 ver [tab] r1)
    (h2 : RunsTo b mem sponge K' (BitVec.ofNat 64 rDecode) 0#64 cfg.numSlots [codeBase, tab, dec] r2)
    (hver : cfg.ver.toWord = ver) (hcode : ∀ i, i < cfg.numSlots → code i = codeAt mem codeBase i) :
    SlotsAt mem cfg code dec := by
  intro i hi
  have hv : ver.toNat < 4 := by rw [← hver]; cases cfg.ver <;> decide
  have h := decode_all hb2 h2 (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) i hi
  refine ⟨codeAt mem codeBase (i + 1#64), fun h => (hcode _ h).symm, ?_⟩
  have hop : (codeAt mem codeBase i &&& 0xFF#64).toNat < 256 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [opTab_all hb1 h1 hv _ hop] at h
  rw [hver, hcode i hi]
  exact h

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.opTab_all
  PanZk.Zkvm.SbpfChipletSound.decode_all
  PanZk.Zkvm.SbpfChipletSound.slots_of_tables
