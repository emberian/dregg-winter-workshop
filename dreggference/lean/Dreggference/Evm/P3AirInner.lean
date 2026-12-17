-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirOuter

/-!
# The AIR verifiers' wiring reduction

`inner` reduces the gate reduction's claim through the wiring sumcheck: after a linear packet for
the share selector, round `j < n` absorbs a two-word packet (48 call-data bytes from
`p1 + 48 j`), copies the state's first 24 bytes to `raw + Y + 24 j`, squeezes the round's
challenge `v_j` into `t`, stores it at `v + 32 j`, reduces the claim with the packet at `v_j`
and multiplies the weight by `v_j`.

* `vS`, `vC`, `sigV`, `wtV`: the states, challenges, claims and weights after `j` rounds;
* `wire_pass`, `wire_loop`.

S03 has `n = 22`, `Y = 528`, `p1 = 2112`; ExitP `n = 20`, `Y = 480`.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirInner
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart rd_upd_word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt)
open Dreggference.Evm.P3WideRead (hp hq Rows)
open Dreggference.Evm.P3WideLine (Fx Ln hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3AirAdvance (ws AdvOut Scr put_fx)
open Dreggference.Evm.NativePaymentSound (expand)
open Dreggference.Evm.P3AirTranscript
open Dsig.Piop CommRingOps
set_option autoImplicit false

/-! ## The rounds' values -/

section Values
variable (z s cd : Bytes) (p1 : Nat) (σ0 W0 : F)

/-- The state after `j` wiring rounds. -/
def vS : Nat → Bytes
  | 0 => s
  | j + 1 => hashB (z ++ vS j ++ cd.sliceD (p1 + 48 * j) 48 0)

/-- Wiring round `j`'s challenge. -/
def vC (j : Nat) : F := chal (vS z s cd p1 (j + 1))

/-- Word `k` of wiring round `j`'s packet. -/
def pw (j k : Nat) : F := fld cd (p1 + 48 * j + 24 * k)

/-- The claim after `j` wiring rounds. -/
def sigV : Nat → F
  | 0 => σ0
  | j + 1 => (expand ⟨pw cd p1 j 0, ws (pw cd p1 j) 2 1⟩ (sigV j)).eval (vC z s cd p1 j)

/-- The weight after `j` wiring rounds. -/
def wtV : Nat → F
  | 0 => W0
  | j + 1 => mul (wtV j) (vC z s cd p1 j)

end Values

open Dreggference.Evm.P3AirCommon in
/-- The wiring loop's body, copying the states to `raw + Y + 24 j`. -/
def wireBody (Y : Nat) : List EvmStmt := [
  absorbS (g pos) (g bytes), save Y, squeeze t,
  EvmDsl.mstore (slot v (g j)) (g t),
  advance 24 readF, put wt (times (g wt) (g t))]

/-- Outside every byte `j` wiring rounds wrote. -/
def Out (Y j q : Nat) : Prop :=
  (q < 0x400 ∨ 0x4c0 ≤ q) ∧ (q < 0x500 ∨ 0x580 ≤ q) ∧ (q < 0x800 ∨ 0x850 ≤ q) ∧
    (q < 0x1000 ∨ 0x1000 + 32 * j ≤ q) ∧
    (q < 0x1300 + Y ∨ 0x1300 + Y + 24 * j ≤ q)

/-- After `j` wiring rounds, from the memory `M`. -/
structure V2 (n p1 Y : Nat) (z s cd : Bytes) (σ0 W0 : F) (M G : Nat → UInt8) (j : Nat) : Prop where
  le : j ≤ n
  cj : val G 0x400 = j
  cp : val G 0x420 = p1 + 48 * j
  cb : val G 0x440 = 48
  st : rd G 0x800 32 = vS z s cd p1 j
  cs : val G 0x480 = rep (sigV z s cd p1 σ0 j)
  cw : val G 0x4a0 = rep (wtV z s cd p1 W0 j)
  vv : ∀ i, i < j → val G (0x1000 + 32 * i) = rep (vC z s cd p1 i)
  raw : ∀ i, i < j → rd G (0x1300 + Y + 24 * i) 24 = (vS z s cd p1 (i + 1)).take 24
  keep : ∀ q, 96 ≤ q → Out Y j q → G q = M q

section Wire
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

open Dreggference.Evm.P3AirCommon in
/-- **One wiring round.** -/
theorem wire_pass (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) {n p1 Y : Nat} {z s : Bytes} {σ0 W0 : F} {M : Nat → UInt8}
    (hz : rd M 0x7f7 9 = z) (hT : Rows 0x2400 M) (hn : n ≤ 24) (hY : Y + 24 * n ≤ 0x1100)
    (hp1 : p1 + 48 * n < 2 ^ 32) {G : Nat → UInt8} {j : Nat}
    (h : V2 n p1 Y z s ctx.calldata σ0 W0 M G j) (hj : j < n) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun t => ∃ G', Line w G' [] t ∧ V2 n p1 Y z s ctx.calldata σ0 W0 M G' (j + 1)) R
      (EvmDsl.seqList (wireBody Y ++ [inc 0x400 1])) := by
  -- absorb the packet
  have z0 : rd G 0x7f7 9 = z := by
    rw [rd_congr fun q q1 q2 => h.keep q (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩]; exact hz
  have e1 := absorb_run ctx.calldata G (pure_g ctx.calldata G (p := 0x420) (by decide))
    (pure_g ctx.calldata G (p := 0x440) (by decide)) (by rw [h.cb]; decide)
  rw [h.cp, h.cb, z0, h.st] at e1
  obtain ⟨G1, hG1, e1⟩ : ∃ G1, G1 = upd (upd G 0x820 (ctx.calldata.sliceD (p1 + 48 * j) 48 0)) 0x800
      (vS z s ctx.calldata p1 (j + 1)) ∧ prun ctx.calldata (absorbS (g pos) (g bytes)) (G, []) =
        some (G1, []) := ⟨_, rfl, e1⟩
  have hl1 : (vS z s ctx.calldata p1 (j + 1)).length = 32 := hashB_length _
  have k1 : ∀ q, (q < 0x800 ∨ 0x850 ≤ q) → G1 q = G q := fun q hq => by
    rw [hG1, P3OrdinaryRun.upd_apart _ _ _ (by rw [hl1]; omega),
      P3OrdinaryRun.upd_apart _ _ _ (by rw [sliceD_length]; omega)]
  have s1 : rd G1 0x800 32 = vS z s ctx.calldata p1 (j + 1) := by rw [hG1, ← hl1, rd_upd_same]
  have c1 : val G1 0x400 = j := by rw [val_congr fun q q1 q2 => k1 q (by omega), h.cj]
  -- copy the state to `raw + Y + 24 j`
  have e2 := save_run ctx.calldata G1 Y j c1 (by omega)
  obtain ⟨G2, hG2, e2⟩ : ∃ G2, G2 = upd G1 (0x1300 + Y + 24 * j) (rd G1 0x800 24) ∧
      prun ctx.calldata (save Y) (G1, []) = some (G2, []) := ⟨_, rfl, e2⟩
  have k2 : ∀ q, (q < 0x1300 + Y + 24 * j ∨ 0x1300 + Y + 24 * j + 24 ≤ q) → G2 q = G1 q := fun q hq => by
    rw [hG2, P3OrdinaryRun.upd_apart _ _ _ (by rw [rd_length]; exact hq)]
  have r2 : rd G2 (0x1300 + Y + 24 * j) 24 = (vS z s ctx.calldata p1 (j + 1)).take 24 := by
    have e := rd_upd_same G1 (0x1300 + Y + 24 * j) (rd G1 0x800 24)
    rw [rd_length] at e
    rw [hG2, e, P3AirRounds.rd24, s1]
  have s2 : rd G2 0x800 32 = vS z s ctx.calldata p1 (j + 1) := by
    rw [rd_congr fun q q1 q2 => k2 q (by omega)]; exact s1
  have T2 : Rows 0x2400 G2 := rows_keep hT fun q hq => (k2 q (by omega)).trans ((k1 q (by omega)).trans
    (h.keep q (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩))
  -- `t ← v_j`
  have e3 := squeeze_run ctx.calldata G2 T2 (dst := 0x460) (by decide)
  rw [s2] at e3
  obtain ⟨G3, hG3, e3⟩ : ∃ G3, G3 = upd G2 0x460 (word (rep (vC z s ctx.calldata p1 j))) ∧
      prun ctx.calldata (squeeze t) (G2, []) = some (G3, []) := ⟨_, rfl, e3⟩
  have k3 : ∀ q, (q < 0x460 ∨ 0x480 ≤ q) → G3 q = G2 q := fun q hq => by rw [hG3]; exact up_apart _ _ _ _ hq
  have t3 : val G3 0x460 = rep (vC z s ctx.calldata p1 j) := by rw [hG3]; exact val_word _ _ (rep_lt _)
  have c3 : val G3 0x400 = j := by
    rw [val_congr fun q q1 q2 => (k3 q (by omega)).trans (k2 q (by omega)), c1]
  -- `v_j ← t`
  have e4 := store_slot_run ctx.calldata G3 (X := g 0x460) (x := val G3 0x460) (by
    simp only [g, c, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mload, small_mod (x := 0x460) (by decide)]) 0x1000 0x400 j (by decide) c3 (by omega)
  rw [t3] at e4
  obtain ⟨G4, hG4, e4⟩ : ∃ G4, G4 = upd G3 (0x1000 + 32 * j) (word (rep (vC z s ctx.calldata p1 j))) ∧
      prun ctx.calldata (EvmDsl.mstore (slot 0x1000 (g 0x400)) (g 0x460)) (G3, []) = some (G4, []) :=
    ⟨_, rfl, e4⟩
  have k4 : ∀ q, (q < 0x1000 + 32 * j ∨ 0x1000 + 32 * j + 32 ≤ q) → G4 q = G3 q := fun q hq => by
    rw [hG4]; exact up_apart _ _ _ _ hq
  have v4 : val G4 (0x1000 + 32 * j) = rep (vC z s ctx.calldata p1 j) := by rw [hG4]; exact val_word _ _ (rep_lt _)
  have k40 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x4c0 ≤ q) → (q < 0x800 ∨ 0x850 ≤ q) →
      (q < 0x1000 + 32 * j ∨ 0x1000 + 32 * j + 32 ≤ q) →
      (q < 0x1300 + Y + 24 * j ∨ 0x1300 + Y + 24 * j + 24 ≤ q) → G4 q = G q := fun q q0 q1 q2 q3 q4 =>
    (k4 q q3).trans ((k3 q (by omega)).trans ((k2 q q4).trans (k1 q q2)))
  have v40 : ∀ q, q = 0x420 ∨ q = 0x440 ∨ q = 0x480 ∨ q = 0x4a0 → val G4 q = val G q := fun q hq =>
    val_congr fun r r1 r2 => (k4 r (by omega)).trans ((k3 r (by omega)).trans ((k2 r (by omega)).trans
      (k1 r (by omega))))
  have T4 : Rows 0x2400 G4 := rows_keep hT fun q hq =>
    (k40 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (h.keep q (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩)
  refine hp hR e1 (hp hR e2 (hp hR e3 (hp hR e4 ?_)))
  -- the round's reduction
  refine hoare_seq (P3AirAdvance.advance_spec hR hE hfn hrank
    (P3AirRead.readF_ok hR (p1 + 48 * j) 2 (pw ctx.calldata p1 j) fun k _ => fld_limbs _ _)
    P3AirRead.rows_stay (by decide) (by decide) (by omega) T4 (by rw [v40 _ (.inl rfl), h.cp])
    (by rw [v40 _ (.inr (.inl rfl)), h.cb]) (by rw [v40 _ (.inr (.inr (.inl rfl))), h.cs])
    (by rw [val_congr fun r r1 r2 => k4 r (by omega), t3]))
    (P3OrdinaryRun.hoare_ex fun G5 => hoare_and' fun h5 => ?_)
  obtain ⟨s5, p5, k5⟩ := h5
  have v54 : ∀ q, q = 0x460 ∨ q = 0x4a0 ∨ q = 0x400 ∨ q = 0x440 → val G5 q = val G4 q := fun q hq =>
    val_congr fun r r1 r2 => k5 r (by omega) ⟨by unfold Scr; omega, by omega, by omega⟩
  -- `wt ← wt v_j`
  let ρ : Nat → F := fun q => if q = 0x4a0 then wtV z s ctx.calldata p1 W0 j else vC z s ctx.calldata p1 j
  refine hoare_seq (put_fx hR hfn hrank 0x4a0 (.mul (.ld 0x4a0) (.ld 0x460)) ρ (by decide) (by decide) rfl
    (G := G5) (fun q hq => by
      simp only [Fx.reads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [v54 _ (.inr (.inl rfl)), v40 _ (.inr (.inr (.inr rfl))), h.cw]; rfl
      · rw [v54 _ (.inl rfl), val_congr fun r r1 r2 => k4 r (by omega), t3]; rfl))
    (P3OrdinaryRun.hoare_ex fun G6 => hoare_and' fun h6 => ?_)
  obtain ⟨w6, k6⟩ := h6
  have c6 : val G6 0x400 = j := by
    rw [val_congr fun r r1 r2 => k6 r (by omega) (by omega), v54 _ (.inr (.inr (.inl rfl))),
      val_congr fun r r1 r2 => k4 r (by omega), c3]
  -- `j ← j + 1`
  refine hq hR (P3AirChallenges.inc_run ctx.calldata G6 j c6 (by omega)) fun t ht => ⟨_, ht, ?_⟩
  have k86 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x4c0 ≤ q) → (q < 0x500 ∨ 0x580 ≤ q) →
      upd G6 0x400 (word (j + 1)) q = G4 q := fun q q0 q1 q1' => by
    rw [up_apart _ _ _ _ (by omega), k6 q q0 (by omega)]
    exact k5 q q0 ⟨by unfold Scr; omega, by omega, by omega⟩
  refine ⟨by omega, val_word _ _ (by omega), ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun q q0 q1 => ?_⟩
  · rw [ap32 _ _ _ _ (by omega), val_congr fun r r1 r2 => k6 r (by omega) (by omega), p5]; omega
  · rw [ap32 _ _ _ _ (by omega), val_congr fun r r1 r2 => k6 r (by omega) (by omega),
      v54 _ (.inr (.inr (.inr rfl))), v40 _ (.inr (.inl rfl)), h.cb]
  · rw [rd_congr fun q q1 q2 => (k86 q (by omega) (by omega) (by omega)).trans ((k4 q (by omega)).trans
      (k3 q (by omega)))]
    exact s2
  · rw [ap32 _ _ _ _ (by omega), val_congr fun r r1 r2 => k6 r (by omega) (by omega), s5]; rfl
  · rw [ap32 _ _ _ _ (by omega), w6]; rfl
  · rw [val_congr fun r r1 r2 => k86 r (by omega) (by omega) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [val_congr fun r r1 r2 => k40 r (by omega) (by omega) (by omega) (by omega) (by omega), h.vv i hi]
    · exact v4
  · rw [rd_congr fun r r1 r2 => k86 r (by omega) (by omega) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [rd_congr fun r r1 r2 => k40 r (by omega) (by omega) (by omega) (by omega) (by omega), h.raw i hi]
    · rw [rd_congr fun r r1 r2 => (k4 r (by omega)).trans (k3 r (by omega))]; exact r2
  · obtain ⟨o0, o1, o2, o3, o4⟩ := q1
    rw [k86 q q0 o0 o1, k40 q q0 o0 o2 (by omega) (by omega)]
    exact h.keep q q0 ⟨o0, o1, o2, by omega, by omega⟩

open Dreggference.Evm.P3AirCommon in
/-- **The wiring rounds**: from the claim `σ0`, the weight `W0`, `pos = p1`, `bytes = 48` and the
state `s`, the loop leaves the claim, weight, challenges and copied states after `n` rounds. -/
theorem wire_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) {n p1 Y : Nat} {z s : Bytes} {σ0 W0 : F} {M : Nat → UInt8}
    (hz : rd M 0x7f7 9 = z) (hT : Rows 0x2400 M) (hn : n ≤ 24) (hY : Y + 24 * n ≤ 0x1100)
    (hp1 : p1 + 48 * n < 2 ^ 32) (hpos : val M 0x420 = p1) (hb : val M 0x440 = 48)
    (hs : rd M 0x800 32 = s) (hsig : val M 0x480 = rep σ0) (hwt : val M 0x4a0 = rep W0) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ V2 n p1 Y z s ctx.calldata σ0 W0 M G n) R (loop n (wireBody Y)) := by
  refine loop_spec hR hE (by omega) (fun j G => V2 n p1 Y z s ctx.calldata σ0 W0 M G j)
    ⟨by omega, val_word _ _ (by decide), ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun q _ q1 => up_apart _ _ _ _ (by unfold Out at q1; omega)⟩
    (fun j G h => ⟨h.cj, h.le⟩) fun j G hj h => wire_pass hR hE hfn hrank hz hT hn hY hp1 h hj
  · rw [ap32 _ _ _ _ (by omega), hpos]; rfl
  · rw [ap32 _ _ _ _ (by omega), hb]
  · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)), hs]; rfl
  · rw [ap32 _ _ _ _ (by omega), hsig]; rfl
  · rw [ap32 _ _ _ _ (by omega), hwt]; rfl

end Wire

#assert_std_axioms wire_pass wire_loop

end Dreggference.Evm.P3AirInner
