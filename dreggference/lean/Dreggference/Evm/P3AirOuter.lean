-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirRounds

/-!
# The end of the AIR verifiers' gate reduction

After the gate rounds, `outer` absorbs the three endpoint words at call-data byte `q0`, copies the
state's first 24 bytes to `raw + X`, squeezes `γ`, squeezes `η` from a fresh state, reads the
endpoint words `a, b, d` and replaces the claim `σ` by `η (σ + W (a b + d)) + (a + γ (b + γ d))`,
`W` the gate-equality weight.

* `putF_run`: `put dst (readF (c q))` stores the call-data element at `q`;
* `sigO`: the new claim; `tail_spec`.

S03 has `q0 = 2016`, `X = 1080`; ExitP `q0 = 1688 + extra`, `X = 960`.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirOuter
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart rd_upd_word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt)
open Dreggference.Evm.P3WideRead (hp hq Rows readV_eq)
open Dreggference.Evm.P3WideLine (Fx Ln Good Agree ln_spec hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3AirTranscript
open Dsig.Piop CommRingOps
set_option autoImplicit false

section Steps
open Dreggference.Evm.P3AirCommon
variable (cd : Bytes) (G : Nat → UInt8)

/-- **`put dst (readF (c q))`** stores the element whose limbs the call data holds at `q`. -/
theorem putF_run (hT : Rows 0x2400 G) (dst q : Nat) (hd : dst < 2 ^ 64) (hq : q < 2 ^ 64) :
    prun cd (put dst (readF (c q))) (G, []) = some (upd G dst (word (rep (fld cd q))), []) := by
  have e0 : prun cd (EvmDsl.eCalldataLoad (c q)) (G, []) = some (G, [P3OrdinaryPublic.cdw cd q]) := by
    simp only [c, EvmDsl.eCalldataLoad, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, small_mod hq]; rfl
  have e1 := P3AirFinish.readF_src cd G e0
  rw [readV_eq (T := 0x2400) (by decide) hT (fld_limbs cd q)] at e1
  unfold put EvmDsl.mstore
  simp only [EvmDsl.seqList, prun]
  rw [show readF (c q) = P3Wide.readF 0x2400 (c q) from rfl, e1]
  simp only [Option.bind_some, c, prun_pushNat, P3OrdinaryProg.pstep_mstore, small_mod hd]

theorem mcopy_run (X : Nat) (hX : 0x1300 + X < 2 ^ 64) :
    prun cd (EvmDsl.mcopy (c (raw + X)) (c state) (c 24)) (G, []) =
      some (upd G (0x1300 + X) (rd G 0x800 24), []) := by
  simp only [EvmDsl.mcopy, EvmDsl.seqList, c, raw, state, prun, prun_pushNat, Option.bind_some,
    pstep_mcopy, small_mod hX, small_mod (show 0x800 < 2 ^ 64 by decide),
    small_mod (show 24 < 2 ^ 64 by decide)]

end Steps

/-- The claim after the gate reduction's last step. -/
def sigO (σ W a b d γ η : F) : F :=
  add (mul η (add σ (mul W (add (mul a b) d)))) (add a (mul γ (add b (mul γ d))))

open Dreggference.Evm.P3AirCommon in
/-- The last five stores of `outer`. -/
def closeLn : Ln := .seq [
  .put tmp (.xor (.mul (.ld a) (.ld b)) (.ld d)),
  .put tmp (.xor (.ld sigma) (.mul (.ld wt) (.ld tmp))),
  .put tmp (.mul (.ld eta) (.ld tmp)),
  .put b (.xor (.ld b) (.mul (.ld gamma) (.ld d))),
  .put sigma (.xor (.ld tmp) (.xor (.ld a) (.mul (.ld gamma) (.ld b))))]

open Dreggference.Evm.P3AirCommon in
/-- The end of `outer`. -/
def tail (q0 X : Nat) : List EvmStmt := [
  absorbS (c q0) (c 72), EvmDsl.mcopy (c (raw + X)) (c state) (c 24), squeeze gamma,
  digestS, squeeze eta,
  put a (readF (c q0)), put b (readF (c (q0 + 24))), put d (readF (c (q0 + 48))), closeLn.stmt]

/-- The state after the endpoint words, and after the fresh squeeze. -/
def sG (z s cd : Bytes) (q0 : Nat) : Bytes := hashB (z ++ s ++ cd.sliceD q0 72 0)
def sE (z s cd : Bytes) (q0 : Nat) : Bytes := hashB (z ++ sG z s cd q0)

/-- What the end of `outer` leaves. -/
structure Tail (z s cd : Bytes) (q0 X : Nat) (σ W : F) (M G : Nat → UInt8) : Prop where
  st : rd G 0x800 32 = sE z s cd q0
  raw : rd G (0x1300 + X) 24 = (sG z s cd q0).take 24
  gm : val G 0x4c0 = rep (chal (sG z s cd q0))
  et : val G 0x4e0 = rep (chal (sE z s cd q0))
  cs : val G 0x480 = rep (sigO σ W (fld cd q0) (fld cd (q0 + 24)) (fld cd (q0 + 48))
    (chal (sG z s cd q0)) (chal (sE z s cd q0)))
  keep : ∀ q, 96 ≤ q → (q < 0x480 ∨ 0x4a0 ≤ q) → (q < 0x4c0 ∨ 0x500 ≤ q) → (q < 0x580 ∨ 0x600 ≤ q) →
    (q < 0x800 ∨ 0x8a0 ≤ q) → (q < 0x1300 + X ∨ 0x1300 + X + 24 ≤ q) → G q = M q

section Tail
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **The end of `outer`.** -/
theorem tail_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {q0 X : Nat} (hq : q0 + 72 < 2 ^ 32) (hX : X + 24 ≤ 0x1100) {z s : Bytes} {σ W : F}
    {M : Nat → UInt8} (hz : rd M 0x7f7 9 = z) (hT : Rows 0x2400 M) (hs : rd M 0x800 32 = s)
    (hsig : val M 0x480 = rep σ) (hwt : val M 0x4a0 = rep W) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ Tail z s ctx.calldata q0 X σ W M G) R (EvmDsl.seqList (tail q0 X)) := by
  -- absorb the endpoint words
  have e1 := absorb_run ctx.calldata M (pure_c ctx.calldata M (n := q0) (by omega))
    (pure_c ctx.calldata M (n := 72) (by decide)) (by decide)
  rw [hz, hs] at e1
  obtain ⟨G1, hG1, e1⟩ : ∃ G1, G1 = upd (upd M 0x820 (ctx.calldata.sliceD q0 72 0)) 0x800
      (sG z s ctx.calldata q0) ∧ prun ctx.calldata (absorbS (P3AirCommon.c q0) (P3AirCommon.c 72)) (M, []) =
        some (G1, []) := ⟨_, rfl, e1⟩
  have hl1 : (sG z s ctx.calldata q0).length = 32 := hashB_length _
  have k1 : ∀ q, (q < 0x800 ∨ 0x8a0 ≤ q) → G1 q = M q := fun q hq => by
    rw [hG1, P3OrdinaryRun.upd_apart _ _ _ (by rw [hl1]; omega),
      P3OrdinaryRun.upd_apart _ _ _ (by rw [sliceD_length]; omega)]
  have s1 : rd G1 0x800 32 = sG z s ctx.calldata q0 := by rw [hG1, ← hl1, rd_upd_same]
  -- copy the state's first 24 bytes to `raw + X`
  obtain ⟨G2, hG2, e2⟩ : ∃ G2, G2 = upd G1 (0x1300 + X) (rd G1 0x800 24) ∧
      prun ctx.calldata (EvmDsl.mcopy (P3AirCommon.c (P3AirCommon.raw + X)) (P3AirCommon.c P3AirCommon.state)
        (P3AirCommon.c 24)) (G1, []) = some (G2, []) := ⟨_, rfl, mcopy_run ctx.calldata G1 X (by omega)⟩
  have k2 : ∀ q, (q < 0x1300 + X ∨ 0x1300 + X + 24 ≤ q) → G2 q = G1 q := fun q hq => by
    rw [hG2, P3OrdinaryRun.upd_apart _ _ _ (by rw [rd_length]; exact hq)]
  have r2 : rd G2 (0x1300 + X) 24 = (sG z s ctx.calldata q0).take 24 := by
    have e := rd_upd_same G1 (0x1300 + X) (rd G1 0x800 24)
    rw [rd_length] at e
    rw [hG2, e, P3AirRounds.rd24, s1]
  have s2 : rd G2 0x800 32 = sG z s ctx.calldata q0 := by
    rw [rd_congr fun q q1 q2 => k2 q (by omega)]; exact s1
  have T2 : Rows 0x2400 G2 := rows_keep hT fun q hq => (k2 q (by omega)).trans (k1 q (by omega))
  -- `γ`
  have e3 := squeeze_run ctx.calldata G2 T2 (dst := 0x4c0) (by decide)
  rw [s2] at e3
  obtain ⟨G3, hG3, e3⟩ : ∃ G3, G3 = upd G2 0x4c0 (word (rep (chal (sG z s ctx.calldata q0)))) ∧
      prun ctx.calldata (P3AirCommon.squeeze P3AirCommon.gamma) (G2, []) = some (G3, []) := ⟨_, rfl, e3⟩
  have k3 : ∀ q, (q < 0x4c0 ∨ 0x4e0 ≤ q) → G3 q = G2 q := fun q hq => by rw [hG3]; exact up_apart _ _ _ _ hq
  -- a fresh state
  have e4 := digest_run ctx.calldata G3
  rw [rd_congr fun q q1 q2 => (k3 q (by omega)).trans ((k2 q (by omega)).trans (k1 q (by omega))), hz,
    rd_congr fun q q1 q2 => k3 q (by omega), s2] at e4
  obtain ⟨G4, hG4, e4⟩ : ∃ G4, G4 = upd G3 0x800 (sE z s ctx.calldata q0) ∧
      prun ctx.calldata digestS (G3, []) = some (G4, []) := ⟨_, rfl, e4⟩
  have hl4 : (sE z s ctx.calldata q0).length = 32 := hashB_length _
  have k4 : ∀ q, (q < 0x800 ∨ 0x820 ≤ q) → G4 q = G3 q := fun q hq => by
    rw [hG4, P3OrdinaryRun.upd_apart _ _ _ (by rw [hl4]; omega)]
  have s4 : rd G4 0x800 32 = sE z s ctx.calldata q0 := by rw [hG4, ← hl4, rd_upd_same]
  have T4 : Rows 0x2400 G4 := rows_keep T2 fun q hq => (k4 q (by omega)).trans (k3 q (by omega))
  -- `η`
  have e5 := squeeze_run ctx.calldata G4 T4 (dst := 0x4e0) (by decide)
  rw [s4] at e5
  obtain ⟨G5, hG5, e5⟩ : ∃ G5, G5 = upd G4 0x4e0 (word (rep (chal (sE z s ctx.calldata q0)))) ∧
      prun ctx.calldata (P3AirCommon.squeeze P3AirCommon.eta) (G4, []) = some (G5, []) := ⟨_, rfl, e5⟩
  have k5 : ∀ q, (q < 0x4e0 ∨ 0x500 ≤ q) → G5 q = G4 q := fun q hq => by rw [hG5]; exact up_apart _ _ _ _ hq
  have T5 : Rows 0x2400 G5 := rows_keep T4 fun q hq => k5 q (by omega)
  -- the endpoint words
  obtain ⟨G6, hG6, e6⟩ : ∃ G6, G6 = upd G5 0x580 (word (rep (fld ctx.calldata q0))) ∧
      prun ctx.calldata (P3AirCommon.put P3AirCommon.a (P3AirCommon.readF (P3AirCommon.c q0))) (G5, []) =
        some (G6, []) := ⟨_, rfl, putF_run ctx.calldata G5 T5 0x580 q0 (by decide) (by omega)⟩
  have T6 : Rows 0x2400 G6 := rows_keep T5 fun q hq => by rw [hG6]; exact up_apart _ _ _ _ (by omega)
  obtain ⟨G7, hG7, e7⟩ : ∃ G7, G7 = upd G6 0x5a0 (word (rep (fld ctx.calldata (q0 + 24)))) ∧
      prun ctx.calldata (P3AirCommon.put P3AirCommon.b (P3AirCommon.readF (P3AirCommon.c (q0 + 24)))) (G6, []) =
        some (G7, []) := ⟨_, rfl, putF_run ctx.calldata G6 T6 0x5a0 (q0 + 24) (by decide) (by omega)⟩
  have T7 : Rows 0x2400 G7 := rows_keep T6 fun q hq => by rw [hG7]; exact up_apart _ _ _ _ (by omega)
  obtain ⟨G8, hG8, e8⟩ : ∃ G8, G8 = upd G7 0x5c0 (word (rep (fld ctx.calldata (q0 + 48)))) ∧
      prun ctx.calldata (P3AirCommon.put P3AirCommon.d (P3AirCommon.readF (P3AirCommon.c (q0 + 48)))) (G7, []) =
        some (G8, []) := ⟨_, rfl, putF_run ctx.calldata G7 T7 0x5c0 (q0 + 48) (by decide) (by omega)⟩
  -- every byte from `G8` back to `M` outside what the steps wrote
  have k8 : ∀ q, (q < 0x580 ∨ 0x5e0 ≤ q) → G8 q = G5 q := fun q hq => by
    rw [hG8, hG7, hG6, up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  have k80 : ∀ q, (q < 0x4c0 ∨ 0x500 ≤ q) → (q < 0x580 ∨ 0x5e0 ≤ q) → (q < 0x800 ∨ 0x8a0 ≤ q) →
      (q < 0x1300 + X ∨ 0x1300 + X + 24 ≤ q) → G8 q = M q := fun q q1 q2 q3 q4 =>
    (k8 q q2).trans ((k5 q (by omega)).trans ((k4 q (by omega)).trans ((k3 q (by omega)).trans
      ((k2 q q4).trans (k1 q q3)))))
  have va : val G8 0x580 = rep (fld ctx.calldata q0) := by
    rw [hG8, hG7, ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), hG6]; exact val_word _ _ (rep_lt _)
  have vb : val G8 0x5a0 = rep (fld ctx.calldata (q0 + 24)) := by
    rw [hG8, ap32 _ _ _ _ (by omega), hG7]; exact val_word _ _ (rep_lt _)
  have vd : val G8 0x5c0 = rep (fld ctx.calldata (q0 + 48)) := by rw [hG8]; exact val_word _ _ (rep_lt _)
  have vg : val G8 0x4c0 = rep (chal (sG z s ctx.calldata q0)) := by
    rw [val_congr fun r r1 r2 => (k8 r (by omega)).trans ((k5 r (by omega)).trans (k4 r (by omega))), hG3]
    exact val_word _ _ (rep_lt _)
  have ve : val G8 0x4e0 = rep (chal (sE z s ctx.calldata q0)) := by
    rw [val_congr fun r r1 r2 => k8 r (by omega), hG5]; exact val_word _ _ (rep_lt _)
  have vs : val G8 0x480 = rep σ := by
    rw [val_congr fun r r1 r2 => k80 r (by omega) (by omega) (by omega) (by omega), hsig]
  have vw : val G8 0x4a0 = rep W := by
    rw [val_congr fun r r1 r2 => k80 r (by omega) (by omega) (by omega) (by omega), hwt]
  refine hp hR e1 (hp hR e2 (hp hR e3 (hp hR e4 (hp hR e5 (hp hR e6 (hp hR e7 (hp hR e8 ?_)))))))
  -- the five stores
  let ρ : Nat → F := fun q => if q = 0x580 then fld ctx.calldata q0 else if q = 0x5a0 then
    fld ctx.calldata (q0 + 24) else if q = 0x5c0 then fld ctx.calldata (q0 + 48) else if q = 0x480 then σ else
    if q = 0x4a0 then W else if q = 0x4c0 then chal (sG z s ctx.calldata q0) else chal (sE z s ctx.calldata q0)
  have hA : Agree G8 ρ [0x580, 0x5a0, 0x5c0, 0x480, 0x4a0, 0x4c0, 0x4e0] := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [va]; rfl
    · rw [vb]; rfl
    · rw [vd]; rfl
    · rw [vs]; rfl
    · rw [vw]; rfl
    · rw [vg]; rfl
    · rw [ve]; rfl
  refine hoare_weaken (fun _ h => h) (fun t ⟨G9, ht, hA9, hF9⟩ => ⟨G9, ht, ?_⟩) (fun _ h => h)
    (ln_spec hR hfn hrank closeLn _ (by decide) (by decide) hA)
  have k9 : ∀ q, 96 ≤ q → (q < 0x480 ∨ 0x4a0 ≤ q) → (q < 0x5a0 ∨ 0x5c0 ≤ q) → (q < 0x5e0 ∨ 0x600 ≤ q) →
      G9 q = G8 q := fun q q0 q1 q2 q3 => hF9 q q0 fun a ha => by
    simp only [closeLn, P3WideLine.Ln.writes, P3WideLine.Ln.writess, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [P3AirCommon.tmp, P3AirCommon.b,
      P3AirCommon.sigma] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q q0 q1 q2 q3 q4 q5 => ?_⟩
  · rw [rd_congr fun q q1 q2 => (k9 q (by omega) (by omega) (by omega) (by omega)).trans
      ((k8 q (by omega)).trans (k5 q (by omega)))]
    exact s4
  · rw [rd_congr fun q q1 q2 => (k9 q (by omega) (by omega) (by omega) (by omega)).trans
      ((k8 q (by omega)).trans ((k5 q (by omega)).trans ((k4 q (by omega)).trans (k3 q (by omega)))))]
    exact r2
  · rw [val_congr fun r r1 r2 => k9 r (by omega) (by omega) (by omega) (by omega), vg]
  · rw [val_congr fun r r1 r2 => k9 r (by omega) (by omega) (by omega) (by omega), ve]
  · have := hA9 0x480 (by decide)
    rw [this]
    rfl
  · rw [k9 q q0 q1 (by omega) (by omega), k80 q q2 (by omega) q4 q5]

#assert_std_axioms putF_run mcopy_run tail_spec

end Tail

end Dreggference.Evm.P3AirOuter
