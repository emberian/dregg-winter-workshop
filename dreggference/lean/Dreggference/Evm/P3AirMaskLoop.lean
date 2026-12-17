-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirAdvance

/-!
# The masks' rolling round claim the AIR verifiers compute

`P3AirCommon.maskWeight n fields` runs, after the field table `E` is at `aux`, the loop
`loop n [put t u_j, put bytes …, advance 32 eMload]`: round `j` reduces the running claim with the
packet `maskPacket E j` (words `3 … 7` for round 0, `5 + 3j … 7 + 3j` after) at the point
coordinate `u_j`. That is the rolling blinding term `blind (maskPacket E) 0 zero u` of the
masks' closed form.

* `acc`, `blind_acc`: the claim after `j` rounds, and `blind` as that claim after all of them;
* `round_pass`, `rounds_spec`: one round, and the loop from claim zero.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirMaskLoop
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3WideRead (hp hq)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3WideLine (hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big shl_mod)
open Dreggference.Evm.P3AirAdvance (ws InMem AdvOut Scr mask_round)
open Dreggference.Evm.NativePaymentSound (Packet expand expand_shift blind)
open Dreggference.Evm.P3MaskClosed (maskPacket)
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## The rolling claim -/

/-- The claim after `j` rounds with the packets `p` at the coordinates `u`. -/
def acc (p : Nat → Packet F) (u : List F) : Nat → F
  | 0 => zero
  | j + 1 => add (mul (acc p u j) (u.getD j zero)) ((expand (p j) zero).eval (u.getD j zero))

theorem blind_acc (p : Nat → Packet F) (u : List F) :
    ∀ j, j ≤ u.length → blind p 0 zero u = blind p j (acc p u j) (u.drop j)
  | 0, _ => rfl
  | j + 1, h => by
    rw [blind_acc p u j (by omega), List.drop_eq_getElem_cons (by omega)]
    show _ = blind p (j + 1) (add (mul (acc p u j) (u.getD j zero)) ((expand (p j) zero).eval (u.getD j zero))) _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rfl

/-- **The rolling blinding term is the claim after every round.** -/
theorem blind_eq (p : Nat → Packet F) (u : List F) : blind p 0 zero u = acc p u u.length := by
  rw [blind_acc p u u.length (Nat.le_refl _), List.drop_length]; rfl

/-- Where round `j`'s packet starts in the field table, and its words. -/
def base (j : Nat) : Nat := if j = 0 then 3 else 5 + 3 * j
def deg (j : Nat) : Nat := if j = 0 then 5 else 3

theorem base_succ (j : Nat) : base (j + 1) = base j + deg j := by
  unfold base deg
  rw [ite_eq_right (Nat.succ_ne_zero j)]
  by_cases h : j = 0
  · rw [ite_eq_left h, ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_right h]; omega

theorem packet_eq (E : Nat → F) (j : Nat) :
    maskPacket E j = ⟨E (base j), ws (fun k => E (base j + k)) (deg j) 1⟩ := by
  unfold maskPacket base deg ws
  split
  · rfl
  · show (⟨E (5 + 3 * j), [E (6 + 3 * j), E (7 + 3 * j)]⟩ : Packet F) =
      ⟨E (5 + 3 * j), [E (5 + 3 * j + (1 + 0)), E (5 + 3 * j + (1 + 1))]⟩
    rw [show 5 + 3 * j + (1 + 0) = 6 + 3 * j by omega, show 5 + 3 * j + (1 + 1) = 7 + 3 * j by omega]

/-- One round of `acc` is `expand` at the running claim. -/
theorem acc_succ (p : Nat → Packet F) (u : List F) (j : Nat) :
    acc p u (j + 1) = (expand (p j) (acc p u j)).eval (u.getD j zero) := by
  have := expand_shift (p j) zero (acc p u j) (u.getD j zero)
  rw [zero_add] at this
  rw [this, acc, add_comm, mul_comm]

/-! ## Straight-line steps -/

theorem pstep_iszero (cd : Bytes) (G : Nat → UInt8) (a : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x15) (G, a :: st) = some (G, (if a = 0 then 1 else 0) :: st) := rfl

theorem pstep_mul (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x02) (G, a :: b :: st) = some (G, (a * b) % 2 ^ 256 :: st) := rfl

open Dreggference.Evm.P3AirCommon in
theorem bytes_run (cd : Bytes) (G : Nat → UInt8) (j : Nat) (hj : val G 0x400 = j) :
    prun cd (put 0x440 (EvmDsl.eAdd (c 96) (EvmDsl.eMul (c 64) (EvmDsl.eIsZero (g 0x400))))) (G, []) =
      some (upd G 0x440 (word (32 * deg j)), []) := by
  simp only [put, g, c, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.eMul, EvmDsl.eIsZero, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, P3RoundShifts.pstep_add', pstep_iszero, pstep_mul, hj,
    small_mod (x := 0x440) (by decide), small_mod (x := 0x400) (by decide),
    small_mod (x := 64) (by decide), small_mod (x := 96) (by decide)]
  unfold deg
  by_cases e : j = 0
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]

/-! ## The rounds -/

/-- Outside the slots the rounds write: `j`, `pos`, `bytes`, `t`, `sigma` and the round's own. -/
def RoundOut (q : Nat) : Prop := (q < 0x400 ∨ 0x4a0 ≤ q) ∧ (q < 0x500 ∨ 0x580 ≤ q)

section Rounds
variable (n : Nat) (E : Nat → F) (u : List F) (M : Nat → UInt8)

/-- What the rounds read from the memory `M` they start on: the field table and the point. -/
structure Fit : Prop where
  hE : ∀ f, f < 3 * n + 5 → val M (0x1900 + 32 * f) = rep (E f)
  hu : ∀ j, j < n → val M (0xd00 + 32 * j) = rep (u.getD j zero)
  n1 : n ≤ 40

/-- After `j` rounds. -/
structure In (G : Nat → UInt8) (j : Nat) : Prop where
  le : j ≤ n
  cj : val G 0x400 = j
  cp : val G 0x420 = 0x1900 + 32 * base j
  cs : val G 0x480 = rep (acc (maskPacket E) u j)
  keep : ∀ q, 96 ≤ q → RoundOut q → G q = M q

variable {n E u M}
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem base_le {j : Nat} (h : j < n) : base j + deg j ≤ 3 * n + 5 := by
  unfold base deg; split <;> omega

open Dreggference.Evm.P3AirCommon in
/-- **One round**: the claim after `j` rounds becomes the claim after `j + 1`. -/
theorem round_pass (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fit n E u M) {G : Nat → UInt8} {j : Nat} (h : In n E u M G j) (hj : j < n) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ In n E u M G' (j + 1)) R
      (EvmDsl.seqList [put 0x460 (entry 0xd00 (g 0x400)),
        put 0x440 (EvmDsl.eAdd (c 96) (EvmDsl.eMul (c 64) (EvmDsl.eIsZero (g 0x400)))),
        advance 32 EvmDsl.eMload, inc 0x400 1]) := by
  have hn := hf.n1
  have hb := base_le hj
  have hdeg : 3 ≤ deg j ∧ deg j ≤ 5 := by unfold deg; split <;> omega
  have hbj : base j ≤ 3 * n + 2 := by omega
  -- `t ← u_j`
  have vu : val G (0xd00 + 32 * j) = rep (u.getD j zero) := by
    rw [val_congr fun r r1 r2 => h.keep r (by omega) ⟨by omega, by omega⟩]; exact hf.hu j hj
  let G1 := upd G 0x460 (word (rep (u.getD j zero)))
  have e1 : prun ctx.calldata (put 0x460 (entry 0xd00 (g 0x400))) (G, []) = some (G1, []) := by
    rw [P3AirMaskTable.entry_run _ _ (by decide) (by decide) (by decide), h.cj, shl_mod j 5 (by omega),
      small_mod (x := 0xd00 + j * 2 ^ 5) (by omega), show 0xd00 + j * 2 ^ 5 = 0xd00 + 32 * j by omega, vu]
  refine hp hR e1 ?_
  -- `bytes ← 32 · deg j`
  have j1 : val G1 0x400 = j := by rw [ap32 _ _ _ _ (by omega), h.cj]
  let G2 := upd G1 0x440 (word (32 * deg j))
  refine hp hR (bytes_run ctx.calldata G1 j j1) ?_
  have k2 : ∀ q, 96 ≤ q → RoundOut q → G2 q = G q := fun q q1 q2 => by
    unfold RoundOut at q2
    show upd (upd G 0x460 _) 0x440 _ q = G q
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  -- the round
  let pos0 := 0x1900 + 32 * base j
  have hW : InMem pos0 (deg j) (fun k => E (base j + k)) G2 := fun k hk => by
    show val G2 (0x1900 + 32 * base j + 32 * k) = _
    rw [val_congr fun r r1 r2 => (k2 r (by omega) ⟨by omega, by omega⟩).trans
      (h.keep r (by omega) ⟨by omega, by omega⟩),
      show 0x1900 + 32 * base j + 32 * k = 0x1900 + 32 * (base j + k) by omega]
    exact hf.hE _ (by omega)
  have vp2 : val G2 0x420 = pos0 := by
    show val (upd (upd G 0x460 _) 0x440 _) 0x420 = _
    rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), h.cp]
  have vb2 : val G2 0x440 = 32 * deg j := val_word _ _ (by omega)
  have vs2 : val G2 0x480 = rep (acc (maskPacket E) u j) := by
    show val (upd (upd G 0x460 _) 0x440 _) 0x480 = _
    rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), h.cs]
  have vt2 : val G2 0x460 = rep (u.getD j zero) := by
    show val (upd (upd G 0x460 _) 0x440 _) 0x460 = _
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (rep_lt _)]
  refine hoare_seq (mask_round hR hE hfn hrank (by omega) (by omega) (by omega) hW vp2 vb2 vs2 vt2)
    (P3OrdinaryRun.hoare_ex fun G3 => hoare_and' fun h3 => ?_)
  have j3 : val G3 0x400 = j := by
    rw [val_congr fun r r1 r2 => h3.2.2 r (by omega) ⟨by unfold Scr; omega, by omega, by omega⟩]
    show val (upd (upd G 0x460 _) 0x440 _) 0x400 = _
    rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), h.cj]
  -- `j ← j + 1`
  refine hq hR (P3OrdinaryNibble.incS_run ctx.calldata G3 0x400 1 (by decide) []) fun s hs => ⟨_, hs, ?_⟩
  unfold P3OrdinaryNibble.bump
  rw [j3]
  refine ⟨by omega, val_word _ _ (Nat.lt_of_lt_of_le (by omega) big) |>.trans (small_mod (by omega)), ?_, ?_,
    fun q q1 q2 => ?_⟩
  · rw [ap32 _ _ _ _ (by omega), h3.2.1, base_succ]; omega
  · rw [ap32 _ _ _ _ (by omega), h3.1, acc_succ, packet_eq, Nat.add_zero]
  · have q2' := q2; unfold RoundOut at q2'
    rw [up_apart _ _ _ _ (by omega), h3.2.2 q q1 ⟨by unfold Scr; omega, by omega, by omega⟩, k2 q q1 q2]
    exact h.keep q q1 q2

open Dreggference.Evm.P3AirCommon in
/-- **The rounds**: from claim zero at `sigma` and `pos = aux + 96`, the loop leaves the claim
after all `n` rounds at `sigma`. -/
theorem rounds_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fit n E u M) (hp0 : val M 0x420 = 0x1900 + 96) (hs0 : val M 0x480 = 0) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ val G 0x480 = rep (acc (maskPacket E) u n) ∧
        ∀ q, 96 ≤ q → RoundOut q → G q = M q) R
      (loop n [put 0x460 (entry 0xd00 (g 0x400)),
        put 0x440 (EvmDsl.eAdd (c 96) (EvmDsl.eMul (c 64) (EvmDsl.eIsZero (g 0x400)))),
        advance 32 EvmDsl.eMload]) := by
  have hn := hf.n1
  have e0 : prun ctx.calldata (put 0x400 (c 0)) (M, []) = some (upd M 0x400 (word 0), []) := by
    simp only [put, c, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mstore, small_mod (x := 0) (by decide), small_mod (x := 0x400) (by decide)]
  have i0 : In n E u M (upd M 0x400 (word 0)) 0 := by
    refine ⟨Nat.zero_le _, val_word _ _ (by decide), ?_, ?_, fun q q1 q2 => up_apart _ _ _ _ (by
      unfold RoundOut at q2; omega)⟩
    · rw [ap32 _ _ _ _ (by omega), hp0]; rfl
    · rw [ap32 _ _ _ _ (by omega), hs0]; exact P3OrdinaryFront.rep_zero.symm
  show EvmHoare _ _ _ _ _ _ _ (.seq (put 0x400 (c 0)) _)
  refine hp hR e0 ?_
  refine hoare_weaken (P := fun s => ∃ G j, Line w G [] s ∧ In n E u M G j)
    (fun s hs => ⟨_, 0, hs, i0⟩) (fun _ h => h) (fun _ h => h) ?_
  refine hoare_while hR hE (Ib := fun s => ∃ G j, Line w G [] s ∧ In n E u M G j ∧ j < n)
    (fun s t' ⟨G, j, hs, ha⟩ k e => ⟨G, j, line_stable w G [] s t' hs k e, ha⟩) ?_ ?_
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
    intro s ⟨hs, hd⟩
    have := hd.le
    refine P3OrdinaryNibble.cond_branch hR
      (P3OrdinaryNibble.ltN_run ctx.calldata G 0x400 n (by decide) (by omega))
      (fun hc t' ht => ⟨G, j, ht, hd, ?_⟩) (fun hc t' ht => ⟨G, ht, ?_, fun q q1 q2 => hd.keep q q1 q2⟩) s hs
    · rw [hd.cj] at hc
      exact Classical.byContradiction fun hn' => hc (by rw [ite_eq_right (by omega)])
    · rw [hd.cj] at hc
      have : j = n := Classical.byContradiction fun hn' => by
        rw [ite_eq_left (by omega)] at hc; exact absurd hc (by decide)
      subst this; exact hd.cs
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
    intro s ⟨hs, hd, hj⟩
    exact hoare_weaken (fun _ h => h) (fun t' ⟨G', ht, hg⟩ => ⟨G', j + 1, ht, hg⟩) (fun _ h => h)
      (round_pass hR hE hfn hrank hf hd hj) s hs

end Rounds

#assert_std_axioms blind_eq round_pass rounds_spec

end Dreggference.Evm.P3AirMaskLoop
