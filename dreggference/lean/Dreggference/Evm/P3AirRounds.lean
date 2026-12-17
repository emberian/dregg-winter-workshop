-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirChallenges

/-!
# The AIR verifiers' gate sumcheck rounds

`outer`'s second loop runs, for `j < n`, round `j` of the gate sumcheck: it absorbs the round's
compact packet (five words for round 0, three after; 24 bytes each, from call-data byte
`p0 + 24 off j`), copies the state's first 24 bytes to `raw + 24 j`, squeezes the round's
challenge `u_j` into `t` (round 0 requires its word to exceed one), stores it at `u + 32 j`,
multiplies the gate-equality weight by `1 + r_j + u_j`, and reduces the claim with the packet at
`u_j` (`P3AirAdvance.advance_spec` over `readF`).

* `off`, `uS`, `uC`, `pk`, `sigU`, `wtU`: the packets' word offsets, the transcript states, the
  challenges, the packets, the claim and the weight after `j` rounds, all functions of the call
  data and the state the rounds start from;
* `round_pass`, `rounds_loop`.

Partial correctness: any exceptional halt is allowed; a `must` that fails reverts.
-/

namespace Dreggference.Evm.P3AirRounds
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart rd_upd_word scratch scratch_frame times_tail)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add product_rep)
open Dreggference.Evm.P3WideRead (hp hq Rows)
open Dreggference.Evm.P3WideLine (hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3AirAdvance (ws AdvOut Scr)
open Dreggference.Evm.P3AirMaskLoop (deg)
open Dreggference.Evm.NativePaymentSound (expand)
open Dreggference.Evm.P3AirTranscript
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## The rounds' values -/

/-- Round `j`'s packet starts `off j` words into the rounds' call data. -/
def off : Nat → Nat
  | 0 => 0
  | j + 1 => off j + deg j

section Values
variable (z s cd : Bytes) (p0 : Nat)

/-- The call-data bytes round `j` absorbs. -/
def packetB (j : Nat) : Bytes := cd.sliceD (p0 + 24 * off j) (24 * deg j) 0

/-- The state after `j` rounds. -/
def uS : Nat → Bytes
  | 0 => s
  | j + 1 => hashB (z ++ uS j ++ packetB cd p0 j)

/-- Round `j`'s challenge. -/
def uC (j : Nat) : F := chal (uS z s cd p0 (j + 1))

/-- Word `k` of round `j`'s packet. -/
def pk (j k : Nat) : F := fld cd (p0 + 24 * off j + 24 * k)

/-- The claim after `j` rounds. -/
def sigU : Nat → F
  | 0 => zero
  | j + 1 => (expand ⟨pk cd p0 j 0, ws (pk cd p0 j) (deg j) 1⟩ (sigU j)).eval (uC z s cd p0 j)

/-- The gate-equality weight after `j` rounds, with the point `r`. -/
def wtU (r : Nat → F) : Nat → F
  | 0 => one
  | j + 1 => mul (wtU r j) (add one (add (r j) (uC z s cd p0 j)))

end Values

theorem deg_le (j : Nat) : 3 ≤ deg j ∧ deg j ≤ 5 := by unfold deg; split <;> omega

theorem off_le (j : Nat) : off j ≤ 5 * j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => show off j + deg j ≤ 5 * (j + 1); have := deg_le j; omega

/-! ## Straight-line steps -/

section Steps
open Dreggference.Evm.P3AirCommon
variable (cd : Bytes) (G : Nat → UInt8)

theorem bytes_run (j : Nat) (hj : val G 0x400 = j) :
    prun cd (put 0x440 (EvmDsl.eAdd (c 72) (EvmDsl.eMul (c 48) (EvmDsl.eIsZero (g 0x400))))) (G, []) =
      some (upd G 0x440 (word (24 * deg j)), []) := by
  simp only [put, g, c, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.eMul, EvmDsl.eIsZero, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, pstep_add, P3AirMaskLoop.pstep_iszero, pstep_mul, hj,
    small_mod (x := 0x440) (by decide), small_mod (x := 0x400) (by decide),
    small_mod (x := 48) (by decide), small_mod (x := 72) (by decide)]
  unfold deg
  by_cases e : j = 0
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]

/-- The word `1 + r_j + t`. -/
theorem eqw_run (j : Nat) (hj : val G 0x400 = j) (hb : 0xa00 + 32 * j < 2 ^ 64) :
    prun cd (EvmDsl.eXor (c 1) (EvmDsl.eXor (entry 0xa00 (g 0x400)) (g 0x460))) (G, []) =
      some (G, [1 ^^^ (val G (0xa00 + 32 * j) ^^^ val G 0x460)]) := by
  have e := slot_run cd G 0xa00 0x400 (by decide) (by decide) [val G 0x460]
  rw [hj, slot_val _ _ hb] at e
  simp only [entry, EvmDsl.eXor, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun, g, c,
    prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload, P3AirMaskTable.pstep_xor,
    small_mod (x := 0x460) (by decide), small_mod (x := 1) (by decide)] at e ⊢
  rw [e]
  rfl

end Steps

/-! ## Hoare steps -/

section Hoare
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

open Dreggference.Evm.P3AirCommon in
/-- **A store of a product** of two words that straight-line code pushes. -/
theorem put_times (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {X Y : EvmStmt} {G : Nat → UInt8} {x y : F}
    (hX : prun ctx.calldata X (G, []) = some (G, [rep x])) (hY : prun ctx.calldata Y (G, []) = some (G, [rep y]))
    {dst : Nat} (hd : dst < 2 ^ 64) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ val G' dst = rep (mul x y) ∧
        ∀ q, 96 ≤ q → (q < dst ∨ dst + 32 ≤ q) → G' q = G q) R (put dst (times X Y)) := by
  have hY' := Dreggference.Evm.P3AirRead.prun_extend ctx.calldata [rep x] Y hY
  show EvmHoare _ _ _ _ _ _ _ (.seq (.seq X (.seq Y _)) (.seq (EvmDsl.pushNat dst) (.prim (.coreOp 0x52))))
  refine hoare_seq (hp hR hX (hp hR hY' (times_tail hR hfn hrank (rep_lt x) (rep_lt y) []))) ?_
  rw [product_rep]
  refine hq hR (P3AirAdvance.store_run ctx.calldata _ dst _ hd) fun s hs => ⟨_, hs, val_word _ _ (rep_lt _),
    fun q q1 q2 => ?_⟩
  rw [up_apart _ _ _ _ q2, scratch_frame _ _ _ _ q1]

open Dreggference.Evm.P3AirCommon in
/-- **`whenDo cond (must x n)`** over pure words: it continues on the same memory, or reverts. -/
theorem when_must (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o) {G : Nat → UInt8} {cond x : EvmStmt}
    {a b : Nat} (hc : prun ctx.calldata cond (G, []) = some (G, [a]))
    (hx : prun ctx.calldata x (G, []) = some (G, [b])) (n : Nat) (hn : n < 2 ^ 64) :
    EvmHoare fns ctx rank hidden (Line w G []) (Line w G []) R (EvmDsl.whenDo cond (must x n)) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq cond (.ifNz (must x n) .skip))
  refine hoare_seq (P3OrdinaryNibble.cond_branch hR hc (Ib := Line w G []) (Q := Line w G [])
    (fun _ t ht => ht) (fun _ t ht => ht)) ?_
  refine hoare_if hR (line_stable w G []) ?_ (Tactics.hoare_skip fun _ h => h)
  refine hoare_weaken (fun _ h => h) (fun t ⟨G', hG, ht, _⟩ => hG ▸ ht) (fun _ h => h)
    (P3AirFinish.must_spec (Q := fun G' => G' = G) (P := fun _ => True) hR hRev n hn ?_)
  exact hq hR hx fun t ht => ⟨G, b, rfl, trivial, ht⟩

end Hoare

#assert_std_axioms bytes_run eqw_run put_times when_must

/-! ## The rounds -/

theorem rd24 (G : Nat → UInt8) (a : Nat) : rd G a 24 = (rd G a 32).take 24 := by
  rw [show (32 : Nat) = 24 + 8 from rfl, rd_split, List.take_left' (rd_length _ _ _)]

open Dreggference.Evm.P3AirCommon in
/-- The second loop's body. -/
def roundBody : List EvmStmt := [
  put bytes (EvmDsl.eAdd (c 72) (EvmDsl.eMul (c 48) (EvmDsl.eIsZero (g j)))),
  absorbS (g pos) (g bytes), save 0, squeeze t,
  EvmDsl.whenDo (EvmDsl.eIsZero (g j)) (must (EvmDsl.eGt (g t) (c 1)) 1),
  EvmDsl.mstore (slot u (g j)) (g t),
  put wt (times (g wt) (EvmDsl.eXor (c 1) (EvmDsl.eXor (entry r (g j)) (g t)))),
  advance 24 readF]

/-- Outside every byte `j` rounds wrote: the slots `j … coef`, the state and the bytes it absorbs,
the `u` slots and the copied states. -/
def Out (j q : Nat) : Prop :=
  (q < 0x400 ∨ 0x580 ≤ q) ∧ (q < 0x800 ∨ 0x898 ≤ q) ∧ (q < 0xd00 ∨ 0xd00 + 32 * j ≤ q) ∧
    (q < 0x1300 ∨ 0x1300 + 24 * j ≤ q)

/-- After `j` rounds, from the memory `M`. -/
structure U2 (n p0 : Nat) (z s cd : Bytes) (rr : Nat → F) (M G : Nat → UInt8) (j : Nat) : Prop where
  le : j ≤ n
  cj : val G 0x400 = j
  cp : val G 0x420 = p0 + 24 * off j
  st : rd G 0x800 32 = uS z s cd p0 j
  cs : val G 0x480 = rep (sigU z s cd p0 j)
  cw : val G 0x4a0 = rep (wtU z s cd p0 rr j)
  uu : ∀ i, i < j → val G (0xd00 + 32 * i) = rep (uC z s cd p0 i)
  raw : ∀ i, i < j → rd G (0x1300 + 24 * i) 24 = (uS z s cd p0 (i + 1)).take 24
  keep : ∀ q, 96 ≤ q → Out j q → G q = M q

section Rounds
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- What the rounds take from the memory they start on: the domain bytes below the state, the byte
tables and the point `r`. -/
structure Start (n : Nat) (z : Bytes) (rr : Nat → F) (M : Nat → UInt8) : Prop where
  hz : rd M 0x7f7 9 = z
  hT : Rows 0x2400 M
  hr : ∀ i, i < n → val M (0xa00 + 32 * i) = rep (rr i)
  hn : n ≤ 24

open Dreggference.Evm.P3AirCommon in
/-- **One round.** -/
theorem round_pass (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) {n p0 : Nat} {z s : Bytes} {rr : Nat → F}
    {M : Nat → UInt8} (hS : Start n z rr M) (hp0 : p0 + 120 * n < 2 ^ 32) {G : Nat → UInt8} {j : Nat}
    (h : U2 n p0 z s ctx.calldata rr M G j) (hj : j < n) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun t => ∃ G', Line w G' [] t ∧ U2 n p0 z s ctx.calldata rr M G' (j + 1)) R
      (EvmDsl.seqList (roundBody ++ [inc 0x400 1])) := by
  have hn := hS.hn
  have hd := deg_le j
  have ho := off_le j
  have hpos : p0 + 24 * off j + 24 * deg j ≤ p0 + 120 * n := by
    have : 24 * off j + 24 * deg j ≤ 120 * j + 120 := by omega
    omega
  -- `bytes ← 24 deg j`
  obtain ⟨G1, hG1, e1⟩ : ∃ G1, G1 = upd G 0x440 (word (24 * deg j)) ∧
      prun ctx.calldata (put 0x440 (EvmDsl.eAdd (c 72) (EvmDsl.eMul (c 48) (EvmDsl.eIsZero (g 0x400)))))
        (G, []) = some (G1, []) := ⟨_, rfl, bytes_run ctx.calldata G j h.cj⟩
  have k1 : ∀ q, (q < 0x440 ∨ 0x460 ≤ q) → G1 q = G q := fun q hq => by rw [hG1]; exact up_apart _ _ _ _ hq
  have b1 : val G1 0x440 = 24 * deg j := by rw [hG1]; exact val_word _ _ (by omega)
  have p1 : val G1 0x420 = p0 + 24 * off j := by rw [hG1, ap32 _ _ _ _ (by omega), h.cp]
  have z1 : rd G1 0x7f7 9 = z := by
    rw [rd_congr fun q q1 q2 => (k1 q (by omega)).trans (h.keep q (by omega) ⟨by omega, by omega, by omega,
      by omega⟩)]
    exact hS.hz
  have s1 : rd G1 0x800 32 = uS z s ctx.calldata p0 j := by
    rw [rd_congr fun q q1 q2 => k1 q (by omega)]; exact h.st
  -- absorb the packet
  have e2 := absorb_run ctx.calldata G1 (pure_g ctx.calldata G1 (p := 0x420) (by decide))
    (pure_g ctx.calldata G1 (p := 0x440) (by decide)) (by rw [b1]; omega)
  rw [p1, b1, z1, s1] at e2
  obtain ⟨G2, hG2, e2⟩ : ∃ G2, G2 = upd (upd G1 0x820 (packetB ctx.calldata p0 j)) 0x800
      (uS z s ctx.calldata p0 (j + 1)) ∧ prun ctx.calldata (absorbS (g pos) (g bytes)) (G1, []) =
        some (G2, []) := ⟨_, rfl, e2⟩
  have hl2 : (uS z s ctx.calldata p0 (j + 1)).length = 32 := hashB_length _
  have k2 : ∀ q, (q < 0x800 ∨ 0x898 ≤ q) → G2 q = G1 q := fun q hq => by
    rw [hG2, P3OrdinaryRun.upd_apart _ _ _ (by rw [hl2]; omega),
      P3OrdinaryRun.upd_apart _ _ _ (by rw [packetB, sliceD_length]; omega)]
  have s2 : rd G2 0x800 32 = uS z s ctx.calldata p0 (j + 1) := by
    rw [hG2, ← hl2, rd_upd_same]
  have c2 : val G2 0x400 = j := by
    rw [val_congr fun q q1 q2 => (k2 q (by omega)).trans (k1 q (by omega)), h.cj]
  -- copy the state's first 24 bytes to `raw + 24 j`
  have e3 := save_run ctx.calldata G2 0 j c2 (by omega)
  rw [Nat.add_zero] at e3
  obtain ⟨G3, hG3, e3⟩ : ∃ G3, G3 = upd G2 (0x1300 + 24 * j) (rd G2 0x800 24) ∧
      prun ctx.calldata (save 0) (G2, []) = some (G3, []) := ⟨_, rfl, e3⟩
  have k3 : ∀ q, (q < 0x1300 + 24 * j ∨ 0x1300 + 24 * j + 24 ≤ q) → G3 q = G2 q := fun q hq => by
    rw [hG3, P3OrdinaryRun.upd_apart _ _ _ (by rw [rd_length]; exact hq)]
  have r3 : rd G3 (0x1300 + 24 * j) 24 = (uS z s ctx.calldata p0 (j + 1)).take 24 := by
    have e := rd_upd_same G2 (0x1300 + 24 * j) (rd G2 0x800 24)
    rw [rd_length] at e
    rw [hG3, e, rd24, s2]
  have s3 : rd G3 0x800 32 = uS z s ctx.calldata p0 (j + 1) := by
    rw [rd_congr fun q q1 q2 => k3 q (by omega)]; exact s2
  have T3 : Rows 0x2400 G3 := rows_keep hS.hT fun q hq => (k3 q (by omega)).trans ((k2 q (by omega)).trans
    ((k1 q (by omega)).trans (h.keep q (by omega) ⟨by omega, by omega, by omega, by omega⟩)))
  -- `t ← u_j`
  have e4 := squeeze_run ctx.calldata G3 T3 (dst := 0x460) (by decide)
  rw [s3] at e4
  obtain ⟨G4, hG4, e4⟩ : ∃ G4, G4 = upd G3 0x460 (word (rep (uC z s ctx.calldata p0 j))) ∧
      prun ctx.calldata (squeeze t) (G3, []) = some (G4, []) := ⟨_, rfl, e4⟩
  have k4 : ∀ q, (q < 0x460 ∨ 0x480 ≤ q) → G4 q = G3 q := fun q hq => by rw [hG4]; exact up_apart _ _ _ _ hq
  have t4 : val G4 0x460 = rep (uC z s ctx.calldata p0 j) := by rw [hG4]; exact val_word _ _ (rep_lt _)
  have c4 : val G4 0x400 = j := by
    rw [val_congr fun q q1 q2 => (k4 q (by omega)).trans (k3 q (by omega)), c2]
  refine hp hR e1 (hp hR e2 (hp hR e3 (hp hR e4 ?_)))
  -- the guard on round 0
  refine hoare_seq (when_must hR hRev (a := if val G4 0x400 = 0 then 1 else 0)
    (b := if 1 < val G4 0x460 then 1 else 0) (by
      simp only [EvmDsl.eIsZero, EvmDsl.eMload, EvmDsl.unOp, g, c, P3AirCommon.j, prun, prun_pushNat, Option.bind_some,
        P3OrdinaryProg.pstep_mload, P3AirMaskLoop.pstep_iszero, small_mod (x := 0x400) (by decide)])
    (by
      simp only [EvmDsl.eGt, EvmDsl.binOp, EvmDsl.seqList, g, c, prun, prun_pushNat, Option.bind_some,
        P3OrdinaryProg.pstep_mload, small_mod (x := 0x460) (by decide), small_mod (x := 1) (by decide)]
      rfl) 1 (by decide)) ?_
  -- `u_j ← t`
  have e5 := store_slot_run ctx.calldata G4 (X := g 0x460) (x := val G4 0x460) (by
    simp only [g, c, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mload, small_mod (x := 0x460) (by decide)]) 0xd00 0x400 j (by decide) c4 (by omega)
  rw [t4] at e5
  obtain ⟨G5, hG5, e5⟩ : ∃ G5, G5 = upd G4 (0xd00 + 32 * j) (word (rep (uC z s ctx.calldata p0 j))) ∧
      prun ctx.calldata (EvmDsl.mstore (slot 0xd00 (g 0x400)) (g 0x460)) (G4, []) = some (G5, []) :=
    ⟨_, rfl, e5⟩
  have k5 : ∀ q, (q < 0xd00 + 32 * j ∨ 0xd00 + 32 * j + 32 ≤ q) → G5 q = G4 q := fun q hq => by
    rw [hG5]; exact up_apart _ _ _ _ hq
  have u5 : val G5 (0xd00 + 32 * j) = rep (uC z s ctx.calldata p0 j) := by rw [hG5]; exact val_word _ _ (rep_lt _)
  -- the chain from `G5` back to `G` on the bytes the round does not write
  have k51 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x580 ≤ q) → (q < 0x800 ∨ 0x898 ≤ q) →
      (q < 0xd00 + 32 * j ∨ 0xd00 + 32 * j + 32 ≤ q) → (q < 0x1300 + 24 * j ∨ 0x1300 + 24 * j + 24 ≤ q) →
      G5 q = G q := fun q q0 q1 q2 q3 q4 =>
    (k5 q q3).trans ((k4 q (by omega)).trans ((k3 q q4).trans ((k2 q q2).trans (k1 q (by omega)))))
  have v5 : ∀ q, q = 0x4a0 ∨ q = 0x460 ∨ q = 0x480 ∨ q = 0x420 ∨ q = 0x440 ∨ q = 0x400 →
      val G5 q = val G4 q := fun q hq =>
    val_congr fun r r1 r2 => k5 r (by omega)
  have w5 : val G5 0x4a0 = rep (wtU z s ctx.calldata p0 rr j) := by
    rw [v5 _ (.inl rfl), val_congr fun r r1 r2 => (k4 r (by omega)).trans ((k3 r (by omega)).trans
      ((k2 r (by omega)).trans (k1 r (by omega)))), h.cw]
  have r5 : val G5 (0xa00 + 32 * j) = rep (rr j) := by
    rw [val_congr fun r r1 r2 => (k51 r (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (h.keep r (by omega) ⟨by omega, by omega, by omega, by omega⟩)]
    exact hS.hr j hj
  refine hp hR e5 ?_
  -- `wt ← wt (1 + r_j + u_j)`
  have eX : prun ctx.calldata (g wt) (G5, []) = some (G5, [rep (wtU z s ctx.calldata p0 rr j)]) := by
    rw [← w5]
    simp only [g, c, wt, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mload, small_mod (x := 0x4a0) (by decide)]
  have eY := eqw_run ctx.calldata G5 j (by rw [v5 _ (.inr (.inr (.inr (.inr (.inr rfl))))), c4]) (by omega)
  rw [r5, v5 _ (.inr (.inl rfl)), t4, ← P3OrdinaryFront.rep_one, ← rep_add, ← rep_add] at eY
  refine hoare_seq (put_times hR hfn hrank eX eY (dst := 0x4a0) (by decide))
    (P3OrdinaryRun.hoare_ex fun G6 => hoare_and' fun h6 => ?_)
  obtain ⟨w6, k6⟩ := h6
  have v6 : ∀ q, q = 0x460 ∨ q = 0x480 ∨ q = 0x420 ∨ q = 0x440 ∨ q = 0x400 → val G6 q = val G4 q := fun q hq =>
    (val_congr fun r r1 r2 => k6 r (by omega) (by omega)).trans (v5 q (by omega))
  have T6 : Rows 0x2400 G6 := rows_keep hS.hT fun q hq =>
    (k6 q (by omega) (by omega)).trans ((k51 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (h.keep q (by omega) ⟨by omega, by omega, by omega, by omega⟩))
  have s6 : val G6 0x480 = rep (sigU z s ctx.calldata p0 j) := by
    rw [v6 _ (.inr (.inl rfl)), val_congr fun r r1 r2 => (k4 r (by omega)).trans ((k3 r (by omega)).trans
      ((k2 r (by omega)).trans (k1 r (by omega)))), h.cs]
  have p6 : val G6 0x420 = p0 + 24 * off j := by
    rw [v6 _ (.inr (.inr (.inl rfl))), val_congr fun r r1 r2 => (k4 r (by omega)).trans ((k3 r (by omega)).trans
      ((k2 r (by omega)).trans (k1 r (by omega)))), h.cp]
  have b6 : val G6 0x440 = 24 * deg j := by
    rw [v6 _ (.inr (.inr (.inr (.inl rfl)))), val_congr fun r r1 r2 => (k4 r (by omega)).trans
      ((k3 r (by omega)).trans (k2 r (by omega))), b1]
  -- the round's reduction
  refine hoare_seq (P3AirAdvance.advance_spec hR hE hfn hrank
    (P3AirRead.readF_ok hR (p0 + 24 * off j) (deg j) (pk ctx.calldata p0 j) fun k _ => fld_limbs _ _)
    P3AirRead.rows_stay (by omega) (by decide) (by omega) T6 p6 b6 s6 (by rw [v6 _ (.inl rfl), t4]))
    (P3OrdinaryRun.hoare_ex fun G7 => hoare_and' fun h7 => ?_)
  obtain ⟨s7, p7, k7⟩ := h7
  have c7 : val G7 0x400 = j := by
    rw [val_congr fun r r1 r2 => k7 r (by omega) ⟨by unfold Scr; omega, by omega, by omega⟩,
      v6 _ (.inr (.inr (.inr (.inr rfl)))), c4]
  -- `j ← j + 1`
  refine hq hR (P3AirChallenges.inc_run ctx.calldata G7 j c7 (by omega)) fun t ht => ⟨_, ht, ?_⟩
  have k8 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x580 ≤ q) → upd G7 0x400 (word (j + 1)) q = G6 q := fun q q0 q1 => by
    rw [up_apart _ _ _ _ (by omega)]
    exact k7 q q0 ⟨by unfold Scr; omega, by omega, by omega⟩
  have k86 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x580 ≤ q) → upd G7 0x400 (word (j + 1)) q = G5 q := fun q q0 q1 =>
    (k8 q q0 q1).trans (k6 q q0 (by omega))
  refine ⟨by omega, val_word _ _ (by omega), ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun q q0 q1 => ?_⟩
  · rw [ap32 _ _ _ _ (by omega), p7, show off (j + 1) = off j + deg j from rfl]; omega
  · rw [rd_congr fun q q1 q2 => (k86 q (by omega) (by omega)).trans ((k5 q (by omega)).trans
      ((k4 q (by omega)).trans (k3 q (by omega))))]
    exact s2
  · rw [ap32 _ _ _ _ (by omega), s7]; rfl
  · rw [ap32 _ _ _ _ (by omega), val_congr fun r r1 r2 => k7 r (by omega) ⟨by unfold Scr; omega, by omega,
      by omega⟩, w6]
    rfl
  · rw [val_congr fun r r1 r2 => k86 r (by omega) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [val_congr fun r r1 r2 => (k51 r (by omega) (by omega) (by omega) (by omega) (by omega)), h.uu i hi]
    · exact u5
  · rw [rd_congr fun r r1 r2 => k86 r (by omega) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [rd_congr fun r r1 r2 => (k51 r (by omega) (by omega) (by omega) (by omega) (by omega)), h.raw i hi]
    · rw [rd_congr fun r r1 r2 => (k5 r (by omega)).trans (k4 r (by omega))]; exact r3
  · obtain ⟨o1, o2, o3, o4⟩ := q1
    rw [k86 q q0 o1, k51 q q0 o1 o2 (by omega) (by omega)]
    exact h.keep q q0 ⟨o1, o2, by omega, by omega⟩

open Dreggference.Evm.P3AirCommon in
/-- **The rounds**: from the claim zero, the weight one, `pos = p0` and the state `s`, the loop
leaves the claim, the weight, the challenges and the copied states after `n` rounds. -/
theorem rounds_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) {n p0 : Nat} {z s : Bytes} {rr : Nat → F}
    {M : Nat → UInt8} (hS : Start n z rr M) (hp0 : p0 + 120 * n < 2 ^ 32) (hpos : val M 0x420 = p0)
    (hs : rd M 0x800 32 = s) (hsig : val M 0x480 = 0) (hwt : val M 0x4a0 = 1) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ U2 n p0 z s ctx.calldata rr M G n) R (loop n roundBody) := by
  have hn := hS.hn
  refine loop_spec hR hE (by omega) (fun j G => U2 n p0 z s ctx.calldata rr M G j)
    ⟨by omega, val_word _ _ (by decide), ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun q _ q1 => up_apart _ _ _ _ (by unfold Out at q1; omega)⟩
    (fun j G h => ⟨h.cj, h.le⟩) fun j G hj h => round_pass hR hE hRev hfn hrank hS hp0 h hj
  · rw [ap32 _ _ _ _ (by omega), hpos]; rfl
  · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)), hs]; rfl
  · rw [ap32 _ _ _ _ (by omega), hsig]; exact P3OrdinaryFront.rep_zero.symm
  · rw [ap32 _ _ _ _ (by omega), hwt]; exact P3OrdinaryFront.rep_one.symm

end Rounds

#assert_std_axioms round_pass rounds_loop


end Dreggference.Evm.P3AirRounds
