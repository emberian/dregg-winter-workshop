-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirTranscript

/-!
# The AIR verifiers' first transcript loop: the gate-equality point `r`

`outer` begins with `loop n [put state (digest (c 32)), mstore (slot r (g j)) (readMem table
(c state))]`: `n` fresh squeezes of the state, the challenge of each stored at `r + 32 j`.

* `rS z s j`: the state after `j` squeezes from `s` with the domain bytes `z`;
* `chal_loop`: from memory holding `z` below the state, `s` at it and the byte tables, the loop
  leaves `rS z s n` at the state and `chal (rS z s (j + 1))` at `r + 32 j`, and keeps every
  other byte from 96 on outside `j`, the state and `r`.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirChallenges
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart rd_upd_word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt)
open Dreggference.Evm.P3WideRead (hp hq Rows)
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3OrdinaryNibble (up_apart bump)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3AirTranscript
set_option autoImplicit false

/-- The state after `j` squeezes of `s` with the domain bytes `z`. -/
def rS (z s : Bytes) : Nat → Bytes
  | 0 => s
  | j + 1 => hashB (z ++ rS z s j)

open Dreggference.Evm.P3AirCommon in
/-- The first loop's body. -/
def chalBody : List EvmStmt :=
  [digestS, EvmDsl.mstore (slot r (g j)) (P3Wide.readMem table (c state))]

/-- After `j` squeezes. -/
structure C1 (n : Nat) (z s : Bytes) (M G : Nat → UInt8) (j : Nat) : Prop where
  le : j ≤ n
  cj : val G 0x400 = j
  st : rd G 0x800 32 = rS z s j
  rr : ∀ i, i < j → val G (0xa00 + 32 * i) = rep (chal (rS z s (i + 1)))
  keep : ∀ q, (q < 0x400 ∨ 0x420 ≤ q) → (q < 0x800 ∨ 0x820 ≤ q) → (q < 0xa00 ∨ 0xa00 + 32 * j ≤ q) →
    G q = M q

theorem inc_run (cd : Bytes) (G : Nat → UInt8) (j : Nat) (hj : val G 0x400 = j) (h : j + 1 < 2 ^ 64) :
    prun cd (P3AirCommon.inc 0x400 1) (G, []) = some (upd G 0x400 (word (j + 1)), []) := by
  have := P3OrdinaryNibble.incS_run cd G 0x400 1 (by decide) []
  unfold bump at this
  rw [hj, small_mod h] at this
  exact this

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **One squeeze.** -/
theorem chal_pass (hR : HaltOk R) {n : Nat} (hn : n ≤ 24) {z s : Bytes} {M : Nat → UInt8}
    (hz : rd M 0x7f7 9 = z) (hT : Rows 0x2400 M) {G : Nat → UInt8} {j : Nat} (h : C1 n z s M G j)
    (hj : j < n) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun t => ∃ G', Line w G' [] t ∧ C1 n z s M G' (j + 1)) R
      (EvmDsl.seqList (chalBody ++ [P3AirCommon.inc 0x400 1])) := by
  have hzG : rd G 0x7f7 9 = z := by
    rw [rd_congr fun k h1 h2 => h.keep k (by omega) (by omega) (by omega)]; exact hz
  have e1 := digest_run ctx.calldata G
  rw [hzG, h.st] at e1
  let G1 := upd G 0x800 (word (Bytes.keccak (z ++ rS z s j)).toNat)
  have s1 : rd G1 0x800 32 = rS z s (j + 1) := rd_upd_word _ _ _
  have t1 : Rows 0x2400 G1 := rows_keep hT fun q hq => by
    show upd G 0x800 _ q = M q
    rw [up_apart _ _ _ _ (by omega)]; exact h.keep q (by omega) (by omega) (by omega)
  have j1 : val G1 0x400 = j := by rw [ap32 _ _ _ _ (by omega), h.cj]
  have e2 := store_slot_run ctx.calldata G1 (readMem_run ctx.calldata G1 t1) 0xa00 0x400 j (by decide) j1
    (by omega)
  rw [s1] at e2
  let G2 := upd G1 (0xa00 + 32 * j) (word (rep (chal (rS z s (j + 1)))))
  have j2 : val G2 0x400 = j := by rw [ap32 _ _ _ _ (by omega), j1]
  have e3 := inc_run ctx.calldata G2 j j2 (by omega)
  refine hp hR e1 (hp hR e2 (hq hR e3 fun t ht => ⟨_, ht, ?_⟩))
  refine ⟨hj, val_word _ _ (by omega), ?_, fun i hi => ?_, fun q q1 q2 q3 => ?_⟩
  · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)),
      rd_upd_apart _ _ _ _ _ (.inl (by omega)), s1]
  · rw [ap32 _ _ _ _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), h.rr i hi]
    · exact val_word _ _ (rep_lt _)
  · show upd (upd (upd G 0x800 _) (0xa00 + 32 * j) _) 0x400 _ q = M q
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
    exact h.keep q q1 q2 (by omega)

open Dreggference.Evm.P3AirCommon in
/-- **The first loop**: `n` squeezes, each challenge at `r + 32 j`. -/
theorem chal_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) {n : Nat} (hn : n ≤ 24) {z s : Bytes}
    {M : Nat → UInt8} (hz : rd M 0x7f7 9 = z) (hs : rd M 0x800 32 = s) (hT : Rows 0x2400 M) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ C1 n z s M G n) R (loop n chalBody) := by
  refine loop_spec hR hE (by omega) (fun j G => C1 n z s M G j) ⟨by omega, val_word _ _ (by decide), ?_, fun i hi => absurd hi
    (by omega), fun q q1 _ _ => up_apart _ _ _ _ (by omega)⟩ (fun j G h => ⟨h.cj, h.le⟩)
    fun j G hj h => chal_pass hR hn hz hT h hj
  rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)), hs]; rfl

#assert_std_axioms chal_pass chal_loop

end Dreggference.Evm.P3AirChallenges
