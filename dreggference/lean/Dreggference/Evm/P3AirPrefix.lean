-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirTranscript

/-!
# The S03 AIR verifier's prefix: the guard, the byte tables and the transcript's first state

`P3NativeAir.profile true program regular ordinary 0` begins with
`must (callvalue = 0 ∧ calldatasize = 3192) 7`, `P3Wide.init table`, `put state (c program)`,
`pre 4`, `absorb (c 0) (c 384)`, `pre 5`. From any memory it reverts, or continues over the byte
tables with the domain bytes `salt 5` below the state and the state
`s0 cd program = keccak(salt 4 ‖ program ‖ cd[0, 384))`, the state `outer` starts from.

* `salt`, `s0`, `prefixS03`, `prefix_spec`.

Partial correctness: any exceptional halt is allowed; a failed guard reverts.
-/

namespace Dreggference.Evm.P3AirPrefix
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart)
open Dreggference.Evm.P3WideRead (hp hq Rows)
open Dreggference.Evm.P3WideLine (hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod)
open Dreggference.Evm.P3AirTranscript
set_option autoImplicit false

/-- The nine domain bytes `pre tag` leaves below the state: the low bytes of
`0x4457575033533033 ‖ tag`. -/
def salt (tag : Nat) : Bytes := (word (0x445757503353303300 + tag)).drop 23

/-- The transcript's state after the statement and the bit commitment. -/
def s0 (cd : Bytes) (program : Nat) : Bytes :=
  hashB (salt 4 ++ word (program % 2 ^ 256) ++ cd.sliceD 0 384 0)

theorem rd_pre (G : Nat → UInt8) (x : Nat) : rd (upd G 0x7e0 (word x)) 0x7f7 9 = (word x).drop 23 := by
  apply List.ext_getElem
  · simp [rd, word_length]
  · intro k h1 h2
    simp only [rd, List.length_map, List.length_range] at h1
    simp only [rd, upd, List.getElem_map, List.getElem_range, List.getElem_drop, word_length]
    rw [ite_eq_left (by omega), show 0x7f7 + k - 0x7e0 = 23 + k by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [word_length]; omega), Option.getD_some]

open Dreggference.Evm.P3AirCommon in
/-- The S03 contract's prefix (no lookup book). -/
def prefixS03 (program : Nat) : List EvmStmt := [
  must (EvmDsl.eAnd (EvmDsl.eIsZero EvmDsl.eCallvalue) (EvmDsl.eEq EvmDsl.eCalldataSize (c 3192))) 7,
  P3Wide.init table, put state (c program), pre 4, absorbS (c 0) (c 384), pre 5]

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- The guard's word, whatever the context: it pushes one word and keeps memory. -/
theorem guard_line (hR : HaltOk R) (G : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun t => ∃ G' v, G' = G ∧ True ∧ Line w G' [v] t) R
      (EvmDsl.eAnd (EvmDsl.eIsZero EvmDsl.eCallvalue) (EvmDsl.eEq EvmDsl.eCalldataSize (P3AirCommon.c 3192))) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (.seq (P3AirCommon.c 3192) (.seq EvmDsl.eCalldataSize (.prim (.coreOp 0x14))))
    (.seq (.seq EvmDsl.eCallvalue (.prim (.coreOp 0x15))) (.prim (.coreOp 0x16))))
  have e0 : prun ctx.calldata (P3AirCommon.c 3192) (G, []) = some (G, [3192]) := by
    simp only [P3AirCommon.c, prun_pushNat]
  refine hoare_seq (M := fun t => ∃ c, Line w G [c] t) (hp hR e0 (hoare_seq
    (P3OrdinaryFetch.line_calldatasize hR [3192]) (P3OrdinaryRun.hoare_ex fun v =>
      hq hR (F' := G) (st' := [if v = 3192 then 1 else 0]) rfl fun t ht => ⟨_, ht⟩))) ?_
  refine P3OrdinaryRun.hoare_ex fun c => ?_
  refine hoare_seq (M := fun t => ∃ c', Line w G [c', c] t) (hoare_seq (P3OrdinaryFetch.line_callvalue hR [c])
    (P3OrdinaryRun.hoare_ex fun v => hq hR (F' := G) (st' := [if v = 0 then 1 else 0, c]) rfl
      fun t ht => ⟨_, ht⟩)) ?_
  exact P3OrdinaryRun.hoare_ex fun c' => hq hR (F' := G) (st' := [c' &&& c]) rfl
    fun t ht => ⟨G, _, rfl, trivial, ht⟩

/-- **The prefix**: it reverts, or leaves the byte tables, `salt 5` below the state and the state
`s0 cd program`. -/
theorem prefix_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (program : Nat) (M : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ Rows 0x2400 G ∧ rd G 0x7f7 9 = salt 5 ∧
        rd G 0x800 32 = s0 ctx.calldata program) R (EvmDsl.seqList (prefixS03 program)) := by
  refine hoare_seq (hoare_weaken (fun _ h => h) (fun t ⟨G', hG, ht, _⟩ => hG ▸ ht) (fun _ h => h)
    (P3AirFinish.must_spec (Q := fun G' => G' = M) (P := fun _ => True) hR hRev 7 (by decide)
      (guard_line hR M))) ?_
  refine hoare_seq (P3WideRead.init_spec (by decide) hR hE M) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
  intro t ⟨ht, hT1, _⟩
  have put_run : ∀ (G : Nat → UInt8) (dst k : Nat), dst < 2 ^ 64 → prun ctx.calldata
      (P3AirCommon.put dst (P3AirCommon.c k)) (G, []) = some (upd G dst (word (k % 2 ^ 256)), []) :=
    fun G dst k hd => by
      simp only [P3AirCommon.put, P3AirCommon.c, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat,
        Option.bind_some, P3OrdinaryProg.pstep_mstore, small_mod hd]
  have e1 := put_run G1 0x800 program (by decide)
  have e2 := put_run (upd G1 0x800 (word (program % 2 ^ 256))) 0x7e0 (0x445757503353303300 + 4) (by decide)
  rw [Nat.mod_eq_of_lt (show 0x445757503353303300 + 4 < 2 ^ 256 by decide)] at e2
  generalize hG2 : upd (upd G1 0x800 (word (program % 2 ^ 256))) 0x7e0 (word (0x445757503353303300 + 4)) = G2 at e2
  have z2 : rd G2 0x7f7 9 = salt 4 := by rw [← hG2, rd_pre]; rfl
  have s2 : rd G2 0x800 32 = word (program % 2 ^ 256) := by
    rw [← hG2, rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length])), ← word_length (program % 2 ^ 256),
      rd_upd_same]
  have e3 := absorb_run ctx.calldata G2 (pure_c ctx.calldata G2 (n := 0) (by decide))
    (pure_c ctx.calldata G2 (n := 384) (by decide)) (by decide)
  rw [z2, s2] at e3
  obtain ⟨G3, hG3, e3⟩ : ∃ G3, upd (upd G2 0x820 (ctx.calldata.sliceD 0 384 0)) 0x800 (s0 ctx.calldata program) = G3 ∧
      prun ctx.calldata (absorbS (P3AirCommon.c 0) (P3AirCommon.c 384)) (G2, []) = some (G3, []) := ⟨_, rfl, e3⟩
  have e4 := put_run G3 0x7e0 (0x445757503353303300 + 5) (by decide)
  rw [Nat.mod_eq_of_lt (show 0x445757503353303300 + 5 < 2 ^ 256 by decide)] at e4
  have hrest : EvmHoare fns ctx rank hidden (Line w G1 [])
      (fun t => ∃ G, Line w G [] t ∧ Rows 0x2400 G ∧ rd G 0x7f7 9 = salt 5 ∧ rd G 0x800 32 = s0 ctx.calldata program) R
      (.seq (P3AirCommon.put 0x800 (P3AirCommon.c program))
        (.seq (P3AirCommon.put 0x7e0 (P3AirCommon.c (0x445757503353303300 + 4)))
          (.seq (absorbS (P3AirCommon.c 0) (P3AirCommon.c 384))
            (P3AirCommon.put 0x7e0 (P3AirCommon.c (0x445757503353303300 + 5)))))) := by
    refine hp hR e1 (hp hR e2 (hp hR e3 (hq hR e4 fun t' ht' => ⟨_, ht', ?_, ?_, ?_⟩)))
    · refine P3AirTranscript.rows_keep hT1 fun q hq => ?_
      rw [P3OrdinaryNibble.up_apart _ _ _ _ (by omega), ← hG3, P3OrdinaryRun.upd_apart _ _ _
        (by rw [show (s0 ctx.calldata program).length = 32 from hashB_length _]; omega),
        P3OrdinaryRun.upd_apart _ _ _ (by rw [sliceD_length]; omega), ← hG2,
        P3OrdinaryNibble.up_apart _ _ _ _ (by omega), P3OrdinaryNibble.up_apart _ _ _ _ (by omega)]
    · rw [rd_pre]; rfl
    · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length])), ← hG3, ← hashB_length (salt 4 ++
        word (program % 2 ^ 256) ++ ctx.calldata.sliceD 0 384 0)]
      exact rd_upd_same _ _ _
  exact hrest t ht

#assert_std_axioms rd_pre guard_line prefix_spec

end Dreggference.Evm.P3AirPrefix
