-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.DecodeTrace

/-! Executable region checker. The instruction count is dynamic, so a
guarded arm can skip static text slots. Success fixes the state, host
context and halt bit and consumes the complete local call tape. -/
namespace SolanaLift.Cfg.Receiver
open Svm
set_option autoImplicit false

def checkTick (p : Program) (h : SyscallHandler InvokeCtx) (text : List (UInt64 × UInt64))
    (v : VmState) (x : InvokeCtx) (cs : List Codec.Call) :
    Option (Bool × VmState × InvokeCtx × List Codec.Call) :=
  match decodeOp p text v with
  | some (.next w) => some (false, w, x, cs)
  | some (.exit w) => some (true, w, x, cs)
  | some (.syscall k a) =>
    match cs with
    | [] => none
    | c :: rest =>
      match h k a x with
      | ⟨.ok (), b, y⟩ =>
        if CallMatches p k a b c then some (false, b, y, rest) else none
      | _ => none
  | _ => none

def checkBlock (p : Program) (h : SyscallHandler InvokeCtx) (text : List (UInt64 × UInt64)) :
    Nat → VmState → InvokeCtx → List Codec.Call → Option (Bool × VmState × InvokeCtx)
  | 0, _, _, _ => none
  | n+1, v, x, cs =>
    match checkTick p h text v x cs with
    | none => none
    | some (halt, w, y, rest) =>
      if n = 0 then
        if rest.isEmpty then some (halt, w, y) else none
      else if halt then none else checkBlock p h text n w y rest

variable {p : Program} {h : SyscallHandler InvokeCtx} {text : List (UInt64 × UInt64)}
  {v w : VmState} {x y : InvokeCtx} {cs rest : List Codec.Call} {halt : Bool} {n : Nat}

theorem checkTick_sound (ok : checkTick p h text v x cs = some (halt, w, y, rest)) :
    ∃ used, cs = used ++ rest ∧ Tick p h text v x used halt w y := by
  unfold checkTick at ok
  cases hd : decodeOp p text v with
  | none => rw [hd] at ok; cases ok
  | some op =>
    rw [hd] at ok
    cases op with
    | next t => cases ok; exact ⟨[], rfl, .next hd⟩
    | exit t => cases ok; exact ⟨[], rfl, .exit hd⟩
    | fault _ _ => cases ok
    | syscall k a =>
      cases cs with
      | nil => cases ok
      | cons c tail =>
        dsimp only at ok
        rcases hh : h k a x with ⟨status, b, z⟩
        rw [hh] at ok
        cases status with
        | error e => cases ok
        | ok u =>
          cases u
          dsimp only at ok
          split at ok
          · rename_i record
            cases ok
            exact ⟨[c], rfl, .host hd hh record⟩
          · cases ok

theorem checkBlock_sound (ok : checkBlock p h text n v x cs = some (halt, w, y)) :
    Segment p h text v x cs halt w y ∧
      w.cu + n + (cs.map (fun c => c.cost.toNat)).sum = v.cu := by
  induction n generalizing v x cs with
  | zero => cases ok
  | succ n ih =>
    rw [checkBlock] at ok
    cases ht : checkTick p h text v x cs with
    | none => rw [ht] at ok; cases ok
    | some z =>
      obtain ⟨stop, t, f, tail⟩ := z
      rw [ht] at ok
      obtain ⟨used, rfl, op⟩ := checkTick_sound ht
      have first := op.debit
      dsimp only at ok
      split at ok
      · rename_i hn
        subst n
        cases tail with
        | nil =>
          cases ok
          rw [List.append_nil]
          exact ⟨.one op, first⟩
        | cons _ _ => cases ok
      · cases stop with
        | true => cases ok
        | false =>
          obtain ⟨more, bill⟩ := ih ok
          refine ⟨.cons op more, ?_⟩
          rw [List.map_append, List.sum_append]
          omega

#assert_std_axioms checkTick_sound checkBlock_sound
end SolanaLift.Cfg.Receiver
