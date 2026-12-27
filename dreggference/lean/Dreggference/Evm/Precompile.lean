-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StaticWorld
import Jaune.PrecompileInput

/-!
# A completed static call of a precompile

`Ran.native`: on a chain without state gas, a completed `STATICCALL` of a precompile is one run of Jaune's
`Precompile.run` on the input bytes, whose output holds the reply words, and the caller goes on in the world
it called from. `Ran.sha256` reads it for `0x02`. `Cmd.raw` is the statement that makes such a call: its
input is bytes, with no selector before them.
-/

namespace Dreggference.Evm.Wp
open Jaune Dreggference.Evm Dreggference.Evm.ViewCall Dreggference.Evm.Straight
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
set_option autoImplicit false

variable {ctx : CallContext}

/-- A call child whose value is zero and whose code address is a precompile is settled at its entry. -/
theorem enter_native {child : Frame} {gas : Nat} {target : Address} {cd : Bytes} {code : ByteArray}
    (hm : child.message = callMessage ctx gas 0 ctx.recipient target target true true cd code false)
    (hpre : ctx.block.rules.isPrecompile target) :
    enter child = .done (runPrecompile (Frame.entered child child.startState child.checkpoint.world) target >>= settle child) := by
  unfold enter enterWith
  simp only [hm, Message.transfer, callMessage, ne_eq, not_true_eq_false, and_false,
    Frame.enteredWorld, Bool.not_false, Bool.true_and, decide_eq_true hpre, ↓reduceIte]

/-- **A completed `STATICCALL` of a precompile opened**, on a chain without state gas, when the account at its
address has no delegation designator for code: the precompile ran on the input bytes and answered with `o`,
which holds the reply words, and the world is the caller's. -/
theorem Ran.native {w w' : World} {to val : Nat} {input : Bytes} {outs : List Nat}
    (h : Ran ctx true w w' to val input outs) (hsg : ctx.block.rules.stateGas = none)
    (hlen : input.length < 2 ^ 256) (hout : outs.length ≤ 8)
    (hdel : getDelegatedCodeAddress (Jaune.State.get w.state (Nat.toU256 to).toAddress).code = none)
    (hpre : ctx.block.rules.isPrecompile (Nat.toU256 to).toAddress) :
    ∃ (gas cost : Nat) (o : Bytes),
      Precompile.run ⟨input, gas, ctx.block.fork⟩ (Nat.toU256 to).toAddress = .ok cost o ∧ w' = w ∧
      32 * outs.length ≤ o.length ∧
      outs = (List.range outs.length).map (fun i => Bytes.toNat ((o.take (32 * outs.length)).drop (32 * i) |>.take 32)) := by
  obtain ⟨s, t, g, rest, rest', hw, hst, hin, hrun, ⟨f, hf, hft⟩, hw', hrd, hval⟩ := h
  simp only [ite_true] at hrun hst
  have small : ∀ n, n < 2 ^ 256 → (Nat.toU256 n).toNat = n := fun n hn => U256.toNat_toU256_of_lt hn
  have nz : ∀ {r : List U256}, t.machine.stack = 0 :: r → False := fun e => by
    rw [hft] at e; injection e with e _; exact hf e
  unfold runNextOpJaune at hrun
  rcases P3AirInvoke.step_cases (ctx := ctx) hsg hst (by rw [← hw] at hdel; exact hdel) with ⟨e, he⟩ | ⟨t', he, hs'⟩ |
    ⟨child, gas, he, hm, hcs, hcm, hcw⟩
  · simp only [NextOp.step, he, MessageOp.Outcome.toStep, Step.ofHalt] at hrun
    obtain ⟨_, _⟩ := e
    cases hrun
  · simp only [NextOp.step, he, MessageOp.Outcome.toStep, Step.ofHalt] at hrun
    cases hrun
    exact (nz hs').elim
  · simp only [NextOp.step, he, MessageOp.Outcome.toStep, enter_native hm hpre] at hrun
    split at hrun
    · cases hrun
    · rename_i t' hr
      cases hrun
      obtain ⟨r, hres, hresume⟩ := P3OrdinaryFetch.resumeCaller_ok hr
      have ht := P3AirInvoke.resume_none hsg hresume
      have hc := P3AirInvoke.resumed_call hsg (Nat.toU256 0xc00).toNat (Nat.toU256 (32 * outs.length)).toNat false child.checkpoint r
      have e1 : t.machine.stack = ReturnTarget.status (.call (Nat.toU256 0xc00).toNat (Nat.toU256 (32 * outs.length)).toNat) r ::
          child.checkpoint.machine.stack := by rw [ht]; exact hc.1
      have e2 : t.machine.memory = child.checkpoint.machine.memory.write (Nat.toU256 0xc00).toNat
          (r.output.take (Nat.toU256 (32 * outs.length)).toNat) := by rw [ht]; exact hc.2.1
      have e3 : t.machine.returnData = r.output := by rw [ht]; exact hc.2.2.1
      have e4 : ∀ o g sg w sub tr, r = .success o g sg w sub tr → t.world = w := by rw [ht]; exact hc.2.2.2
      clear ht hc
      have hk : child.message.kind = .call := by rw [hm]; rfl
      have hinput : (Frame.entered child child.startState child.checkpoint.world).precompileInput =
          ⟨input, (Frame.entered child child.startState child.checkpoint.world).state.gasLeft, ctx.block.fork⟩ := by
        unfold Frame.Running.precompileInput
        congr 1
        · show child.message.context.calldata = input
          rw [hm]
          show rd (mb s.machine.memory) _ _ = input
          rw [small _ (by omega), small _ hlen, hin]
        · show child.message.context.block.fork = _
          rw [hm]; rfl
      unfold runPrecompile at hres
      rw [hinput] at hres
      cases hp : Precompile.run ⟨input, (Frame.entered child child.startState child.checkpoint.world).state.gasLeft, ctx.block.fork⟩
          (Nat.toU256 to).toAddress with
      | error reason cost =>
        rw [hp] at hres
        cases reason with
        | halt q =>
          simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle] at hres
          cases hres
          exact (nz (by rw [e1]; rfl)).elim
        | «revert» =>
          simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle] at hres
          cases hres
          exact (nz (by rw [e1]; rfl)).elim
        | crypto q => cases hres
        | internal q => cases hres
      | ok cost o =>
        rw [hp] at hres
        simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle, hk] at hres
        cases hres
        have hmem := e2
        rw [e3] at hrd
        replace hrd : 32 * outs.length ≤ (Nat.toU256 o.length).toNat := hrd
        have ho : 32 * outs.length ≤ o.length := by
          have : (Nat.toU256 o.length).toNat ≤ o.length := by rw [U256.toNat_toU256]; exact Nat.mod_le _ _
          omega
        refine ⟨_, cost, o, hp, ?_, ho, ?_⟩
        · rw [← hw', ← hw, ← hcw]
          exact e4 _ _ _ _ _ _ rfl
        · rw [hval]
          simp only [List.length_map, List.length_range]
          refine List.map_congr_left fun i hi => ?_
          have hi' := List.mem_range.mp hi
          have hG : mb t.machine.memory = upd (mb child.checkpoint.machine.memory) 0xc00 (o.take (32 * outs.length)) := by
            rw [hmem, mb_write', small 0xc00 (by decide), small (32 * outs.length) (by omega)]
            rfl
          show Bytes.toNat (rd (mb t.machine.memory) (0xc00 + 32 * i) 32) = _
          rw [hG, rd_upd_part _ _ _ _ (by rw [List.length_take]; omega)]

/-- Reply words are words. -/
theorem Ran.outs_lt {st : Bool} {w w' : World} {to val : Nat} {input : Bytes} {outs : List Nat} (h : Ran ctx st w w' to val input outs) :
    ∀ x ∈ outs, x < 2 ^ 256 := by
  obtain ⟨s, t, g, rest, rest', -, -, -, -, -, -, -, hval⟩ := h
  intro x hx
  rw [hval] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact P3OrdinaryRun.val_lt _ _

/-- What the precompiles of a deployment's chain are: no state gas, and at each address of `l` a precompile whose
account has no delegation designator for code. -/
structure Natives (ctx : CallContext) (l : List Nat) (w : World) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  active : ∀ a ∈ l, ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress
  plain : ∀ a ∈ l, getDelegatedCodeAddress (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = none

/-- Byte strings of one length are their numbers. -/
theorem bytes_inj {a b : Bytes} (hl : a.length = b.length) (h : Bytes.toNat a = Bytes.toNat b) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have hl' : xs.length = ys.length := by simpa using hl
      rw [toNat_cons', toNat_cons', hl'] at h
      have h1 := Bytes.toNat_lt xs
      have h2 := Bytes.toNat_lt ys
      rw [hl'] at h1
      have hp : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
      have e1 : (x.toNat * 256 ^ ys.length + Bytes.toNat xs) / 256 ^ ys.length = x.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]
      have e2 : (y.toNat * 256 ^ ys.length + Bytes.toNat ys) / 256 ^ ys.length = y.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h2, Nat.zero_add]
      have ex : x.toNat = y.toNat := by rw [← e1, h, e2]
      rw [ex] at h
      rw [UInt8.toNat_inj.mp ex, ih hl' (by omega)]

theorem word_toNat {b : Bytes} (h : b.length = 32) : word (Bytes.toNat b) = b :=
  bytes_inj (by rw [word_length, h]) (toNat_word (by have := Bytes.toNat_lt b; rw [h] at this; exact this))

/-- The reply words hold the reply, when it is as long as they are. -/
theorem outs_abi : ∀ (n : Nat) (o : Bytes), o.length = 32 * n →
    abi ((List.range n).map (fun i => Bytes.toNat ((o.take (32 * n)).drop (32 * i) |>.take 32))) = o
  | 0, o, h => (List.length_eq_zero_iff.mp h).symm
  | n + 1, o, h => by
    have ih := outs_abi n (o.drop 32) (by rw [List.length_drop, h]; omega)
    have hd : (o.take 32).length = 32 := by rw [List.length_take, h]; omega
    rw [List.take_of_length_le (Nat.le_of_eq h), List.range_succ_eq_map, List.map_cons, List.map_map, abi, List.flatMap_cons,
      Nat.mul_zero, List.drop_zero, word_toNat hd]
    rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)] at ih
    conv => rhs; rw [← List.take_append_drop 32 o]
    congr 1
    refine Eq.trans (congrArg abi (List.map_congr_left fun i _ => ?_)) ih
    show Bytes.toNat ((o.drop (32 * (i + 1))).take 32) = Bytes.toNat (((o.drop 32).drop (32 * i)).take 32)
    rw [List.drop_drop]; congr 3; omega

/-- Bytes of 32 as one word. -/
theorem word_of_bytes {b : Bytes} (h : b.length = 32) :
    (List.range 1).map (fun i => Bytes.toNat ((b.take 32).drop (32 * i) |>.take 32)) = [Bytes.toNat b] := by
  simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.mul_zero, List.drop_zero, List.take_take, Nat.min_self]
  rw [List.take_of_length_le (Nat.le_of_eq h)]

/-- **A static call of `0x02` is SHA-256 of its input.** -/
theorem Ran.sha256 {l : List Nat} {w w' : World} {val x : Nat} {input : Bytes} (h : Ran ctx true w w' 2 val input [x])
    (n : Natives ctx l w) (hl : 2 ∈ l) (hlen : input.length < 2 ^ 256) :
    w' = w ∧ x = Bytes.toNat (Bytes.sha256 input).toBytes := by
  obtain ⟨gas, cost, o, hr, hw, _, hx⟩ := h.native n.stateGas hlen (by simp) (n.plain 2 hl) (n.active 2 hl)
  refine ⟨hw, ?_⟩
  have ha : (Nat.toU256 2).toAddress = 2 := by decide
  rw [ha] at hr
  replace hr : Precompile.sha256 ⟨input, gas, ctx.block.fork⟩ = .ok cost o := hr
  unfold Precompile.sha256 Precompile.chargeGas at hr
  simp only at hr
  split at hr
  · injection hr with _ hr
    have hb : (Bytes.sha256 input).toBytes.length = 32 := rfl
    rw [← hr] at hx
    exact (List.cons.inj (hx.trans (word_of_bytes hb))).1
  · cases hr

/-- One contract of one raw call: it returns SHA-256 of its call data from byte 4 on, 43 bytes, and 21 zeros. -/
def shaExample : Cmd := .seq (.raw 2 [.data 43 4, .words 21 (.ofList [0])] [0] 0) (.ret (.ofList [.var 0]))

example : shaExample.ok = true := rfl
#guard shaExample.prog.compile matches .ok _

theorem shaExample_returns {s t : Frame.State} {o : Bytes} {code : ByteArray} (hc : shaExample.prog.compile = .ok code) (hcode : ctx.code = code)
    (hs : s.machine.stack = []) (hm : ∀ k, mb s.machine.memory k = 0) (n : Natives ctx [2] s.world)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    o = (Bytes.sha256 (cdRange ctx 4 43 ++ List.replicate 21 0)).toBytes ∧ t.world = s.world := by
  have g := Cmd.run_sound (Z := fun l w' => l = [Bytes.toNat (Bytes.sha256 (cdRange ctx 4 43 ++ List.replicate 21 0)).toBytes] ∧ w' = s.world)
    (Rv := True) (c := shaExample) rfl hc hcode hs hm ⟨trivial, fun w' outs hl ran => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
      have hi : rawInput ctx ⟨fun _ => 0, s.world⟩ [.data 43 4, .words 21 (.ofList [0])] = cdRange ctx 4 43 ++ List.replicate 21 0 := by
        have : (abi [0 % 2 ^ 256]).take 21 = List.replicate 21 0 := by decide
        show cdRange ctx (4 % 2 ^ 256) 43 ++ ((abi [0 % 2 ^ 256]).take 21 ++ []) = _
        rw [this, List.append_nil]
      rw [hi] at ran
      obtain ⟨hw, hx⟩ := ran.sha256 n (by simp) (by rw [List.length_append, cdRange_length', List.length_replicate]; decide)
      exact ⟨by rw [hx]; rfl, hw⟩⟩
  rw [h] at g
  obtain ⟨l, h1, -, h2, h3⟩ := g
  refine ⟨?_, h3⟩
  have hb : (Bytes.sha256 (cdRange ctx 4 43 ++ List.replicate 21 0)).toBytes.length = 32 := rfl
  rw [h1, h2]
  show word _ ++ [] = _
  rw [List.append_nil]
  exact word_toNat hb

#assert_std_axioms Ran.native Ran.sha256 shaExample_returns

end Dreggference.Evm.Wp
