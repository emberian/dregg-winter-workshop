-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Relation
import Dreggference.Evm.LowerStatement

/-!
# The circuit of WETH9's successful `transfer`

`transferSpec` is the path of `transferRel` that passes both checks (no value sent; balance at
least the amount): its conditions, its atoms, its two entry reads, its two writes and its
return word, planned by `Expr.plan`. `transferCircuit` is that path built by `lowerPath`.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
set_option autoImplicit false

/-- The outputs of a branch-free path: each write's key and value, then the returned words. -/
def outsOf (t : Tree) : List Expr :=
  (t.writes.flatMap fun (k, v) => [k, v]) ++ ((t.retData.map Data.toList).getD [])

def specOf (cs : List (Expr × Bool)) (t : Tree) : PathSpec :=
  let outs := outsOf t
  { plan := (cs.map Prod.fst ++ outs).foldl (fun p e => e.plan p) {}, conds := cs, outs := outs }

/-- The branch directions of the successful transfer. -/
def transferDirs : List Bool := [true, true]

def transferPath : List (Expr × Bool) × Tree := (transferRel.walk transferDirs).getD ([], .invalid)

def transferSpec : PathSpec := specOf transferPath.1 transferPath.2

set_option maxRecDepth 100000 in
theorem transferPath_some : (transferRel.walk transferDirs).isSome = true := by decide +kernel

theorem transfer_walk : transferRel.walk transferDirs = some transferPath := by
  unfold transferPath
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp transferPath_some
  rw [hp]; rfl

set_option maxRecDepth 100000 in
theorem transferSpec_ok : transferSpec.Ok = true := by decide +kernel

def transferCircuit : SlabCircuit := SlabM.build (lowerPath transferSpec)

set_option maxRecDepth 100000 in
theorem transferSpec_base : transferSpec.plan.base = [.env .callvalue, .env .caller, .arg 36, .arg 4] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem transferSpec_shape : transferSpec.plan.loads.length = 2 ∧ transferSpec.conds = transferPath.1 ∧
    transferSpec.outs = (transferPath.2.writes.flatMap fun (k, v) => [k, v]) ++ [.lit 1] ∧
    transferPath.2.retData.isSome = true ∧ transferPath.2.writes.length = 2 ∧
    ((transferPath.2.retData).map (·.bytes ⟨default, default⟩)).getD [] = (Nat.toU256 1).toBytes := by
  decide +kernel

theorem retBytes (env : Env) :
    ((transferPath.2.retData).map (·.bytes env)).getD [] = (Nat.toU256 1).toBytes := by
  have h : transferPath.2.retData = some (.cons (.lit 1) .nil) := by decide +kernel
  rw [h]
  rfl

set_option maxRecDepth 100000 in
/-- **A proof of WETH9's transfer circuit pins the deployed contract's run.** If a witness
satisfies `transferCircuit` with public words `pubIo`, then for every call context running the
deployed WETH9 bytes on `transfer` call data and every frame state at its first instruction
whose call value, caller and call data words are the published words 0-3 and whose token
storage holds published words 6 and 7 at published keys 4 and 5, Jaune's run of the frame
either halts exceptionally (gas, static call) or returns the word `1` and leaves the token's
storage equal to its entry storage with published word 9 written at key 8 and then word 11 at
key 10. -/
theorem transfer_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : transferCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat)
    (hcaller : pubNat pubIo 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat pubIo 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat pubIo 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat pubIo 4))).toNat = pubNat pubIo 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat pubIo 5))).toNat = pubNat pubIo 7) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = .halted ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
        storeOf ctx e' = applyPairs
          [(Nat.toU256 (pubNat pubIo 8), Nat.toU256 (pubNat pubIo 9)),
           (Nat.toU256 (pubNat pubIo 10), Nat.toU256 (pubNat pubIo 11))] (storeOf ctx s) := by
  have hw := transfer_walk
  have hsh := transferSpec_shape
  have hrb := retBytes
  generalize transferPath = p at hw hsh hrb
  obtain ⟨cs, t'⟩ := p
  obtain ⟨hnl, hcs, houts, hret, hwl, _⟩ := hsh
  unfold transferCircuit at hsat
  rw [transfer_rel ctx hcode args hargs hcd s hs hm]
  have := path_statement hw transferSpec hcs [.lit 1] houts hret transferSpec_ok hsat
    ⟨ctx, storeOf ctx s⟩ ?_ ?_ (strip s) rfl
  · rcases this with h | ⟨out, e', h, hst, hout⟩
    · exact Or.inl h
    · right
      refine ⟨e', ?_, ?_⟩
      · rw [h, hout, hrb]
      · rw [hst, hwl]
        have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
        have hnl' : transferSpec.nl = 2 := hnl
        rw [hnb, hnl']
        rfl
  · intro j e he
    rw [transferSpec_base] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; exact hcaller
    | 2, he => cases he; exact hwad
    | 3, he => cases he; exact hto
  · intro j hj
    have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
    have hnl' : transferSpec.nl = 2 := hnl
    rw [hnb, hnl']
    rw [hnl'] at hj
    match j, hj with
    | 0, _ => exact hreadA
    | 1, _ => exact hreadB

#assert_std_axioms transfer_proved

end Dreggference.Evm.Weth9
