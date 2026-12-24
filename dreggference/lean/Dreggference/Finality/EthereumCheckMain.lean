-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.EthereumCheck

/-!
`eth-light-check FILE [--root 0x…] [--bls K]`: the Ethereum light client of
`Dreggference.Finality.EthereumChain` on a recorded mainnet file.

The file holds a `bootstrap` and either `updates` (as `eth-record` writes them) or an `update` and
a `finality` (as `consensus/research/eth/mainnet.json`). The trusted root is `--root`, else the
file's `checkpoint`, else the bootstrap header's own root (said so in the output). The program runs
`bootCheck`, then for each update `stepCheck` and, for the first `K` updates (all by default),
`signedBy` (`Dsig.Bls12381.blsVerify`) with the committee whose root the store names for the
signature period: the bootstrap's, then each update's next committee. It carries the proof terms
`bootCheck_sound` and `step_bls` give, so it prints a receipt only holding a value of
`Receipt bls mainnet root bootstrap updates t`, each update with the committee that signed it.
-/

namespace Dreggference.Finality.EthereumCheckMain

open Lean (Json)
open Dreggference.Finality Ssz EthereumChain EthereumCheck LightJson

def hex (w : Word) : String :=
  let d := "0123456789abcdef".toList
  "0x" ++ String.ofList (w.toList.flatMap fun b => [d[b.toNat / 16]!, d[b.toNat % 16]!])

def flag (args : List String) (name : String) : Option String :=
  match args.dropWhile (· != name) with
  | _ :: v :: _ => some v
  | _ => none

/-- The updates of a recorded file, in order. -/
def items (j : Json) : Check (List Json) :=
  match j.getObjVal? "updates" with
  | .ok a => return (← a.getArr?).toList
  | .error _ => pure (["update", "finality"].filterMap fun k => (j.getObjVal? k).toOption)

abbrev Held := Array (Word × Committee)

def describe (i : Nat) (u : Update) : String :=
  s!"update {i}: signature period {period u.sigSlot}, attested slot {u.attSlot}, finalized slot {u.finSlot}, participants {Quorum.count u.bits}/512"

def outcome (t : State) : String :=
  s!"finalized root {hex t.finalized}, execution state root {hex t.stateRoot}"

/-- The keys of the committee whose root the store names for the update's signature period. -/
def keysFor (held : Held) (s : State) (u : Update) : Option Committee := do
  let r ← signer s u
  (held.find? fun e => decide (e.1 = r)).map Prod.snd

def hold (held : Held) (u : Update) (keys : Option Committee) : Held :=
  match u.next, keys with
  | some (r, _), some k => held.push (r, k)
  | _, _ => held

/-- `stepCheck` and `signedBy` on each update, extending the chain from `s0`. -/
def proveSteps (s0 : State) : Nat → Held → (done : List (Update × Committee)) → (s : State) →
    Chain bls mainnet s0 done s → List (Update × Option Committee) →
    IO (Option (Held × {p : List (Update × Committee) × State // Chain bls mainnet s0 p.1 p.2}))
  | _, held, done, s, chain, [] => pure (some (held, ⟨(done, s), chain⟩))
  | i, held, done, s, chain, (u, keys) :: rest => do
    match hm : stepCheck s u with
    | none =>
      IO.println s!"{describe i u}: rejected by stepCheck"
      pure none
    | some t =>
      let some c := keysFor held s u
        | IO.println s!"{describe i u}: no keys held for the signing committee"; pure none
      let t0 ← IO.monoMsNow
      if hs : signedBy mainnet s u c = true then
        let t1 ← IO.monoMsNow
        IO.println s!"{describe i u}, {outcome t}, BLS accepted in {t1 - t0} ms"
        proveSteps s0 (i + 1) (hold held u keys) (done ++ [(u, c)]) t
          (Chain.snoc chain (step_bls hm hs)) rest
      else
        let t1 ← IO.monoMsNow
        IO.println s!"{describe i u}, {outcome t}, BLS rejected in {t1 - t0} ms"
        pure none

def run (args : List String) : IO UInt32 := do
  let some path := args.head?
    | throw (IO.userError "usage: eth-light-check FILE [--root 0x…] [--bls K]")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let (b, keys) ← IO.ofExcept (bootstrap (← IO.ofExcept (field j "bootstrap")))
  let updates ← IO.ofExcept ((← IO.ofExcept (items j)).mapM update)
  let (root, source) ← match flag args "--root", j.getObjVal? "checkpoint" with
    | some r, _ => pure (← IO.ofExcept (word (Json.str r)), "--root")
    | none, .ok r => pure (← IO.ofExcept (word r), "the file's checkpoint")
    | none, .error _ => pure (b.header.beacon.root sha, "the bootstrap header itself")
  let blsCount := ((flag args "--bls").bind String.toNat?).getD updates.length
  IO.println s!"{path}: {updates.length} updates; trusted root {hex root} ({source})"
  match hb : bootCheck root b with
  | none =>
    IO.println "bootstrap: rejected by bootCheck"
    return 1
  | some s0 =>
  IO.println s!"bootstrap: slot {s0.slot} (period {period s0.slot}), committee {hex s0.current}, execution state root {hex s0.stateRoot}"
  let some (held, ⟨(us, t), chain⟩) ←
      proveSteps s0 1 #[(b.current, keys)] [] s0 (Chain.nil s0) (updates.take blsCount)
    | return 1
  have _ : Receipt bls mainnet root b us t := ⟨s0, bootCheck_sound hb, chain⟩
  IO.println s!"receipt: Receipt bls mainnet over {us.length} updates; slot {t.slot} (period {period t.slot}), {outcome t}"
  -- Updates past `--bls K`: every check but the aggregate signature.
  let mut held := held
  let mut s := t
  let mut i := us.length
  for (u, keys) in updates.drop blsCount do
    i := i + 1
    let some t := stepCheck s u
      | IO.println s!"{describe i u}: rejected by stepCheck"; return 1
    IO.println s!"{describe i u}, {outcome t}, BLS not run (keys held: {(keysFor held s u).isSome})"
    held := hold held u keys
    s := t
  return 0

end Dreggference.Finality.EthereumCheckMain

def main (args : List String) : IO UInt32 := Dreggference.Finality.EthereumCheckMain.run args
