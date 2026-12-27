-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.AlpenglowCertData
import Dreggference.Evm.SendRun

/-!
# `alpenglow-cert`: the compiled verifier on a mainnet certificate, under Jaune

`alpenglow-cert DIR` reads Solana mainnet's epoch stakes and the certificate of slot 482,658,308 from the footer of slot 482,658,310, and the
opening of the certified block (`consensus/helius/mainnet`, `consensus/solcap/mainnet` under `DIR`, the repository's root). It makes the
contract with that table, sends the certificate, and prints the gas. It changes one thing at a time and expects a revert each time.
`alpenglow-cert DIR N` does it for a table of `N` made voters, all signing, who certify the same block in two rounds.
-/

namespace Dreggference.Evm.AlpenglowCertVerifier.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Run Dreggference.Evm.AlpenglowCertVerifier
set_option autoImplicit false

def certA : Nat := 0xce47000000000000000000000000000000000001
def anyoneA : Nat := 0xa11
def deployed (p : Params) : IO Jaune.State := do
  let code := codeOf (verifier p)
  if code.size = 0 then throw (.userError "the verifier does not compile")
  IO.println s!"verifier: {code.size} bytes of code, {p.voters} voters, slots {p.first} to {p.first + p.width - 1}"
  if code.size > 24576 then throw (.userError "more code than a contract may have")
  return (default : Jaune.State).setCode (adr certA) code

def bankAt (w : Jaune.State) (s : Nat) : Nat :=
  Bytes.toNat (sendOrder w 0 anyoneA certA 0 ((abi [Sel.finalizedBank]).drop 28 ++ abi [s])).output

def report (what : String) (s : OrderTx) : IO Unit := do
  IO.println s!"{what}: ok {s.ok}, {s.gas} gas of execution, {s.tx} as a transaction, {s.calldataBytes} bytes of call data, at most {s.signedBytes} signed; fits {s.fits}"
  (← IO.getStdout).flush

def mainnet (root : System.FilePath) : IO UInt32 := do
  let ⟨_, rows, s, _, notar, fin, o⟩ ← capture root
  let p ← IO.ofExcept (paramsOf rows 50093 (482658308 / slotsPerEpoch) slotsPerEpoch)
  IO.println s!"slot {s}: {(notar.bits.filter id).length} of {rows.length} voters notarized, finalization {fin.isSome}"
  -- dsig's own check of the same aggregate: the other implementation of the curve.
  let payload := 1 :: PanZk.Solana.leBytes 8 s ++ o.tree.2 ++ PanZk.Solana.leBytes 2 50093
  let signers := (List.range rows.length).filterMap fun i => if notar.bits.getD i false then rows[i]? else none
  let word64 (i : Nat) : Nat := Bytes.toNat ((notar.signature.drop (64 * i)).take 64)
  let e (i : Nat) : Dsig.Bls12381.Fp2 := ⟨Fin.ofNat _ (word64 i), Fin.ofNat _ (word64 (i + 1))⟩
  unless Dsig.Bls12381.blsVerify payload (signers.map fun r => Dsig.Bls12381.encodeG1 (pt1 r.key)) (Dsig.Bls12381.encodeG2 (.aff (e 0) (e 2))) do
    throw (.userError "dsig refuses the certificate's signature")
  IO.println "dsig's blsVerify takes the certificate's signature"
  let w ← deployed p
  let data := finalizeData rows s notar fin o
  let r := sendOrder w 0 anyoneA certA 0 data
  report "finalize" r
  unless r.ok && r.fits do throw (.userError s!"refused with {r.output.take 8}")
  let bank := bankAt r.world s
  -- The bank hash of the block's footer, as the capture has it.
  let footer := (o.shreds.getD 1 ⟨[], [], [], []⟩).body
  unless bank == Bytes.toNat ((footer.drop 14).take 32) && bank ≠ 0 do throw (.userError "another bank hash")
  unless bankAt r.world (s + 1) == 0 && bankAt w s == 0 do throw (.userError "a mark that nobody made")
  IO.println s!"finalizedBank({s}) = {String.ofList (Nat.toDigits 16 bank)}"
  let refuses (what : String) (d : List UInt8) : IO Unit := do
    let r := sendOrder w 0 anyoneA certA 0 d
    unless r.reverted do throw (.userError s!"{what} did not revert (ok {r.ok}, {r.tx} gas)")
    IO.println s!"refused: {what} ({Bytes.toNat (r.output.take 4)} {r.output.length})"
    (← IO.getStdout).flush
  let flip (i : Nat) : List UInt8 := data.modify i (· ^^^ 1)
  let at_ (k : Nat) : Nat := Bytes.toNat ((data.drop (4 + 32 * k)).take 32)
  refuses "another slot" (flip (4 + 31))
  refuses "another BlockId" (flip (36 + 31))
  refuses "another signature" (flip (68 + 255))
  refuses "a stake of the table" (flip (at_ 19 + 103))
  -- The last signer's stake is small: without it the quorum still stands, and the signature does not.
  let last := (List.range rows.length).foldl (fun a i => if notar.bits.getD i false then i else a) 0
  refuses "a signer less" (finalizeData rows s { notar with bits := (List.range rows.length).map fun i => i ≠ last && notar.bits.getD i false } fin o)
  refuses "a signer more" (finalizeData rows s { notar with bits := List.replicate rows.length true } fin o)
  refuses "too few signers" (finalizeData rows s { notar with bits := (List.range rows.length).map fun i => i < 10 } fin o)
  refuses "a node of the BlockId tree" (flip (at_ 22 + 20 * 40))
  refuses "the footer's bank hash" (flip (at_ 25 + 176 + 14))
  refuses "the parent" (flip (4 + 32 * 30))
  refuses "a slot of another epoch" ((abi [Sel.finalize]).drop 28 ++ abi [s + slotsPerEpoch] ++ data.drop 36)
  let other ← IO.ofExcept (paramsOf rows 50094 (482658308 / slotsPerEpoch) slotsPerEpoch)
  let r2 := sendOrder (← deployed other) 0 anyoneA certA 0 data
  unless r2.reverted do throw (.userError "another shred version did not revert")
  IO.println "all checks passed"
  return 0

/-- `n` voters with the keys `g, 2g, ..., ng` and stakes `10 n, 10 n - 1, ...`. -/
def madeRows (n : Nat) : List Row :=
  ((List.range n).foldl (fun (acc : List Row × Bls12G1) i => (⟨i + 1, i + 1, acc.2, 10 * n - i⟩ :: acc.1, acc.2 + blsG1Generator)) ([], blsG1Generator)).1.reverse

def scaled (n : Nat) (root : System.FilePath) : IO UInt32 := do
  let rows := madeRows n
  let p ← IO.ofExcept (paramsOf rows 50093 (482658308 / slotsPerEpoch) slotsPerEpoch)
  let o ← capturedOpening root
  let s := 482658308
  let block := o.tree.2
  let secret := n * (n + 1) / 2
  let sign (m : List UInt8) : List UInt8 := match Dsig.Bls12381.Pt.smul secret (Dsig.Bls12381.hashToG2 m Dsig.Bls12381.dstPop) with
    | .aff x y => [x.c0, x.c1, y.c0, y.c1].flatMap fun c => Bytes.pack (Jaune.Nat.toBytes c.val) 64
    | .inf => List.replicate 256 0
  let le := PanZk.Solana.leBytes
  let all := List.replicate n true
  let notar : Signers := ⟨all, sign (1 :: le 8 s ++ block ++ le 2 50093)⟩
  let fin : Signers := ⟨all, sign (2 :: le 8 s ++ le 2 50093)⟩
  let w ← deployed p
  let one := sendOrder w 0 anyoneA certA 0 (finalizeData rows s notar none o)
  report s!"{n} voters, all sign, one round" one
  let two := sendOrder w 0 anyoneA certA 0 (finalizeData rows s notar (some fin) o)
  report s!"{n} voters, all sign, two rounds" two
  unless (one.ok || !one.fits) && (two.ok || !two.fits) do throw (.userError "a good certificate was refused")
  return 0

end Dreggference.Evm.AlpenglowCertVerifier.Run

def main : List String → IO UInt32
  | [root] => Dreggference.Evm.AlpenglowCertVerifier.Run.mainnet root
  | [root, n] => match n.toNat? with
    | some n => Dreggference.Evm.AlpenglowCertVerifier.Run.scaled n root
    | none => do IO.eprintln "usage: alpenglow-cert REPOSITORY [VOTERS]"; return 2
  | _ => do IO.eprintln "usage: alpenglow-cert REPOSITORY [VOTERS]"; return 2
