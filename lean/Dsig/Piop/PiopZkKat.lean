/-
# `Dsig.Piop.PiopZkKat` — the Lean hiding-mode verifier agrees with the Rust one on every KAT case

`PiopZkKatData.katLines` (written by `crates/dsig-piop/tests/piop_zk_verifier_kat.rs`) holds
honest hiding-mode proofs (with a second phase too, the `case2` lines), proofs of unsatisfying witnesses, proofs with one message changed and
proofs with a message of the wrong length, each cut before its WHIR openings, with the verdict of
`zk::verify_zk_unopened`. For each case this file decodes the descriptor with
`decodeDescriptorBytes`, runs `PiopZkFs.verifyZkBytes` (the model `ZkVerifier.verifyZk` over the
Fiat-Shamir channel) and renders its verdict in the Rust format: the rejection reason, or every
claim on the committed columns, the Libra masks and the `psi` limbs with its point and value.
The `#guard`s fail elaboration if any verdict differs.

The interpreter runs TurboSHAKE256 over every transcript, so `Dsig.lean` does not import this
file; run it on a build box with
`lake build Dsig.Piop.PiopZkFs Dsig.Piop.PiopZkKatData && lake env lean Dsig/Piop/PiopZkKat.lean`.
-/
import Dsig.Piop.PiopZkFs
import Dsig.Piop.PiopZkKatData

namespace Dsig.Piop.PiopZkKat

open Dsig.Ir Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.PiopFs Dsig.Piop.PiopZkFs

def hexExts (xs : List Ext5) : String := hexStr (xs.flatMap extBytes)

def render (d : CanonicalDescriptor) : Except ZErr (ZClaims Ext5) → String
  | .ok c =>
    "ok" ++
    String.join (c.cols.map (fun e => s!";c{e.table}.{e.column}@{hexExts e.point}={hexExts [e.value]}")) ++
    String.join (c.libra.map (fun e => s!";l{e.slot}.{e.ell}@{hexExts [e.r]}={hexExts [e.value]}")) ++
    String.join (c.psi.map (fun e => s!";p{e.group}.{e.limb}@{hexExts e.point}={hexExts [e.value]}"))
  | .error e =>
    let tn := fun (ti : Nat) => (d.tables.getD ti ⟨"", 0, []⟩).name
    match e with
    | .shape => "shape"
    | .parse w => s!"parse:{w}"
    | .zerocheck ti => s!"zerocheck:{tn ti}"
    | .inverse ti => s!"inverse:{tn ti}"
    | .channel => "channel"
    | .unmodelled w => s!"unmodelled:{w}"

/-- The second-phase public columns of the `phase2_parity` cases at challenge `c`, as
`crates/dsig-piop/tests/piop_zk_verifier_kat.rs` computes them: bit `j` of limb 0, 1, 2 of `c` is
row `j` of `a0`, `a1`, `b`; every other column (the parity `m`, which the passkey's binary half
supplies) is read from the case line. -/
def phase2Pub (late : TableAssignment) (c : Ext5) : TableAssignment := fun tn cn j =>
  match cn with
  | "a0" => Fp61.ofNat ((c.c0.val >>> j) % 2)
  | "a1" => Fp61.ofNat ((c.c1.val >>> j) % 2)
  | "b" => Fp61.ofNat ((c.c2.val >>> j) % 2)
  | _ => late tn cn j

/-- The Lean verdict on one KAT line, and the Rust one. A `case2` line carries the external bytes
and the second-phase public columns that are not functions of the challenge. -/
def runCase (line : String) : String × String × String :=
  match line.splitOn " " with
  | ["case", name, k, proto, cbor, pubs, proof, want] =>
    match decodeDescriptorBytes (unhex cbor) with
    | some d => (name, render d (verifyZkBytes (unhex proto) (unhex cbor) d (parsePub d pubs) k.toNat! []
        (fun _ _ _ _ => Fp61.ofNat 0) (unhex proof)), want)
    | none => (name, "descriptor does not decode", want)
  | ["case2", name, k, proto, cbor, pubs, ext, late, proof, want] =>
    match decodeDescriptorBytes (unhex cbor) with
    | some d => (name, render d (verifyZkBytes (unhex proto) (unhex cbor) d (parsePub d pubs) k.toNat! (unhex ext)
        (phase2Pub (parsePub d late)) (unhex proof)), want)
    | none => (name, "descriptor does not decode", want)
  | _ => (line.take 40 |>.toString, "malformed line", "")

/-- Every case on which the verdicts differ. -/
def mismatches : List (String × String × String) :=
  (katLines.map runCase).filter (fun (_, got, want) => got != want)

def verdicts : List String := katLines.map (fun l => (runCase l).2.2)

/-- The first position at which two verdicts differ. -/
def firstDiff (a b : String) : Nat :=
  ((a.toList.zip b.toList).findIdx (fun (x, y) => x != y))

-- On a mismatch: each case's name, the first differing position, and both verdicts from there.
#eval mismatches.map (fun (n, got, want) =>
  let i := firstDiff got want
  (n, i, (got.drop (i - min i 40)).take 200 |>.toString, (want.drop (i - min i 40)).take 200 |>.toString))
#guard katLines.length ≥ 25
#guard mismatches.isEmpty
-- both one term per `psi` and groups of several
#guard katLines.any (·.startsWith "case box/")
#guard katLines.any (·.startsWith "case box_k1/")
-- the second phase: an accepting case and rejections
#guard (katLines.filter (·.startsWith "case2 ")).length ≥ 4
#guard (katLines.filter (·.startsWith "case2 ")).any (fun l => (runCase l).2.2.startsWith "ok")
#guard (katLines.filter (·.startsWith "case2 ")).any (fun l => !(runCase l).2.2.startsWith "ok")
-- every kind of verdict the KAT means to cover occurs
#guard verdicts.any (·.startsWith "ok")
#guard verdicts.any (·.startsWith "zerocheck:")
#guard verdicts.any (·.startsWith "inverse:")
#guard verdicts.any (· == "channel")
#guard verdicts.any (· == "shape")
-- an accepting case with claims of all three kinds
#guard verdicts.any (fun v => v.startsWith "ok" && (v.splitOn ";c").length > 1 &&
  (v.splitOn ";l").length > 1 && (v.splitOn ";p").length > 1)

end Dsig.Piop.PiopZkKat
