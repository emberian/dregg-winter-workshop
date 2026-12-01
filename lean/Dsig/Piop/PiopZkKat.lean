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

-- Evaluate every case once (rather than re-running TurboSHAKE256 per `#guard`) and check all
-- verdicts, mismatch count, coverage of `K`, second-phase, and `eval_product` cases.
#eval (
  let results := katLines.map runCase
  let mm := results.filter (fun (_, got, want) => got != want)
  let vs := results.map (fun r => r.2.2)
  let case2 := (katLines.zip results).filter (fun (l, _) => l.startsWith "case2 ")
  let evals := (katLines.zip results).filter (fun (l, _) => l.startsWith "case eval_product")
  let checks : List (String × Bool) := [
    ("count>=25", katLines.length ≥ 25),
    ("zero_mismatches", mm.isEmpty),
    ("box_grouped", katLines.any (·.startsWith "case box/")),
    ("box_k1", katLines.any (·.startsWith "case box_k1/")),
    ("case2_count>=4", case2.length ≥ 4),
    ("case2_ok", case2.any (fun (_, r) => r.2.2.startsWith "ok")),
    ("case2_reject", case2.any (fun (_, r) => !(r.2.2.startsWith "ok"))),
    ("eval_count>=2", evals.length ≥ 2),
    ("eval_ok", evals.any (fun (_, r) => r.2.2.startsWith "ok")),
    ("eval_reject", evals.any (fun (_, r) => !(r.2.2.startsWith "ok"))),
    ("has_ok", vs.any (·.startsWith "ok")),
    ("has_zerocheck", vs.any (·.startsWith "zerocheck:")),
    ("has_inverse", vs.any (·.startsWith "inverse:")),
    ("has_channel", vs.any (· == "channel")),
    ("has_shape", vs.any (· == "shape")),
    ("has_all_claim_kinds", vs.any (fun v => v.startsWith "ok" && (v.splitOn ";c").length > 1 &&
      (v.splitOn ";l").length > 1 && (v.splitOn ";p").length > 1))
  ]
  if mm.isEmpty && checks.all (·.2) then
    s!"PiopZkKat OK ({results.length} cases, 0 mismatches)"
  else
    let badMm := mm.map (fun (n, got, want) =>
      let i := firstDiff got want
      (n, i, (got.drop (i - min i 40)).take 200 |>.toString, (want.drop (i - min i 40)).take 200 |>.toString))
    panic! s!"PiopZkKat FAILED: checks={checks.filter (!·.2)} mismatches={badMm}"
)

#guard (
  let results := katLines.map runCase
  let vs := results.map (fun r => r.2.2)
  let case2 := (katLines.zip results).filter (fun (l, _) => l.startsWith "case2 ")
  let evals := (katLines.zip results).filter (fun (l, _) => l.startsWith "case eval_product")
  katLines.length ≥ 25 &&
  (results.filter (fun (_, got, want) => got != want)).isEmpty &&
  katLines.any (·.startsWith "case box/") &&
  katLines.any (·.startsWith "case box_k1/") &&
  case2.length ≥ 4 &&
  case2.any (fun (_, r) => r.2.2.startsWith "ok") &&
  case2.any (fun (_, r) => !(r.2.2.startsWith "ok")) &&
  evals.length ≥ 2 &&
  evals.any (fun (_, r) => r.2.2.startsWith "ok") &&
  evals.any (fun (_, r) => !(r.2.2.startsWith "ok")) &&
  vs.any (·.startsWith "ok") &&
  vs.any (·.startsWith "zerocheck:") &&
  vs.any (·.startsWith "inverse:") &&
  vs.any (· == "channel") &&
  vs.any (· == "shape") &&
  vs.any (fun v => v.startsWith "ok" && (v.splitOn ";c").length > 1 &&
    (v.splitOn ";l").length > 1 && (v.splitOn ";p").length > 1)
)

end Dsig.Piop.PiopZkKat
