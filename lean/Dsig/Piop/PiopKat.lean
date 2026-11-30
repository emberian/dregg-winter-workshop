/-
# `Dsig.Piop.PiopKat` — the Lean verifier agrees with the Rust verifier on every KAT case

`PiopKatData.katLines` (written by `crates/dsig-piop/tests/piop_verifier_kat.rs`) holds honest
proofs, proofs of unsatisfying witnesses, and tampered proofs, each with the Rust verdict. For
each case this file decodes the descriptor with `decodeDescriptorBytes`, runs
`PiopFs.verifyBytes` (the model `Verifier.verify` over the Fiat-Shamir channel) and renders its
verdict in the Rust format: the rejection reason with table or bus names, or every evaluation
claim's table, column and value. The `#guard`s fail elaboration if any verdict differs.

The check runs the interpreter over every transcript (TurboSHAKE256 and `Ext5` inverses), about
seven minutes, so `Dsig.lean` does not import it; run it on a build box with
`lake build Dsig.Piop.PiopFs Dsig.Piop.PiopKatData && lake env lean Dsig/Piop/PiopKat.lean`.
-/
import Dsig.Piop.PiopFs
import Dsig.Piop.PiopKatData

namespace Dsig.Piop.PiopKat

open Dsig.Ir Dsig.Piop.Verifier Dsig.Piop.PiopFs

def busNames (d : CanonicalDescriptor) : List String :=
  d.logupPulls.map (·.name) ++ d.linmemBuses.map (·.name) ++ d.beforeBounds.map (·.name)

def render (d : CanonicalDescriptor) : Except Err (List (Claim Ext5)) → String
  | .ok cls => "ok" ++ String.join (cls.map (fun c =>
      s!";{c.table}.{c.column}={hexStr (extBytes c.value)}"))
  | .error e =>
    let tn := fun (ti : Nat) => (d.tables.getD ti ⟨"", 0, []⟩).name
    let bn := fun (bi : Nat) => (busNames d).getD bi ""
    match e with
    | .deferred => "deferred"
    | .parse w => s!"parse:{w}"
    | .zerocheck ti => s!"zerocheck:{tn ti}"
    | .gkrLayer ti m => s!"gkrlayer:{tn ti}:{m}"
    | .gkrLeaf ti => s!"gkrleaf:{tn ti}"
    | .zeroDen bi => s!"zeroden:{bn bi}"
    | .unbalanced bs => "unbalanced:" ++ ",".intercalate (bs.map bn)

/-- `ti.ci,ti.ci,…` (or `-`) as the deferred list; `none` on any other token. -/
def parseDeferred (s : String) : Option (List (Nat × Nat)) :=
  if s == "-" then some [] else (s.splitOn ",").mapM (fun e =>
    match e.splitOn "." with
    | [ti, ci] => if ti.isNat && ci.isNat then some (ti.toNat!, ci.toNat!) else none
    | _ => none)

/-- The Lean verdict on one KAT line, and the Rust one. -/
def runCase (line : String) : String × String × String :=
  match line.splitOn " " with
  | ["case", name, proto, cbor, pubs, dfr, proof, want] =>
    match decodeDescriptorBytes (unhex cbor), parseDeferred dfr with
    | some d, some deferred =>
      let pub := parsePub d pubs
      (name, render d (verifyBytes (unhex proto) (unhex cbor) d pub deferred (unhex proof)), want)
    | none, _ => (name, "descriptor does not decode", want)
    | _, none => (name, "malformed deferred list", want)
  | _ => (line.take 40 |>.toString, "malformed line", "")

/-- Every case on which the verdicts differ. -/
def mismatches : List (String × String × String) :=
  (katLines.map runCase).filter (fun (_, got, want) => got != want)

def verdicts : List String := katLines.map (fun l => (runCase l).2.2)

#guard katLines.length ≥ 40
#guard mismatches.isEmpty
-- The KAT reaches acceptance and these rejections (not `zeroden`: an honest or tampered proof
-- reaches the balance check only with true roots, whose denominators vanish only if `alpha` hits a
-- compressed tuple; `balance` itself is checked on a zero root in `PiopSoundBusTeeth`).
#guard verdicts.any (·.startsWith "ok")
#guard verdicts.any (·.startsWith "deferred")
-- An honest proof with the deferred columns `0.1` and `0.4` accepts with claims on both.
#guard katLines.any (fun l => match l.splitOn " " with
  | ["case", "box_deferred/proof", _, _, _, "0.1,0.4", _, want] =>
    want.startsWith "ok" && (want.splitOn ";0.1=").length > 1 && (want.splitOn ";0.4=").length > 1
  | _ => false)
#guard verdicts.any (·.startsWith "zerocheck:")
#guard verdicts.any (·.startsWith "gkrlayer:")
#guard verdicts.any (·.startsWith "gkrleaf:")
#guard verdicts.any (·.startsWith "unbalanced:")
#guard verdicts.any (·.startsWith "parse:")

end Dsig.Piop.PiopKat
