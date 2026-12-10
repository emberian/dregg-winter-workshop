/-
# `Dsig.Piop.PiopKat` — the Lean verifier agrees with the Rust verifier on every KAT case

`PiopKatData.katLines` (written by `crates/dsig-piop/tests/piop_verifier_kat.rs`) holds honest
proofs, proofs of unsatisfying witnesses, and tampered proofs, each with the Rust verdict. For
each case this file decodes the descriptor with `decodeDescriptorBytes`, runs
`PiopFs.verifyBytes` (the model `Verifier.verify` over the Fiat-Shamir channel) and renders its
verdict in the Rust format: the rejection reason with table or bus names, or every evaluation
claim's table, column and value. `kats_PiopKat` lists the checks: no verdict differs, and the cases
reach acceptance and each rejection.

They are run compiled by `lake exe dsig-kats` (the `--kats` gate of
`scripts/check_lean_spec_lock.py`), not at elaboration: the interpreter took about thirteen minutes
over the transcripts (TurboSHAKE256 and `Ext5` inverses). Nothing here is a theorem, and nothing
imports this file but `KatMain.lean`.
-/
import Dsig.Piop.PiopFs
import Dsig.Piop.PiopKatData

namespace Dsig.Piop.PiopKat

-- Compiled, an argument-free term is evaluated once at program start and kept for its lifetime;
-- the checks below must run when `dsig-kats` calls them, and free what they allocate.
set_option compiler.extract_closed false

open Dsig.Ir Dsig.Piop.Verifier Dsig.Piop.PiopFs

def busNames (d : CanonicalDescriptor) : List String :=
  d.logupPulls.map (·.name) ++ d.linmemBuses.map (·.name) ++ d.beforeBounds.map (·.name)

def render (d : CanonicalDescriptor) : Except Err (List (Claim Ext5)) → String
  | .ok cls => "ok" ++ String.join (cls.map (fun c =>
      s!";{c.table}.{c.column}={hexStr (extBytes c.value)}"))
  | .error e =>
    let tn := fun (ti : Nat) => (d.tables.getD ti ⟨"", 0, []⟩).name
    match e with
    | .deferred => "deferred"
    | .parse w => s!"parse:{w}"
    | .zerocheck ti => s!"zerocheck:{tn ti}"
    | .gkrLayer ti m => s!"gkrlayer:{tn ti}:{m}"
    | .gkrLeaf ti => s!"gkrleaf:{tn ti}"
    | .zeroDen => "zeroden"
    | .unbalanced => "unbalanced"
    | .evalSumcheck ti => s!"evalsumcheck:{tn ti}"
    | .evalCheck => "evalcheck"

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
def mismatches (_ : Unit) : List (String × String × String) :=
  (katLines.map runCase).filter (fun (_, got, want) => got != want)

/-- The Rust verdict of every case: the last field of its line, `(runCase l).2.2` without running
the Lean verifier (`""` for a malformed line, as `runCase` gives). -/
def verdicts (_ : Unit) : List String := katLines.map fun l =>
  match l.splitOn " " with
  | [_, _, _, _, _, _, _, want] => want
  | _ => ""

def kat_PiopKat_1 : Unit → Bool := fun _ => decide (katLines.length ≥ 40)
def kat_PiopKat_2 : Unit → Bool := fun _ => decide ((mismatches ()).isEmpty)
-- The KAT reaches acceptance and these rejections (not `zeroden`: an honest or tampered proof
-- reaches the balance check only with true roots, whose denominators vanish only if `alpha` hits a
-- compressed tuple; `balance` itself is checked on a zero root in `PiopSoundBusFalsifiers`).
def kat_PiopKat_3 : Unit → Bool := fun _ => decide ((verdicts ()).any (·.startsWith "ok"))
def kat_PiopKat_4 : Unit → Bool := fun _ => decide ((verdicts ()).any (·.startsWith "deferred"))
-- An honest proof with the deferred columns `0.1` and `0.4` accepts with claims on both.
def kat_PiopKat_5 : Unit → Bool := fun _ => decide (katLines.any (fun l => match l.splitOn " " with
  | ["case", "box_deferred/proof", _, _, _, "0.1,0.4", _, want] =>
    want.startsWith "ok" && (want.splitOn ";0.1=").length > 1 && (want.splitOn ";0.4=").length > 1
  | _ => false))
def kat_PiopKat_6 : Unit → Bool := fun _ => decide ((verdicts ()).any (·.startsWith "zerocheck:"))
def kat_PiopKat_7 : Unit → Bool := fun _ => decide ((verdicts ()).any (·.startsWith "gkrlayer:"))
def kat_PiopKat_8 : Unit → Bool := fun _ => decide ((verdicts ()).any (·.startsWith "gkrleaf:"))
def kat_PiopKat_9 : Unit → Bool := fun _ => decide ((verdicts ()).any (· == "unbalanced"))
def kat_PiopKat_10 : Unit → Bool := fun _ => decide ((verdicts ()).any (·.startsWith "parse:"))

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_PiopKat : List (String × (Unit → Bool)) := [
  ("kat_PiopKat_1", kat_PiopKat_1),
  ("kat_PiopKat_2", kat_PiopKat_2),
  ("kat_PiopKat_3", kat_PiopKat_3),
  ("kat_PiopKat_4", kat_PiopKat_4),
  ("kat_PiopKat_5", kat_PiopKat_5),
  ("kat_PiopKat_6", kat_PiopKat_6),
  ("kat_PiopKat_7", kat_PiopKat_7),
  ("kat_PiopKat_8", kat_PiopKat_8),
  ("kat_PiopKat_9", kat_PiopKat_9),
  ("kat_PiopKat_10", kat_PiopKat_10)
]

end Dsig.Piop.PiopKat
