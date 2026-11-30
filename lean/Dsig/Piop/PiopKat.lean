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

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : List UInt8 :=
  let cs := s.toList
  (List.range (cs.length / 2)).map (fun i => (16 * hexVal (cs.getD (2 * i) '0') + hexVal (cs.getD (2 * i + 1) '0')).toUInt8)

def hexByte (b : UInt8) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

def hexStr (bs : List UInt8) : String := String.join (bs.map hexByte)

def extBytes (a : Ext5) : List UInt8 :=
  le64 a.c0.val ++ le64 a.c1.val ++ le64 a.c2.val ++ le64 a.c3.val ++ le64 a.c4.val

/-- `ti.ci=v,v,…;…` as a table assignment by table and column name. -/
def parsePub (d : CanonicalDescriptor) (s : String) : TableAssignment :=
  let entries : List (String × String × List Fp61) :=
    if s == "-" then [] else (s.splitOn ";").filterMap (fun e =>
      match e.splitOn "=" with
      | [key, vals] => match key.splitOn "." with
        | [ti, ci] =>
          let t := d.tables.getD ti.toNat! ⟨"", 0, []⟩
          let c := (t.columns.getD ci.toNat! (.committed "")).name
          some (t.name, c, (vals.splitOn ",").map (fun v => Fp61.ofNat v.toNat!))
        | _ => none
      | _ => none)
  fun tn cn j => match entries.find? (fun e => e.1 == tn && e.2.1 == cn) with
    | some (_, _, vs) => vs.getD j (Fp61.ofNat 0)
    | none => Fp61.ofNat 0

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

/-- `ti.ci,ti.ci,…` (or `-`) as the deferred list. -/
def parseDeferred (s : String) : List (Nat × Nat) :=
  if s == "-" then [] else (s.splitOn ",").filterMap (fun e =>
    match e.splitOn "." with
    | [ti, ci] => some (ti.toNat!, ci.toNat!)
    | _ => none)

/-- The Lean verdict on one KAT line, and the Rust one. -/
def runCase (line : String) : String × String × String :=
  match line.splitOn " " with
  | ["case", name, proto, cbor, pubs, dfr, proof, want] =>
    match decodeDescriptorBytes (unhex cbor) with
    | some d =>
      let pub := parsePub d pubs
      (name, render d (verifyBytes (unhex proto) (unhex cbor) d pub (parseDeferred dfr)
        (unhex proof)), want)
    | none => (name, "descriptor does not decode", want)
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
#guard (katLines.filter (fun l => match l.splitOn " " with
  | ["case", _, _, _, _, dfr, _, want] => dfr != "-" && want.startsWith "ok"
  | _ => false)).length ≥ 1
#guard verdicts.any (·.startsWith "zerocheck:")
#guard verdicts.any (·.startsWith "gkrlayer:")
#guard verdicts.any (·.startsWith "gkrleaf:")
#guard verdicts.any (·.startsWith "unbalanced:")
#guard verdicts.any (·.startsWith "parse:")

end Dsig.Piop.PiopKat
