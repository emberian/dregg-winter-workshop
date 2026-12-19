/-
# `Dsig.Spine.BinPcsVerifyKat` — the Lean `BinPcs` verifier agrees with the Rust one on every case

`BinPcsVerifyKatData.katLines` (written by `crates/dsig-binfield/src/pcs_verify_kat.rs`) holds
honest openings at plan-table shapes and, for every refusal `verify_inner` reaches, openings
changed to reach it, each with the Rust verdict. For each case this file runs
`BinPcsVerify.verifyDescriptor` on the same descriptor, root, claims and proof bytes, from
`BinTranscript::new` of the same label, and renders its verdict as the Rust side does. The checks:

* every case's verdict is the Rust one, by shape (`c13`, `c17`, …): the honest opening alone (its
  time is one verification at that shape) and the changed ones;
* the cases accept and reach every refusal `verify_inner` produces at plan-table parameters;
* the soundness model `binPcsVerifyAt`, at the coins `BinPcsVerify.coins` draws and with the
  verifier's pieces, accepts the honest openings and refuses openings changed in a lane, a round
  message, a stage-`0` fiber and a stage-`1` fiber: the hypothesis of
  `verify_accept_binPcsVerifyAt` cannot be dropped;
* the verifier's weight `wEvalOf` (`RingFrobCoeffs::eval`) is the dense
  `sum_y eq(r', y) phi_alpha(sum_i eta^i eq(z_i,hi, y))` at the honest openings' coins.

They are run compiled by `lake exe dsig-kats` (`KatMain.lean`); nothing here is a theorem.
-/
import Dsig.Spine.BinPcsVerify
import Dsig.Spine.BinPcsVerifyKatData

namespace Dsig.Spine.BinPcsVerifyKat

-- Compiled, an argument-free term is evaluated once at program start and kept for its lifetime;
-- the checks below must run when `dsig-kats` calls them, and free what they allocate.
set_option compiler.extract_closed false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhexGo : List Char → List UInt8 → List UInt8
  | a :: b :: rest, acc => unhexGo rest ((16 * hexVal a + hexVal b).toUInt8 :: acc)
  | _, acc => acc.reverse

def unhex (s : String) : Bytes := unhexGo s.toList []

/-- `z:v,z:v,…` (or `-`) as claims. -/
def parseClaims (s : String) : List (Claim E) :=
  if s == "-" then [] else (s.splitOn ",").map fun c =>
    match c.splitOn ":" with
    | [z, v] => ((chunks 40 (unhex z)).map extOf, extOf (unhex v))
    | _ => ([], zero)

structure Case where
  name : String
  proto : Bytes
  desc : Bytes
  root : Bytes
  claims : List (Claim E)
  proof : Bytes
  want : String

def parse (line : String) : Option Case :=
  match line.splitOn " " with
  | ["case", name, proto, desc, root, cl, proof, want] =>
    some ⟨name, unhex proto, unhex desc, unhex root, parseClaims cl, unhex proof, want⟩
  | _ => none

def cases (_ : Unit) : List Case := katLines.filterMap parse

/-- The Lean verdict, rendered as the Rust one. -/
def run (c : Case) : String :=
  match verifyDescriptor c.desc c.root c.claims c.proof (Transcript.new c.proto) with
  | .ok () => "ok"
  | .error e => e.render

def byPrefix (p : String) : List Case := (cases ()).filter (·.name.startsWith (p ++ "/"))

/-- The honest opening of a shape gets the Rust verdict (`ok`); its time is one verification. -/
def honestAgrees (p : String) : Bool :=
  match (byPrefix p).find? (·.name == p ++ "/honest") with
  | some c => c.want == "ok" && run c == "ok"
  | none => false

/-- Every changed opening of a shape gets the Rust verdict. -/
def tampersAgree (p : String) : Bool :=
  let cs := (byPrefix p).filter (·.name != p ++ "/honest")
  !cs.isEmpty && cs.all fun c => run c == c.want

def find (name : String) : Option Case := (cases ()).find? (·.name == name)

/-- `(word % 2^powBits == 0) && binPcsVerifyAt …` at the case's coins, with the verifier's pieces. -/
def abstractAccepts (c : Case) : Option Bool := do
  let r ← rowOf c.desc
  let ms ← suiteOf c.desc
  let pf ← decodeProof ms.db c.proof
  let cn := coins ms r c.root c.claims pf (Transcript.new c.proto)
  pure (cn.powWord % 2 ^ r.powBits == 0 &&
    binPcsVerifyAt bin320 r.shape c.claims none (laneEvalsOf pf) (ringPOf r c.claims none pf) (finalOf pf)
      (finalEvalOf r.finalVars) (wEvalOf c.claims) (baseFoldOf ms r c.root pf) cn.eta cn.alpha cn.rs cn.qIdx)

def eqAt (pt : List E) (y : Nat) : E :=
  (pt.zipIdx).foldl (fun acc (x, t) => mul acc (if y.testBit t then x else add one x)) one

/-- `phi_alpha(x) = sum_k bit_k(x) alpha^k`. -/
def phiAlpha (pows : Array E) (x : E) : E :=
  esum ((List.range 320).filterMap fun k => if extBit x k then some (pows.getD k zero) else none)

/-- The dense ring-switching weight `sum_y eq(r', y) phi_alpha(sum_i eta^i eq(z_i,hi, y))`. -/
def denseWeight (claims : List (Claim E)) (η α : E) (rp : List E) : E :=
  let pows := powersAlpha α
  esum ((List.range (2 ^ rp.length)).map fun y =>
    let inner := (claims.foldl (fun (acc, ep) cl => (add acc (mul ep (eqAt (cl.1.drop 6) y)), mul ep η))
      (zero, one)).1
    mul (eqAt rp y) (phiAlpha pows inner))

def weightAgrees (name : String) : Bool :=
  match find name with
  | none => false
  | some c => match rowOf c.desc, suiteOf c.desc with
    | some r, some ms =>
      (match decodeProof ms.db c.proof with
      | none => false
      | some pf =>
        let cn := coins ms r c.root c.claims pf (Transcript.new c.proto)
        let rp := cn.rs.map Prod.fst
        wEvalOf c.claims cn.eta cn.alpha rp == denseWeight c.claims cn.eta cn.alpha rp)
    | _, _ => false

def kat_BinPcsVerifyKat_count : Unit → Bool := fun _ =>
  decide ((cases ()).length = katLines.length ∧ katLines.length ≥ 50)
def kat_BinPcsVerifyKat_c13_honest : Unit → Bool := fun _ => honestAgrees "c13"
def kat_BinPcsVerifyKat_c13_tampered : Unit → Bool := fun _ => tampersAgree "c13"
def kat_BinPcsVerifyKat_c17_honest : Unit → Bool := fun _ => honestAgrees "c17"
def kat_BinPcsVerifyKat_c17_tampered : Unit → Bool := fun _ => tampersAgree "c17"
def kat_BinPcsVerifyKat_q13_honest : Unit → Bool := fun _ => honestAgrees "q13"
def kat_BinPcsVerifyKat_q13_tampered : Unit → Bool := fun _ => tampersAgree "q13"
def kat_BinPcsVerifyKat_c16_honest : Unit → Bool := fun _ => honestAgrees "c16"
def kat_BinPcsVerifyKat_c16_tampered : Unit → Bool := fun _ => tampersAgree "c16"
def kat_BinPcsVerifyKat_q17_honest : Unit → Bool := fun _ => honestAgrees "q17"
def kat_BinPcsVerifyKat_q17_tampered : Unit → Bool := fun _ => tampersAgree "q17"
def kat_BinPcsVerifyKat_q18_honest : Unit → Bool := fun _ => honestAgrees "q18"
def kat_BinPcsVerifyKat_q18_tampered : Unit → Bool := fun _ => tampersAgree "q18"
def kat_BinPcsVerifyKat_c22_honest : Unit → Bool := fun _ => honestAgrees "c22"
def kat_BinPcsVerifyKat_c22_tampered : Unit → Bool := fun _ => tampersAgree "c22"
def kat_BinPcsVerifyKat_offcode : Unit → Bool := fun _ =>
  let cs := (cases ()).filter (·.name.startsWith "offcode")
  cs.length = 2 && cs.all fun c => run c == c.want
/-- The cases accept, and reach every refusal `verify_inner` produces at plan-table parameters
(`BaseFoldSumcheck`, `FoldConsistency` and `Size` it does not produce there). -/
def kat_BinPcsVerifyKat_coverage : Unit → Bool := fun _ =>
  let ws := (cases ()).map (·.want)
  ["ok", "decode", "shape", "claims", "ringswitch", "sumcheck", "pow", "merkle:0", "merkle:1",
    "finalpoly"].all ws.contains
/-- `binPcsVerifyAt` accepts the honest openings at their coins. -/
def kat_BinPcsVerifyKat_abstract_accepts : Unit → Bool := fun _ =>
  ["c13/honest", "q13/honest", "c17/honest"].all fun n => (find n >>= abstractAccepts) == some true
/-- `binPcsVerifyAt` refuses openings changed in a lane, a round message, a stage-`0` fiber and a
stage-`1` fiber, at their coins. -/
def kat_BinPcsVerifyKat_abstract_refuses : Unit → Bool := fun _ =>
  ["c13/lane", "c13/sumcheck_fold", "c13/base_fiber", "c17/ext_fiber"].all fun n =>
    (find n >>= abstractAccepts) == some false
/-- `RingFrobCoeffs::eval` summed over the claims is the dense weight, at shapes of `7`, `10` and
`11` word variables with one, two and three claims. -/
def kat_BinPcsVerifyKat_weight : Unit → Bool := fun _ =>
  ["c13/honest", "q13/honest", "c16/honest", "c17/honest"].all weightAgrees

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_BinPcsVerifyKat : List (String × (Unit → Bool)) := [
  ("kat_BinPcsVerifyKat_count", kat_BinPcsVerifyKat_count),
  ("kat_BinPcsVerifyKat_c13_honest", kat_BinPcsVerifyKat_c13_honest),
  ("kat_BinPcsVerifyKat_c13_tampered", kat_BinPcsVerifyKat_c13_tampered),
  ("kat_BinPcsVerifyKat_c17_honest", kat_BinPcsVerifyKat_c17_honest),
  ("kat_BinPcsVerifyKat_c17_tampered", kat_BinPcsVerifyKat_c17_tampered),
  ("kat_BinPcsVerifyKat_q13_honest", kat_BinPcsVerifyKat_q13_honest),
  ("kat_BinPcsVerifyKat_q13_tampered", kat_BinPcsVerifyKat_q13_tampered),
  ("kat_BinPcsVerifyKat_c16_honest", kat_BinPcsVerifyKat_c16_honest),
  ("kat_BinPcsVerifyKat_c16_tampered", kat_BinPcsVerifyKat_c16_tampered),
  ("kat_BinPcsVerifyKat_q17_honest", kat_BinPcsVerifyKat_q17_honest),
  ("kat_BinPcsVerifyKat_q17_tampered", kat_BinPcsVerifyKat_q17_tampered),
  ("kat_BinPcsVerifyKat_q18_honest", kat_BinPcsVerifyKat_q18_honest),
  ("kat_BinPcsVerifyKat_q18_tampered", kat_BinPcsVerifyKat_q18_tampered),
  ("kat_BinPcsVerifyKat_c22_honest", kat_BinPcsVerifyKat_c22_honest),
  ("kat_BinPcsVerifyKat_c22_tampered", kat_BinPcsVerifyKat_c22_tampered),
  ("kat_BinPcsVerifyKat_offcode", kat_BinPcsVerifyKat_offcode),
  ("kat_BinPcsVerifyKat_coverage", kat_BinPcsVerifyKat_coverage),
  ("kat_BinPcsVerifyKat_abstract_accepts", kat_BinPcsVerifyKat_abstract_accepts),
  ("kat_BinPcsVerifyKat_abstract_refuses", kat_BinPcsVerifyKat_abstract_refuses),
  ("kat_BinPcsVerifyKat_weight", kat_BinPcsVerifyKat_weight)
]

end Dsig.Spine.BinPcsVerifyKat
