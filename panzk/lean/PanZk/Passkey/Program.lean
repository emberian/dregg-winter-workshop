import PanZk.Zkvm.Slice
import PanZk.Passkey.Relation

/-! # The passkey glue program

The Pancake side of the passkey proof: a list of `Step`s (`PanZk.Zkvm.Events`) that loads the
assertion from memory, compares it with the statement, counts, assembles the signed message,
and hands everything heavy to coprocessors through calls. It authors no cryptography and no
parsing; those are the calls:

| id | coprocessor | reads | writes |
| --- | --- | --- | --- |
| 0 | SHA-256 of the clientDataJSON (`cdjLen` bytes) | its cells | the 32-byte hash |
| 1 | SHA-256 of `authData ‖ hash` (69 bytes) | four authData cells and five assembled cells | `e` |
| 2 | SHA-256 of `COSE_Key ‖ blind` (109 bytes) | the key cells | the commitment |
| 3 | P-256 ECDSA under the COSE_Key | the COSE_Key cells and `e` | `1` if some signature verifies |
| 4 | the clientDataJSON automaton | its cells | `1` if it accepts |

**Memory**, in cells of eight little-endian bytes from `base`: authData (37 bytes, five cells),
the clientDataJSON (`cdjLen` bytes), `COSE_Key ‖ blind` (109 bytes, fourteen cells), then the
cells the program and the calls write: the clientDataJSON hash, the five assembled message
cells, `e`, the commitment, and the two answers. The first three regions are the secret input.

**Public input variables**: `base`, the four words of `SHA-256(rpId)`, the four words of the key
commitment, the stored counter, `1` or `0` for "UV required", and the words of §5.8.1.2's
`expected` prefix (`limitedExpected`). The program ends with `result = 0` exactly when every
check of the glue passes (`passkey_vectors` in `ProgramVectors.lean` evaluates that on the test
vectors).

**One plan, two readings.** The program is written as a plan of events (`Ev`), lowered to steps
by `lower`, which numbers the request and response variables in order. `schedule` reads the same
plan as the memory schedule the prover's wiring needs, so the variable numbering is not restated
outside Lean. -/

namespace PanZk.Passkey

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

/-- What the program is specialised to: the clientDataJSON length and the length of the
§5.8.1.2 prefix (both public). -/
structure Shape where
  cdjLen : Nat
  prefixLen : Nat
  deriving Repr, DecidableEq

namespace Shape

variable (sh : Shape)

def cdjCells : Nat := (sh.cdjLen + 7) / 8

/-- Words of the clientDataJSON the prefix check loads: those holding bytes `0 .. prefixLen`,
the last of which is the byte that must be `}` or `,`. -/
def pw : Nat := sh.prefixLen / 8 + 1

/-! ### Cells -/

def cA (i : Nat) : Nat := i
def cC (i : Nat) : Nat := 5 + i
def cK (i : Nat) : Nat := 5 + sh.cdjCells + i
def cH (i : Nat) : Nat := 19 + sh.cdjCells + i
def cM (i : Nat) : Nat := 23 + sh.cdjCells + i
def cE (i : Nat) : Nat := 28 + sh.cdjCells + i
def cKH (i : Nat) : Nat := 32 + sh.cdjCells + i
def cOkP : Nat := 36 + sh.cdjCells
def cOkJ : Nat := 37 + sh.cdjCells
def cellsUsed : Nat := 38 + sh.cdjCells
/-- Cells of the secret input: authData, clientDataJSON, `COSE_Key ‖ blind`. -/
def inputCells : Nat := 19 + sh.cdjCells

/-! ### Variables -/

def vBase : Nat := 0
def vR (i : Nat) : Nat := 1 + i
def vKC (i : Nat) : Nat := 5 + i
def vStored : Nat := 9
def vUV : Nat := 10
def vResult : Nat := 11
def vP (i : Nat) : Nat := 12 + i
def vA (i : Nat) : Nat := 12 + sh.pw + i
def vH (i : Nat) : Nat := 17 + sh.pw + i
def vKH (i : Nat) : Nat := 21 + sh.pw + i
def vOkP : Nat := 25 + sh.pw
def vOkJ : Nat := 26 + sh.pw
def vCp (i : Nat) : Nat := 27 + sh.pw + i
def vM (i : Nat) : Nat := 27 + 2 * sh.pw + i
/-- The clientDataJSON word holding its last byte. -/
def vLast : Nat := 32 + 2 * sh.pw
def firstReq : Nat := 33 + 2 * sh.pw

end Shape

/-! ## Events and their lowering -/

/-- One event of the plan. -/
inductive Ev where
  /-- Load cell `cell` into variable `x`. -/
  | load (x cell : Nat)
  /-- Store the value of `v` into cell `cell`, through the value variable `qv`. -/
  | store (qv cell : Nat) (v : FExp)
  /-- Call coprocessor `f` on the cells `ins`, writing the cells `outs`. -/
  | call (f : Nat) (ins outs : List Nat)

/-- The address of a cell: `base ||| 8 c`. The statement requires `base` to be a multiple of
`8 · 2^k` for a `2^k` above every cell index (the prover's memory has a power of two of cells
beyond `cellsUsed`), and then this is `base + 8 c` without a carry chain in the circuit (the glue's
address computations are most of its gates otherwise). -/
def cellAddr (c : Nat) : FExp := if c = 0 then .var 0 else .op .Or (.var 0) (.const (BitVec.ofNat 64 (8 * c)))

/-- `q := addr c₀; q + 1 := addr c₁; …`. -/
def assignCells (q : Nat) : List Nat → List FStmt
  | [] => []
  | c :: cs => .assign q (cellAddr c) :: assignCells (q + 1) cs

/-- Request variables are numbered from `q`, response variables from `r`, in plan order. -/
def lower : List Ev → Nat → Nat → List Step
  | [], _, _ => []
  | .load x c :: rest, q, r => .load x q r (cellAddr c) :: lower rest (q + 1) (r + 1)
  | .store qv c v :: rest, q, r => .store q qv (cellAddr c) v :: lower rest (q + 1) r
  | .call f ins outs :: rest, q, r =>
    .call f (seqAll (assignCells q (ins ++ outs))) ((List.range ins.length).map (q + ·))
      ((List.range outs.length).map (q + ins.length + ·)) :: lower rest (q + ins.length + outs.length) r

def Ev.requests : Ev → Nat
  | .load .. | .store .. => 1
  | .call _ ins outs => ins.length + outs.length

def Ev.responses : Ev → Nat
  | .load .. => 1
  | _ => 0

/-! ## The program -/

namespace Shape

variable (sh : Shape)

private def x (a b : FExp) : FExp := .op .Xor a b
private def o (a b : FExp) : FExp := .op .Or a b
private def n (a b : FExp) : FExp := .op .And a b
private def k (w : Nat) : FExp := .const (BitVec.ofNat 64 w)
private def v (i : Nat) : FExp := .var i
private def shr (a : FExp) (s : Nat) : FExp := .shift .Lsr a s
private def shl (a : FExp) (s : Nat) : FExp := .shift .Lsl a s

/-- Word `i` of the assembled message `authData ‖ SHA-256(clientDataJSON)`, `i = 4 .. 8` (the
first four are authData's own cells). -/
def msgWord : Nat → FExp
  | 4 => o (n (v (sh.vA 4)) (k 0xFFFFFFFFFF)) (shl (v (sh.vH 0)) 40)
  | 8 => shr (v (sh.vH 3)) 24
  | i => o (shr (v (sh.vH (i - 5))) 24) (shl (v (sh.vH (i - 4))) 40)

/-- The mask of the prefix bytes in word `i` of the clientDataJSON. -/
def pfxMask (i : Nat) : Nat :=
  ((List.range 8).filter fun j => 8 * i + j < sh.prefixLen).foldl (fun m j => m ||| (0xFF <<< (8 * j))) 0

/-- The flags byte, authData byte 32. -/
def flagsE : FExp := n (v (sh.vA 4)) (k 0xFF)

/-- The signature counter, authData bytes 33–36 read big-endian. -/
def countE : FExp :=
  let b (j : Nat) := n (shr (v (sh.vA 4)) (8 * j)) (k 0xFF)
  o (o (o (shl (b 1) 24) (shl (b 2) 16)) (shl (b 3) 8)) (b 4)

/-- The disjunction of `es`, `0` for none. -/
def ors : List FExp → FExp
  | [] => k 0
  | [e] => e
  | e :: es => o e (ors es)

/-- Nonzero exactly when some check of the glue fails. -/
def mismatch : FExp :=
  let f := sh.flagsE
  let bit (e : FExp) (j : Nat) := n (shr e j) (k 1)
  let nextByte := n (shr (v (sh.vCp (sh.prefixLen / 8))) (8 * (sh.prefixLen % 8))) (k 0xFF)
  ors <|
    -- rpIdHash
    ((List.range 4).map fun i => x (v (sh.vA i)) (v (vR i))) ++
    -- UP, UV if required, BS only with BE
    [ x (bit f 0) (k 1),
      n (v vUV) (x (bit f 2) (k 1)),
      n (bit f 4) (x (bit f 3) (k 1)),
    -- AT and ED clear: 37 bytes of authenticator data carry neither attested data nor extensions
      bit f 6, bit f 7,
    -- the counter: (count = 0 and stored = 0) or stored < count
      x (o (.cmp .Lower (v vStored) sh.countE) (.cmp .Equal (o sh.countE (v vStored)) (k 0))) (k 1) ] ++
    -- the §5.8.1.2 prefix, then `}` or `,`
    ((List.range sh.pw).map fun i => n (x (v (sh.vCp i)) (v (vP i))) (k (sh.pfxMask i))) ++
    [ n (.cmp .NotEqual nextByte (k 0x7D)) (.cmp .NotEqual nextByte (k 0x2C)) ] ++
    -- the key commitment
    ((List.range 4).map fun i => x (v (sh.vKH i)) (v (vKC i))) ++
    -- the clientDataJSON's last byte is not 0: the automaton reads it padded with zeros, so a
    -- text that ends in 0 would be read as a shorter one (`cdjDfa_sound`'s `hlast`)
    [ .cmp .Equal (n (shr (v sh.vLast) (8 * ((sh.cdjLen - 1) % 8))) (k 0xFF)) (k 0) ] ++
    -- the answers of the P-256 and clientDataJSON coprocessors
    [ x (v sh.vOkP) (k 1), x (v sh.vOkJ) (k 1) ]

/-- The plan. -/
def plan : List Ev :=
  ((List.range 5).map fun i => .load (sh.vA i) (cA i)) ++
  [ .call 0 ((List.range sh.cdjCells).map cC) ((List.range 4).map sh.cH) ] ++
  ((List.range 4).map fun i => .load (sh.vH i) (sh.cH i)) ++
  ((List.range 5).map fun i => .store (sh.vM i) (sh.cM i) (sh.msgWord (4 + i))) ++
  [ .call 1 ((List.range 4).map cA ++ (List.range 5).map sh.cM) ((List.range 4).map sh.cE),
    .call 2 ((List.range 14).map sh.cK) ((List.range 4).map sh.cKH),
    .call 3 ((List.range 10).map sh.cK ++ (List.range 4).map sh.cE) [sh.cOkP],
    .call 4 ((List.range sh.cdjCells).map cC) [sh.cOkJ] ] ++
  ((List.range 4).map fun i => .load (sh.vKH i) (sh.cKH i)) ++
  [ .load sh.vOkP sh.cOkP, .load sh.vOkJ sh.cOkJ ] ++
  ((List.range sh.pw).map fun i => .load (sh.vCp i) (cC i)) ++
  [ .load sh.vLast (cC ((sh.cdjLen - 1) / 8)) ]

def nReq : Nat := (sh.plan.map Ev.requests).sum
def nResp : Nat := (sh.plan.map Ev.responses).sum
def firstResp : Nat := sh.firstReq + sh.nReq
def nvars : Nat := sh.firstResp + sh.nResp

/-- The passkey program. -/
def program : List Step := lower sh.plan sh.firstReq sh.firstResp ++ [.pure (.assign vResult sh.mismatch)]

def layout (base : Word) : Layout := { nvars := sh.nvars, ncells := 0, base := base }

end Shape

/-! ## The coprocessors' functions -/

/-- The little-endian bytes of words. -/
def wordsBytes (ws : List Word) : List UInt8 :=
  ws.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w.toNat / 256 ^ i % 256)

/-- Little-endian words of bytes, the last one padded with zeros. -/
def bytesWords (bs : List UInt8) : List Word :=
  (List.range ((bs.length + 7) / 8)).map fun i =>
    BitVec.ofNat 64 ((List.range 8).foldl (fun acc j => acc + (bs.getD (8 * i + j) 0).toNat * 256 ^ j) 0)

/-- The functions of the five calls. `p256Ok cose e` and `jsonOk cdj` are the answers of the
P-256 and automaton coprocessors; the soundness theorem fixes what they must imply. -/
def calls (sh : Shape) (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool) :
    Nat → List Word → List Word
  | 0, ws => bytesWords (sha256 ((wordsBytes ws).take sh.cdjLen))
  | 1, ws => bytesWords (sha256 ((wordsBytes ws).take 69))
  | 2, ws => bytesWords (sha256 ((wordsBytes ws).take 109))
  | 3, ws => [if p256Ok ((wordsBytes ws).take 77) ((wordsBytes (ws.drop 10)).take 32) then 1 else 0]
  | 4, ws => [if jsonOk ((wordsBytes ws).take sh.cdjLen) then 1 else 0]
  | _, _ => []

/-! ## Statement and memory -/

/-- The shape of a statement and a clientDataJSON length. -/
def shapeOf (st : Statement) (cdjLen : Nat) : Shape :=
  { cdjLen := cdjLen, prefixLen := (limitedExpected st.challenge st.originCps).length }

/-- The words of `bs` padded with zeros to `n` words. -/
def wordsN (bs : List UInt8) (n : Nat) : List Word := (bytesWords (bs ++ List.replicate (8 * n) 0)).take n

/-- The program's input state for `st` with the given responses: public words, zeros, the
responses at their variables. -/
def inputVars (sh : Shape) (st : Statement) (base : Word) (resp : List Word) : List Word :=
  let pub : List Word := [base] ++ wordsN (sha256 st.rpId) 4 ++ wordsN st.keyCommitment.toList 4 ++
    [BitVec.ofNat 64 st.storedSignCount.toNat, if st.requireUV then 1 else 0, 0] ++
    wordsN (limitedExpected st.challenge st.originCps) sh.pw
  pub ++ List.replicate (sh.firstResp - pub.length) 0 ++ resp

/-- The secret input as the first `inputCells` cells, then zeros. -/
def inputMem (sh : Shape) (a : Assertion) : List Word :=
  wordsN a.authData 5 ++ wordsN a.clientDataJSON sh.cdjCells ++
    wordsN (a.credentialPublicKey ++ a.blind) 14 ++ List.replicate (sh.cellsUsed - sh.inputCells) 0

end PanZk.Passkey
