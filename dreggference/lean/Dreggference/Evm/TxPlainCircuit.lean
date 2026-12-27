-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StateHolds
import Dreggference.Evm.TxWords
import Dreggference.Evm.TxPlain

/-!
# A plain value transfer as one circuit between two state roots

`plainTxCircuit S` checks one EIP-1559 transfer with no call data and no access list to an
account without code, between the state root before and the state root after it. The recipient
either exists (`RcpShape.old`: its leaf is changed in place) or does not (`RcpShape.new`: the
transfer carries a nonzero value and a new leaf is inserted under a branch, `TrieAcct.acctInsK`,
after the circuit opened the key's absence). Its 48 public
words, as twelve 256-bit values of four little-endian limbs (`Sym.pubNat pubIo i`; the two
roots as 32 bytes, `pubBytes pubIo 0` and `1`):

| `i` | value |
| --- | --- |
| 0, 1 | state root before, after |
| 2, 3, 4 | sender, recipient, block coinbase (addresses) |
| 5 | value |
| 6, 7 | the fee cap and priority fee per gas |
| 8 | the block's base fee |
| 9, 10, 11 | nonce, gas limit, gas used |

Three account pieces (`TrieAcct.acctBodyK`) are chained over one witness: the sender's leaf from
the root before to a root `R1`, the recipient's from `R1` to `R2`, the coinbase's from `R2` to the
root after; each key is Keccak-256 of the address word's 20 bytes, computed in the circuit
(`addrKeyW`), and the sender's and recipient's code hash is Keccak-256 of the empty string,
computed in the circuit. The arithmetic is the transaction's, on words (`TxWords`):

* admission: the nonce is the sender's and not `2^64 − 1`; the gas limit is at least 21,000 and
  below `2^24` (Osaka's cap, which every earlier fork's limit allows); the priority fee and the
  base fee are at most the fee cap; `gasLimit × feeCap` is below `2^256`, and with the value at
  most the sender's balance;
* the effective price `min(priority, feeCap − baseFee) + baseFee`; gas used 21,000;
* the sender's nonce plus one and balance less `21,000 × price` and the value; the recipient's
  balance plus the value; the coinbase's balance plus `21,000 × (price − baseFee)`;
* the three addresses differ and the recipient is not below `2^16` (no precompile is).

`plain_root` states Jaune's run: for every Jaune `State` held by a trie with the published root
before (`StateHolds.Holds`), every block and every EIP-1559 transaction with the published words
whose signature recovers to the published sender, `Transaction.run` succeeds, uses the
published gas, adds it to the block's execution and cumulative gas, writes a receipt with status 1
and no logs, and a trie with the published root after holds the state after it; or two of the byte
strings the statement hashes have one Keccak-256 digest (`plainSeen`: the witness's opened paths
(`plainWit`, built over the stub words the circuit allocates),
the trie before, the three addresses, the state's addresses and codes).
-/

namespace Dreggference.Evm.TxPlainCircuit
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256 Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## The circuit -/

/-- The recipient's update: an account that exists, changed in place, or a new account
inserted under a branch. -/
inductive RcpShape where
  | old (A : AcctK)
  | new (A : AcctInsK)
  deriving Repr

def RcpShape.ok : RcpShape → Bool
  | .old A => A.ok
  | .new A => A.ok

def RcpShape.isNew : RcpShape → Bool
  | .old _ => false
  | .new _ => true

/-- The number of child-digest words the recipient's path takes. -/
def RcpShape.stubs : RcpShape → Nat
  | .old A => 64 * A.shape.length
  | .new A => 64 * (A.upper.length + 1)

/-- The three account updates: sender, recipient, coinbase. -/
structure PlainShape where
  snd : AcctK
  rcp : RcpShape
  cb : AcctK
  deriving Repr

def PlainShape.ok (S : PlainShape) : Bool := S.snd.ok && S.rcp.ok && S.cb.ok

/-- The four limbs of a constant below `2 ^ 64`. -/
def constLins (n : Nat) : List SlabLin := [SlabLin.const (BitVec.ofNat 64 n), .zero, .zero, .zero]

/-- Words `4 j ..< 4 j + 4` as indices. -/
def si (v : List WWord) (j : Nat) : List Nat := ((v.drop (4 * j)).take 4).map (·.idx)

/-- The recipient's piece, from root `root` to `root'`, at the key `kt`, for the value `vl`:
an account with nonce, balance and storage root in `tA` (words 0-3, 4-7, 8-11) gains the value;
or a new account (nonce zero, the empty storage trie's root computed here) is inserted holding
the value, which is then not zero. `ec` holds Keccak-256 of the empty code. -/
def rcpPiece (r : RcpShape) (root root' : List WWord) (vl : List SlabLin) (tA : List WWord) (ec : List Nat)
    (kt : WVec 4) (st : WVec r.stubs) : SlabM Unit :=
  match r, st with
  | .old A, st => do
    let bt' ← addExactW (Sym.chunk tA 1) vl
    acctBodyK A ⟨root, root', Sym.chunk tA 0, Sym.chunk tA 1, Sym.chunk tA 0, bt', si tA 2, ec, si tA 2, ec⟩ kt st
  | .new A, st => do
    neW vl (constLins 0)
    let es ← keccakLayW (segsLen [.c [0x80]]) (segLay 0 [.c [0x80]])
    acctInsK A root root' (constLins 0) vl es.indices ec kt st

theorem rcpPiece_noPub (r : RcpShape) (root root' : List WWord) (vl : List SlabLin) (tA : List WWord)
    (ec : List Nat) (kt : WVec 4) (st : WVec r.stubs) : Sym.NoPub (rcpPiece r root root' vl tA ec kt st) := by
  cases r with
  | old A =>
    exact Sym.NoPub.bind (addExactW_noPub _ _) fun _ => acctBodyK_noPub _ _ _ _
  | new A =>
    exact Sym.NoPub.bind (neW_noPub _ _) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => acctInsK_noPub _ _ _ _ _ _ _ _ _

/-- The words a plain-transfer circuit allocates for its prover: the roots between the pieces
(`mid`), the sender's (`sA`), recipient's (`tA`) and coinbase's (`cA`) account words, and the first
word of each path's child digests (`sbS`, `sbT`, `sbC`). -/
structure PlainVecs where
  mid : List WWord
  sA : List WWord
  tA : List WWord
  cA : List WWord
  sbS : Nat
  sbT : Nat
  sbC : Nat

/-- The rows after the public words. The prover's words come first: the roots between the
pieces, the sender's balance and storage root, the recipient's nonce, balance and storage root,
the coinbase's nonce, balance, storage root and code hash, then the child digests of each path.
Returns where they are. -/
def plainBody (S : PlainShape) (pub : WVec 48) : SlabM PlainVecs := do
  let mid ← allocPrivVec 8
  let sA ← allocPrivVec 8
  let tA ← allocPrivVec 12
  let cA ← allocPrivVec 16
  let stS ← allocPrivVec (64 * S.snd.shape.length)
  let stT ← allocPrivVec S.rcp.stubs
  let stC ← allocPrivVec (64 * S.cb.shape.length)
  let P := pub.words
  neW (Sym.chunk P 9) (constLins (2 ^ 64 - 1))
  leW (Sym.chunk P 10) (constLins (2 ^ 24 - 1))
  leW (constLins 21000) (Sym.chunk P 10)
  eqW (Sym.chunk P 11) (constLins 21000)
  leW (Sym.chunk P 7) (Sym.chunk P 6)
  leW (Sym.chunk P 8) (Sym.chunk P 6)
  leW (constLins 65536) (Sym.chunk P 3)
  neW (Sym.chunk P 2) (Sym.chunk P 3)
  neW (Sym.chunk P 2) (Sym.chunk P 4)
  neW (Sym.chunk P 3) (Sym.chunk P 4)
  let n1 ← addExactW (Sym.chunk P 9) (constLins 1)
  let d ← subExactW (Sym.chunk P 6) (Sym.chunk P 8)
  let f ← subW (Sym.chunk P 7) d
  let e0 ← Sym.selectW f.2 (Sym.chunk P 7) d
  let e ← addExactW e0 (Sym.chunk P 8)
  let m ← mulSmallW (P.getD 40 default) 24 (Sym.chunk P 6 ++ [SlabLin.zero])
  eqW [m.getD 4 SlabLin.zero] [SlabLin.zero]
  let sm ← addExactW (m.take 4) (Sym.chunk P 5)
  leW sm (Sym.chunk sA.words 0)
  let c1 ← mulSmallW (P.getD 44 default) 24 (e ++ [SlabLin.zero])
  eqW [c1.getD 4 SlabLin.zero] [SlabLin.zero]
  let bs1 ← subExactW (Sym.chunk sA.words 0) (c1.take 4)
  let bs' ← subExactW bs1 (Sym.chunk P 5)
  let pe ← subExactW e (Sym.chunk P 8)
  let c2 ← mulSmallW (P.getD 44 default) 24 (pe ++ [SlabLin.zero])
  eqW [c2.getD 4 SlabLin.zero] [SlabLin.zero]
  let bc' ← addExactW (Sym.chunk cA.words 1) (c2.take 4)
  let ks ← addrKeyW (Sym.chunk P 2)
  let kt ← addrKeyW (Sym.chunk P 3)
  let kc ← addrKeyW (Sym.chunk P 4)
  let ec ← keccakLayW (segsLen []) (segLay 0 [])
  acctBodyK S.snd ⟨P.take 4, mid.words.take 4, Sym.chunk P 9, Sym.chunk sA.words 0, n1, bs',
    si sA.words 1, ec.indices, si sA.words 1, ec.indices⟩ ks stS
  rcpPiece S.rcp (mid.words.take 4) ((mid.words.drop 4).take 4) (Sym.chunk P 5) tA.words ec.indices kt stT
  acctBodyK S.cb ⟨(mid.words.drop 4).take 4, (P.drop 4).take 4, Sym.chunk cA.words 0, Sym.chunk cA.words 1,
    Sym.chunk cA.words 0, bc', si cA.words 2, si cA.words 3, si cA.words 2, si cA.words 3⟩ kc stC
  return ⟨mid.words, sA.words, tA.words, cA.words, (stS.words.headD default).idx, (stT.words.headD default).idx,
    (stC.words.headD default).idx⟩

def plainM (S : PlainShape) : SlabM (WVec 48) := do
  let pub ← allocPubVec 48
  let _ ← plainBody S pub
  return pub

def plainTxCircuit (S : PlainShape) : SlabCircuit := SlabM.build (plainM S)

theorem plainBody_noPub (S : PlainShape) (pub : WVec 48) : Sym.NoPub (plainBody S pub) := by
  unfold plainBody
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (subW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.selectW_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (mulSmallW_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (mulSmallW_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (mulSmallW_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addrKeyW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (addrKeyW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (addrKeyW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (acctBodyK_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (rcpPiece_noPub _ _ _ _ _ _ _ _) fun _ => ?_
  exact Sym.NoPub.bind (acctBodyK_noPub _ _ _ _) fun _ => Sym.NoPub.pure _

/-! ## What an accepted circuit says, on numbers and bytes -/

/-- The bytes of the trie key of the address held in a word: Keccak-256 of its low 20 bytes. -/
def keyBytes (v : Nat) : Raw := kec ((Nat.toU256 v).toBytes.drop 12)

/-- The trie key of the address held in a word. -/
def keyOfNat (v : Nat) : List Nat := keyNibs (keyBytes v)

/-- The effective price per gas. -/
def effPrice (pubIo : List (BitVec 64)) : Nat :=
  min (Sym.pubNat pubIo 7) (Sym.pubNat pubIo 6 - Sym.pubNat pubIo 8) + Sym.pubNat pubIo 8

/-- The values the witness chooses. -/
structure PlainWit where
  R1 : Raw
  R2 : Raw
  bs : Nat
  ss : Raw
  nt : Nat
  bt : Nat
  st : Raw
  nc : Nat
  bc : Nat
  sc : Raw
  cc : Raw
  P1 : Node
  P1' : Node
  P2 : Node
  P2' : Node
  P3 : Node
  P3' : Node

/-- One account piece's conclusion: an opened path with root `r` holding `v` at `k`, on which
putting `v'` gives a path with root `r'`. -/
def Step (P P' : Node) (r r' : Raw) (k : List Nat) (v v' : Raw) : Prop :=
  Wf true P ∧ P.isStub = false ∧ P'.isStub = false ∧ rootOf P = r ∧ rootOf P' = r' ∧
    P.get k = some (some v) ∧ P.put k v' = some P'

/-- An insert piece's conclusion: an opened path with root `r` on which `k` reads absent, and on
which putting `v'` gives a path with root `r'`. -/
def InsStep (P P' : Node) (r r' : Raw) (k : List Nat) (v' : Raw) : Prop :=
  Wf true P ∧ P.isStub = false ∧ P'.isStub = false ∧ rootOf P = r ∧ rootOf P' = r' ∧
    P.get k = some none ∧ P.put k v' = some P'

/-- The recipient's part: an existing account gains the value, or a new one is inserted with it. -/
def RcpOk (pubIo : List (BitVec 64)) (z : PlainWit) : Bool → Prop
  | false => z.bt + Sym.pubNat pubIo 5 < 2 ^ 256 ∧
      Step z.P2 z.P2' z.R1 z.R2 (keyOfNat (Sym.pubNat pubIo 3))
        (acctVal z.nt z.bt z.st (kec [])) (acctVal z.nt (z.bt + Sym.pubNat pubIo 5) z.st (kec []))
  | true => Sym.pubNat pubIo 5 ≠ 0 ∧
      InsStep z.P2 z.P2' z.R1 z.R2 (keyOfNat (Sym.pubNat pubIo 3))
        (acctVal 0 (Sym.pubNat pubIo 5) (kec [0x80]) (kec []))

/-- What an accepted `plainTxCircuit` says, for a recipient that exists (`new = false`) or not. -/
structure PlainOk (pubIo : List (BitVec 64)) (new : Bool) (z : PlainWit) : Prop where
  nonce : Sym.pubNat pubIo 9 ≠ 2 ^ 64 - 1
  gasLe : Sym.pubNat pubIo 10 ≤ 2 ^ 24 - 1
  gasGe : 21000 ≤ Sym.pubNat pubIo 10
  used : Sym.pubNat pubIo 11 = 21000
  prio : Sym.pubNat pubIo 7 ≤ Sym.pubNat pubIo 6
  base : Sym.pubNat pubIo 8 ≤ Sym.pubNat pubIo 6
  rcpBig : 65536 ≤ Sym.pubNat pubIo 3
  dst : Sym.pubNat pubIo 2 ≠ Sym.pubNat pubIo 3
  dsc : Sym.pubNat pubIo 2 ≠ Sym.pubNat pubIo 4
  dtc : Sym.pubNat pubIo 3 ≠ Sym.pubNat pubIo 4
  over : Sym.pubNat pubIo 10 * Sym.pubNat pubIo 6 < 2 ^ 256
  cover : Sym.pubNat pubIo 10 * Sym.pubNat pubIo 6 + Sym.pubNat pubIo 5 ≤ z.bs
  pay : 21000 * effPrice pubIo + Sym.pubNat pubIo 5 ≤ z.bs
  cbFit : z.bc + 21000 * (effPrice pubIo - Sym.pubNat pubIo 8) < 2 ^ 256
  lens : z.R1.length = 32 ∧ z.R2.length = 32 ∧ z.ss.length = 32 ∧ z.st.length = 32 ∧ z.sc.length = 32 ∧
    z.cc.length = 32
  small : z.bs < 2 ^ 256 ∧ z.nt < 2 ^ 256 ∧ z.bt < 2 ^ 256 ∧ z.nc < 2 ^ 256 ∧ z.bc < 2 ^ 256
  snd : Step z.P1 z.P1' (pubBytes pubIo 0) z.R1 (keyOfNat (Sym.pubNat pubIo 2))
    (acctVal (Sym.pubNat pubIo 9) z.bs z.ss (kec []))
    (acctVal (Sym.pubNat pubIo 9 + 1) (z.bs - 21000 * effPrice pubIo - Sym.pubNat pubIo 5) z.ss (kec []))
  rcp : RcpOk pubIo z new
  cb : Step z.P3 z.P3' z.R2 (pubBytes pubIo 1) (keyOfNat (Sym.pubNat pubIo 4))
    (acctVal z.nc z.bc z.sc z.cc)
    (acctVal z.nc (z.bc + 21000 * (effPrice pubIo - Sym.pubNat pubIo 8)) z.sc z.cc)

/-- The recipient's paths before and after, over the stub words at `sb`, at the key with bytes
`key`: an existing account with nonce `nt`, balance `bt`, storage root `st` and code hash `c`
that gains `v`, or a new account holding `v` inserted under a branch. -/
def rcpPaths (r : RcpShape) (w : Nat → BitVec 64) (sb : Nat) (key : Raw) (nt bt : Nat) (st c : Raw) (v : Nat) :
    Node × Node :=
  match r with
  | .old A => (acctPathK A.shape w sb key (acctVal nt bt st c), acctPathK A.shape w sb key (acctVal nt (bt + v) st c))
  | .new A => (insPathK A w sb key .empty,
      insPathK A w sb key (.leaf ((keyNibs key).drop (A.upper.length + 1)) (acctVal 0 v (kec [0x80]) c)))

/-- **The openings a witness spells.** The values and paths of `PlainWit` that a witness `w` of a
plain-transfer circuit holds in the words `v` it allocates: the roots between the pieces and the
account words are those words; each path is built over its stub words (`acctPathK`, `insPathK`)
at the key of the published address, with the leaf before and after the published transfer. -/
def plainWitV (S : PlainShape) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) (v : PlainVecs) : PlainWit where
  R1 := wordBytes w ((v.mid.take 4).map (·.idx))
  R2 := wordBytes w (((v.mid.drop 4).take 4).map (·.idx))
  bs := linsVal w (Sym.chunk v.sA 0)
  ss := pubBytes (v.sA.map (·.val w)) 1
  nt := linsVal w (Sym.chunk v.tA 0)
  bt := linsVal w (Sym.chunk v.tA 1)
  st := pubBytes (v.tA.map (·.val w)) 2
  nc := linsVal w (Sym.chunk v.cA 0)
  bc := linsVal w (Sym.chunk v.cA 1)
  sc := pubBytes (v.cA.map (·.val w)) 2
  cc := pubBytes (v.cA.map (·.val w)) 3
  P1 := acctPathK S.snd.shape w v.sbS (keyBytes (Sym.pubNat pubIo 2))
    (acctVal (Sym.pubNat pubIo 9) (linsVal w (Sym.chunk v.sA 0)) (pubBytes (v.sA.map (·.val w)) 1) (kec []))
  P1' := acctPathK S.snd.shape w v.sbS (keyBytes (Sym.pubNat pubIo 2))
    (acctVal (Sym.pubNat pubIo 9 + 1)
      (linsVal w (Sym.chunk v.sA 0) - 21000 * effPrice pubIo - Sym.pubNat pubIo 5)
      (pubBytes (v.sA.map (·.val w)) 1) (kec []))
  P2 := (rcpPaths S.rcp w v.sbT (keyBytes (Sym.pubNat pubIo 3)) (linsVal w (Sym.chunk v.tA 0))
    (linsVal w (Sym.chunk v.tA 1)) (pubBytes (v.tA.map (·.val w)) 2) (kec []) (Sym.pubNat pubIo 5)).1
  P2' := (rcpPaths S.rcp w v.sbT (keyBytes (Sym.pubNat pubIo 3)) (linsVal w (Sym.chunk v.tA 0))
    (linsVal w (Sym.chunk v.tA 1)) (pubBytes (v.tA.map (·.val w)) 2) (kec []) (Sym.pubNat pubIo 5)).2
  P3 := acctPathK S.cb.shape w v.sbC (keyBytes (Sym.pubNat pubIo 4))
    (acctVal (linsVal w (Sym.chunk v.cA 0)) (linsVal w (Sym.chunk v.cA 1)) (pubBytes (v.cA.map (·.val w)) 2)
      (pubBytes (v.cA.map (·.val w)) 3))
  P3' := acctPathK S.cb.shape w v.sbC (keyBytes (Sym.pubNat pubIo 4))
    (acctVal (linsVal w (Sym.chunk v.cA 0))
      (linsVal w (Sym.chunk v.cA 1) + 21000 * (effPrice pubIo - Sym.pubNat pubIo 8))
      (pubBytes (v.cA.map (·.val w)) 2) (pubBytes (v.cA.map (·.val w)) 3))

/-! ### Small facts about limbs -/

theorem linsVal_append_zero (w : Nat → BitVec 64) : ∀ xs : List SlabLin,
    linsVal w (xs ++ [SlabLin.zero]) = linsVal w xs
  | [] => by simp [linsVal, eval_zero]
  | x :: xs => by simp [linsVal, linsVal_append_zero w xs]

theorem linsVal_five (w : Nat → BitVec 64) (m : List SlabLin) (h : m.length = 5) :
    linsVal w m = linsVal w (m.take 4) + 2 ^ 256 * linsVal w [m.getD 4 SlabLin.zero] := by
  match m, h with
  | [a, b, c, d, e], _ => simp [linsVal]; omega

theorem linsVal_constLins (w : Nat → BitVec 64) (n : Nat) (hn : n < 2 ^ 64) : linsVal w (constLins n) = n := by
  simp only [constLins, linsVal, eval_const, eval_zero, BitVec.toNat_ofNat]
  simp; omega

theorem constLins_length (n : Nat) : (constLins n).length = 4 := rfl

theorem take4 {α : Type} (d : α) (l : List α) (h : 4 ≤ l.length) :
    l.take 4 = [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d] := by
  match l, h with
  | a :: b :: c :: e :: _, _ => rfl

/-- The low limb of a public value below `2 ^ 24` is that value. -/
theorem low_limb (w : Nat → BitVec 64) (P : List WWord) (hP : P.length = 48) (i : Nat) (hi : i < 12)
    (h : linsVal w (Sym.chunk P i) < 2 ^ 24) :
    ((P.getD (4 * i) default).val w).toNat % 2 ^ 24 = linsVal w (Sym.chunk P i) := by
  have hc : Sym.chunk P i = [(P.getD (4 * i) default).lin, (P.getD (4 * i + 1) default).lin,
      (P.getD (4 * i + 2) default).lin, (P.getD (4 * i + 3) default).lin] := by
    unfold Sym.chunk
    rw [take4 default _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hc] at h ⊢
  simp only [linsVal, WWord.eval_lin] at h ⊢
  omega

theorem chunk_len (P : List WWord) (n i : Nat) (hP : P.length = n) (hi : 4 * i + 4 ≤ n) :
    (Sym.chunk P i).length = 4 := Sym.chunk_length _ _ (by omega)

theorem si_len (P : List WWord) (n i : Nat) (hP : P.length = n) (hi : 4 * i + 4 ≤ n) :
    (si P i).length = 4 := by simp [si]; omega

theorem si_bytes (w : Nat → BitVec 64) (P : List WWord) (i : Nat) :
    wordBytes w (si P i) = pubBytes (P.map (·.val w)) i := by
  rw [si, wordBytes_idx, pubBytes, List.map_take, List.map_drop]

theorem pubBytes_len (vs : List (BitVec 64)) (n i : Nat) (h : vs.length = n) (hi : 4 * i + 4 ≤ n) :
    (pubBytes vs i).length = 32 := by
  unfold pubBytes; rw [flatMap_le8_length]; simp; omega

theorem key_of_word (w : Nat → BitVec 64) (a : List SlabLin) (ha : a.length = 4) (kw : WVec 4)
    (h : wordBytes w kw.indices = kec ((u256Of (a.map (·.eval w))).toBytes.drop 12)) :
    keyNibs (wordBytes w kw.indices) = keyOfNat (linsVal w a) := by
  rw [h, keyOfNat, keyBytes, (holds_u256Of w a ha).2, toU256_toNat]

theorem keyBytes_of_word (w : Nat → BitVec 64) (a : List SlabLin) (ha : a.length = 4) (kw : WVec 4)
    (h : wordBytes w kw.indices = kec ((u256Of (a.map (·.eval w))).toBytes.drop 12)) :
    wordBytes w kw.indices = keyBytes (linsVal w a) := by
  rw [h, keyBytes, (holds_u256Of w a ha).2, toU256_toNat]

theorem bound24 (x : Nat) (hx : x < 2 ^ 256) : 2 ^ 24 * x < 2 ^ (64 * 5) :=
  calc 2 ^ 24 * x < 2 ^ 24 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos _)
    _ ≤ 2 ^ (64 * 5) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)

theorem lt256 (w : Nat → BitVec 64) (xs : List SlabLin) (h : xs.length = 4) : linsVal w xs < 2 ^ 256 := by
  have := linsVal_lt w xs; rwa [h] at this

theorem min_of_flag (w : Nat → BitVec 64) (f : SlabLin) (hf : CarryBit w f) (a b : Nat) (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) (hv : (f.eval w).toNat = if a < b then 1 else 0) :
    (if bit0 w f = 1 then Nat.toU256 a else Nat.toU256 b).toNat = min a b := by
  rcases carryBit_cases hf with ⟨he, hb0⟩ | ⟨he, hb0⟩
  · rw [he] at hv
    have : ¬ a < b := by intro h; rw [if_pos h] at hv; exact absurd hv (by decide)
    rw [hb0, if_neg (by decide), U256.toNat_toU256_of_lt hb]; omega
  · rw [he] at hv
    have : a < b := Decidable.byContradiction fun h => by rw [if_neg h] at hv; exact absurd hv (by decide)
    rw [hb0, if_pos rfl, U256.toNat_toU256_of_lt ha]; omega

/-- What the recipient's piece says, on words: its paths are the ones the witness spells over the
stub words at `sb` (`rcpPaths`). -/
def RcpConclW (w : Nat → BitVec 64) (r : RcpShape) (root root' : List WWord) (vl : List SlabLin)
    (tA : List WWord) (ec : List Nat) (kt : WVec 4) (sb : Nat) : Prop :=
  ∃ P P' : Node,
    P = (rcpPaths r w sb (wordBytes w kt.indices) (linsVal w (Sym.chunk tA 0)) (linsVal w (Sym.chunk tA 1))
      (wordBytes w (si tA 2)) (wordBytes w ec) (linsVal w vl)).1 ∧
    P' = (rcpPaths r w sb (wordBytes w kt.indices) (linsVal w (Sym.chunk tA 0)) (linsVal w (Sym.chunk tA 1))
      (wordBytes w (si tA 2)) (wordBytes w ec) (linsVal w vl)).2 ∧
    match r with
  | .old _ => linsVal w (Sym.chunk tA 1) + linsVal w vl < 2 ^ 256 ∧
      Step P P' (wordBytes w (root.map (·.idx))) (wordBytes w (root'.map (·.idx))) (keyNibs (wordBytes w kt.indices))
        (acctVal (linsVal w (Sym.chunk tA 0)) (linsVal w (Sym.chunk tA 1)) (wordBytes w (si tA 2)) (wordBytes w ec))
        (acctVal (linsVal w (Sym.chunk tA 0)) (linsVal w (Sym.chunk tA 1) + linsVal w vl) (wordBytes w (si tA 2))
          (wordBytes w ec))
  | .new _ => linsVal w vl ≠ 0 ∧
      InsStep P P' (wordBytes w (root.map (·.idx))) (wordBytes w (root'.map (·.idx))) (keyNibs (wordBytes w kt.indices))
        (acctVal 0 (linsVal w vl) (kec [0x80]) (wordBytes w ec))

theorem rcpPiece_sound (w : Nat → BitVec 64) (r : RcpShape) (hr : r.ok = true) (root root' : List WWord)
    (vl : List SlabLin) (tA : List WWord) (ec : List Nat) (kt : WVec 4) (st : WVec r.stubs)
    (h0 : root.length = 4) (h1 : root'.length = 4) (hv : vl.length = 4) (ht : tA.length = 12) (he : ec.length = 4) :
    SlabSound w (rcpPiece r root root' vl tA ec kt st)
      (fun _ => RcpConclW w r root root' vl tA ec kt (st.words.headD default).idx) := by
  have ht0 : (Sym.chunk tA 0).length = 4 := chunk_len _ 12 0 ht (by omega)
  have ht1 : (Sym.chunk tA 1).length = 4 := chunk_len _ 12 1 ht (by omega)
  cases r with
  | old A =>
    unfold rcpPiece
    apply (addExactW_sound w _ _ (by rw [ht1, hv])).step; intro bt' ⟨hbl, hbv⟩
    refine (acctBodyK_sound w A hr _ ⟨h0, h1, ht0, ht1, ht0, by rw [hbl, ht1], si_len _ 12 2 ht (by omega), he,
      si_len _ 12 2 ht (by omega), he⟩ kt st).weaken fun _ h => ?_
    obtain ⟨P, P', hp, hp', h⟩ := h
    rw [hbv] at hp'
    refine ⟨P, P', hp, hp', ?_, ?_⟩
    · rw [← hbv]; exact lt256 w _ (hbl.trans ht1)
    · simpa [Step, hbv] using h
  | new A =>
    unfold rcpPiece
    apply (neW_sound w _ _ (by rw [hv]; rfl)).step; intro _ hne
    apply (keccakLayW_bytes w [.c [0x80]] ⟨trivial, trivial⟩).step; intro es hes
    refine (acctInsK_sound w A hr _ _ _ _ _ _ h0 h1 rfl hv (WVec.indices_length es) he kt st).weaken
      fun _ h => ?_
    obtain ⟨P, P', hp, hp', h⟩ := h
    have hk : wordBytes w es.indices = kec [0x80] := by simpa [Seg.eval] using hes
    rw [hk, linsVal_constLins w 0 (by decide)] at hp'
    refine ⟨P, P', hp, hp', ?_, ?_⟩
    · rw [linsVal_constLins w 0 (by decide)] at hne; exact hne
    · simpa [InsStep, hk, linsVal_constLins w 0 (by decide)] using h

/-- An accepted plain-transfer body gives the openings its witness spells in the words it allocates
(`plainWitV`), and what they say. -/
theorem plainBody_sound (w : Nat → BitVec 64) (S : PlainShape) (hS : S.ok = true) (pub : WVec 48) :
    SlabSound w (plainBody S pub) (fun v => ∃ z, z = plainWitV S w (pub.words.map (·.val w)) v ∧
      PlainOk (pub.words.map (·.val w)) S.rcp.isNew z) := by
  simp only [PlainShape.ok, Bool.and_eq_true] at hS
  obtain ⟨⟨hA1, hA2⟩, hA3⟩ := hS
  have hPl : pub.words.length = 48 := pub.len_eq
  have hc : ∀ i, i < 12 → (Sym.chunk pub.words i).length = 4 := fun i hi => chunk_len _ 48 i hPl (by omega)
  have hv : ∀ i, linsVal w (Sym.chunk pub.words i) = Sym.pubNat (pub.words.map (·.val w)) i :=
    Sym.linsVal_chunk w pub.words
  unfold plainBody
  apply (allocPrivVec_sound w _).step; intro mid _
  apply (allocPrivVec_sound w _).step; intro sA _
  apply (allocPrivVec_sound w _).step; intro tA _
  apply (allocPrivVec_sound w _).step; intro cA _
  apply (allocPrivVec_sound w _).step; intro stS _
  apply (allocPrivVec_sound w _).step; intro stT _
  apply (allocPrivVec_sound w _).step; intro stC _
  have hml := mid.len_eq
  have hsl := sA.len_eq
  have htl := tA.len_eq
  have hcl := cA.len_eq
  have hs0 : (Sym.chunk sA.words 0).length = 4 := chunk_len _ 8 0 hsl (by omega)
  have ht0 : (Sym.chunk tA.words 0).length = 4 := chunk_len _ 12 0 htl (by omega)
  have ht1 : (Sym.chunk tA.words 1).length = 4 := chunk_len _ 12 1 htl (by omega)
  have hc0 : (Sym.chunk cA.words 0).length = 4 := chunk_len _ 16 0 hcl (by omega)
  have hc1 : (Sym.chunk cA.words 1).length = 4 := chunk_len _ 16 1 hcl (by omega)
  apply (neW_sound w _ _ (by rw [hc 9 (by decide)]; rfl)).step; intro _ hnN
  apply (leW_sound w _ _ (by rw [hc 10 (by decide)]; rfl)).step; intro _ hGle
  apply (leW_sound w _ _ (by rw [hc 10 (by decide)]; rfl)).step; intro _ hGge
  apply (eqW_sound w _ _ (by rw [hc 11 (by decide)]; rfl)).step; intro _ hU
  apply (leW_sound w _ _ (by rw [hc 7 (by decide), hc 6 (by decide)])).step; intro _ hPF
  apply (leW_sound w _ _ (by rw [hc 8 (by decide), hc 6 (by decide)])).step; intro _ hBF
  apply (leW_sound w _ _ (by rw [hc 3 (by decide)]; rfl)).step; intro _ hT16
  apply (neW_sound w _ _ (by rw [hc 2 (by decide), hc 3 (by decide)])).step; intro _ hd23
  apply (neW_sound w _ _ (by rw [hc 2 (by decide), hc 4 (by decide)])).step; intro _ hd24
  apply (neW_sound w _ _ (by rw [hc 3 (by decide), hc 4 (by decide)])).step; intro _ hd34
  apply (addExactW_sound w _ _ (by rw [hc 9 (by decide)]; rfl)).step; intro n1 ⟨hn1l, hn1⟩
  apply (subExactW_sound w _ _ (by rw [hc 6 (by decide), hc 8 (by decide)])).step; intro d ⟨hdl, hdle, hd⟩
  apply (subW_sound w _ d (by rw [hc 7 (by decide), hdl, hc 6 (by decide)])).step; intro f ⟨_, _, hfc, hfv⟩
  rw [hc 6 (by decide)] at hdl
  apply (Sym.selectW_sound w f.2 _ d (Nat.toU256 (linsVal w (Sym.chunk pub.words 7)))
    (Nat.toU256 (linsVal w d)) hfc
    ⟨hc 7 (by decide), (U256.toNat_toU256_of_lt (lt256 w _ (hc 7 (by decide)))).symm⟩
    ⟨hdl, (U256.toNat_toU256_of_lt (lt256 w _ hdl)).symm⟩).step; intro e0 ⟨he0l, he0⟩
  rw [min_of_flag w f.2 hfc _ _ (lt256 w _ (hc 7 (by decide))) (lt256 w _ hdl) hfv] at he0
  apply (addExactW_sound w e0 _ (by rw [he0l, hc 8 (by decide)])).step; intro e ⟨hel, he⟩
  rw [he0l] at hel
  apply (mulSmallW_sound w _ 24 (by decide) _ (by
    rw [linsVal_append_zero, List.length_append, hc 6 (by decide)]
    exact bound24 _ (lt256 w _ (hc 6 (by decide))))).step; intro m ⟨hmlen, hm⟩
  rw [List.length_append, hc 6 (by decide)] at hmlen
  apply (eqW_sound w [m.getD 4 SlabLin.zero] [SlabLin.zero] rfl).step; intro _ hm4
  have hm4l : (m.take 4).length = 4 := by simp [hmlen]
  apply (addExactW_sound w (m.take 4) _ (by rw [hm4l, hc 5 (by decide)])).step; intro sm ⟨hsml, hsm⟩
  apply (leW_sound w sm _ (by rw [hsml, hm4l, hs0])).step; intro _ hcover
  apply (mulSmallW_sound w _ 24 (by decide) (e ++ [SlabLin.zero]) (by
    rw [linsVal_append_zero, List.length_append, hel]
    exact bound24 _ (lt256 w _ hel))).step; intro c1 ⟨hc1len, hc1v⟩
  rw [List.length_append, hel] at hc1len
  apply (eqW_sound w [c1.getD 4 SlabLin.zero] [SlabLin.zero] rfl).step; intro _ hc14
  have hc14l : (c1.take 4).length = 4 := by simp [hc1len]
  apply (subExactW_sound w _ (c1.take 4) (by rw [hs0, hc14l])).step; intro bs1 ⟨hbs1l, hle1, hbs1⟩
  apply (subExactW_sound w bs1 _ (by rw [hbs1l, hs0, hc 5 (by decide)])).step; intro bs' ⟨hbs'l, hle2, hbs'⟩
  apply (subExactW_sound w e _ (by rw [hel, hc 8 (by decide)])).step; intro pe ⟨hpel, hle3, hpe⟩
  rw [hel] at hpel
  apply (mulSmallW_sound w _ 24 (by decide) (pe ++ [SlabLin.zero]) (by
    rw [linsVal_append_zero, List.length_append, hpel]
    exact bound24 _ (lt256 w _ hpel))).step; intro c2 ⟨hc2len, hc2v⟩
  rw [List.length_append, hpel] at hc2len
  apply (eqW_sound w [c2.getD 4 SlabLin.zero] [SlabLin.zero] rfl).step; intro _ hc24
  have hc24l : (c2.take 4).length = 4 := by simp [hc2len]
  apply (addExactW_sound w (Sym.chunk cA.words 1) (c2.take 4) (by rw [hc1, hc24l])).step
  intro bc' ⟨hbc'l, hbc'⟩
  apply (addrKeyW_sound w _ (hc 2 (by decide))).step; intro ks hks
  apply (addrKeyW_sound w _ (hc 3 (by decide))).step; intro kt hkt
  apply (addrKeyW_sound w _ (hc 4 (by decide))).step; intro kc hkc
  apply (keccakLayW_bytes w [] trivial).step; intro ec hec
  simp only [List.flatMap_nil] at hec
  have hecl : ec.indices.length = 4 := WVec.indices_length ec
  have hmidA : (mid.words.take 4).length = 4 := by simp [hml]
  have hmidB : ((mid.words.drop 4).take 4).length = 4 := by simp [hml]
  have hP0 : (pub.words.take 4).length = 4 := by simp [hPl]
  have hP1 : ((pub.words.drop 4).take 4).length = 4 := by simp [hPl]
  apply (acctBodyK_sound w _ hA1 _ ⟨hP0, hmidA, hc 9 (by decide), hs0, by rw [hn1l, hc 9 (by decide)],
    by rw [hbs'l, hbs1l, hs0], si_len _ 8 1 hsl (by omega), hecl, si_len _ 8 1 hsl (by omega), hecl⟩
    ks stS).step; intro _ h1
  apply (rcpPiece_sound w S.rcp hA2 _ _ _ _ _ kt stT hmidA hmidB (hc 5 (by decide)) htl hecl).step; intro _ h2
  apply (acctBodyK_sound w _ hA3 _ ⟨hmidB, hP1, hc0, hc1, hc0, by rw [hbc'l, hc1],
    si_len _ 16 2 hcl (by omega), si_len _ 16 3 hcl (by omega), si_len _ 16 2 hcl (by omega),
    si_len _ 16 3 hcl (by omega)⟩ kc stC).step; intro _ h3
  refine SlabSound.pure w _ ?_
  -- the numbers
  rw [hv, linsVal_constLins w _ (by decide)] at hnN hGle hU
  rw [hv, linsVal_constLins w _ (by decide)] at hGge hT16
  rw [hv, hv] at hPF hBF hd23 hd24 hd34
  rw [hv, linsVal_constLins w _ (by decide)] at hn1
  rw [hv, hv] at hd hdle
  rw [hv] at he0
  rw [hv] at he
  have hlin4 : ∀ (xs : List SlabLin) (hx : xs.length = 5),
      linsVal w [xs.getD 4 SlabLin.zero] = linsVal w [SlabLin.zero] → linsVal w (xs.take 4) = linsVal w xs := by
    intro xs hx h0
    rw [linsVal_five w xs hx, h0]; simp [linsVal, eval_zero]
  have hGlow := low_limb w pub.words hPl 10 (by decide) (by rw [hv]; omega)
  have hUlow := low_limb w pub.words hPl 11 (by decide) (by rw [hv, hU]; decide)
  rw [show 4 * 10 = 40 from rfl, hv] at hGlow
  rw [show 4 * 11 = 44 from rfl, hv, hU] at hUlow
  rw [hGlow, linsVal_append_zero, hv] at hm
  rw [hUlow, linsVal_append_zero] at hc1v hc2v
  have hmv := (hlin4 m hmlen hm4).trans hm
  have hc1v' := (hlin4 c1 hc1len hc14).trans hc1v
  have hc2v' := (hlin4 c2 hc2len hc24).trans hc2v
  rw [hmv, hv] at hsm
  rw [hc1v'] at hle1 hbs1
  rw [hv] at hle2 hbs'
  rw [hv] at hle3 hpe
  rw [hc2v', hpe] at hbc'
  have heff : linsVal w e = effPrice (pub.words.map (·.val w)) := by rw [he, he0, hd]; rfl
  have hover : Sym.pubNat (pub.words.map (·.val w)) 10 * Sym.pubNat (pub.words.map (·.val w)) 6 < 2 ^ 256 := by
    rw [← hmv]; exact lt256 w _ hm4l
  -- the pieces
  obtain ⟨P1, P1', p1, p1', w1, s1, s1', r1, r1', g1, u1⟩ := h1
  obtain ⟨P2, P2', p2, p2', h2⟩ := h2
  obtain ⟨P3, P3', p3, p3', w3, s3, s3', r3, r3', g3, u3⟩ := h3
  rw [keyBytes_of_word w _ (hc 2 (by decide)) ks hks] at p1 p1'
  rw [keyBytes_of_word w _ (hc 3 (by decide)) kt hkt] at p2 p2'
  rw [keyBytes_of_word w _ (hc 4 (by decide)) kc hkc] at p3 p3'
  rw [hn1, hbs', hbs1, heff] at p1'
  rw [hbc', heff] at p3'
  simp only [hv, hec, si_bytes] at p1 p1' p2 p2' p3 p3'
  rw [key_of_word w _ (hc 2 (by decide)) ks hks, hv] at g1 u1
  rw [key_of_word w _ (hc 3 (by decide)) kt hkt, hv, hec, hv] at h2
  rw [key_of_word w _ (hc 4 (by decide)) kc hkc, hv] at g3 u3
  simp only [hec, si_bytes] at g1 u1 g3 u3
  rw [hv] at g1
  rw [hn1, hbs', hbs1, heff] at u1
  rw [hbc', heff] at u3
  have hb0 : wordBytes w ((pub.words.take 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 0 := by
    rw [wordBytes_idx, pubBytes]; simp [List.map_take]
  have hb1 : wordBytes w (((pub.words.drop 4).take 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 1 := by
    rw [wordBytes_idx, pubBytes]; simp [List.map_take, List.map_drop]
  rw [hb0] at r1
  rw [hb1] at r3'
  have hlen32 : ∀ xs : List Nat, xs.length = 4 → (wordBytes w xs).length = 32 := fun xs h => by
    rw [wordBytes_length, h]
  have hpl : (pub.words.map (·.val w)).length = 48 := by simp [hPl]
  have hsm' := hsm
  refine ⟨⟨wordBytes w ((mid.words.take 4).map (·.idx)), wordBytes w (((mid.words.drop 4).take 4).map (·.idx)),
    linsVal w (Sym.chunk sA.words 0), pubBytes (sA.words.map (·.val w)) 1,
    linsVal w (Sym.chunk tA.words 0), linsVal w (Sym.chunk tA.words 1), pubBytes (tA.words.map (·.val w)) 2,
    linsVal w (Sym.chunk cA.words 0), linsVal w (Sym.chunk cA.words 1), pubBytes (cA.words.map (·.val w)) 2,
    pubBytes (cA.words.map (·.val w)) 3, P1, P1', P2, P2', P3, P3'⟩, ?_, ?_⟩
  · subst p1 p1' p2 p2' p3 p3'
    rfl
  have hcov : Sym.pubNat (pub.words.map (·.val w)) 10 * Sym.pubNat (pub.words.map (·.val w)) 6 +
      Sym.pubNat (pub.words.map (·.val w)) 5 ≤ linsVal w (Sym.chunk sA.words 0) := by
    rw [← hsm]; exact hcover
  have hpay : 21000 * effPrice (pub.words.map (·.val w)) + Sym.pubNat (pub.words.map (·.val w)) 5 ≤
      linsVal w (Sym.chunk sA.words 0) := by
    rw [← heff]; omega
  have hcfit : linsVal w (Sym.chunk cA.words 1) +
      21000 * (effPrice (pub.words.map (·.val w)) - Sym.pubNat (pub.words.map (·.val w)) 8) < 2 ^ 256 := by
    rw [← heff, ← hbc']; exact lt256 w _ (hbc'l.trans hc1)
  have hs1 : (pubBytes (sA.words.map (·.val w)) 1).length = 32 := pubBytes_len _ 8 1 (by simp [hsl]) (by omega)
  have ht2 : (pubBytes (tA.words.map (·.val w)) 2).length = 32 := pubBytes_len _ 12 2 (by simp [htl]) (by omega)
  have hc2' : (pubBytes (cA.words.map (·.val w)) 2).length = 32 := pubBytes_len _ 16 2 (by simp [hcl]) (by omega)
  have hc3' : (pubBytes (cA.words.map (·.val w)) 3).length = 32 := pubBytes_len _ 16 3 (by simp [hcl]) (by omega)
  refine ⟨hnN, by omega, hGge, hU, hPF, hBF, hT16, hd23, hd24, hd34, hover, hcov, hpay, hcfit,
    ⟨hlen32 _ (by simp [hml]), hlen32 _ (by simp [hml]), hs1, ht2, hc2', hc3'⟩,
    ⟨lt256 w _ hs0, lt256 w _ ht0, lt256 w _ ht1, lt256 w _ hc0, lt256 w _ hc1⟩,
    ⟨w1, s1, s1', r1, r1', g1, u1⟩, ?_, ⟨w3, s3, s3', r3, r3', g3, u3⟩⟩
  revert h2
  cases S.rcp with
  | old A => intro h2; simp only [RcpShape.isNew, RcpOk]; simpa [si_bytes] using h2
  | new A => intro h2; simp only [RcpShape.isNew, RcpOk]; simpa using h2

theorem plainM_sound (w : Nat → BitVec 64) (S : PlainShape) (hS : S.ok = true) :
    SlabSoundPub w (plainM S) (fun pub => pub.vals w)
      (fun pub => ∃ z, PlainOk (pub.words.map (·.val w)) S.rcp.isNew z) := by
  unfold plainM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 48) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (plainBody_noPub S pub) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (plainBody_sound w S hS pub).step fun _ ⟨z, _, h⟩ =>
      SlabSound.pure w pub (P := fun r : WVec 48 => ∃ z, PlainOk (r.words.map (·.val w)) S.rcp.isNew z) ⟨z, h⟩

/-- The words `plainTxCircuit S` allocates for its prover, where the circuit is built. -/
def plainVecs (S : PlainShape) : PlainVecs :=
  ((plainBody S ((allocPubVec 48).run SlabSt.empty).1).run ((allocPubVec 48).run SlabSt.empty).2).1

/-- The openings a witness `w` of `plainTxCircuit S` with public words `pubIo` spells: its paths
built over the stub words of `plainVecs S` at the keys of the published addresses. -/
def plainWit (S : PlainShape) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) : PlainWit :=
  plainWitV S w pubIo (plainVecs S)

/-- **What an accepted plain-transfer circuit says, on its public words**: of the openings its
witness spells (`plainWit`). Who discharges `hS`: `decide` on the concrete shape. -/
theorem plain_proved (S : PlainShape) (hS : S.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (plainTxCircuit S).Sat pubIo w) : ∃ z, z = plainWit S w pubIo ∧ PlainOk pubIo S.rcp.isNew z := by
  obtain ⟨hpub, -⟩ := SlabM.run_sound (plainM_sound w S hS) hsat
  obtain ⟨-, hand, hmul, -⟩ := (sat_iff_pubIo (SlabM.build (plainM S)) pubIo w).1 hsat
  have hrows : ((plainM S).run SlabSt.empty).2.RowsSat w := (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  simp only [plainM, SlabM.run_bind, SlabM.run_pure] at hrows hpub
  rw [hpub]
  exact (plainBody_sound w S hS _).hold _ hrows

#assert_std_axioms plain_proved

/-! ## From the circuit to Jaune's run -/

/-- **One account piece on a whole trie.** An accepted piece whose root before is the root of a
trie `T` in Ethereum's shape storing short values: either two of the nodes that the opened path and
`T` hash have one Keccak-256 digest, or `T` holds the leaf before at the key, and `T` with the leaf
after put there is a trie in that shape, storing short values, with the root after, whose nodes are
the opened path's after the write or `T`'s. -/
theorem step_root {T P P' : Node} {r r' : Raw} {k : List Nat} {v v' : Raw}
    (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf T = r) (hk : k.length = 64) (hkn : Nibs k)
    (hv' : v'.length < 2 ^ 32) (h : Step P P' r r' k v v') :
    Clash (P.nodes ++ T.nodes) ∨ (T.get k = some (some v) ∧ ∃ T', CanonRoot 64 T' ∧ Vals T' ∧ rootOf T' = r' ∧
      (∀ k', k'.length = 64 → T'.get k' = if k' = k then some (some v') else T.get k') ∧
      ∀ x ∈ T'.nodes, x ∈ P'.nodes ∨ x ∈ T.nodes) := by
  obtain ⟨hwf, hst, hst', hr, hr', hg, hs⟩ := h
  rcases refines_of_root hwf (canonRoot_wf hT (by decide) hv) hst (hr.trans hroot.symm) with href | hc
  · obtain ⟨T', hput, hsh, hget⟩ := put_get (canonRoot_shaped hT) k v' hk hkn
    have hc : CanonRoot 64 T' := by
      rcases hT with rfl | hc
      · simp [Node.put] at hput; subst hput; exact .inr (.leaf hk hkn)
      · exact .inr (put_canon hc k v' T' hk hkn hput)
    refine .inr ⟨refines_get href _ _ hg, T', hc, fun k'' x hx => ?_,
      by rw [← put_root_after hT href hk hkn hs hst' T' hc hget, hr'], hget, nodes_put href hs hput⟩
    have hl := shaped_get_length hsh k'' x hx
    rw [hget k'' hl] at hx
    split at hx
    · cases hx; exact hv'
    · exact hv k'' x hx
  · exact .inl hc

/-- **An insert piece on a whole trie.** An accepted insert piece whose root before is the root
of a trie `T` in Ethereum's shape storing short values: either two of the nodes that the opened
path and `T` hash have one Keccak-256 digest, or `T` lacks the key, and `T` with the new leaf put
there is a trie in that shape, storing short values, with the root after, whose nodes are the
opened path's after the write or `T`'s. -/
theorem ins_root {T P P' : Node} {r r' : Raw} {k : List Nat} {v' : Raw}
    (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf T = r) (hk : k.length = 64) (hkn : Nibs k)
    (hv' : v'.length < 2 ^ 32) (h : InsStep P P' r r' k v') :
    Clash (P.nodes ++ T.nodes) ∨ (T.get k = some none ∧ ∃ T', CanonRoot 64 T' ∧ Vals T' ∧ rootOf T' = r' ∧
      (∀ k', k'.length = 64 → T'.get k' = if k' = k then some (some v') else T.get k') ∧
      ∀ x ∈ T'.nodes, x ∈ P'.nodes ∨ x ∈ T.nodes) := by
  obtain ⟨hwf, hst, hst', hr, hr', hg, hs⟩ := h
  rcases refines_of_root hwf (canonRoot_wf hT (by decide) hv) hst (hr.trans hroot.symm) with href | hc
  · obtain ⟨T', hput, hsh, hget⟩ := put_get (canonRoot_shaped hT) k v' hk hkn
    have hc : CanonRoot 64 T' := by
      rcases hT with rfl | hc
      · simp [Node.put] at hput; subst hput; exact .inr (.leaf hk hkn)
      · exact .inr (put_canon hc k v' T' hk hkn hput)
    obtain ⟨T'', hT'', hr''⟩ := refines_put href k v' P' hs
    rw [hput] at hT''; cases hT''
    refine .inr ⟨refines_get href _ _ hg, T', hc, fun k'' x hx => ?_, ?_, hget, nodes_put href hs hput⟩
    · have hl := shaped_get_length hsh k'' x hx
      rw [hget k'' hl] at hx
      split at hx
      · cases hx; exact hv'
      · exact hv k'' x hx
    · unfold rootOf at hr' ⊢; rw [← (refines_enc hr'').2 hst']; exact hr'
  · exact .inl hc

theorem code_toList_nil {acc : Account} (h : acc.code.size = 0) : acc.code.data.toList = [] := by
  rcases acc with ⟨_, _, _, ⟨d⟩⟩
  apply List.eq_nil_of_length_eq_zero
  rw [Array.length_toList]; exact h

theorem addr_toBytes_inj {a b : Address} (h : a.toBytes = b.toBytes) : a = b := by
  apply Address.toU256_inj
  have hb : a.toU256.toBytes = b.toU256.toBytes := by rw [addr_toU256_toBytes, addr_toU256_toBytes, h]
  rw [← toU256_toNat a.toU256, ← toU256_toNat b.toU256, ← big_toBytes, ← big_toBytes, hb]

theorem addrKey_inj {a b : Address} (h : addrKey a = addrKey b) : a = b ∨ Clash [a.toBytes, b.toBytes] := by
  have hk := keyNibs_inj h
  by_cases hab : a.toBytes = b.toBytes
  · exact .inl (addr_toBytes_inj hab)
  · exact .inr ⟨_, List.mem_cons_self .., _, List.mem_cons_of_mem _ (List.mem_cons_self ..), hab, hk⟩

theorem keyOfNat_addr (a : Address) : keyOfNat a.toNat = addrKey a := by
  rw [keyOfNat, keyBytes, ← addr_toU256_toNat, toU256_toNat, addr_toU256_toBytes, addrKey]
  simp

/-- Split the decoded recipient opening at the shape bit before
applying a root theorem. Both paths refer to the same circuit witness. -/
theorem recipient_update (S : PlainShape) (hS : S.ok = true) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (plainTxCircuit S).Sat pubIo w)
    {z : PlainWit} (hz : z = plainWit S w pubIo) {t : Address} (ht : Sym.pubNat pubIo 3 = t.toNat)
    (old : S.rcp.isNew = false) :
    z.bt + Sym.pubNat pubIo 5 < 2 ^ 256 ∧
      Step z.P2 z.P2' z.R1 z.R2 (addrKey t)
        (acctVal z.nt z.bt z.st (kec [])) (acctVal z.nt (z.bt + Sym.pubNat pubIo 5) z.st (kec [])) := by
  obtain ⟨z', hz', ok⟩ := plain_proved S hS hsat
  rw [hz, ← hz', ← keyOfNat_addr, ← ht]
  exact (show RcpOk pubIo z' false from old ▸ ok.rcp)

theorem recipient_insert (S : PlainShape) (hS : S.ok = true) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (plainTxCircuit S).Sat pubIo w)
    {z : PlainWit} (hz : z = plainWit S w pubIo) {t : Address} (ht : Sym.pubNat pubIo 3 = t.toNat)
    (fresh : S.rcp.isNew = true) :
    Sym.pubNat pubIo 5 ≠ 0 ∧
      InsStep z.P2 z.P2' z.R1 z.R2 (addrKey t)
        (acctVal 0 (Sym.pubNat pubIo 5) (kec [0x80]) (kec [])) := by
  obtain ⟨z', hz', ok⟩ := plain_proved S hS hsat
  rw [hz, ← hz', ← keyOfNat_addr, ← ht]
  exact (show RcpOk pubIo z' true from fresh ▸ ok.rcp)

theorem pre_small (f : Fork) : ∀ a ∈ f.ruleSet.precompiles, a.toNat < 65536 := by
  cases f <;> decide

theorem maxGas_ge (f : Fork) (h : f ≠ .amsterdam) (m : Nat) (hm : f.ruleSet.tx.maxGas = some m) :
    16777215 ≤ m := by
  cases f <;> simp only [Fork.ruleSet] at hm <;>
    first | exact absurd rfl h | (cases hm; done) | (cases hm; omega)

theorem code_empty {acc : Account} (h : kec acc.code.data.toList = kec [])
    (hc : ¬ Clash [acc.code.data.toList, []]) : acc.code.size = 0 := by
  by_cases he : acc.code.data.toList = []
  · rcases acc with ⟨_, _, _, ⟨d⟩⟩
    show d.size = 0
    rw [← Array.length_toList, show d.toList = [] from he]; rfl
  · exact absurd ⟨_, List.mem_cons_self .., _, List.mem_cons_of_mem _ (List.mem_cons_self ..), he, h⟩ hc

/-- What a plain transfer's statement hashes: the witness's opened paths (each of the three
pieces' before, and the first two's after, which the next piece's trie is made of), the trie
before, the three addresses, and the state's addresses and codes. -/
def plainSeen (z : PlainWit) (T : Node) (state : State) (snd t cb : Address) : List Raw :=
  z.P1.nodes ++ z.P1'.nodes ++ z.P2.nodes ++ z.P2'.nodes ++ z.P3.nodes ++ T.nodes ++
    [snd.toBytes, t.toBytes, cb.toBytes] ++ addrBytes state ++ codeBytes state

/-- A code of the state and the empty code do not collide when the list holds the state's codes. -/
theorem code_pair_in {Q : List Raw} (nb : ¬ Clash Q) (state : State) (hq : ∀ x ∈ codeBytes state, x ∈ Q)
    (a : Address) : ¬ Clash [(state.get a).code.data.toList, []] := fun c =>
  nb (c.mono fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hq _ (mem_codeBytes state a)
    · rw [List.mem_singleton.mp hx]; exact hq _ (List.mem_cons_self ..))

theorem not_empty_of {acc acc' : Account} (h : ¬ acc.isEmpty) (hn : acc'.nonce = acc.nonce)
    (hc : acc'.code = acc.code) (hb : acc.balance.toNat ≤ acc'.balance.toNat) : ¬ acc'.isEmpty := by
  rintro ⟨h1, h2, h3⟩
  apply h
  refine ⟨hc ▸ h1, hn ▸ h2, ?_⟩
  have : acc'.balance.toNat = 0 := by rw [h3]; rfl
  rw [← toU256_toNat acc.balance, show acc.balance.toNat = 0 by omega]; rfl

/-- **Admission of a legacy call, from checks on words.** As `TxEnvelope.admit_eip1559`, for a
legacy transaction to `t` at `gasPrice`: admitted with effective price `gasPrice` when its
signature's chain id check passes (`hcid`, the signature circuit's check of `v`), its gas limit
fits and covers the intrinsic gas and the floor, its nonce is the sender's and not `2^64 − 1`,
the base fee is at most the gas price, `gasLimit × gasPrice` is below `2^256` and with the value
at most the sender's balance, and the sender's code is empty or, where the fork admits it, a
delegation designator. -/
theorem admit_legacy {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {gasPrice : Nat} {t : Address} {s : Address}
    (hsg : block.rules.stateGas = none)
    (htype : tx.type = .legacy gasPrice (some t))
    (hcid : checkTransactionChainId block tx = .ok ())
    (hrec : recoverSender block.chainId tx = .ok s)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hig : (Transaction.intrinsicGas block.rules tx 0).1 ≤ tx.gasLimit)
    (hfl : (Transaction.intrinsicGas block.rules tx 0).2 ≤ tx.gasLimit)
    (hcap : ∀ m, block.rules.tx.maxGas = some m → tx.gasLimit ≤ m)
    (hnmax : tx.nonce ≠ UInt64.max)
    (hbase : block.baseFeePerGas ≤ gasPrice)
    (hover : tx.gasLimit * gasPrice ≤ U256.max.toNat)
    (hnonce : (state.get s).nonce = tx.nonce)
    (hbal : tx.gasLimit * gasPrice + tx.value ≤ (state.get s).balance.toNat)
    (hcode : (state.get s).code.size = 0 ∨
      (block.rules.delegationEnabled = true ∧ isValidDelegation (state.get s).code)) :
    Transaction.admit block state bout tx index =
      .ok ⟨{bout with
              transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx},
            s, gasPrice, [], 0,
            (Transaction.intrinsicGas block.rules tx 0).1, (Transaction.intrinsicGas block.rules tx 0).2⟩ := by
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hbg : getTotalBlobGas tx = 0 := by simp [getTotalBlobGas, htype]
  refine TxEnvelope.admit_core hsg (TxEnvelope.validate_ok hsg hto hig hfl hcap hnmax)
    (hbg ▸ TxEnvelope.limits_ok (bout := {bout with transactionsTrie := _}) hsg hblock (by rw [hbg]; omega))
    hcid hrec (mg := tx.gasLimit * gasPrice) (mc := tx.gasLimit * gasPrice) ?_ ?_ ?_ ?_
    (TxEnvelope.sender_ok hnonce hbal hcode)
  · unfold checkTransactionGasFee checkTransactionLegacyGasFee
    rw [htype]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · unfold checkTransactionBlobData; rw [htype]
  · unfold checkTransactionReceiver Transaction.isEip4844; rw [htype]; rfl
  · unfold checkTransactionAuthorizationList; rw [htype]

#assert_std_axioms admit_legacy

/-- The common part of `plain_root` and `plain_root_legacy`: as they state, for any
transaction type whose admission (`hadmit`, given the sender's nonce, balance and empty code)
gives the published sender and the effective price `effPrice`. -/
theorem plain_core (S : PlainShape) (hS : S.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (plainTxCircuit S).Sat pubIo w)
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address}
    (hfork : block.fork ≠ .amsterdam)
    (hto : tx.type.to? = some t) (hdata : tx.data = []) (hal : tx.accessList = [])
    (hauth : tx.authorizationList = []) (hblob : TxEnvelope.blobFee block tx = 0)
    (hadmit : (state.get snd).nonce = tx.nonce →
      tx.gasLimit * Sym.pubNat pubIo 6 + tx.value ≤ (state.get snd).balance.toNat →
      (state.get snd).code.size = 0 →
      ∃ a, Transaction.admit block state bout tx index = .ok a ∧ a.sender = snd ∧
        a.effectiveGasPrice = effPrice pubIo)
    (hs : Sym.pubNat pubIo 2 = snd.toNat) (ht : Sym.pubNat pubIo 3 = t.toNat)
    (hcb : Sym.pubNat pubIo 4 = block.coinbase.toNat) (hval : Sym.pubNat pubIo 5 = tx.value)
    (hB : Sym.pubNat pubIo 8 = block.baseFeePerGas) (hN : Sym.pubNat pubIo 9 = tx.nonce.toNat)
    (hG : Sym.pubNat pubIo 10 = tx.gasLimit)
    (T : Node) (hT : Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ z, z = plainWit S w pubIo ∧ PlainOk pubIo S.rcp.isNew z ∧
      (Clash (plainSeen z T state snd t block.coinbase) ∨
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = Sym.pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + Sym.pubNat pubIo 11) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + Sym.pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + Sym.pubNat pubIo 11 ∧
      ∃ U, Holds U r.state ∧ rootOf U = pubBytes pubIo 1) := by
  obtain ⟨z, hz, ok⟩ := plain_proved S hS hsat
  refine ⟨z, hz, ok, ?_⟩
  by_cases hcol : Clash (plainSeen z T state snd t block.coinbase)
  · exact .inl hcol
  right
  have inQ : ∀ x, x ∈ z.P1.nodes ∨ x ∈ z.P1'.nodes ∨ x ∈ z.P2.nodes ∨ x ∈ z.P2'.nodes ∨ x ∈ z.P3.nodes ∨
      x ∈ T.nodes ∨ x = snd.toBytes ∨ x = t.toBytes ∨ x = block.coinbase.toBytes ∨ x ∈ addrBytes state ∨
      x ∈ codeBytes state → x ∈ plainSeen z T state snd t block.coinbase := by
    intro x hx
    simp only [plainSeen, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    rcases hx with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  generalize plainSeen z T state snd t block.coinbase = Q at hcol inQ
  have nodesQ : ∀ A B : Node, (∀ x ∈ A.nodes, x ∈ Q) → (∀ x ∈ B.nodes, x ∈ Q) → ¬ Clash (A.nodes ++ B.nodes) :=
    fun A B hA hB c => hcol (c.mono fun x hx => (List.mem_append.mp hx).elim (hA x) (hB x))
  have kdist : ∀ a b : Address, a.toBytes ∈ Q → b.toBytes ∈ Q → a ≠ b → addrKey a ≠ addrKey b :=
    fun a b ha hb hab he => (addrKey_inj he).elim hab fun c => hcol (c.mono fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  have qs : snd.toBytes ∈ Q := inQ _ (by simp)
  have qt : t.toBytes ∈ Q := inQ _ (by simp)
  have qc : block.coinbase.toBytes ∈ Q := inQ _ (by simp)
  have hcodes : ∀ x ∈ codeBytes state, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have qT : ∀ x ∈ T.nodes, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have qP1 : ∀ x ∈ z.P1.nodes, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have qP1' : ∀ x ∈ z.P1'.nodes, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have qP2 : ∀ x ∈ z.P2.nodes, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have qP2' : ∀ x ∈ z.P2'.nodes, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have qP3 : ∀ x ∈ z.P3.nodes, x ∈ Q := fun x hx => inQ x (by simp [hx])
  have hts : t ≠ snd := fun h => ok.dst (by rw [hs, ht, h])
  have hsc : snd ≠ block.coinbase := fun h => ok.dsc (by rw [hs, hcb, h])
  have htc : t ≠ block.coinbase := fun h => ok.dtc (by rw [ht, hcb, h])
  have snd1 := ok.snd; rw [hs, keyOfNat_addr] at snd1
  have cb1 := ok.cb; rw [hcb, keyOfNat_addr] at cb1
  obtain ⟨lR1, lR2, lss, lst, lsc, lcc⟩ := ok.lens
  obtain ⟨sbs, snt, sbt, snc, sbc⟩ := ok.small
  have hN64 : Sym.pubNat pubIo 9 < 2 ^ 64 := by rw [hN]; exact tx.nonce.toNat_lt_size
  have hk0 : (kec []).length = 32 := kec_length _
  -- the three steps on the whole trie
  rcases step_root hT.1 (holds_vals hT) hroot (addrKey_shape snd).1 (addrKey_shape snd).2
    (acctVal_small _ _ _ _ (by omega) (by omega) lss hk0) snd1 with hc | ⟨hTs, T1, c1, v1, r1, g1, n1⟩
  · exact absurd hc (nodesQ _ _ qP1 qT)
  have q1 : ∀ x ∈ T1.nodes, x ∈ Q := fun x hx => (n1 x hx).elim (qP1' x) (qT x)
  -- the accounts before
  have held : ∀ a : Address, a.toBytes ∈ Q → ∀ v, T.get (addrKey a) = some (some v) →
      ¬ (state.get a).isEmpty ∧ AcctHeld (state.get a) v := by
    intro a ha v hv
    by_cases he : (state.get a).isEmpty
    · rw [holds_empty_in hcol hT he ha fun b hb => inQ b (by simp [hb])] at hv; cases hv
    · obtain ⟨v', hv', hav⟩ := hT.2.2.1 a he
      rw [hv] at hv'; cases hv'
      exact ⟨he, hav⟩
  have hT1get : ∀ k, k.length = 64 → k ≠ addrKey snd → T1.get k = T.get k := fun k hk hne => by
    rw [g1 k hk, if_neg hne]
  -- the recipient: an account that exists gains the value, or a new one is inserted
  obtain ⟨vT', T2, c2, v2, r2, g2, q2, hvT', hcodeT, hafter⟩ : ∃ (vT' : Raw) (T2 : Node), CanonRoot 64 T2 ∧ Vals T2 ∧
      rootOf T2 = z.R2 ∧ (∀ k, k.length = 64 → T2.get k = if k = addrKey t then some (some vT') else T1.get k) ∧
      (∀ x ∈ T2.nodes, x ∈ Q) ∧
      vT'.length < 2 ^ 32 ∧ (state.get t).code.size = 0 ∧
      (∀ acc : Account, acc.nonce = (state.get t).nonce → acc.code = (state.get t).code →
        acc.balance = (state.get t).balance + tx.value.toU256 →
        (¬ acc.isEmpty → acc.storage = (state.get t).storage) → ¬ acc.isEmpty ∧ AcctHeld acc vT') := by
    cases hnew : S.rcp.isNew
    · obtain ⟨hfit, hstep⟩ := recipient_update S hS hsat hz ht hnew
      rcases step_root c1 v1 r1 (addrKey_shape t).1 (addrKey_shape t).2
        (acctVal_small _ _ _ _ snt hfit lst hk0) hstep with hc | ⟨hT1t, T2, c2, v2, r2, g2, n2⟩
      · exact absurd hc (nodesQ _ _ qP2 q1)
      rw [hT1get _ (addrKey_shape t).1 (kdist _ _ qt qs hts)] at hT1t
      obtain ⟨htE, htH⟩ := held t qt _ hT1t
      obtain ⟨htn, htb, hts', htc'⟩ := acctHeld_fields snt sbt lst hk0 htH
      refine ⟨_, T2, c2, v2, r2, g2, fun x hx => (n2 x hx).elim (qP2' x) (q1 x),
        acctVal_small _ _ _ _ snt hfit lst hk0, code_empty htc' (code_pair_in hcol state hcodes t),
        fun acc hn hc hb hst => ?_⟩
      have hbal : acc.balance.toNat = z.bt + Sym.pubNat pubIo 5 := by
        rw [hb, ← hval, ← htb]; exact U256.toNat_add_toU256_of_lt (by rw [htb]; exact hfit)
      have hne := not_empty_of htE hn hc (by rw [hbal, htb]; omega)
      exact ⟨hne, z.st, hst hne ▸ hts', by rw [hn, hbal, hc, htc', htn]⟩
    · obtain ⟨hV0, hstep⟩ := recipient_insert S hS hsat hz ht hnew
      rcases ins_root c1 v1 r1 (addrKey_shape t).1 (addrKey_shape t).2
        (acctVal_small _ _ _ _ (by decide) (Sym.pubNat_lt _ _) (kec_length _) hk0) hstep with
        hc | ⟨hT1t, T2, c2, v2, r2, g2, n2⟩
      · exact absurd hc (nodesQ _ _ qP2 q1)
      rw [hT1get _ (addrKey_shape t).1 (kdist _ _ qt qs hts)] at hT1t
      have htE : (state.get t).isEmpty := Decidable.byContradiction fun hne => by
        obtain ⟨v, hv, _⟩ := hT.2.2.1 t hne
        rw [hv] at hT1t; cases hT1t
      have hSt := hT.2.1 t htE
      refine ⟨_, T2, c2, v2, r2, g2, fun x hx => (n2 x hx).elim (qP2' x) (q1 x),
        acctVal_small _ _ _ _ (by decide) (Sym.pubNat_lt _ _) (kec_length _) hk0,
        htE.1, fun acc hn hc hb hst => ?_⟩
      have hbal : acc.balance.toNat = Sym.pubNat pubIo 5 := by
        rw [hb, htE.2.2, hval]
        have := U256.toNat_add_toU256_of_lt (x := 0) (n := tx.value)
          (by rw [show (0 : U256).toNat = 0 by decide, Nat.zero_add, ← hval]; exact Sym.pubNat_lt _ _)
        rw [this, show (0 : U256).toNat = 0 by decide, Nat.zero_add]
      have hne : ¬ acc.isEmpty := fun h => hV0 (by rw [← hbal, h.2.2]; decide)
      refine ⟨hne, kec [0x80], ⟨.empty, hst hne ▸ hSt, rfl⟩, ?_⟩
      rw [hn, htE.2.1, hbal, hc, code_toList_nil htE.1]
      rfl
  rcases step_root c2 v2 r2 (addrKey_shape block.coinbase).1 (addrKey_shape block.coinbase).2
    (acctVal_small _ _ _ _ snc ok.cbFit lsc lcc) cb1 with hc | ⟨hT2c, T3, c3, _, r3, g3, _⟩
  · exact absurd hc (nodesQ _ _ qP3 q2)
  rw [g2 _ (addrKey_shape block.coinbase).1, if_neg (kdist _ _ qc qt (Ne.symm htc)),
    hT1get _ (addrKey_shape _).1 (kdist _ _ qc qs hsc.symm)] at hT2c
  obtain ⟨hsE, hsH⟩ := held snd qs _ hTs
  obtain ⟨hsn, hsb, hss, hsc'⟩ := acctHeld_fields (by omega) sbs lss hk0 hsH
  obtain ⟨hcE, hcH⟩ := held block.coinbase qc _ hT2c
  obtain ⟨hcn, hcbl, hcs, hcc⟩ := acctHeld_fields snc sbc lsc lcc hcH
  -- admission
  have hsg : block.rules.stateGas = none := TxEnvelope.stateGas_none block.fork hfork
  have hnmax : tx.nonce ≠ UInt64.max := fun h => ok.nonce (by rw [hN, h]; rfl)
  obtain ⟨a, hadm, haS, haP⟩ := hadmit (UInt64.toNat_inj.mp (by rw [hsn, hN]))
    (by rw [hsb, ← hG, ← hval]; exact ok.cover) (code_empty hsc' (code_pair_in hcol state hcodes snd))
  have hgas := TxPlain.plain_gasUsed (index := index) hfork hto hdata hal hauth hadm
  have hpre : ¬ block.rules.isPrecompile t := fun h => by
    have := pre_small block.fork t h; have := ok.rcpBig; omega
  obtain ⟨r, out', hrun, hgu, hn', hb', hcode', hstor', htb', htn', htc'', hcb', hcn', hcc', hoth, hstorage,
      hrec', hcum', hblk', _⟩ := TxPlain.plain_transfer hsg hto hauth hpre hadm hcodeT (haS ▸ hts) (haS ▸ hsc) htc
  rw [hgas] at hgu hb' hcb' hrec' hcum' hblk'
  rw [haS] at hn' hb' hcode' hstor' hoth
  rw [haP, hblob] at hb'
  rw [haP] at hcb'
  refine ⟨r, out', hrun, by rw [hgu, ok.used], by rw [hrec', ok.used],
    by rw [hblk', ok.used], by rw [hcum', ok.used], ?_⟩
  -- the state after is held by the trie after the three steps
  have hsnE : ¬ (r.state.get snd).isEmpty := fun h => TxEnvelope.nonce_succ_ne_zero hnmax (hn' ▸ h.2.1)
  have hcbal : (r.state.get block.coinbase).balance.toNat =
      z.bc + 21000 * (effPrice pubIo - Sym.pubNat pubIo 8) := by
    rw [hcb', ← hB, ← hcbl]; exact U256.toNat_add_toU256_of_lt (by rw [hcbl]; exact ok.cbFit)
  obtain ⟨htnE, htHeld⟩ := hafter _ htn' htc'' htb' (hstorage t)
  have hcnE : ¬ (r.state.get block.coinbase).isEmpty := not_empty_of hcE hcn' hcc' (by rw [hcbal, hcbl]; omega)
  have hnonce' : (r.state.get snd).nonce.toNat = Sym.pubNat pubIo 9 + 1 := by
    rw [hn', UInt64.toNat_add, hN]
    have := tx.nonce.toNat_lt_size
    have hne : tx.nonce.toNat ≠ 2 ^ 64 - 1 := fun h => hnmax (UInt64.toNat_inj.mp (by rw [h]; rfl))
    show (tx.nonce.toNat + 1) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)]
  have hG3 : ∀ k, k.length = 64 → T3.get k =
      if k = addrKey block.coinbase then some (some (acctVal z.nc (z.bc + 21000 * (effPrice pubIo - Sym.pubNat pubIo 8)) z.sc z.cc))
      else if k = addrKey t then some (some vT')
      else if k = addrKey snd then some (some (acctVal (Sym.pubNat pubIo 9 + 1)
        (z.bs - 21000 * effPrice pubIo - Sym.pubNat pubIo 5) z.ss (kec [])))
      else T.get k := by
    intro k hk; rw [g3 k hk, g2 k hk, g1 k hk]
  have h3 : Holds T3 r.state := by
    refine ⟨c3, fun a he => ?_, fun a hne => ?_, fun k hk hnot => ?_⟩
    · have hs' : a ≠ snd := fun h => hsnE (h ▸ he)
      have ht' : a ≠ t := fun h => htnE (h ▸ he)
      have hc' : a ≠ block.coinbase := fun h => hcnE (h ▸ he)
      rw [hoth a hs' ht' hc']
      exact hT.2.1 a (hoth a hs' ht' hc' ▸ he)
    · by_cases hac : a = block.coinbase
      · subst hac
        rw [hG3 _ (addrKey_shape _).1, if_pos rfl]
        refine ⟨_, rfl, z.sc, hstorage _ hne ▸ hcs, ?_⟩
        rw [hcn', hcbal, hcc', hcc, hcn]
      by_cases hat : a = t
      · subst hat
        rw [hG3 _ (addrKey_shape _).1, if_neg (kdist _ _ qt qc hac), if_pos rfl]
        exact ⟨_, rfl, htHeld⟩
      by_cases has : a = snd
      · subst has
        rw [hG3 _ (addrKey_shape _).1, if_neg (kdist _ _ qs qc hac), if_neg (kdist _ _ qs qt hat), if_pos rfl]
        refine ⟨_, rfl, z.ss, hstor' ▸ hss, ?_⟩
        rw [hnonce', hb', hcode', hsc', hsb, Nat.sub_zero, hval]
      · have haQ : a.toBytes ∈ Q := inQ _ (by
          have := mem_addrBytes (show ¬ (state.get a).isEmpty from hoth a has hat hac ▸ hne); simp [this])
        rw [hG3 _ (addrKey_shape _).1, if_neg (kdist _ _ haQ qc hac), if_neg (kdist _ _ haQ qt hat),
          if_neg (kdist _ _ haQ qs has)]
        rw [hoth a has hat hac] at hne ⊢
        exact hT.2.2.1 a hne
    · have hks : addrKey snd ≠ k := hnot snd hsnE
      have hkt : addrKey t ≠ k := hnot t htnE
      have hkc : addrKey block.coinbase ≠ k := hnot _ hcnE
      rw [hG3 k hk, if_neg (fun h => hkc h.symm), if_neg (fun h => hkt h.symm), if_neg (fun h => hks h.symm)]
      refine hT.2.2.2 k hk fun a hne => ?_
      by_cases has : a = snd
      · subst has; exact hks
      by_cases hat : a = t
      · subst hat; exact hkt
      by_cases hac : a = block.coinbase
      · subst hac; exact hkc
      exact hnot a (by rw [hoth a has hat hac]; exact hne)
  exact ⟨T3, h3, r3⟩

#assert_std_axioms plain_core

/-- **A plain value transfer between two state roots, as Jaune runs it.** Let a witness satisfy
`plainTxCircuit S` with public words `pubIo`. For every block on a fork without state gas, every
Jaune `State` held by a trie `T` whose root is the published root before, and every EIP-1559
transaction to an address `t` with no call data and no access list whose fields, sender, block
base fee and coinbase are the published words and whose signature recovers to the published
sender: the witness spells openings `z` (`plainWit`: its paths over the stub words the circuit
allocates; `PlainOk`), and either two of the byte strings the
statement hashes have one Keccak-256 digest (`plainSeen`: the openings' nodes, `T`'s, the three
addresses, the state's addresses and codes), or `Transaction.run`
succeeds, uses the published gas (21,000), adds it to the block output's execution and cumulative
gas, writes a receipt with status 1 and no logs, and a trie with the published root after holds
the state after it (the only one: `StateHolds.holds_unique`).

Who discharges the hypotheses: `hS` is `decide` on the shape; `hsat` is the proof's
verification; `hrec` is the signature (the `sidecar` lane's secp256k1 circuit over the
transaction's signing hash); `hblock` is the block statement's running gas count; `htype`,
`hdata` and the word equations are the block statement's decoding of the transaction it commits
to, and of its header (base fee, coinbase, chain id); `hT` and `hroot` are the chain's state at
the root before. -/
theorem plain_root (S : PlainShape) (hS : S.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (plainTxCircuit S).Sat pubIo w)
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address} {prio maxFee : Nat}
    (hfork : block.fork ≠ .amsterdam)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hdata : tx.data = [])
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hs : Sym.pubNat pubIo 2 = snd.toNat) (ht : Sym.pubNat pubIo 3 = t.toNat)
    (hcb : Sym.pubNat pubIo 4 = block.coinbase.toNat) (hval : Sym.pubNat pubIo 5 = tx.value)
    (hF : Sym.pubNat pubIo 6 = maxFee) (hP : Sym.pubNat pubIo 7 = prio)
    (hB : Sym.pubNat pubIo 8 = block.baseFeePerGas) (hN : Sym.pubNat pubIo 9 = tx.nonce.toNat)
    (hG : Sym.pubNat pubIo 10 = tx.gasLimit)
    (T : Node) (hT : Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ z, z = plainWit S w pubIo ∧ PlainOk pubIo S.rcp.isNew z ∧
      (Clash (plainSeen z T state snd t block.coinbase) ∨
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = Sym.pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + Sym.pubNat pubIo 11) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + Sym.pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + Sym.pubNat pubIo 11 ∧
      ∃ U, Holds U r.state ∧ rootOf U = pubBytes pubIo 1) := by
  obtain ⟨z, -, ok⟩ := plain_proved S hS hsat
  have hsg : block.rules.stateGas = none := TxEnvelope.stateGas_none block.fork hfork
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hal : tx.accessList = [] := by unfold Transaction.accessList; rw [htype]; rfl
  have hauth : tx.authorizationList = [] := by unfold Transaction.authorizationList; rw [htype]
  have hbare := TxPlain.intrinsicGas_bare hsg hto hdata hal hauth
  have hbase21 : block.rules.gas.txBase = 21000 := TxPlain.txBase block.fork hfork
  have hnmax : tx.nonce ≠ UInt64.max := fun h => ok.nonce (by rw [hN, h]; rfl)
  refine plain_core S hS hsat hfork hto hdata hal hauth
    (by unfold TxEnvelope.blobFee; simp [Transaction.isEip4844, htype]) (fun hn hb hc => ?_)
    hs ht hcb hval hB hN hG T hT hroot
  refine ⟨_, TxEnvelope.admit_eip1559 (index := index) hsg htype rfl hrec hblock
    (by rw [hbare, hbase21]; have := ok.gasGe; omega)
    (by rw [hbare, hbase21]; have := ok.gasGe; split <;> omega)
    (fun m hm => by have := maxGas_ge block.fork hfork m hm; have := ok.gasLe; omega)
    hnmax (by rw [← hP, ← hF]; exact ok.prio) (by rw [← hB, ← hF]; exact ok.base)
    (by rw [show U256.max.toNat = 2 ^ 256 - 1 by decide, ← hG, ← hF]; have := ok.over; omega)
    hn (by rw [← hF]; exact hb) (.inl hc), rfl, by rw [effPrice, hP, hF, hB]⟩

#assert_std_axioms plain_root

/-- **A plain legacy transfer between two state roots, as Jaune runs it.** As `plain_root`, for a
legacy transaction at `gasPrice` (published as both the fee cap and the priority fee, words 6
and 7): the run succeeds with 21,000 gas and a trie with the published root after holds its
result, or two of the byte strings in `plainSeen` collide. Who discharges `hcid`: the signature circuit, which
reads the chain id from `v`; the rest as for `plain_root`. -/
theorem plain_root_legacy (S : PlainShape) (hS : S.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (plainTxCircuit S).Sat pubIo w)
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address} {gasPrice : Nat}
    (hfork : block.fork ≠ .amsterdam)
    (htype : tx.type = .legacy gasPrice (some t))
    (hcid : checkTransactionChainId block tx = .ok ())
    (hdata : tx.data = [])
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hs : Sym.pubNat pubIo 2 = snd.toNat) (ht : Sym.pubNat pubIo 3 = t.toNat)
    (hcb : Sym.pubNat pubIo 4 = block.coinbase.toNat) (hval : Sym.pubNat pubIo 5 = tx.value)
    (hF : Sym.pubNat pubIo 6 = gasPrice) (hP : Sym.pubNat pubIo 7 = gasPrice)
    (hB : Sym.pubNat pubIo 8 = block.baseFeePerGas) (hN : Sym.pubNat pubIo 9 = tx.nonce.toNat)
    (hG : Sym.pubNat pubIo 10 = tx.gasLimit)
    (T : Node) (hT : Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ z, z = plainWit S w pubIo ∧ PlainOk pubIo S.rcp.isNew z ∧
      (Clash (plainSeen z T state snd t block.coinbase) ∨
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = Sym.pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + Sym.pubNat pubIo 11) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + Sym.pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + Sym.pubNat pubIo 11 ∧
      ∃ U, Holds U r.state ∧ rootOf U = pubBytes pubIo 1) := by
  obtain ⟨z, -, ok⟩ := plain_proved S hS hsat
  have hsg : block.rules.stateGas = none := TxEnvelope.stateGas_none block.fork hfork
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hal : tx.accessList = [] := by unfold Transaction.accessList; rw [htype]; rfl
  have hauth : tx.authorizationList = [] := by unfold Transaction.authorizationList; rw [htype]
  have hbare := TxPlain.intrinsicGas_bare hsg hto hdata hal hauth
  have hbase21 : block.rules.gas.txBase = 21000 := TxPlain.txBase block.fork hfork
  have hnmax : tx.nonce ≠ UInt64.max := fun h => ok.nonce (by rw [hN, h]; rfl)
  have hbg : block.baseFeePerGas ≤ gasPrice := by rw [← hB, ← hF]; exact ok.base
  refine plain_core S hS hsat hfork hto hdata hal hauth
    (by unfold TxEnvelope.blobFee; simp [Transaction.isEip4844, htype]) (fun hn hb hc => ?_)
    hs ht hcb hval hB hN hG T hT hroot
  refine ⟨_, admit_legacy (index := index) hsg htype hcid hrec hblock
    (by rw [hbare, hbase21]; have := ok.gasGe; omega)
    (by rw [hbare, hbase21]; have := ok.gasGe; split <;> omega)
    (fun m hm => by have := maxGas_ge block.fork hfork m hm; have := ok.gasLe; omega)
    hnmax hbg
    (by rw [show U256.max.toNat = 2 ^ 256 - 1 by decide, ← hG, ← hF]; have := ok.over; omega)
    hn (by rw [← hF]; exact hb) (.inl hc), rfl, ?_⟩
  show gasPrice = effPrice pubIo
  rw [effPrice, hP, hF, hB]; omega

#assert_std_axioms plain_root_legacy


end Dreggference.Evm.TxPlainCircuit
