import Dsig.Spine.BinPcsVerify
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningExtract` — the committed word, the code, and the word read off a query log

What makes an opening's statement false is a property of the word its root commits to, and in the
ideal-permutation model (`Dsig.Spine.FiatShamir`) that word is the one a prover's permutation queries
computed the root from. This module defines, as functions that compute:

* `codeword0 r w`: the stage-`0` codeword `pcs::commit` writes for a packed word table `w`: the
  Möbius transform to the multilinear monomial (novel-basis) coefficients (`mobius_gf64`, here
  `hcTransform`), bit reversal, and the additive FFT onto `2^d0` points of the coset domain
  (`additive_fft` on `params.subspaces(word_vars)`; the layers of `finalCodeword` run from step `0`);
* `Close r x m`: the codeword of `m` agrees with the word `x` on at least an `agreement / 2^20`
  fraction of the stage-`0` fibers (the radius of the `[CWYZ26]` list the plan rows bound);
* `extract0 db r log root`: the stage-`0` word read off a query log of the permutation (entries
  `(x, p x)`, as `Strategy.run` logs them), for digests of `db` bytes. From the root down, a node of
  the addressed tree is one sponge call whose input state holds `l | r | le64 tree | le64 lvl |
  le64 idx` (`2 db + 24` bytes), the domain byte `0x1B` and `0x80` at byte `135`, with zero capacity,
  and whose output starts with the node's digest (`findNode`); a leaf's digest is the last call of a
  chain of calls found backwards, each
  call's input capacity the capacity of the call before it, the first call's zero
  (`chainBack`); its bytes are the fiber's words and `leafAddr 0 q` under the padding with domain
  byte `0x1A` (`leafPayload`). A position whose path or chain is not in the log reads `0`;
* `ExtractedFalse r log root claims`: every word close to the extracted word is false on some
  claim, the event a Fiat–Shamir statement for the opening bounds.

`OpeningCodewordKat` checks `codeword0` against the codewords `pcs::commit` writes, and
`OpeningExtractHonest.extract0_treeRoot` shows `extract0` is the intended definition: on a log that
holds the calls building a word's tree, with no two calls of equal output capacity or first `db`
output bytes, it returns that word, at every width `db ≤ 48`.
-/

namespace Dsig.Spine.OpeningExtract

set_option autoImplicit false

open Dsig.Emit Dsig.BinField Dsig.Piop CommRingOps Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify
open Dsig.Emit.Duplex (output)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-! ## The stage-`0` code -/

/-- The stage-`0` codeword of the packed word table `w` (`pcs::commit`): the Möbius transform of the
`2^wordVars` words, bit-reversed, through the additive FFT onto `2^d0` points of the coset
domain, each symbol a `GF2_64` word in the extension's first limb. -/
def codeword0 (r : Row) (w : Nat → GF2_64) : Array E :=
  let tws := twBases (d0 r) (wordVars r + 1)
  let vars := wordVars r
  let dF := d0 r
  let rep := 2 ^ (dF - vars)
  let cA := (hcTransform ((List.range (2 ^ vars)).map fun y => ofLimb0 (w y))).toArray
  let cur := (List.range (2 ^ dF)).toArray.map fun i => cA.getD (bitRev (i / rep) vars) zero
  (List.range vars).reverse.foldl (fun cur s => fcLayer tws s (2 ^ (dF - s - 1)) cur) cur

/-- The stage-`0` fiber width `2^folds[0]`. -/
def fiberWidth (r : Row) : Nat := 2 ^ r.folds.headD 0

/-- The fibers on which `m`'s codeword and the word `x` agree, counted, are at least an
`agreement / 2^20` fraction of the stage-`0` fibers. -/
def Close (r : Row) (x : Nat → GF2_64) (m : Nat → GF2_64) : Prop :=
  let cw := codeword0 r m
  r.agreement * r.shape.numFibers ≤
    (List.range r.shape.numFibers).countP (fun q =>
      (List.range (fiberWidth r)).all fun j =>
        cw.getD (q * fiberWidth r + j) zero == ofLimb0 (x (q * fiberWidth r + j))) * 2 ^ 20

/-! ## The word read off a query log -/

/-- A log of permutation calls `(x, p x)`. -/
abbrev Log := List (KeccakState × KeccakState)

/-- The capacity lanes `17 .. 24` of a state. -/
def capacity (st : KeccakState) : List UInt64 := (List.range 8).map fun i => getLaneKs st (17 + i)

def zeroCapacity : List UInt64 := List.replicate 8 0

/-- The input bytes after a node's two `db`-byte children: the address, the domain byte `0x1B`,
zeros, `0x80` at byte `135`. -/
def nodeTail (db tree lvl idx : Nat) : Bytes :=
  le64 tree ++ le64 lvl ++ le64 idx ++ [0x1B] ++ List.replicate (110 - 2 * db) 0 ++ [0x80]

/-- The children `(l, r)` of the node `(tree, lvl, idx)` with `db`-byte digest `dig`, from the first
call in the log that computes it. -/
def findNode (db : Nat) (log : Log) (dig : Bytes) (tree lvl idx : Nat) : Option (Bytes × Bytes) :=
  log.findSome? fun (x, y) =>
    let bx := output x
    if (output y).take db == dig && capacity x == zeroCapacity && bx.drop (2 * db) == nodeTail db tree lvl idx
    then some (bx.take db, (bx.drop db).take db) else none

/-- The digest of leaf `q` of a tree of height `h` under `root`, following `q`'s bits from the top. -/
def descend (db : Nat) (log : Log) (tree q : Nat) : Nat → Nat → Bytes → Option Bytes
  | 0, _, dig => some dig
  | lvl + 1, idx, dig =>
    match findNode db log dig tree (lvl + 1) idx with
    | some (l, r) =>
      if (q >>> lvl) % 2 == 0 then descend db log tree q lvl (2 * idx) l
      else descend db log tree q lvl (2 * idx + 1) r
    | none => none

/-- The bytes `out ⊕ inp` of two rate blocks. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

/-- The absorbed blocks of a chain of `n + 1` calls ending at the call with input `x`: each earlier
call found by its output capacity equal to the next call's input capacity, the first call's input
capacity zero; each block is a call's input rate bytes xor the earlier call's output. -/
def chainBack (log : Log) : Nat → KeccakState → Option (List Bytes)
  | 0, x => if capacity x == zeroCapacity then some [output x] else none
  | n + 1, x =>
    match log.find? (fun e => capacity e.2 == capacity x) with
    | some (x', y') => (chainBack log n x').map fun bs => bs ++ [xorBytes (output x) (output y')]
    | none => none

/-- The padding after a message of `rem` bytes in its last block, domain byte `0x1A`. -/
def leafPad (rem : Nat) : Bytes :=
  if rem = 135 then [0x9A] else [0x1A] ++ List.replicate (134 - rem) 0 ++ [0x80]

/-- The words of stage-`0` leaf `q` with `db`-byte digest `dig`: the chain of calls ending in a call
whose output starts with `dig`, its bytes the fiber's `width` words, `leafAddr 0 q` and the
padding. -/
def leafPayload (db : Nat) (r : Row) (log : Log) (q : Nat) (dig : Bytes) : Option (List GF2_64) :=
  let len := 8 * fiberWidth r + 8
  match log.find? (fun e => (output e.2).take db == dig) with
  | none => none
  | some (x, _) =>
    match chainBack log (len / 136) x with
    | none => none
    | some blocks =>
      let bytes := blocks.flatten
      if bytes.drop len == leafPad (len % 136) && (bytes.take len).drop (8 * fiberWidth r) == leafAddr 0 q
      then some ((chunks 8 (bytes.take (8 * fiberWidth r))).map gfOf) else none

/-- **The stage-`0` word a query log commits to under `root`**, digests of `db` bytes: at position
`i`, word `i mod width` of leaf `i / width` along the path the log computes from the root, `0` where
the log does not hold it. -/
def extract0 (db : Nat) (r : Row) (log : Log) (root : Bytes) (i : Nat) : GF2_64 :=
  let q := i / fiberWidth r
  match descend db log 0 q (d0 r - r.folds.headD 0) 0 root with
  | none => zero
  | some dig =>
    match leafPayload db r log q dig with
    | some vals => vals.getD (i % fiberWidth r) zero
    | none => zero

/-- **The opening's statement is false for the word the log commits to**: every word whose
codeword is close to it fails some claim. -/
def ExtractedFalse (db : Nat) (r : Row) (log : Log) (root : Bytes) (claims : List (Claim E)) : Prop :=
  ∀ m : Nat → GF2_64, Close r (extract0 db r log root) m → ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m)

/-- An empty log commits to the zero word. -/
theorem extract0_nil (db : Nat) (r : Row) (root : Bytes) (i : Nat) (h : 0 < d0 r - r.folds.headD 0) :
    extract0 db r [] root i = zero := by
  obtain ⟨k, hk⟩ : ∃ k, d0 r - r.folds.headD 0 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  simp only [extract0, hk, descend, findNode, List.findSome?_nil]

#assert_std_axioms extract0_nil

end Dsig.Spine.OpeningExtract
