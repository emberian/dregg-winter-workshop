-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Consensus
import Dsig.Tactics.StdAxioms
import Dsig.Emit.Keccak256
import Dsig.Emit.TurboShake

/-!
# qAx: a one-time hash-based vote signature shaped for the proof that verifies it

Quantumglow (Anza, Alpenglow white paper v1.2, Section 5.2) replaces BLS votes with Ax, a
Winternitz one-time signature with target-sum encoding whose one-time public keys validators cache,
and records certificates as local events because no compact post-quantum aggregate is assumed.
qAx is the same kind of signature with its parameters, hash and layout chosen for the receiver that
matters outside the validator set: a proof that a slot's votes verify and that their signers hold a
Votor quorum of stake (`Solana.Consensus.signed`).

One parameterised scheme (`Params`):
* `hash`: `Keccak-256` (FIPS 202, Solana's `sol_keccak256`: what a program can run today) or
  `TurboSHAKE256` (RFC 9861, `Keccak-p[1600, 12]`: half the rounds, the permutation the proof
  system's transcript already uses; Solana has no syscall for it). Both are rate-136 sponges, so one
  call on at most 135 bytes is one permutation.
* `n` bytes per value, radix `w = 2 ^ logW`, `v` chains, digit sum `target`, tree height `height`.
  A full vote reveals `v` chain values; every accepted digest has digit sum `target`, so every
  accepted vote completes exactly `verifySteps p = v (w - 1) - target` chain steps
  (`steps_eq_verifySteps`): `N` votes are `N` instances of one template.
* Each validator holds one tree per epoch of `epochSlots * keysPerSlot` leaves; the leaf a vote
  uses is fixed by its slot and kind (`leafOf`), so an honest validator that votes once per slot and
  kind uses each one-time key once. Its epoch key is `seed ++ root`.
* Zero-bit votes (Ax's skip and final): the leaf is the hash of one secret; the vote opens it.

`verify` is the receiver's whole check of one vote with its authentication path (the external
form; validators that cache the one-time keys drop the path on the wire, as Ax does).
`callsFull` and `callsZeroBit` count its sponge calls exactly; for the `ax192` preset they are 455
and 19 (the examples after the presets).

What is proved here: the uniform step count, the call counts, and that the certificate regime is
`Solana.Consensus.signed` over this scheme. Its two vote lists give the individual
case of `StakeEvidence` used in `certificate_safe` and in receipt binding.
What `HonestSigners` asks of qAx (among the signatures shown, an honest key verifies at most one
hash per slot) holds when an honest validator uses each leaf once and the one-time signature is
unforgeable for a single use; the reduction of the latter to the hash is not stated here yet.
-/

namespace Solana.QAx

open Solana.Consensus (Scheme Regime signed HonestSigners)
open Votor (Voter Schedule weight select ranks)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- The sponge the scheme calls. -/
inductive Hash where
  | keccak256
  | turboShake256
  deriving DecidableEq, Repr

/-- One sponge call on `b`, 32 bytes out. -/
def Hash.eval : Hash → Bytes → Bytes
  | .keccak256, b => Dsig.Emit.keccak256 b
  | .turboShake256, b => Dsig.Emit.turboShake256List b 0x51 32

/-- Rate of both sponges in bytes. -/
def rate : Nat := 136

/-- Permutations one sponge call on `len` bytes runs: padding takes at least one byte. -/
def blocks (len : Nat) : Nat := len / rate + 1

structure Params where
  hash : Hash
  /-- Bytes per chain value, tree node and seed (at most 32). -/
  n : Nat
  logW : Nat
  /-- Chains of a full vote. -/
  v : Nat
  /-- Digit sum of every accepted digest. -/
  target : Nat
  height : Nat
  epochSlots : Nat
  keysPerSlot : Nat
  deriving Repr

def Params.w (p : Params) : Nat := 2 ^ p.logW

/-- Chain steps every accepted full vote completes. -/
def Params.verifySteps (p : Params) : Nat := p.v * (p.w - 1) - p.target

/-- Bytes of a full vote's signature on the wire (leaf, counter, chain values) and with its path. -/
def Params.wireBytes (p : Params) : Nat := 8 + p.v * p.n
def Params.pathBytes (p : Params) : Nat := 8 + (p.v + p.height) * p.n

/-! ## Encodings -/

def le32 (x : Nat) : Bytes := [x.toUInt8, (x / 256).toUInt8, (x / 65536).toUInt8, (x / 16777216).toUInt8]

def le64 (x : Nat) : Bytes := le32 (x % 4294967296) ++ le32 (x / 4294967296)

def readLe : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * readLe bs

/-- A 16-byte address: role, three zero bytes, then three little-endian 32-bit fields. -/
def adrs (role : UInt8) (a b c : Nat) : Bytes := [role, 0, 0, 0] ++ le32 a ++ le32 b ++ le32 c

theorem adrs_length (role : UInt8) (a b c : Nat) : (adrs role a b c).length = 16 := by
  simp [adrs, le32]

/-- The tweakable hash: one sponge call on `seed ++ address ++ x`, truncated to `n` bytes. -/
def th (p : Params) (seed adr x : Bytes) : Bytes := (p.hash.eval (seed ++ adr ++ x)).take p.n

/-- Split off `k` chunks of `n` bytes. -/
def chunks (n : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | k + 1, bs => bs.take n :: chunks n k (bs.drop n)

/-! ## Digits -/

/-- The digest a full vote's digits come from: `seed`, `root`, the grinding counter, the message. -/
def digest (p : Params) (seed root msg : Bytes) (counter : Nat) : Bytes :=
  p.hash.eval ([0x44] ++ seed ++ root ++ le32 counter ++ msg)

/-- Digit `j` of a digest read as a little-endian number. -/
def digits (p : Params) (d : Bytes) : List Nat :=
  (List.range p.v).map fun j => readLe d / p.w ^ j % p.w

theorem digits_lt (p : Params) (d : Bytes) : ∀ x ∈ digits p d, x < p.w := by
  intro x hx
  simp only [digits, List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem digits_length (p : Params) (d : Bytes) : (digits p d).length = p.v := by
  simp [digits]

/-- Steps the verifier runs on chains started at digits `ds`. -/
def steps (p : Params) (ds : List Nat) : Nat := (ds.map fun x => p.w - 1 - x).sum

theorem steps_add_sum (k : Nat) :
    ∀ ds : List Nat, (∀ x ∈ ds, x ≤ k) → (ds.map fun x => k - x).sum + ds.sum = ds.length * k
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := steps_add_sum k xs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- **Uniform verification.** Every digest with the target digit sum costs the verifier the same
number of chain steps, `verifySteps`. -/
theorem steps_eq_verifySteps (p : Params) (d : Bytes) (sum : (digits p d).sum = p.target) :
    steps p (digits p d) = p.verifySteps := by
  have le : ∀ x ∈ digits p d, x ≤ p.w - 1 := fun x hx => by
    have := digits_lt p d x hx
    omega
  have h := steps_add_sum (p.w - 1) (digits p d) le
  rw [digits_length, sum] at h
  simp only [steps, Params.verifySteps]
  omega

/-! ## The receiver's check -/

/-- Run chain `j` of leaf `leaf` from position `pos` for `k` steps. -/
def chain (p : Params) (seed : Bytes) (leaf j : Nat) : Nat → Nat → Bytes → Bytes
  | _, 0, x => x
  | pos, k + 1, x => chain p seed leaf j (pos + 1) k (th p seed (adrs 1 leaf j pos) x)

/-- The leaf a full vote's chain values recover. -/
def fullLeaf (p : Params) (seed : Bytes) (leaf : Nat) (ds : List Nat) (vals : List Bytes) : Bytes :=
  let ends := ((ds.zip vals).zipIdx).map fun ((x, val), j) => chain p seed leaf j x (p.w - 1 - x) val
  th p seed (adrs 2 leaf 0 0) ends.flatten

/-- The leaf a zero-bit vote's secret opens. -/
def zeroLeaf (p : Params) (seed : Bytes) (leaf : Nat) (secret : Bytes) : Bytes :=
  th p seed (adrs 4 leaf 0 0) secret

/-- The root a leaf value and its path reach. -/
def climb (p : Params) (seed : Bytes) : Nat → Nat → Bytes → List Bytes → Bytes
  | _, _, node, [] => node
  | lvl, idx, node, sib :: rest =>
    let parent := if idx % 2 = 0 then th p seed (adrs 3 lvl (idx / 2) 0) (node ++ sib)
      else th p seed (adrs 3 lvl (idx / 2) 0) (sib ++ node)
    climb p seed (lvl + 1) (idx / 2) parent rest

/-- Vote kinds in Quantumglow's per-slot reserve: index below `keysPerSlot`; `zeroBit` kinds (skip,
final) sign no payload. -/
structure Kinds where
  zeroBit : Nat → Bool

/-- The leaf that a vote of kind `kind` at `slot` uses. -/
def leafOf (p : Params) (slot kind : Nat) : Nat := slot % p.epochSlots * p.keysPerSlot + kind

/-- A vote message: kind, slot, payload (the block hash, empty for zero-bit kinds). -/
def message (kind slot : Nat) (payload : Bytes) : Bytes := [kind.toUInt8] ++ le64 slot ++ payload

/-- **The receiver's check of one vote** under the epoch key `seed ++ root`. A full vote's
signature is `leaf, counter, v chain values, height path nodes`; a zero-bit vote's is
`leaf, 0, secret, path`, its counter field zero so that each zero-bit vote has one encoding. -/
def verify (p : Params) (ks : Kinds) (msg key sig : Bytes) : Bool :=
  let seed := key.take p.n
  let root := key.drop p.n
  let kind := (msg.headD 0).toNat
  let slot := readLe ((msg.drop 1).take 8)
  let leaf := readLe (sig.take 4)
  let counter := readLe ((sig.drop 4).take 4)
  let body := sig.drop 8
  decide (key.length = 2 * p.n ∧ msg.length ≥ 9 ∧ kind < p.keysPerSlot ∧
      leaf = leafOf p slot kind ∧ leaf < 2 ^ p.height) &&
    if ks.zeroBit kind then
      decide (msg.length = 9 ∧ counter = 0 ∧ sig.length = 8 + (1 + p.height) * p.n ∧
        climb p seed 0 leaf (zeroLeaf p seed leaf (body.take p.n)) (chunks p.n p.height (body.drop p.n)) = root)
    else
      let ds := digits p (digest p seed root msg counter)
      let vals := chunks p.n p.v body
      decide (sig.length = p.pathBytes ∧ ds.sum = p.target ∧
        climb p seed 0 leaf (fullLeaf p seed leaf ds vals)
          (chunks p.n p.height (body.drop (p.v * p.n))) = root)

def scheme (p : Params) (ks : Kinds) : Scheme := ⟨fun m k s => verify p ks m k s = true⟩

/-! ## Cost of one verification, in sponge calls (= permutations) -/

/-- Full vote: the digest, the chain steps, the leaf compression of `v` values, the path. -/
def callsFull (p : Params) (msgLen : Nat) : Nat :=
  blocks (1 + 2 * p.n + 4 + msgLen) + p.verifySteps + blocks (p.n + 16 + p.v * p.n) + p.height

/-- Zero-bit vote: the leaf and the path. -/
def callsZeroBit (p : Params) : Nat := 1 + p.height

/-- A certificate over `full` full votes and `zero` zero-bit votes. -/
def callsCertificate (p : Params) (msgLen full zeros : Nat) : Nat :=
  full * callsFull p msgLen + zeros * callsZeroBit p

/-! ## Signing (key generation, the leaf tree, grinding) -/

/-- Chain `j`'s start value of leaf `leaf`, from the secret seed. -/
def secretOf (p : Params) (sk : Bytes) (leaf j : Nat) : Bytes := th p sk (adrs 0 leaf j 0) []

/-- Leaf values of a tree of `2 ^ height` leaves: full one-time keys, or zero-bit commitments. -/
def leafValue (p : Params) (ks : Kinds) (sk seed : Bytes) (leaf : Nat) : Bytes :=
  if ks.zeroBit (leaf % p.keysPerSlot) then zeroLeaf p seed leaf (secretOf p sk leaf 0)
  else th p seed (adrs 2 leaf 0 0)
    ((List.range p.v).map fun j => chain p seed leaf j 0 (p.w - 1) (secretOf p sk leaf j)).flatten

/-- The parents of the nodes of level `lvl`, the `i`-th parent first. -/
def parents (p : Params) (seed : Bytes) (lvl : Nat) : Nat → List Bytes → List Bytes
  | i, a :: b :: rest => th p seed (adrs 3 lvl i 0) (a ++ b) :: parents p seed lvl (i + 1) rest
  | _, _ => []

/-- All levels, leaves first. -/
def levels (p : Params) (seed : Bytes) : Nat → Nat → List Bytes → List (List Bytes)
  | 0, _, nodes => [nodes]
  | k + 1, lvl, nodes => nodes :: levels p seed k (lvl + 1) (parents p seed lvl 0 nodes)

def tree (p : Params) (ks : Kinds) (sk seed : Bytes) : List (List Bytes) :=
  levels p seed p.height 0 ((List.range (2 ^ p.height)).map (leafValue p ks sk seed))

def rootOf (p : Params) (ks : Kinds) (sk seed : Bytes) : Bytes :=
  ((tree p ks sk seed).getLast?.bind List.head?).getD []

/-- The siblings of leaf `leaf`, bottom up. -/
def pathOf (p : Params) (ks : Kinds) (sk seed : Bytes) (leaf : Nat) : List Bytes :=
  ((tree p ks sk seed).take p.height).zipIdx.map fun (lvl, i) => lvl.getD ((leaf / 2 ^ i) ^^^ 1) []

/-- The first counter below `bound` whose digest has the target digit sum. -/
def grind (p : Params) (seed root msg : Bytes) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, c => if (digits p (digest p seed root msg c)).sum = p.target then some c
      else grind p seed root msg k (c + 1)

/-- A vote's signature, if the grinding bound finds a counter. -/
def sign (p : Params) (ks : Kinds) (sk seed : Bytes) (kind slot : Nat) (payload : Bytes) (bound : Nat) :
    Option Bytes :=
  let leaf := leafOf p slot kind
  let root := rootOf p ks sk seed
  let path := (pathOf p ks sk seed leaf).flatten
  if ks.zeroBit kind then some (le32 leaf ++ le32 0 ++ secretOf p sk leaf 0 ++ path)
  else (grind p seed root (message kind slot payload) bound 0).map fun c =>
    let ds := digits p (digest p seed root (message kind slot payload) c)
    let vals := ((ds.zipIdx).map fun (x, j) => chain p seed leaf j 0 x (secretOf p sk leaf j)).flatten
    le32 leaf ++ le32 c ++ vals ++ path

/-- A small instance: 16-byte values, `w = 4`, 8 chains, target 12, 4 leaves (two slots of two
kinds: kind 0 full, kind 1 zero-bit). -/
def tiny : Params :=
  { hash := .keccak256, n := 16, logW := 2, v := 8, target := 12, height := 2, epochSlots := 2,
    keysPerSlot := 2 }

def tinyKinds : Kinds := ⟨fun k => k == 1⟩

def tinySk : Bytes := (List.range 16).map (·.toUInt8)
def tinySeed : Bytes := (List.range 16).map (fun i => (i + 100).toUInt8)
def tinyKey : Bytes := tinySeed ++ rootOf tiny tinyKinds tinySk tinySeed
def tinyHash : Bytes := List.replicate 32 0xab

#guard match sign tiny tinyKinds tinySk tinySeed 0 1 tinyHash 4096 with
  | some sig => verify tiny tinyKinds (message 0 1 tinyHash) tinyKey sig
  | none => false
#guard match sign tiny tinyKinds tinySk tinySeed 1 1 [] 1 with
  | some sig => verify tiny tinyKinds (message 1 1 []) tinyKey sig
  | none => false
-- the same signature does not verify another hash, another slot's leaf, or a changed byte
#guard match sign tiny tinyKinds tinySk tinySeed 0 1 tinyHash 4096 with
  | some sig => !verify tiny tinyKinds (message 0 1 (List.replicate 32 0xac)) tinyKey sig &&
      !verify tiny tinyKinds (message 0 0 tinyHash) tinyKey sig &&
      !verify tiny tinyKinds (message 0 1 tinyHash) tinyKey (sig.set 20 ((sig.getD 20 0) ^^^ 1))
  | none => false
-- the Keccak-256 and TurboSHAKE256 instances differ
#guard rootOf tiny tinyKinds tinySk tinySeed != rootOf { tiny with hash := .turboShake256 } tinyKinds tinySk tinySeed

/-! ## Presets -/

/-- Ax's published shape (Alpenglow v1.2, Section 5.2): 24-byte values, `w = 32`, target 781,
39 chains (952-byte signatures there; 944 bytes here with an 8-byte leaf and counter), an epoch of
18,000 slots with 13 keys each in a tree of height 18. -/
def ax192 (hash : Hash) : Params :=
  { hash, n := 24, logW := 5, v := 39, target := 781, height := 18, epochSlots := 18000,
    keysPerSlot := 13 }

/-- Fewer verifier calls at a 160-bit digest (`v * logW`): `w = 16`, 40 chains, target 406
(about 2^16 expected grinding trials; 960 bytes on the wire). -/
def q160 (hash : Hash) : Params :=
  { hash, n := 24, logW := 4, v := 40, target := 406, height := 18, epochSlots := 18000,
    keysPerSlot := 13 }

/-- The fewest verifier calls at a 128-bit digest and 16-byte values, the level of leanVM's
"128-bit ROM (64-bit QROM)" and of the `common128` proof tier: `w = 4`, 64 chains, target 131.
An exact count of the digit sums gives about 2^15.7 expected grinding trials; among all
`(n, w, v, target)` with a vote inside 1,120 bytes and at most 2^16 expected trials, none at a
128-bit digest has fewer calls. 1,032 bytes on the wire. -/
def q128 (hash : Hash) : Params :=
  { hash, n := 16, logW := 2, v := 64, target := 131, height := 18, epochSlots := 18000,
    keysPerSlot := 13 }

/-- A notarisation message: kind, slot, 32-byte block hash. -/
def notarMsgLen : Nat := 41

example (h : Hash) : (ax192 h).wireBytes + 40 ≤ 1120 := by cases h <;> decide
example (h : Hash) : (q160 h).wireBytes + 40 ≤ 1120 := by cases h <;> decide
example (h : Hash) : (ax192 h).epochSlots * (ax192 h).keysPerSlot ≤ 2 ^ (ax192 h).height := by
  cases h <;> decide

example (h : Hash) :
    (ax192 h).verifySteps = 428 ∧ callsFull (ax192 h) notarMsgLen = 455 ∧ callsZeroBit (ax192 h) = 19 := by
  cases h <;> decide

example (h : Hash) : (q160 h).verifySteps = 194 ∧ callsFull (q160 h) notarMsgLen = 221 := by
  cases h <;> decide

example (h : Hash) : (q128 h).wireBytes + 40 ≤ 1120 := by cases h <;> decide
example (h : Hash) : (q128 h).verifySteps = 61 ∧ callsFull (q128 h) notarMsgLen = 88 := by
  cases h <;> decide

/-- 644 notarisation votes (all of epoch 1117's ranked voters) under `ax192`: 293,020 permutations. -/
example (h : Hash) : callsCertificate (ax192 h) notarMsgLen 644 0 = 293020 := by cases h <;> decide
/-- The same 644 votes under `q128`: 56,672 permutations, a fifth of `ax192`'s. -/
example (h : Hash) : callsCertificate (q128 h) notarMsgLen 644 0 = 56672 := by cases h <;> decide

/-! ## The certificate regime -/

/-- A slot's qAx votes by ranked voters holding at least `num/den` of the stake: Votor's fifths
rule (`4 5` for fast finalisation, `3 5` otherwise) over individually verified votes. -/
def certificate (p : Params) (ks : Kinds) (key : Voter → Bytes) (votesFor : Bytes → Nat → Bytes → Prop)
    (num den : Nat) : Regime :=
  signed (scheme p ks) key votesFor num den

/-- The stake evidence for the two qAx vote lists, including those extracted
from a pair of wired certificate tables by `proved_safe_of_table`. The same
evidence can be used directly with `Consensus.finalized_binds_of_stake`. -/
theorem certificate_stake {p : Params} {ks : Kinds} {key : Voter → Bytes}
    {votesFor : Bytes → Nat → Bytes → Prop} {num den : Nat} {s : Schedule} {e e' : Consensus.Votes}
    (bad : Voter → Bool)
    (faults : den * weight ((ranks s).filter bad) + den * weight (ranks s) < 2 * num * weight (ranks s))
    (honest : HonestSigners (scheme p ks) key votesFor s bad (e.signed ++ e'.signed)) :
    Consensus.StakeEvidence (certificate p ks key votesFor num den) s e e' :=
  Consensus.StakeEvidence.individual (scheme := scheme p ks) (key := key) (votesFor := votesFor)
    (num := num) (den := den) (s := s) (e := e) (e' := e') bad faults honest

/-- **Safety of qAx certificates**: two qAx certificates for one slot finalize one hash when the
faulty stake is below `(2 num - den)/den` of the table (20% for `3 5`) and, among their votes,
honest voters' keys verify one hash per slot. `honest` is the consensus assumption with qAx's
unforgeability inside it; `faults` is Votor's fault bound. -/
theorem certificate_safe {p : Params} {ks : Kinds} {key : Voter → Bytes}
    {votesFor : Bytes → Nat → Bytes → Prop} {num den : Nat} {s : Schedule} {e e' : Consensus.Votes}
    (bad : Voter → Bool)
    (faults : den * weight ((ranks s).filter bad) + den * weight (ranks s) < 2 * num * weight (ranks s))
    (honest : HonestSigners (scheme p ks) key votesFor s bad (e.signed ++ e'.signed)) :
    (certificate p ks key votesFor num den).Agree s e e' :=
  Consensus.StakeEvidence.agree
    (certificate_stake (p := p) (ks := ks) (key := key) (votesFor := votesFor)
      (num := num) (den := den) (s := s) (e := e) (e' := e') bad faults honest)

#assert_std_axioms certificate_stake certificate_safe

/-- A certificate carried as a proof: the evidence is a receipt `r` for the statement
`(slot, hash, bits)`; `accepts` is the receipt verifier. -/
def proved (accepts : Bytes → Nat → Bytes → List Bool → Prop) : Regime where
  Held := Schedule
  Evidence := Bytes × List Bool
  Finalizes _ e slot hash := accepts e.1 slot hash e.2

/-- **Two proved certificates are as safe as the votes their proofs stand for.** `ext` and `ext'`
are the votes an extractor finds in the two receipts shown, at a statement they are accepted at;
`sound` and `sound'`: they finalize the statement under `certificate`. That is the knowledge
soundness of the proof of the verification circuit compiled from `verify` and Votor's rule, at these
two receipts, discharged by that circuit's theorem (`proved_safe_of_calls`). The honest voters'
unforgeability is said of the signatures extracted. -/
theorem proved_safe {p : Params} {ks : Kinds} {key : Voter → Bytes}
    {votesFor : Bytes → Nat → Bytes → Prop} {num den : Nat} {s : Schedule}
    {accepts : Bytes → Nat → Bytes → List Bool → Prop} {e e' : Bytes × List Bool}
    {ext ext' : Nat → Bytes → Consensus.Votes}
    (sound : ∀ slot hash, accepts e.1 slot hash e.2 →
      (certificate p ks key votesFor num den).Finalizes s (ext slot hash) slot hash)
    (sound' : ∀ slot hash, accepts e'.1 slot hash e'.2 →
      (certificate p ks key votesFor num den).Finalizes s (ext' slot hash) slot hash)
    (bad : Voter → Bool)
    (faults : den * weight ((ranks s).filter bad) + den * weight (ranks s) < 2 * num * weight (ranks s))
    (honest : ∀ slot x y, HonestSigners (scheme p ks) key votesFor s bad ((ext slot x).signed ++ (ext' slot y).signed)) :
    (proved accepts).Agree s e e' := fun slot x y fx fy =>
  certificate_safe bad faults (honest slot x y) slot x y (sound slot x fx) (sound' slot y fy)

end Solana.QAx
