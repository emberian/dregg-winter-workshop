import Dsig.Emit.Duplex
import Dsig.Emit.Keccak256
import Dsig.Emit.KeccakChain
import Dsig.ConcreteSecurity.EverydayRows
import Dsig.ConcreteSecurity.CommonRows
import Dsig.ConcreteSecurity.BinPcsShipped

/-!
# `Dsig.Spine.BinPcsVerify` — the transparent `BinPcs` verifier, computing on proof bytes

A total model of `verify` in `crates/dsig-binfield/src/pcs.rs` (descriptor `binpcs/4`), run
on the bytes the Rust writes: `BinPcsParams::descriptor_words`, the commitment root, the claims and
`BinPcsProof::to_bytes`. Every value the Rust derives from its transcript is derived here the same
way, over the word duplex of `dsig_field::Duplex` (`Dsig.Emit.Duplex`), and every
check `verify_inner` makes is made here in the same order with the same refusal (`Err`).

* The Merkle hash suite `ms : MerkleSuite` (`BinMerkleHash`: TurboSHAKE256 or Keccak-256 trees at a
  digest width `ms.db` of `32`, `40` or `48` bytes, `digestWidths`) is an explicit argument of every
  definition that hashes; the ones that only read or absorb a digest take the width `db`. A
  TurboSHAKE row's suite is `.turboShake r.target.digestBytes`; a descriptor binds the suite it was
  made at (`widthCode`, the Keccak bit), and `verifyDescriptor` reads it from there
  (`suiteOf`). At `.turboShake 48` every byte is the one before the suite was a parameter.
* `decodeProof db` is `BinPcsProof::from_bytes(_, db)`; `verifyDescriptor` reads the descriptor and
  takes the parameters from the plan table (`shippedRows`), refusing a descriptor that is not the
  table's row for its size and target at its suite (`BinPcsParams::canonical`).
* `coins` replays the transcript: `bind_pcs_statement`, the lanes, `eta`, `alpha`, the fold
  rounds' `(alpha_j, beta_j)` with the inner roots between stages, the final polynomial, the tail
  rounds' `r_j`, the grinding word and the query indices.
* `verify` makes the checks: the claims, the proof's lengths, the ring-switching column checks
  (`colsOk`), the sum-check's last claim (`sumcheckOk`), the grinding word, and the query phase
  (`queryPhase`: `OpenedFibers::rebuild`, the Merkle multi-openings of every stage, and the last
  stage's folds against `final_codeword`).

The pieces the soundness model `Dsig.Spine.binPcsVerifyAt` takes as parameters are the functions
`verify` itself uses: `laneEvalsOf`, `ringPOf` (the round messages, with `c1 = claim + c2`),
`finalOf`, `finalEvalOf`, `wEvalOf` (`RingFrobCoeffs::eval`) and `baseFoldOf` (`queryPhase`).
`verify_accept_binPcsVerifyAt` proves that an accept of `verify` is an accept of the grinding check
and of `binPcsVerifyAt` at the row's shape, at the coins the transcript drew, so the statement of
`shippedRows_opening_sound` is about this verifier (`verify_opening_sound`).

`Dsig.Spine.BinPcsVerifyKat` runs the model on cases the Rust writes (honest and tampered proofs at
plan-table shapes) and checks that the verdicts agree.
-/

namespace Dsig.Spine.BinPcsVerify

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit Dsig.Crypto.RingSwitchSubfield
open Dsig.ConcreteSecurity.BinPcsPlan (Row Target shippedRows everydayChainRows everydayOffchainRows
  everydayHidingChainRows everydayHidingOffchainRows commonChainRows commonOffchainRows commonHidingChainRows
  commonHidingOffchainRows)
open Dsig.Piop.Twist (tuples)
open Dsig.ConcreteSecurity (Frac words)
open Dsig.Emit.Duplex (Permutation)

abbrev E := BinExt320
abbrev Bytes := List UInt8

/-! ## Bytes -/

/-- `x.to_le_bytes()` of a `u64`. -/
def le64 (n : Nat) : Bytes := (List.range 8).map fun i => ((n >>> (8 * i)) % 256).toUInt8

/-- A little-endian natural number. -/
def leNat (bs : Bytes) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

def lbl (s : String) : Bytes := s.toUTF8.toList

def gfBytes (a : GF2_64) : Bytes := le64 a.val

/-- `BinExt::to_bytes`: the five limbs, `c₀` first, each little-endian. -/
def extBytes (a : E) : Bytes := a.1.flatMap gfBytes

def extsBytes (as : List E) : Bytes := as.flatMap extBytes

def gfOf (bs : Bytes) : GF2_64 := GF2_64.ofNat (leNat bs)

/-- `BinExt::from_bytes` of `40` bytes. -/
def extOf (bs : Bytes) : E :=
  BinExt320.ofWords (leNat (bs.take 8)) (leNat ((bs.drop 8).take 8)) (leNat ((bs.drop 16).take 8))
    (leNat ((bs.drop 24).take 8)) (leNat ((bs.drop 32).take 8))

/-- `xs` in consecutive pieces of `n` (the last one shorter if `n` does not divide the length). -/
def chunks {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  go xs.length xs
where
  go : Nat → List α → List (List α)
    | 0, _ => []
    | _, [] => []
    | fuel + 1, xs => xs.take n :: go fuel (xs.drop n)

/-- `v.sort_unstable(); v.dedup()` on a sorted list: drop repeats. -/
def dedupSorted : List Nat → List Nat
  | a :: tl@(b :: _) => if a == b then dedupSorted tl else a :: dedupSorted tl
  | xs => xs

/-! ## The digest width (`DigestWidth`) -/

/-- The Merkle digest widths in bytes: `DigestWidth::{W32, W40, W48}`. -/
def digestWidths : List Nat := [32, 40, 48]

theorem le_48_of_mem_digestWidths {db : Nat} (h : db ∈ digestWidths) : db ≤ 48 := by
  simp only [digestWidths, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem dvd_8_of_mem_digestWidths {db : Nat} (h : db ∈ digestWidths) : 8 ∣ db := by
  simp only [digestWidths, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- Every target's width is one of the three. -/
theorem digestBytes_mem_digestWidths (t : Target) : t.digestBytes ∈ digestWidths := by
  cases t <;> decide

/-- `DigestWidth::code`, its word in a parameter descriptor: `0` at `48` bytes, `1` at `32`, `2` at
`40`. -/
def widthCode (db : Nat) : Nat := if db = 32 then 1 else if db = 40 then 2 else 0

/-- The width a descriptor's code names. -/
def widthOfCode : Nat → Option Nat
  | 0 => some 48
  | 1 => some 32
  | 2 => some 40
  | _ => none

theorem widthOfCode_widthCode {db : Nat} (h : db ∈ digestWidths) : widthOfCode (widthCode db) = some db := by
  simp only [digestWidths, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- At `48` bytes the descriptor's encoding word is `0`, as before the width was a parameter. -/
example : 4 * widthCode 48 = 0 := rfl

/-- The Merkle hash suite (`BinMerkleHash`): TurboSHAKE256 or Keccak-256 trees, at a digest width in
bytes. -/
inductive MerkleSuite
  | turboShake (db : Nat)
  | keccak (db : Nat)
  deriving DecidableEq, Repr

/-- The suite's digest width in bytes. -/
def MerkleSuite.db : MerkleSuite → Nat
  | .turboShake db => db
  | .keccak db => db

/-- `uses_keccak_merkle` as a descriptor bit. -/
def MerkleSuite.keccakBit : MerkleSuite → Nat
  | .turboShake _ => 0
  | .keccak _ => 1

/-! ## The transcript (`BinTranscript`: the word duplex or the Keccak-256 hash chain) -/

/-- The transcript's engine (`BinTranscript`'s `Engine`): the word duplex over the permutation
(`dsig_field::Duplex`, `Keccak-p[1600, 12]` at capacity 512, 16 message words a call), for proofs
verified off chain or inside a proof; or the native Keccak-256 hash chain
(`Dsig.Emit.KeccakChain`, `BinTranscript::new_evm`), for proofs a chain verifies with its
`KECCAK256`. Both run the same word schedule: every absorb, draw and alignment of the verifier
below is one of the three operations, by case. -/
inductive Transcript where
  | duplex (d : Dsig.Emit.Duplex.Duplex)
  | chain (c : Dsig.Emit.KeccakChain.Chain)

/-- Which engine a suite's transcript runs. -/
inductive TranscriptKind where
  | duplex
  | chain
  deriving DecidableEq, Repr

namespace Transcript

/-- `"dsig/w1\0"` read as a little-endian `u64` (`BinTranscript::FORMAT_WORD`). -/
def formatWord : Nat := leNat (lbl "dsig/w1" ++ [0])

/-- `BinTranscript::absorb_word`. -/
def absorbWord [Permutation] : Transcript → Nat → Transcript
  | .duplex d, w => .duplex (Dsig.Emit.Duplex.absorb d (UInt64.ofNat w))
  | .chain c, w => .chain (Dsig.Emit.KeccakChain.absorb c (UInt64.ofNat w))

/-- `BinTranscript::absorb_words`. -/
def absorbWords [Permutation] (t : Transcript) (ws : List Nat) : Transcript :=
  ws.foldl absorbWord t

/-- `Duplex::absorb_bytes`: one length word, then the bytes zero-padded to little-endian words. -/
def absorbBytes [Permutation] (t : Transcript) (bs : Bytes) : Transcript :=
  (t.absorbWord bs.length).absorbWords ((chunks 8 bs).map leNat)

/-- `Duplex::align`: permute pending words if absorbing and non-empty, drop unread output;
`Chain::align`: close when anything is pending or drawn. -/
def align [Permutation] : Transcript → Transcript
  | .duplex d =>
    let d := if !d.squeezing && !d.pending.isEmpty then d.doCall d.pending else d
    .duplex { d with pending := [], squeezing := false, pos := 0 }
  | .chain c => .chain (Dsig.Emit.KeccakChain.align c)

/-- `BinTranscript::absorb_digest_at`: a digest of width `db` as its `db / 8` little-endian words. -/
def absorbDigest [Permutation] (t : Transcript) (db : Nat) (d : Bytes) : Transcript :=
  t.absorbWords ((List.range (db / 8)).map fun i => leNat ((d.drop (8 * i)).take 8))

/-- `BinTranscript::absorb_ext` for one element: five limb words, `c₀` first. -/
def absorbExt [Permutation] (t : Transcript) (a : E) : Transcript :=
  t.absorbWords (a.1.map (·.val))

/-- `BinTranscript::absorb_ext` for a slice of elements. -/
def absorbExts [Permutation] (t : Transcript) (as : List E) : Transcript :=
  as.foldl absorbExt t

/-- `BinTranscript::draw_word`, as the 64-bit word the engine reads. -/
def drawWord64 [Permutation] : Transcript → UInt64 × Transcript
  | .duplex d => ((Dsig.Emit.Duplex.draw d).1, .duplex (Dsig.Emit.Duplex.draw d).2)
  | .chain c => ((Dsig.Emit.KeccakChain.draw c).1, .chain (Dsig.Emit.KeccakChain.draw c).2)

/-- `BinTranscript::draw_word`. -/
def drawWord [Permutation] (t : Transcript) : Nat × Transcript :=
  (t.drawWord64.1.toNat, t.drawWord64.2)

/-- `BinTranscript::challenge_ext`: five drawn words, `c₀` first. -/
def challengeExt [Permutation] (t : Transcript) : E × Transcript :=
  let (a, t) := t.drawWord
  let (b, t) := t.drawWord
  let (c, t) := t.drawWord
  let (d, t) := t.drawWord
  let (e, t) := t.drawWord
  (BinExt320.ofWords a b c d e, t)

/-- `BinTranscript::challenge_index(bits)`: the low `bits` bits of one drawn word. -/
def challengeIndex [Permutation] (t : Transcript) (bits : Nat) : Nat × Transcript :=
  let (w, t) := t.drawWord
  (if bits = 0 then 0 else w % 2 ^ bits, t)

/-- `BinTranscript::new(context)` (the duplex) or `BinTranscript::new_evm(context)` (the chain):
the format word, then the context as a byte string. -/
def newOf [Permutation] (k : TranscriptKind) (context : Bytes) : Transcript :=
  let t : Transcript := match k with
    | .duplex => .duplex Dsig.Emit.Duplex.init
    | .chain => .chain Dsig.Emit.KeccakChain.init
  (t.absorbWord formatWord).absorbBytes context

/-- `BinTranscript::new(context)`: the duplex. -/
def new [Permutation] (context : Bytes) : Transcript := newOf .duplex context

/-- The duplex's state words (meaningful as a hand-over when aligned); the chain has none. -/
def duplexState? : Transcript → Option KeccakState
  | .duplex d => some d.st
  | .chain _ => none

end Transcript

/-- A proof's hash suite: the Merkle trees' hash and width, and the transcript's engine. A proof
a chain verifies takes `.keccak db` trees and the `.chain` transcript (every node and every
transcript block one `KECCAK256`); a proof verified off chain or inside a proof takes the
`TurboSHAKE256` trees and the `.duplex` transcript (`Keccak-p[1600, 12]`, half the rows in a
circuit and the fastest native hash). -/
structure Suite where
  merkle : MerkleSuite
  transcript : TranscriptKind
  deriving DecidableEq, Repr

/-- The transcript a suite's proofs run, for the application context `context`. -/
def Suite.newTranscript [Permutation] (s : Suite) (context : Bytes) : Transcript :=
  Transcript.newOf s.transcript context

/-- The chain-bound suite at 32-byte digests (`Everyday80` on a chain). -/
def Suite.evm32 : Suite := ⟨.keccak 32, .chain⟩

/-- The chain transcript of `Transcript.newOf` is `KeccakChain.new`: on `b"row"`, the frame
`BinTranscript::new_evm` writes (`evm_pair_frames_and_cursor`). -/
example : (match @Transcript.newOf Permutation.keccak .chain [0x72, 0x6f, 0x77] with
    | .chain c => c.frame | .duplex _ => []) = (Dsig.Emit.KeccakChain.new [0x72, 0x6f, 0x77]).frame := by
  decide +kernel

/-! ## The proof (`BinPcsProof`) and its decoding -/

structure OpeningAt (R : Type) where
  base : List GF2_64
  ext : List R
  sibs : List Bytes

abbrev Opening := OpeningAt E

instance : Inhabited Opening := ⟨⟨[], [], []⟩⟩

/-- Opening data over a challenge field. The byte parser below remains specialized to five words. -/
structure ProofAt (R : Type) where
  /-- Per claim, the 64 lane values. -/
  lanes : List (List R)
  /-- `(c0, c2)` per round. -/
  sumcheck : List (R × R)
  /-- `(e0, e1)` per fold round. -/
  terms : List (R × R)
  roots : List Bytes
  final : List R
  openings : List (OpeningAt R)
  nonce : Nat
  canopies : List (List Bytes)

abbrev Proof := ProofAt E

/-- A parser over the unread bytes. -/
abbrev Dec (α : Type) := Bytes → Option (α × Bytes)

namespace Dec

def take (n : Nat) : Dec Bytes := fun s =>
  let t := s.take n
  if t.length = n then some (t, s.drop n) else none

def bnd {α β : Type} (p : Dec α) (f : α → Dec β) : Dec β := fun s =>
  match p s with
  | some (a, s) => f a s
  | none => none

def ret {α : Type} (a : α) : Dec α := fun s => some (a, s)

def fmap {α β : Type} (f : α → β) (p : Dec α) : Dec β := bnd p fun a => ret (f a)

def word : Dec Nat := fmap leNat (take 8)

/-- A `u64` length that fits its protocol limit and the bytes left (`Reader::count_within`). -/
def count (limit item : Nat) : Dec Nat := fun s =>
  match take 8 s with
  | some (b, s) =>
    let n := leNat b
    if n ≤ limit ∧ n ≤ s.length / max item 1 then some (n, s) else none
  | none => none

def many {α : Type} (p : Dec α) : Nat → Dec (List α)
  | 0 => ret []
  | n + 1 => bnd p fun a => fmap (a :: ·) (many p n)

def ext : Dec E := fmap extOf (take 40)

def gf : Dec GF2_64 := fmap gfOf (take 8)

def pair : Dec (E × E) := bnd ext fun a => fmap (a, ·) ext

def vec {α : Type} (limit item : Nat) (p : Dec α) : Dec (List α) := bnd (count limit item) (many p)

/-- A stage's opening, its siblings `db` bytes each. -/
def opening (db : Nat) : Dec Opening :=
  bnd (vec (2 ^ 20) 8 gf) fun base =>
  bnd (vec (2 ^ 20) 40 ext) fun ext =>
  fmap (⟨base, ext, ·⟩) (vec (2 ^ 20) db (take db))

/-- A canopy of `db`-byte digests. -/
def canopy (db : Nat) : Dec (List Bytes) :=
  bnd (count (2 ^ 20) db) fun n =>
  if n = 0 then fun _ => none else many (take db) n

end Dec

/-- `BinPcsProof::from_bytes(bytes, db)`: every digest `db` bytes. -/
def decodeProof (db : Nat) (bytes : Bytes) : Option Proof :=
  let body : Dec Proof :=
    Dec.bnd (Dec.vec 1024 (64 * 40) (Dec.many Dec.ext 64)) fun lanes =>
    Dec.bnd (Dec.vec 64 80 Dec.pair) fun sumcheck =>
    Dec.bnd (Dec.vec 64 80 Dec.pair) fun terms =>
    Dec.bnd (Dec.vec 64 db (Dec.take db)) fun roots =>
    Dec.bnd (Dec.vec 4097 40 Dec.ext) fun final =>
    Dec.bnd (Dec.vec 64 24 (Dec.opening db)) fun openings =>
    Dec.bnd Dec.word fun nonce =>
    Dec.fmap (⟨lanes, sumcheck, terms, roots, final, openings, nonce, ·⟩) (Dec.vec 64 (8 + db) (Dec.canopy db))
  match body bytes with
  | some (pf, []) => some pf
  | _ => none

/-! ## The parameters: a plan-table row -/

def tag : Target → Nat
  | .classical128 => 0
  | .qrom128 => 1
  | .qrom148 => 3
  | .common128 => 4
  | .everyday80 => 5

def wordVars (r : Row) : Nat := r.shape.wordVars
def totalFolds (r : Row) : Nat := r.shape.totalFolds
def d0 (r : Row) : Nat := r.shape.d0

/-- `"binpcs/4"` read as a little-endian `u64` (`pcs::DESCRIPTOR_VERSION`). -/
def descriptorVersion : Nat := leNat (lbl "binpcs/4")

/-- `BinPcsParams::descriptor_words` at a plan-table row and Merkle suite (merged encoding `0`, `2` for
Keccak trees, the width's code times `4`, coset offset `2^d0`). -/
def descriptorWords (ms : MerkleSuite) (r : Row) : List Nat :=
  [descriptorVersion, r.bitVars, r.logInvRate, r.queries, tag r.target, r.powBits, r.finalVars,
    2 * ms.keccakBit + 4 * widthCode ms.db, 2 ^ d0 r, r.folds.length] ++ r.folds

/-- `descriptor_words` serialized as little-endian 64-bit words. -/
def descriptor (ms : MerkleSuite) (r : Row) : Bytes :=
  (descriptorWords ms r).flatMap le64

/-- Every row a descriptor may name: the shipped table, then the destination tiers' tables
(`Everyday80`'s and `common128`'s chain and off-chain rows, transparent and hiding), which hold two
rows a size. -/
def descriptorRows : List Row :=
  shippedRows ++ everydayChainRows ++ everydayOffchainRows ++
    everydayHidingChainRows ++ everydayHidingOffchainRows ++
    commonChainRows ++ commonOffchainRows ++ commonHidingChainRows ++
    commonHidingOffchainRows

/-- The row a descriptor names: among the rows of its size and target (`descriptorRows`), the one
whose descriptor agrees with it in every word but the suite's, else the first of its size and target
(whose descriptor `verifyDescriptor` then refuses as `shape`). -/
def rowOf (desc : Bytes) : Option Row :=
  if desc.length % 8 != 0 || desc.length < 80 then none else
  let bitVars := leNat ((desc.drop 8).take 8)
  let t := leNat ((desc.drop 32).take 8)
  let cands := descriptorRows.filter fun r => r.bitVars == bitVars && tag r.target == t
  let fields := fun (d : Bytes) => d.take 56 ++ d.drop 64
  (cands.find? fun r => fields (descriptor (.turboShake 48) r) == fields desc) <|> cands.head?

/-- The Merkle suite a descriptor names in its encoding word: bit `1` Keccak, the width's code
above it. -/
def suiteOf (desc : Bytes) : Option MerkleSuite :=
  let w := leNat ((desc.drop 56).take 8)
  (widthOfCode (w / 4)).map fun db => if (w / 2) % 2 = 1 then .keccak db else .turboShake db

/-! ## Binary-field helpers -/

def limb (a : E) (i : Nat) : GF2_64 := a.1.getD i zero

/-- `BinExt::mul_gf64`: every limb times a `GF2_64` scalar. -/
def mulG (a : E) (s : GF2_64) : E := ⟨a.1.map (fun c => mul c s), by rw [List.length_map]; exact a.2⟩

/-- `BinExt::mul_y`: times `Y`, `Y^5 = Y^2 + 1`. -/
def mulY (a : E) : E :=
  ⟨[limb a 4, limb a 0, add (limb a 1) (limb a 4), limb a 2, limb a 3], rfl⟩

def esum (xs : List E) : E := xs.foldl add zero

def powList : Nat → E → E → List E
  | 0, _, _ => []
  | n + 1, cur, a => cur :: powList n (mul cur a) a

/-- `powers_alpha`: `alpha^k`, `k < 320`. -/
def powersAlpha (α : E) : Array E := (powList 320 one α).toArray

/-! ## The ring-switching weight (`RingFrobCoeffs`) -/

def traceGo : Nat → GF2_64 → GF2_64 → GF2_64
  | 0, _, acc => acc
  | n + 1, cur, acc => traceGo n (mul cur cur) (add acc cur)

/-- The absolute trace `sum_{i < 64} a^(2^i)`, `0` or `1`. -/
def trace (a : GF2_64) : GF2_64 := traceGo 64 a zero

def xPow (j : Nat) : GF2_64 := GF2_64.ofNat (2 ^ j)

/-- Row `j` of the trace Gram matrix, bit `k` = `Tr(X^j X^k)`. -/
def gramRow (j : Nat) : Nat :=
  (List.range 64).foldl (fun acc k => if trace (mul (xPow j) (xPow k)) == one then acc ||| 2 ^ k else acc) 0

/-- One Gauss–Jordan column over `GF(2)` rows (bitmasks), on the matrix and its running inverse. -/
def gaussCol (st : List Nat × List Nat) (col : Nat) : List Nat × List Nat :=
  let (mat, inv) := st
  match (List.range' col (64 - col)).find? fun r => (mat.getD r 0).testBit col with
  | none => (mat, inv)
  | some piv =>
    let sw := fun (l : List Nat) => (List.range 64).map fun r =>
      if r = col then l.getD piv 0 else if r = piv then l.getD col 0 else l.getD r 0
    let mat := sw mat
    let inv := sw inv
    let prow := mat.getD col 0
    let pinv := inv.getD col 0
    ((List.range 64).map fun r =>
        let m := mat.getD r 0
        if r ≠ col ∧ m.testBit col then m ^^^ prow else m,
      (List.range 64).map fun r =>
        let v := inv.getD r 0
        if r ≠ col ∧ (mat.getD r 0).testBit col then v ^^^ pinv else v)

/-- `gf64::dual_basis`: the trace-dual basis of `{1, X, …, X^63}` as the Rust computes it, the
rows of the inverse Gram matrix by Gauss–Jordan elimination. Not compiled: a compiled closed term
is evaluated when its module is initialized, and only the kernel evaluates this one. -/
noncomputable def dualBasisGJ : List GF2_64 :=
  let st := (List.range 64).foldl gaussCol ((List.range 64).map gramRow, (List.range 64).map (2 ^ ·))
  st.2.map GF2_64.ofNat

/-- The trace-dual basis of `{1, X, …, X^63}` as words: `dualBasisGJ`'s value
(`BinPcsVerifyEval.dualBasisGJ_eq`), whose defining property `Tr(d_j X^i) = δ_ij` is
`BinPcsVerifyEval.trace_dual_xPow`. -/
def dualLit : List Nat :=
  [0x2aaaaaaaaaaaaaa9, 0xbffffffffffffff0, 0x5ffffffffffffff8, 0x555555555555555, 0xa80000000000000e,
   0x5400000000000007, 0xaa0000000000000e, 0x5500000000000007, 0xaa8000000000000e, 0x5540000000000007,
   0xaaa000000000000e, 0x5550000000000007, 0xaaa800000000000e, 0x5554000000000007, 0xaaaa00000000000e,
   0x5555000000000007, 0xaaaa80000000000e, 0x5555400000000007, 0xaaaaa0000000000e, 0x5555500000000007,
   0xaaaaa8000000000e, 0x5555540000000007, 0xaaaaaa000000000e, 0x5555550000000007, 0xaaaaaa800000000e,
   0x5555554000000007, 0xaaaaaaa00000000e, 0x5555555000000007, 0xaaaaaaa80000000e, 0x5555555400000007,
   0xaaaaaaaa0000000e, 0x5555555500000007, 0xaaaaaaaa8000000e, 0x5555555540000007, 0xaaaaaaaaa000000e,
   0x5555555550000007, 0xaaaaaaaaa800000e, 0x5555555554000007, 0xaaaaaaaaaa00000e, 0x5555555555000007,
   0xaaaaaaaaaa80000e, 0x5555555555400007, 0xaaaaaaaaaaa0000e, 0x5555555555500007, 0xaaaaaaaaaaa8000e,
   0x5555555555540007, 0xaaaaaaaaaaaa000e, 0x5555555555550007, 0xaaaaaaaaaaaa800e, 0x5555555555554007,
   0xaaaaaaaaaaaaa00e, 0x5555555555555007, 0xaaaaaaaaaaaaa80e, 0x5555555555555407, 0xaaaaaaaaaaaaaa0e,
   0x5555555555555507, 0xaaaaaaaaaaaaaa8e, 0x5555555555555547, 0xaaaaaaaaaaaaaaae, 0x5555555555555557,
   0xaaaaaaaaaaaaaaa6, 0x5555555555555553, 0xaaaaaaaaaaaaaaa4, 0x5555555555555552]

/-- The trace-dual basis the verifier uses: `dualLit`, so that a binary importing this module does
not run the `64 × 64` Gauss–Jordan elimination over `4,096` traces when it starts (`dualBasisGJ`,
equal to it by `BinPcsVerifyEval.dualBasisGJ_eq`). -/
def dualBasis : List GF2_64 := dualLit.map GF2_64.ofNat

def sqIterG : Nat → GF2_64 → GF2_64
  | 0, a => a
  | n + 1, a => sqIterG n (mul a a)

/-- `dual_y_frob[0]`, the trace-dual basis of `{1, Y, …, Y^4}` in `F_2[Y]/(Y^5 + Y^2 + 1)`. -/
def dualY0 : List Nat := [0b10111, 0b11001, 0b01001, 0b10110, 0b01011]

/-- Squaring in `F_2[Y]/(Y^5 + Y^2 + 1)` on 5-bit masks. -/
def sqF32 (m : Nat) : Nat :=
  ((List.range 5).zip [0b00001, 0b00100, 0b10000, 0b01010, 0b01101]).foldl
    (fun acc (b, v) => if m.testBit b then acc ^^^ v else acc) 0

def dualYFrob (b : Nat) : List Nat := (List.range b).foldl (fun row _ => row.map sqF32) dualY0

def iterList {α : Type} (f : α → α) : Nat → α → List α
  | 0, _ => []
  | n + 1, a => a :: iterList f n (f a)

/-- `RingFrobCoeffs::new`: `coeffs[i] = t_tab[i % 5] s_tab[i % 64]`. -/
def frobCoeffs (pows : Array E) : Array E :=
  let dual := dualBasis
  let sTab := (List.range 64).map fun a =>
    esum ((List.range 64).map fun u => mulG (pows.getD u zero) (sqIterG a (dual.getD u zero)))
  let a64y := (List.range 5).map fun v => iterList mulY 5 (pows.getD (64 * v) zero)
  let tTab := (List.range 5).map fun b =>
    let masks := dualYFrob b
    esum ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
      if (masks.getD v 0).testBit d then some ((a64y.getD v []).getD d zero) else none)
  (List.range 320).toArray.map fun i => mul (tTab.getD (i % 5) zero) (sTab.getD (i % 64) zero)

def frobProds (onePlusR : List E) : Nat → E → List E → List E
  | 0, _, _ => []
  | n + 1, w, z =>
    ((onePlusR.zip z).foldl (fun p (o, zc) => mul p (add o zc)) w) ::
      frobProds onePlusR n (mul w w) (z.map fun x => mul x x)

/-- `RingFrobCoeffs::eval(r', z_hi, weight)`:
`sum_i c_i weight^(2^i) prod_t (1 + r'_t + z_t^(2^i))`. -/
def frobEval (coeffs : Array E) (rp zHi : List E) (w : E) : E :=
  if w = zero then zero else
  let prods := frobProds (rp.map (add one ·)) 320 w zHi
  esum ((List.range 320).zip prods |>.map fun (i, p) => mul (coeffs.getD i zero) p)

/-! ## The final polynomial (`hypercube_monomial_transform`, `mle_eval`) -/

def butterfly (half : Nat) (v : List E) : List E :=
  (chunks (2 * half) v).flatMap fun blk => blk.take half ++ List.zipWith add (blk.drop half) (blk.take half)

def hcLayers : Nat → Nat → List E → List E
  | 0, _, v => v
  | n + 1, half, v => hcLayers n (2 * half) (butterfly half v)

/-- `hypercube_monomial_transform` on `2^k` values. -/
def hcTransform (v : List E) : List E := hcLayers v.length.log2 1 v

def pairsOf : List E → List (E × E)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

/-- `mle_eval`: fold variable `0` first, `v'[j] = v[2j] + r (v[2j+1] - v[2j])`. -/
def mleEval (v : List E) : List E → E
  | [] => v.headD zero
  | r :: rs => mleEval ((pairsOf v).map fun (a, b) => add a (mul r (sub b a))) rs

/-! ## The additive code (`Subspaces`, `final_codeword`, `fold_pair`) -/

/-- Per step of `Subspaces::on_coset`: `(offsets[step], twiddle_basis[step])`. -/
abbrev Subspaces := Array (GF2_64 × List GF2_64)

def twBasesGo : Nat → List GF2_64 → GF2_64 → List (GF2_64 × List GF2_64)
  | 0, _, _ => []
  | n + 1, basis, shift =>
    let g := GF2_64.inv (basis.headD zero)
    let tw := basis.tail.map fun b => mul b g
    let o := mul shift g
    (o, tw) :: twBasesGo n (tw.map fun w => add (mul w w) w) (add (mul o o) o)

/-- `Subspaces::on_coset(d, steps, offset)`: the step offsets and normalized twiddle bases. -/
def twBasesOnCoset (d steps : Nat) (offset : GF2_64) : Subspaces :=
  (twBasesGo steps ((List.range d).map xPow) offset).toArray

/-- `Subspaces::coset(d, steps)`: the canonical coset `X^d + span(1, X, …, X^(d - 1))`. -/
def twBases (d steps : Nat) : Subspaces :=
  twBasesOnCoset d steps (xPow d)

/-- `Subspaces::twiddle(step, j)`: the step's offset plus the basis elements at the set bits of `j`. -/
def twiddle (tws : Subspaces) (step j : Nat) : GF2_64 :=
  let (o, tw) := tws.getD step (zero, [])
  (tw.zipIdx).foldl (fun acc (t, i) => if j.testBit i then add acc t else acc) o

/-- `Subspaces::point(step, idx)`. -/
def point (tws : Subspaces) (step idx : Nat) : GF2_64 :=
  add (GF2_64.ofNat (idx % 2)) (twiddle tws step (idx / 2))

def bitRev (x bits : Nat) : Nat :=
  (List.range bits).foldl (fun acc i => if x.testBit i then acc ||| 2 ^ (bits - 1 - i) else acc) 0

def fcLayer (tws : Subspaces) (step half : Nat) (cur : Array E) : Array E :=
  (List.range cur.size).toArray.map fun i =>
    let base := i / (2 * half) * (2 * half)
    let p := i % (2 * half)
    let j := p / 2
    let o := cur.getD (base + half + j) zero
    let lo := add (cur.getD (base + j) zero) (mulG o (twiddle tws step j))
    if p % 2 = 0 then lo else add lo o

/-- `final_codeword`: the final polynomial (`2^finalVars` low coefficients and the high one) on
the step-`totalFolds` coset domain of `2^(finalVars + logInvRate)` points. -/
def finalCodeword (r : Row) (tws : Subspaces) (fc : List E) : Array E :=
  let vars := r.finalVars + 1
  let dF := r.finalVars + r.logInvRate
  let rep := 2 ^ (dF - vars)
  let fcA := fc.toArray
  let cur := (List.range (2 ^ dF)).toArray.map fun i => fcA.getD (bitRev (i / rep) vars) zero
  (List.range vars).reverse.foldl
    (fun cur s => fcLayer tws (totalFolds r + s) (2 ^ (dF - s - 1)) cur) cur

/-- `fold_pair`: `lo + (x + alpha + beta y)(lo + hi)`. -/
def foldPair (lo hi : E) (x y : GF2_64) (a b : E) : E :=
  add lo (mul (add (add (ofLimb0 x) a) (mulG b y)) (add lo hi))

def foldFiberGo (tws : Subspaces) (fc : Array (E × E)) (q k step : Nat) :
    Nat → Nat → Array E → Array E
  | 0, _, cur => cur
  | n + 1, loc, cur =>
    let (a, b) := fc.getD (step + loc) (zero, zero)
    let baseJ := q <<< (k - 1 - loc)
    foldFiberGo tws fc q k step n (loc + 1) ((List.range (cur.size / 2)).toArray.map fun u =>
      foldPair (cur.getD (2 * u) zero) (cur.getD (2 * u + 1) zero)
        (twiddle tws (step + loc) (baseJ + u)) (point tws (step + loc + 1) (baseJ + u)) a b)

/-- `fold_fiber`: a fiber of `2^k` symbols at fiber index `q` folded by the stage's challenges. -/
def foldFiber (tws : Subspaces) (fc : Array (E × E)) (q k step : Nat) (fiber : List E) : E :=
  (foldFiberGo tws fc q k step k 0 fiber.toArray).getD 0 zero

/-! ## Addressed Merkle multi-openings in a hash suite (`BinMerkleHash`, `bin_root_from_opening`) -/

/-- `bin_leaf_addr(tree, index) = (tree << 56) | index` as little-endian bytes. -/
def leafAddr (tree idx : Nat) : Bytes := le64 (((tree % 256) <<< 56) ||| idx)

/-- `x.to_be_bytes()` of a `u64`. -/
def be64 (n : Nat) : Bytes := (le64 n).reverse

/-- The Keccak suite's `26`-byte header (`keccak_header`): the domain byte, the tree, level and index
as big-endian `u64`s, and the branch byte. -/
def keccakHeader (domain : UInt8) (tree lvl idx : Nat) (branch : UInt8) : Bytes :=
  [domain] ++ be64 tree ++ be64 lvl ++ be64 idx ++ [branch]

/-- `keccak_digest`: Keccak-256 (`Permutation.hash`) of `header | body` at branch `0`, and above `32` bytes the first
`db - 32` bytes of the same at branch `1` after it. -/
def keccakDigest [Permutation] (db : Nat) (domain : UInt8) (tree lvl idx : Nat) (body : Bytes) : Bytes :=
  let first := Permutation.hash (keccakHeader domain tree lvl idx 0 ++ body)
  if db ≤ 32 then first.take db
  else first ++ (Permutation.hash (keccakHeader domain tree lvl idx 1 ++ body)).take (db - 32)

/-- `BinMerkleHash::hash_leaf(tree, index, payload)`. TurboSHAKE: `TurboSHAKE256(payload | leaf
address, 0x1A)` squeezed to `db` bytes (`bin_hash_leaf`); Keccak: `keccakDigest` of the payload under
the header `(0x1A, tree, 0, index)`. -/
def hashLeaf [Permutation] : MerkleSuite → Nat → Nat → Bytes → Bytes
  | .turboShake db, tree, idx, payload => Permutation.sponge (payload ++ leafAddr tree idx) 0x1A db
  | .keccak db, tree, idx, payload => keccakDigest db 0x1A tree 0 idx payload

/-- `hash_field_leaf` of `GF2_64` words: their little-endian bytes as the payload. -/
def hashLeafGf [Permutation] (ms : MerkleSuite) (tree idx : Nat) (vals : List GF2_64) : Bytes :=
  hashLeaf ms tree idx (vals.flatMap gfBytes)

/-- `hash_field_leaf` of extension symbols: their limbs' little-endian bytes as the payload. -/
def hashLeafExt [Permutation] (ms : MerkleSuite) (tree idx : Nat) (vals : List E) : Bytes :=
  hashLeaf ms tree idx (extsBytes vals)

/-- `BinMerkleHash::hash_node`. TurboSHAKE: `TurboSHAKE256(l | r | tree | level | index, 0x1B)`
squeezed to `db` bytes (`bin_hash_node`; with `db`-byte children the input is `2 db + 24` bytes);
Keccak: `keccakDigest` of `l | r` under the header `(0x1B, tree, level, index)` (one `keccak256` at
`32` bytes). -/
def hashNode [Permutation] : MerkleSuite → Nat → Nat → Nat → Bytes → Bytes → Bytes
  | .turboShake db, tree, lvl, idx, l, r => Permutation.sponge (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B db
  | .keccak db, tree, lvl, idx, l, r => keccakDigest db 0x1B tree lvl idx (l ++ r)

/-- The TurboSHAKE suite's leaf, as the sponge it is. -/
theorem hashLeafGf_turboShake [Permutation] (db tree idx : Nat) (vals : List GF2_64) :
    hashLeafGf (.turboShake db) tree idx vals =
      Permutation.sponge (vals.flatMap gfBytes ++ leafAddr tree idx) 0x1A db := rfl

theorem hashLeafExt_turboShake [Permutation] (db tree idx : Nat) (vals : List E) :
    hashLeafExt (.turboShake db) tree idx vals =
      Permutation.sponge (extsBytes vals ++ leafAddr tree idx) 0x1A db := rfl

/-- The TurboSHAKE suite's node, as the sponge it is. -/
theorem hashNode_turboShake [Permutation] (db tree lvl idx : Nat) (l r : Bytes) :
    hashNode (.turboShake db) tree lvl idx l r =
      Permutation.sponge (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B db := rfl

/-- The Keccak suite's node is the Rust test `keccak_node_is_one_call_at_32_bytes`'s: at `32` bytes
one `keccak256` of the header `(0x1B, 7, 3, 11, 0)` and the children, at `40` bytes that and the
first `8` bytes of the branch-`1` call (values from `cast keccak`). -/
example : hashNode (.keccak 32) 7 3 11 (List.replicate 32 0x09) (List.replicate 32 0x43) =
    [0x83, 0x4a, 0x6e, 0x08, 0xb8, 0x38, 0x29, 0x83, 0x64, 0x82, 0x45, 0x79, 0x33, 0x53, 0x71, 0x99, 0x9d, 0xaf, 0x4c, 0x73, 0x4b, 0x7e, 0x15, 0xd5, 0x92, 0x17, 0x5e, 0x94, 0x20, 0xa7, 0x18, 0x3f] := by
  decide +kernel

example : hashNode (.keccak 40) 7 3 11 (List.replicate 40 0x09) (List.replicate 40 0x43) =
    [0x97, 0x2a, 0x73, 0xfc, 0xbb, 0x09, 0x67, 0xef, 0x48, 0x66, 0xc7, 0x78, 0x1f, 0x28, 0x76, 0x24, 0xb1, 0xae, 0x6f, 0x97, 0x16, 0x2b, 0xfe, 0x51, 0xfa, 0x8f, 0x4d, 0x81, 0xa4, 0x8f, 0x68, 0xc9, 0xc3, 0x87, 0xa9, 0x37, 0xec, 0x23, 0x97, 0xcc] := by
  decide +kernel

/-- A lone node at heap index `n` climbs to level `lvl` (`half = 2 ^ (h - lvl)`) with the next sibling. -/
def climbOne [Permutation] (ms : MerkleSuite) (tree lvl half n : Nat) (d : Bytes) : List Bytes → Option ((Nat × Bytes) × List Bytes)
  | [] => none
  | s :: ss =>
    let p := n / 2
    some ((p, if n % 2 == 0 then hashNode ms tree lvl (p - half) d s else hashNode ms tree lvl (p - half) s d), ss)

/-- One level `lvl` (`half = 2 ^ (h - lvl)`) of the climb: a node with its partner, or with the next sibling. -/
def climb [Permutation] (ms : MerkleSuite) (tree lvl half : Nat) : List (Nat × Bytes) → List Bytes → Option (List (Nat × Bytes) × List Bytes)
  | [], sibs => some ([], sibs)
  | [(n, d)], sibs => (climbOne ms tree lvl half n d sibs).map fun (x, s) => ([x], s)
  | (n, d) :: tl@((m, e) :: rest), sibs =>
    if m == n ^^^ 1 then
      let p := n / 2
      (climb ms tree lvl half rest sibs).map fun (l, s) => ((p, hashNode ms tree lvl (p - half) d e) :: l, s)
    else match climbOne ms tree lvl half n d sibs with
      | some (x, s) => (climb ms tree lvl half tl s).map fun (l, s) => (x :: l, s)
      | none => none

def climbAll [Permutation] (ms : MerkleSuite) (tree : Nat) : Nat → Nat → List (Nat × Bytes) → List Bytes → Option (List (Nat × Bytes) × List Bytes)
  | 0, _, level, sibs => some (level, sibs)
  | rem + 1, lvl, level, sibs => match climb ms tree lvl (2 ^ rem) level sibs with
    | some (level, sibs) => climbAll ms tree rem (lvl + 1) level sibs
    | none => none

def increasing : List Nat → Bool
  | a :: tl@(b :: _) => a < b && increasing tl
  | _ => true

/-- `bin_root_from_opening(tree, height, leaves, siblings)` at digest width `ms`. -/
def rootFromOpening [Permutation] (ms : MerkleSuite) (tree h : Nat) (leaves : List (Nat × Bytes)) (sibs : List Bytes) : Option Bytes :=
  if leaves.isEmpty || !increasing (leaves.map (·.1)) then none
  else if h = 0 then
    if leaves.length = 1 ∧ (leaves.headD (0, [])).1 = 0 ∧ sibs.isEmpty then some (leaves.headD (0, [])).2
    else none
  else if 64 ≤ h ∨ ((leaves.getLast?.map (·.1)).getD 0) >>> h ≠ 0 then none
  else match climbAll ms tree h 1 (leaves.map fun (i, d) => (2 ^ h + i, d)) sibs with
    | some (level, []) => some (level.headD (0, [])).2
    | _ => none

/-! ## Refusals -/

/-- `BinPcsError`, and `decode` for bytes `BinPcsProof::from_bytes` refuses. -/
inductive Err
  | decode
  | size
  | claims
  | ringSwitch
  | sumcheck
  | pow
  | merkle (tree : Nat)
  | finalPoly
  | shape
  deriving DecidableEq, Repr

def Err.render : Err → String
  | .decode => "decode"
  | .size => "size"
  | .claims => "claims"
  | .ringSwitch => "ringswitch"
  | .sumcheck => "sumcheck"
  | .pow => "pow"
  | .merkle t => s!"merkle:{t}"
  | .finalPoly => "finalpoly"
  | .shape => "shape"

/-! ## The query phase (`OpenedFibers::rebuild`, the Merkle checks, the final codeword) -/

/-- An opened fiber of a later stage with the symbols folded from the stage before put back
(`for_each_inner_symbol`): at an elided position the fold, else the next sent symbol. -/
def fill : List Nat → List (Nat × E) → List E → List E
  | [], _, _ => []
  | p :: ps, known, sent =>
    let known := known.dropWhile (·.1 < p)
    match known with
    | (q, f) :: _ => if q == p then f :: fill ps known sent else sent.headD zero :: fill ps known sent.tail
    | [] => sent.headD zero :: fill ps [] sent.tail

/-- The stages after `0`: per stage its queried fibers and their symbols, then the last stage's
queries and folds. -/
def rebuildGo (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) :
    List Nat → Nat → Nat → List Nat → List E → Except Err (List (List Nat × List E) × List Nat × List E)
  | [], _, _, prev, folds => .ok ([], prev, folds)
  | k :: ks, s, step, prev, folds =>
    let nextQ := dedupSorted (prev.map (· >>> k))
    let op := pf.openings.getD s default
    if !op.base.isEmpty || op.ext.length != nextQ.length * 2 ^ k - prev.length then .error .shape else
    let fibers := fill (nextQ.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)) (prev.zip folds) op.ext
    let folds' := (nextQ.zip (chunks (2 ^ k) fibers)).map fun (q, f) => foldFiber tws fc q k step f
    match rebuildGo tws fc pf ks (s + 1) (step + k) nextQ folds' with
    | .error e => .error e
    | .ok (st, lq, lf) => .ok ((nextQ, fibers) :: st, lq, lf)

/-- The Merkle check of the stages after `0`, tree `s` at height `h - k`. -/
def merkleGo [Permutation] (ms : MerkleSuite) (pf : Proof) : List Nat → Nat → Nat → List (List Nat × List E) → Except Err Unit
  | k :: ks, s, d, (qs, fibers) :: rest =>
    let leaves := (qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, hashLeafExt ms s q f)
    if rootFromOpening ms s (d - k) leaves (pf.openings.getD s default).sibs != some (pf.roots.getD (s - 1) [])
    then .error (.merkle s) else merkleGo ms pf ks (s + 1) (d - k) rest
  | _, _, _, _ => .ok ()

/-- The query phase on the fold challenges `rFold`, the final polynomial `fin` and the sampled
stage-`0` fiber indices `qIdx`: `OpenedFibers::rebuild`, every stage's Merkle opening, and the last
stage's folds on `final_codeword`, every digest `ms` bytes. -/
def queryPhase [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof) (rFold : List (E × E)) (fin : List E)
    (qIdx : List Nat) : Except Err Unit :=
  let tws := twBases (d0 r) (wordVars r + 1)
  let fcw := finalCodeword r tws fin
  let fc := rFold.toArray
  let qs := dedupSorted (qIdx.mergeSort (· ≤ ·))
  let f0 := r.folds.headD 0
  let op0 := pf.openings.headD default
  if pf.openings.length != r.folds.length || rFold.length != totalFolds r then .error .shape else
  if op0.base.length != qs.length * 2 ^ f0 || !op0.ext.isEmpty then .error .shape else
  let base := chunks (2 ^ f0) op0.base
  let folds0 := (qs.zip base).map fun (q, f) => foldFiber tws fc q f0 0 (f.map ofLimb0)
  match rebuildGo tws fc pf r.folds.tail 1 f0 qs folds0 with
  | .error e => .error e
  | .ok (stages, lastQ, lastFolds) =>
    let leaves0 := (qs.zip base).map fun (q, f) => (q, hashLeafGf ms 0 q f)
    if rootFromOpening ms 0 (d0 r - f0) leaves0 op0.sibs != some root then .error (.merkle 0)
    else match merkleGo ms pf r.folds.tail 1 (d0 r - f0) stages with
    | .error e => .error e
    | .ok () =>
      if (lastQ.zip lastFolds).all fun (pos, f) => fcw.getD pos zero == f then .ok () else .error .finalPoly

/-! ## The transcript's coins -/

/-- What the transcript draws: `eta`, `alpha`, a pair per round of the sum-check (a fold round's
`(alpha_j, beta_j)`, a tail round's `(r_j, 0)`), the grinding word and the sampled stage-`0` fiber
indices. -/
structure Coins where
  eta : E
  alpha : E
  rs : List (E × E)
  powWord : Nat
  qIdx : List Nat

/-- `bind_pcs_statement` (bare opening): descriptor words, claim count, each claim's point and
value, the words `extra` (a word claim's count, terms and value, `UniformZkByteVerify.WordClaim`;
none without one), then the commitment root as `ms / 8` words. -/
def bindStatementWith [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (extra : List Nat) (t : Transcript) : Transcript :=
  let t := (t.absorbWords (descriptorWords ms r)).absorbWord claims.length
  let t := claims.foldl (fun t cl => (t.absorbExts cl.1).absorbExt cl.2) t
  (t.absorbWords extra).absorbDigest ms.db root

/-- `bind_pcs_statement` without a word claim. -/
def bindStatement [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E)) (t : Transcript) : Transcript :=
  bindStatementWith ms r root claims [] t

/-- `bind_statement` for an opening inside a proof (`Binding::InProof`): align to a block boundary
and absorb nothing of the statement. -/
def bindBound [Permutation] (t : Transcript) : Transcript := t.align

def runRounds (f : Nat → Transcript → (E × E) × Transcript) : Nat → Nat → Transcript → List (E × E) × Transcript
  | _, 0, t => ([], t)
  | i, n + 1, t =>
    let (x, t) := f i t
    let (xs, t) := runRounds f (i + 1) n t
    (x :: xs, t)

/-- `fold_challenge`: round `i`'s `(c0, c2)` and `(e0, e1)`, then `(alpha, beta)`. -/
def foldRound [Permutation] (pf : Proof) (i : Nat) (t : Transcript) : (E × E) × Transcript :=
  let (c0, c2) := pf.sumcheck.getD i (zero, zero)
  let (e0, e1) := pf.terms.getD i (zero, zero)
  let t := (t.absorbExts [c0, c2]).absorbExts [e0, e1]
  let (a, t) := t.challengeExt
  let (b, t) := t.challengeExt
  ((a, b), t)

/-- `sumcheck_challenge`: round `i`'s `(c0, c2)`, then `r`. -/
def tailRound [Permutation] (pf : Proof) (i : Nat) (t : Transcript) : (E × E) × Transcript :=
  let (c0, c2) := pf.sumcheck.getD i (zero, zero)
  let (r, t) := (t.absorbExts [c0, c2]).challengeExt
  ((r, zero), t)

/-- The fold rounds stage by stage, an inner root absorbed after every stage but the last. -/
def foldStages [Permutation] (db : Nat) (pf : Proof) (nStages : Nat) : List Nat → Nat → Nat → Transcript → List (E × E) × Transcript
  | [], _, _, t => ([], t)
  | k :: ks, s, i, t =>
    let (xs, t) := runRounds (foldRound pf) i k t
    let t := if s + 1 < nStages then t.absorbDigest db (pf.roots.getD s []) else t
    let (ys, t) := foldStages db pf nStages ks (s + 1) (i + k) t
    (xs ++ ys, t)

def sampleQueries [Permutation] (bits : Nat) : Nat → Transcript → List Nat × Transcript
  | 0, t => ([], t)
  | n + 1, t =>
    let (q, t) := t.challengeIndex bits
    let (qs, t) := sampleQueries bits n t
    (q :: qs, t)

/-- The coins of `verify_inner` drawn from `t`, the transcript after the statement is bound: the
lanes, `eta` and `alpha`, the fold rounds stage by stage, the final polynomial, the tail rounds,
the grinding nonce and word, the query indices. -/
def coinsFrom [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (t : Transcript) : Coins :=
  let t := pf.lanes.foldl (fun t s => t.absorbExts s) t
  let (eta, t) := t.challengeExt
  let (alpha, t) := t.challengeExt
  let (fs, t) := foldStages ms.db pf r.folds.length r.folds 0 0 t
  let t := t.absorbExts pf.final
  let (ts, t) := runRounds (tailRound pf) (totalFolds r) r.finalVars t
  let (w, t) := (t.absorbWord pf.nonce).drawWord
  let (qs, _) := sampleQueries (d0 r - r.folds.headD 0) r.queries t
  ⟨eta, alpha, fs ++ ts, w, qs⟩

/-- The transcript of `verify_inner` (bare, internal PoW), replayed from `t`: the statement bound
(`bindStatement`), then `coinsFrom`. -/
def coins [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof) (t : Transcript) : Coins :=
  coinsFrom ms r pf (bindStatement ms r root claims t)

/-- The transcript of `verify_bound` (`Binding::InProof`): the duplex of the proof that holds the
opening, aligned to a block boundary (`bindBound`) and with nothing of the statement absorbed, then
`coinsFrom`. -/
def coinsBound [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (t : Transcript) : Coins :=
  coinsFrom ms r pf (bindBound t)

/-- A bound opening draws the coins of a bare one whose bound statement leaves the transcript
where the alignment does. -/
theorem coinsBound_eq_coins [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : Proof) (t tBare : Transcript)
    (hAlign : bindBound t = bindStatement ms r root claims tBare) :
    coinsBound ms r pf t = coins ms r root claims pf tBare := by
  unfold coinsBound coins
  rw [hAlign]

/-! ## The checks, and the pieces of `binPcsVerifyAt` -/

/-- Claim `i`'s lane `u` as the proof sends it. -/
def laneEvalsOf {R : Type} [CommRingOps R] (pf : ProofAt R) (i u : Nat) : R := (pf.lanes.getD i []).getD u zero

/-- The ring-switching column checks: `sum_u eq(z_lo, u) s_u = v` per claim. -/
def colsOk (claims : List (Claim E)) (pf : Proof) : Bool :=
  (List.range claims.length).all fun i =>
    let cl := claims.getD i ([], zero)
    decide (laneDot (cl.1.take 6) (laneEvalsOf pf i) = cl.2)

/-- `sigma = sum_k alpha^k c_k`, `c_k` the `GF2_64` word of bit `k` of the 64 combined lanes. -/
def sigmaOf {m : Modulus GF2_64} [LawfulIntegralDomain (K m)] (pf : ProofAt (K m)) (n : Nat) (η α : K m) : K m :=
  let comb := (List.range 64).map (combinedProverLane n (laneEvalsOf pf) η)
  sigma (64 * m.low.length) (fun k => ofLimb0 (packedRow (fun u => comb.getD u zero) k)) α

/-- A round's message as a polynomial: `q = c0 + (claim + c2) X + c2 X^2`. -/
def qOf {R : Type} [CommRingOps R] (c : R) (m : R × R) : UniPoly R := ⟨[m.1, add c m.2, m.2]⟩

/-- A fold round's `beta` term `e = e0 + e1 X`. -/
def eOf {R : Type} [CommRingOps R] (t : R × R) : UniPoly R := ⟨[t.1, t.2]⟩

/-- The sum-check's claim after rounds `i, i + 1, …` with coins `xs`: `q(a) + b e(a)` in a fold
round, `q(a)` in a tail round (`fold_challenge`, `sumcheck_challenge`). -/
def claimGo {R : Type} [LawfulIntegralDomain R] (pf : ProofAt R) (tf : Nat) : Nat → R → List (R × R) → R
  | _, c, [] => c
  | i, c, x :: xs =>
    claimGo pf tf (i + 1)
      (affNext (decide (i < tf)) (qOf c (pf.sumcheck.getD i (zero, zero)))
        (eOf (pf.terms.getD i (zero, zero))) x.1 x.2) xs

/-- The prover's messages as a strategy: after the coins `pref`, the round's `(q, e)`, the claims
starting at `sigma` with the word claim's value `wv` batched in (`withWord`). -/
def ringPOf (r : Row) (claims : List (Claim E)) (wv : Option E) (pf : Proof) (η α : E) (pref : List (E × E)) :
    UniPoly E × UniPoly E :=
  (qOf (claimGo pf (totalFolds r) 0 (withWord claims.length η (sigmaOf pf claims.length η α) wv) pref)
      (pf.sumcheck.getD pref.length (zero, zero)),
    eOf (pf.terms.getD pref.length (zero, zero)))

/-- The final polynomial the proof sends, whatever the coins. -/
def finalOf (pf : Proof) (_ _ : E) (_ : List (E × E)) : List E := pf.final

/-- `P_low~(r_tail)`: the final polynomial's `2^finalVars` low coefficients read as a multilinear's
monomial coefficients. -/
def finalEvalOf (fv : Nat) (fin rTail : List E) : E := mleEval (hcTransform (fin.take (2 ^ fv))) rTail

/-- `W~(r') = sum_i RingFrobCoeffs::eval(r', z_i[6..], eta^i)`. -/
def wEvalOf (claims : List (Claim E)) (η α : E) (rp : List E) : E :=
  let fc := frobCoeffs (powersAlpha α)
  (claims.foldl (fun (acc, ep) cl => (add acc (frobEval fc rp (cl.1.drop 6) ep), mul ep η)) (zero, one)).1

/-- The query phase as `binPcsVerifyAt`'s `baseFoldAccepts`. -/
def baseFoldOf [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof) (_ _ : E) (rFold : List (E × E))
    (fin : List E) (qIdx : List Nat) : Bool :=
  match queryPhase ms r root pf rFold fin qIdx with
  | .ok () => true
  | .error _ => false

/-- The sum-check ends at `P_low~(r_tail) W~(r')`. -/
def sumcheckOk (r : Row) (claims : List (Claim E)) (pf : Proof) (c : Coins) : Bool :=
  let tf := totalFolds r
  let rp := c.rs.map Prod.fst
  decide (claimGo pf tf 0 (sigmaOf pf claims.length c.eta c.alpha) c.rs =
    mul (finalEvalOf r.finalVars pf.final (rp.drop tf)) (wEvalOf claims c.eta c.alpha rp))

def claimsBad (r : Row) (claims : List (Claim E)) : Bool :=
  claims.isEmpty || decide (1024 < claims.length) || claims.any fun cl => cl.1.length != r.bitVars

def shapeBad (r : Row) (claims : List (Claim E)) (pf : Proof) : Bool :=
  pf.lanes.length != claims.length || pf.sumcheck.length != wordVars r ||
    pf.roots.length != r.folds.length - 1 || pf.terms.length != totalFolds r ||
    pf.final.length != 2 ^ r.finalVars + 1 || pf.openings.length != r.folds.length

/-- **The verifier's checks at the coins `c`**: the claims and the proof's lengths, the column
checks, the sum-check's last claim, the grinding checks, the query phase. `verify` and
`verifyBound` are this at the coins their transcripts draw. -/
def verifyAt [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof)
    (c : Coins) : Except Err Unit :=
  if claimsBad r claims then .error .claims else
  if shapeBad r claims pf then .error .shape else
  if !colsOk claims pf then .error .ringSwitch else
  if !sumcheckOk r claims pf c then .error .sumcheck else
  if r.powBits = 0 ∧ pf.nonce ≠ 0 then .error .shape else
  if c.powWord % 2 ^ r.powBits != 0 then .error .pow else
  if !pf.canopies.isEmpty then .error .shape else
  queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx

/-- **The verifier** (`verify_inner` without an external PoW header), at a plan-table row and
digest width `ms`: `verifyAt` on the coins of the bare transcript (`coins`). -/
def verify [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof)
    (t : Transcript) : Except Err Unit :=
  verifyAt ms r root claims pf (coins ms r root claims pf t)

/-- **The bound verifier** (`pcs::verify_bound`, the opening inside a proof under
`Binding::InProof`): `verifyAt` on the coins the transcript `t` of the proof that holds the
opening draws after aligning (`coinsBound`). The statement (root and claims) is not absorbed: the
proof's transcript has bound it before. -/
def verifyBound [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof)
    (t : Transcript) : Except Err Unit :=
  verifyAt ms r root claims pf (coinsBound ms r pf t)

/-- **What an accept of `verifyAt` is**: each of its checks at the coins `c`. -/
theorem verifyAt_ok_iff [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : Proof) (c : Coins) :
    verifyAt ms r root claims pf c = .ok () ↔
      claimsBad r claims = false ∧ shapeBad r claims pf = false ∧ colsOk claims pf = true ∧
      sumcheckOk r claims pf c = true ∧ (r.powBits = 0 → pf.nonce = 0) ∧
      c.powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = [] ∧
      queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx = .ok () := by
  unfold verifyAt
  constructor
  · intro h
    split at h; · cases h
    rename_i hcl
    split at h; · cases h
    rename_i hsh
    split at h; · cases h
    rename_i hcols
    split at h; · cases h
    rename_i hsc
    split at h; · cases h
    rename_i hnz
    split at h; · cases h
    rename_i hpow
    split at h; · cases h
    rename_i hcan
    exact ⟨by simpa using hcl, by simpa using hsh, by simpa using hcols, by simpa using hsc,
      fun h0 => Classical.byContradiction fun hne => hnz ⟨h0, hne⟩, by simpa using hpow,
      by simpa [List.isEmpty_iff] using hcan, h⟩
  · rintro ⟨hcl, hsh, hcols, hsc, hnz, hpow, hcan, hq⟩
    rw [ite_eq_right (by simp [hcl]), ite_eq_right (by simp [hsh]), ite_eq_right (by simp [hcols]),
      ite_eq_right (by simp [hsc]), ite_eq_right (fun h => h.2 (hnz h.1)), ite_eq_right (by simp [hpow]),
      ite_eq_right (by simp [hcan])]
    exact hq

/-- **What an accept of the bound verifier is**: each of its checks, on the coins `coinsBound`
draws (`verifyAt_ok_iff` at them). -/
theorem verifyBound_ok_iff [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : Proof) (t : Transcript) :
    verifyBound ms r root claims pf t = .ok () ↔
      claimsBad r claims = false ∧ shapeBad r claims pf = false ∧ colsOk claims pf = true ∧
      sumcheckOk r claims pf (coinsBound ms r pf t) = true ∧ (r.powBits = 0 → pf.nonce = 0) ∧
      (coinsBound ms r pf t).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = [] ∧
      queryPhase ms r root pf ((coinsBound ms r pf t).rs.take (totalFolds r)) pf.final
        (coinsBound ms r pf t).qIdx = .ok () :=
  verifyAt_ok_iff ms r root claims pf _

/-- `verify` at the parameters the descriptor names, which must be the plan table's row for its size
and target at the width it names (`BinPcsParams::canonical`), on the proof
`BinPcsProof::from_bytes` reads at that width. -/
def verifyDescriptor [Permutation] (desc root : Bytes) (claims : List (Claim E)) (proof : Bytes) (t : Transcript) :
    Except Err Unit :=
  match rowOf desc, suiteOf desc with
  | some r, some ms =>
    match decodeProof ms.db proof with
    | none => .error .decode
    | some pf => if descriptor ms r != desc then .error .shape else verify ms r root claims pf t
  | _, _ => .error .size

/-! ## The link to `binPcsVerifyAt` -/

theorem neg_eq (a : E) : neg a = a := by
  have h : ∀ l : List GF2_64, pneg l = l := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => show neg x :: pneg l = x :: l; rw [ih]; rfl
  exact K.ext (h a.1)

/-- Characteristic `2`. -/
theorem add_self (a : E) : add a a = zero := by
  have h := LawfulCommRing.add_left_neg a
  rwa [neg_eq] at h

/-- A round's message sums to the claim: `q(0) + q(1) = c` for `q = c0 + (c + c2) X + c2 X^2`. -/
theorem qOf_sum (c : E) (m : E × E) :
    add ((qOf c m).eval zero) ((qOf c m).eval one) = c := by
  simp only [qOf, UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.zero_mul,
    LawfulCommRing.add_zero, LawfulCommRing.one_mul, LawfulCommRing.mul_zero]
  rw [← LawfulCommRing.add_assoc, add_self, LawfulCommRing.zero_add, LawfulCommRing.add_assoc,
    add_self, LawfulCommRing.add_zero]

theorem affOk_qOf (fold : Bool) (c : E) (m t : E × E) : affOk fold (qOf c m) (eOf t) c = true := by
  unfold affOk
  rw [qOf_sum]
  simp [qOf, eOf]

theorem claimGo_snoc (pf : Proof) (tf : Nat) (x : E × E) :
    ∀ (xs : List (E × E)) (i : Nat) (c : E),
      claimGo pf tf i c (xs ++ [x]) =
        affNext (decide (i + xs.length < tf))
          (qOf (claimGo pf tf i c xs) (pf.sumcheck.getD (i + xs.length) (zero, zero)))
          (eOf (pf.terms.getD (i + xs.length) (zero, zero))) x.1 x.2
  | [], i, c => by simp [claimGo]
  | y :: xs, i, c => by
    simp only [List.cons_append, claimGo]
    rw [claimGo_snoc pf tf x xs (i + 1), List.length_cons, show i + (xs.length + 1) = i + 1 + xs.length by omega]

/-- The abstract sum-check run on the proof's messages, from the claim the model holds after a
prefix, ends at the model's claim. -/
theorem affRun_claimGo (pf : Proof) (tf : Nat) (sig : E) :
    ∀ (rs pref : List (E × E)),
      affRun (fun pref => (qOf (claimGo pf tf 0 sig pref) (pf.sumcheck.getD pref.length (zero, zero)),
          eOf (pf.terms.getD pref.length (zero, zero)))) tf pref (claimGo pf tf 0 sig pref) rs =
        some (claimGo pf tf 0 sig (pref ++ rs))
  | [], pref => by simp [affRun]
  | x :: rs, pref => by
    simp only [affRun, affOk_qOf, ↓reduceIte]
    have h := claimGo_snoc pf tf x pref 0 sig
    simp only [Nat.zero_add] at h
    rw [← h, affRun_claimGo pf tf sig rs (pref ++ [x]), List.append_assoc, List.singleton_append]

theorem packBits_congr : ∀ (m : Nat) (f g : Nat → Bool), (∀ u, u < m → f u = g u) →
    packBits m f = packBits m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [packBits]
    rw [h 0 (Nat.succ_pos m), packBits_congr m (fun u => f (u + 1)) (fun u => g (u + 1))
      (fun u hu => h (u + 1) (by omega))]

theorem packedRow_congr (s t : Nat → E) (k : Nat) (h : ∀ u, u < 64 → s u = t u) :
    packedRow s k = packedRow t k := by
  have hv : packBits 64 (fun u => extBit (s u) k) = packBits 64 (fun u => extBit (t u) k) :=
    packBits_congr 64 (fun u => extBit (s u) k) (fun u => extBit (t u) k)
      fun u hu => congrArg (extBit · k) (h u hu)
  exact GF2_64.ext hv

/-- The model's `sigma` (lanes combined once) is the soundness model's. -/
theorem sigmaOf_eq (pf : Proof) (K : Nat) (η α : E) :
    sigmaOf pf K η α =
      sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane K (laneEvalsOf pf) η) k)) α := by
  have hrow : ∀ k, packedRow (fun u =>
      ((List.range 64).map (combinedProverLane K (laneEvalsOf pf) η)).getD u zero) k =
      packedRow (combinedProverLane K (laneEvalsOf pf) η) k := fun k =>
    packedRow_congr _ _ k fun u hu => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
        Option.map_some, Option.getD_some]
  unfold sigmaOf
  simp only [hrow, show 64 * mExt.low.length = 320 from rfl]

/-- **The checks that accept are an accept of the soundness model.** At a plan-table row `r` and
the coins `c`, with a word claim `wc` or none: if the proof's lengths pass (`shapeBad`), the column
checks pass, the sum-check run on the proof's messages from the batch with the word claim's value
ends at `P_low~(r_tail) · wEval(r')`, the grinding word passes and the query phase accepts, then the
grinding check and `binPcsVerifyAt` accept at the row's shape and those coins, with the prover
strategy read from the proof (`laneEvalsOf`, `ringPOf`, `finalOf`) and the verifier's
`finalEvalOf`, `wEval` and query phase (`baseFoldOf`). -/
theorem checks_accept_binPcsVerifyAt [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes)
    (claims : List (Claim E)) (wc : Option (WordClaimOn E)) (wEval : E → E → List E → E)
    (pf : Proof) (c : Coins) (hshape : shapeBad r claims pf = false) (hcols : colsOk claims pf = true)
    (hsc : claimGo pf (totalFolds r) 0
        (withWord claims.length c.eta (sigmaOf pf claims.length c.eta c.alpha) (wc.map Prod.snd)) c.rs =
      mul (finalEvalOf r.finalVars pf.final ((c.rs.map Prod.fst).drop (totalFolds r)))
        (wEval c.eta c.alpha (c.rs.map Prod.fst)))
    (hpow : c.powWord % 2 ^ r.powBits = 0)
    (hq0 : queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx = .ok ()) :
    (c.powWord % 2 ^ r.powBits == 0 &&
      binPcsVerifyAt bin320 r.shape claims wc (laneEvalsOf pf) (ringPOf r claims (wc.map Prod.snd) pf)
        (finalOf pf) (finalEvalOf r.finalVars) wEval (baseFoldOf ms r root pf)
        c.eta c.alpha c.rs c.qIdx) = true := by
  have hlen : pf.final.length = 2 ^ r.finalVars + 1 :=
    Classical.byContradiction fun hne => by simp [shapeBad, hne] at hshape
  have hq : baseFoldOf ms r root pf c.eta c.alpha (c.rs.take (totalFolds r)) pf.final c.qIdx = true := by
    unfold baseFoldOf; rw [hq0]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨hpow, ?_⟩
  simp only [binPcsVerifyAt, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hcols, ?_⟩, hlen⟩, hq⟩
  rw [← sigmaOf_eq]
  have hrun := affRun_claimGo pf (totalFolds r)
    (withWord claims.length c.eta (sigmaOf pf claims.length c.eta c.alpha) (wc.map Prod.snd)) c.rs []
  simp only [List.nil_append] at hrun
  exact hrun.trans (congrArg some hsc)

/-- **An accept of the verifier's checks is an accept of the soundness model**, without a word
claim: `checks_accept_binPcsVerifyAt` at `none` and `wEvalOf`. This is the predicate
`Row.OpeningSound` bounds over the grinding words and coins. -/
theorem verifyAt_accept_binPcsVerifyAt [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : Proof) (c : Coins) (h : verifyAt ms r root claims pf c = .ok ()) :
    (c.powWord % 2 ^ r.powBits == 0 &&
      binPcsVerifyAt bin320 r.shape claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
        (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf ms r root pf)
        c.eta c.alpha c.rs c.qIdx) = true := by
  obtain ⟨_, hshape, hcols', hsc', _, hpow', _, hq0⟩ := (verifyAt_ok_iff ms r root claims pf c).1 h
  exact checks_accept_binPcsVerifyAt ms r root claims none (wEvalOf claims) pf c hshape hcols'
    (of_decide_eq_true hsc') hpow' hq0

/-- **An accept of the bare verifier is an accept of the soundness model**, at the coins its
transcript drew (`coins`): `verifyAt_accept_binPcsVerifyAt` at them. -/
theorem verify_accept_binPcsVerifyAt [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : Proof) (t : Transcript) (h : verify ms r root claims pf t = .ok ()) :
    let c := coins ms r root claims pf t
    (c.powWord % 2 ^ r.powBits == 0 &&
      binPcsVerifyAt bin320 r.shape claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
        (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf ms r root pf)
        c.eta c.alpha c.rs c.qIdx) = true :=
  verifyAt_accept_binPcsVerifyAt ms r root claims pf _ h

/-- **An accept of the bound verifier is an accept of the soundness model**, at the coins the
proof's transcript drew after aligning (`coinsBound`): `verifyAt_accept_binPcsVerifyAt` at them. -/
theorem verifyBound_accept_binPcsVerifyAt [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : Proof) (t : Transcript) (h : verifyBound ms r root claims pf t = .ok ()) :
    let c := coinsBound ms r pf t
    (c.powWord % 2 ^ r.powBits == 0 &&
      binPcsVerifyAt bin320 r.shape claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
        (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf ms r root pf)
        c.eta c.alpha c.rs c.qIdx) = true :=
  verifyAt_accept_binPcsVerifyAt ms r root claims pf _ h

/-- **`binPcs_opening_sound` about the verifier that runs.** At every row whose opening statement
holds (`Row.OpeningSound`: every shipped row, `shippedRows_opening_sound`, and every Everyday80 row,
`everyday*Rows_opening`), at every digest width `ms`, with the
verifier's own pieces in `binPcsVerifyAt` (those `verify_accept_binPcsVerifyAt` shows an accept of
`verify` reaches) and the proof's messages as the prover strategy, the grinding check and the
soundness model accept on at most `2^-184` (classical) or `2^-256` (QROM) of the joint grinding
words and coins, under `[CWYZ26]` for the query phase `baseFoldOf`, honest list members for the
verifier's `finalEvalOf` and `wEvalOf`, every member false on some claim, and no Merkle
collision. This verifier reads `GF(2^320)` elements (`h320`: the row's target asks at most `320`
bits, `Target.fieldBits_le_320`; `Row.OpeningSound` is read at `bin320`). -/
theorem verify_opening_sound [Permutation] (ms : MerkleSuite) (r : Row) (hr : r.OpeningSound)
    (h320 : r.target.fieldBits ≤ 320) (root : Bytes) (pf : Proof)
    (N : Nat) (hN : 0 < N) (claims : List (Claim E)) (hK : claims.length ≤ Dsig.ConcreteSecurity.BinPcsPlan.Row.maxClaims)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (merkleCollision : Prop) (members : List (BinPcsMember bin320))
    (hhonest : ∀ m ∈ members, m.Honest r.shape claims none (finalEvalOf r.finalVars) (wEvalOf claims))
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound bin320 r.shape (baseFoldOf ms r root pf η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (hfalse : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable))
    (hnocoll : ¬ merkleCollision) :
    let p := r.shape
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt bin320 p claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
        (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf ms r root pf)
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits :=
  hr bin320 h320 N hN claims none hK hclLen
    (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf) (finalEvalOf r.finalVars) (wEvalOf claims)
    (baseFoldOf ms r root pf) merkleCollision members hhonest hbf (fun m hm => Or.inl (hfalse m hm)) hnocoll

/-! ## The verifier over a permutation

Every definition above that permutes takes the instance `[Permutation]`: the transcript's calls
(`Dsig.Emit.Duplex.call`) and every Merkle hash (`hashLeafGf`, `hashLeafExt`, `hashNode`, through
`Permutation.sponge`). Without the argument they are the deployed verifier over
`Keccak-p[1600, 12]` (the instance `Permutation.keccak`), which they unfold to definitionally; the
theorems above hold for every instance. -/

/-- The coins `coinsBound` draws with the transcript over the permutation `p`. -/
abbrev coinsBoundP (p : KeccakState → KeccakState) : MerkleSuite → Row → Proof → Transcript → Coins :=
  @coinsBound (Permutation.of p)

/-- **The bound verifier over the permutation `p`**: the transcript's calls and every Merkle hash
over `p`, and the sponge over `p` in place of `TurboSHAKE256`. -/
abbrev verifyBoundP (p : KeccakState → KeccakState) :
    MerkleSuite → Row → Bytes → List (Claim E) → Proof → Transcript → Except Err Unit :=
  @verifyBound (Permutation.of p)

/-- The deployed bound verifier is the one over `Keccak-p[1600, 12]`. -/
theorem verifyBound_eq_verifyBoundP : @verifyBound Permutation.keccak = verifyBoundP keccakP12 := by
  rw [verifyBoundP, ← Dsig.Emit.Duplex.keccak_eq_of]

theorem coinsBound_eq_coinsBoundP : @coinsBound Permutation.keccak = coinsBoundP keccakP12 := by
  rw [coinsBoundP, ← Dsig.Emit.Duplex.keccak_eq_of]

#assert_std_axioms le_48_of_mem_digestWidths dvd_8_of_mem_digestWidths digestBytes_mem_digestWidths
  widthOfCode_widthCode coinsBound_eq_coins verifyAt_ok_iff verifyBound_ok_iff checks_accept_binPcsVerifyAt
  verifyAt_accept_binPcsVerifyAt
  verify_accept_binPcsVerifyAt verifyBound_accept_binPcsVerifyAt verify_opening_sound verifyBound_eq_verifyBoundP coinsBound_eq_coinsBoundP

end Dsig.Spine.BinPcsVerify
