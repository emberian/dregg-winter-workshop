import Dsig.Spine.OpeningFs
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.FiatShamirChain` — the opening's verifier with Keccak-256 as a random oracle

A proof a chain verifies runs the Keccak suite (`BinPcsVerify.Suite.evm32`): its Merkle trees hash
with `keccakDigest` and its transcript is the Keccak-256 hash chain (`Transcript.chain`,
`Dsig.Emit.KeccakChain`), both through the instance's `Permutation.hash`. Its Fiat–Shamir statement
is therefore over Keccak-256 as a random oracle on byte strings, with no permutation and no inverse
queries: the model of `Dsig.Spine.FiatShamir` with the oracle in place of the permutation.

* `Strategy α`: a prover that queries the hash at byte strings and then outputs; `Within Q` bounds
  its queries, `run h` returns its output and the query log `(x, h x)`.
* `oracleFrac L E`: the fraction of the functions from the byte strings shorter than `L` to
  32-byte digests on which `E` holds (`L` bounds every frame and every hashed node and leaf, so
  no run reads the oracle elsewhere). A definition, never evaluated.
* `stmtTranscript`, `Accepts h r o`: the bound verifier at the Keccak suite of the row's digest
  width (`.keccak d`) on the chain transcript, with `h` as Keccak-256 (`Permutation.ofOracle`);
  `accepts_keccak` is the deployed verifier at `keccak256`.
* `extractK`: the stage-`0` word the log commits to under the root: from the root, the logged
  node call (input starting `0x1B`) whose output starts with the digest, its two children, down to
  the logged leaf call (input starting `0x1A`) whose payload is the fiber. The frames of the
  transcript start with the limb byte `4` or `5`, so no frame is read as a node or a leaf.
* `RbrFiatShamirChain r Q` (**assumed**): the transform's statement of `OpeningFs.RbrFiatShamir`
  over the oracle. For every state function and per-round errors meeting `OpeningFs.RbrPremises`
  (the oracle protocol and its coin sets are the duplex's: both engines draw uniform 64-bit words),
  every strategy within `Q` queries outputs an opening the verifier accepts while the word its
  log commits to is false for its claims (`ExtractedFalseK`) on at most
  `(Q + openRounds r) · max_i err i + 4 (Q + verifierCallsK r)^2 / 2^(8 min(d, 32))`
  of the oracles. The collision term: two of the `t = Q + V` hash calls agreeing on their first
  `min(d, 32)` bytes (a node digest is the first `d ≤ 32` bytes of one call; at `40` and `48` bytes
  the first 32 bytes already fix the extraction), or a verifier call on data no query made
  returning a digest it compares against; at most `(t^2 + t) / 2^(8 min(d,32))`, charged as
  `4 t^2 / 2^(8 min(d,32))`. `verifierCallsK r` bounds the verifier's calls: one per Merkle node and
  leaf as in `OpeningFs.verifierCalls`, and two per transcript block of at most eight drawn words.
* What would prove it: lazy sampling of the oracle, straight-line extraction from the log (as
  `extractK` reads it) and the round-by-round accounting; the random-oracle form of ArkLib's
  `fiatShamir_soundness_of_rbrSoundness`, without the permutation model's inverse queries and
  capacity bound. Nothing in the tree discharges it; whoever states a chain-bound proof's soundness
  takes it as a hypothesis, as the duplex statement takes `RbrFiatShamir`.
-/

namespace Dsig.Spine.FiatShamirChain

set_option autoImplicit false

open Dsig.Emit Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine.FiatShamir (Output)
open Dsig.Spine.OpeningFs (RbrPremises maxErr)
open Dsig.Spine.OpeningExtract (Close fiberWidth)
open Dsig.Spine.OpeningIop (openRounds)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-! ## Strategies that query the hash -/

/-- A strategy: query the hash at a byte string, or output. -/
inductive Strategy (α : Type) where
  | done (a : α)
  | query (x : Bytes) (k : Bytes → Strategy α)

namespace Strategy

variable {α : Type}

/-- At most `Q` queries on every path. -/
def Within : Nat → Strategy α → Prop
  | _, done _ => True
  | 0, query _ _ => False
  | Q + 1, query _ k => ∀ y, Within Q (k y)

/-- Run against the hash `h`: the output and the query log `(x, h x)`. -/
def run (h : Bytes → Bytes) : Strategy α → α × List (Bytes × Bytes)
  | done a => (a, [])
  | query x k => ((run h (k (h x))).1, (x, h x) :: (run h (k (h x))).2)

/-- A strategy within `Q` queries logs at most `Q` of them. -/
theorem length_run_le (h : Bytes → Bytes) :
    ∀ (A : Strategy α) (Q : Nat), A.Within Q → (A.run h).2.length ≤ Q
  | done _, _, _ => Nat.zero_le _
  | query _ _, 0, hw => absurd hw id
  | query x k, Q + 1, hw => by
    simp only [run, List.length_cons]
    exact Nat.succ_le_succ (length_run_le h (k (h x)) Q (hw _))

end Strategy

/-! ## The uniform oracle, by counting -/

/-- Every byte string of length `n`. -/
def stringsOf : Nat → List Bytes
  | 0 => [[]]
  | n + 1 => (stringsOf n).flatMap fun s => (List.range 256).map fun b => UInt8.ofNat b :: s

/-- The oracle's domain: every byte string shorter than `L`. -/
def inputs (L : Nat) : List Bytes := (List.range L).flatMap stringsOf

/-- Every table giving each input of `xs` a 32-byte digest. -/
def tables : List Bytes → List (List Bytes)
  | [] => [[]]
  | _ :: xs => (tables xs).flatMap fun t => (stringsOf 32).map (· :: t)

/-- The oracle a table is: input `x` (shorter than `L`) to its entry. -/
def ofTable (L : Nat) (tb : List Bytes) (x : Bytes) : Bytes :=
  tb.getD ((inputs L).findIdx (· == x)) (List.replicate 32 0)

open Classical in
/-- **The fraction of oracles on which `E` holds**: over every table of 32-byte digests on the byte
strings shorter than `L`. A definition; never evaluated. -/
noncomputable def oracleFrac (L : Nat) (E : (Bytes → Bytes) → Prop) : Frac :=
  Frac.ofDiv ((tables (inputs L)).countP fun tb => decide (E (ofTable L tb))) (tables (inputs L)).length

/-! ## The verifier at an oracle -/

/-- The hashes with `h` as Keccak-256 (the permutation is unused by the Keccak suite). -/
@[reducible] def hashes (h : Bytes → Bytes) : Permutation := Permutation.ofOracle keccakP12 h

/-- At `keccak256` they are the deployed instance. -/
theorem hashes_keccak : hashes keccak256 = Permutation.keccak := by
  have ext : ∀ a b : Permutation, a.perm = b.perm → a.sponge = b.sponge → a.hash = b.hash → a = b := by
    intro a b h1 h2 h3
    rcases a with ⟨p1, s1, e1, k1⟩
    rcases b with ⟨p2, s2, e2, k2⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  exact ext _ _ rfl Dsig.Emit.Duplex.spongeWith_keccakP12 rfl

/-- The transcript the bound opening resumes on a chain: from `Transcript.newOf .chain []`, the
enclosing proof's words, then the statement at the Keccak suite of the row's digest width. -/
def stmtTranscript [Permutation] (r : Row) (o : Output) : Transcript :=
  bindStatement (.keccak r.target.digestBytes) r o.root o.claims ((Transcript.newOf .chain []).absorbWords o.pre)

/-- The bound verifier with `h` as Keccak-256 accepts the output. -/
def Accepts (h : Bytes → Bytes) (r : Row) (o : Output) : Prop :=
  @verifyBound (hashes h) (.keccak r.target.digestBytes) r o.root o.claims o.pf (@stmtTranscript (hashes h) r o) = .ok ()

/-- At `keccak256` it is the deployed verifier's accept. -/
theorem accepts_keccak (r : Row) (o : Output) :
    Accepts keccak256 r o ↔
      verifyBound (.keccak r.target.digestBytes) r o.root o.claims o.pf (stmtTranscript r o) = .ok () := by
  unfold Accepts
  rw [hashes_keccak]

/-! ## The word read off a log of hash calls -/

/-- A log of hash calls `(x, h x)`. -/
abbrev RLog := List (Bytes × Bytes)

/-- Digest bytes the extraction compares: the first call's, `min d 32`. -/
def cmpBytes (d : Nat) : Nat := min d 32

/-- The input of the first logged call whose input starts with `dom` and whose output starts with
the digest `dig`. -/
def findCall (log : RLog) (dom : UInt8) (dig : Bytes) : Option Bytes :=
  (log.find? fun e => e.1.headD 0 == dom && e.2.take dig.length == dig).map (·.1)

/-- The digest of leaf `q` of a tree of height `h` under `dig`, following `q`'s bits from the top:
at each node the logged call `0x1B | header | l | r`, then `l` or `r`. -/
def descendK (d : Nat) (log : RLog) (q : Nat) : Nat → Bytes → Option Bytes
  | 0, dig => some dig
  | n + 1, dig =>
    match findCall log 0x1B (dig.take (cmpBytes d)) with
    | some x => descendK d log q n
        (if (q >>> n) % 2 == 0 then ((x.drop 26).take d) else ((x.drop (26 + d)).take d))
    | none => none

/-- The words of a leaf with digest `dig`: the payload of the logged call `0x1A | header | payload`. -/
def leafVals (d : Nat) (log : RLog) (dig : Bytes) : Option (List GF2_64) :=
  (findCall log 0x1A (dig.take (cmpBytes d))).map fun x => (chunks 8 (x.drop 26)).map gfOf

/-- **The stage-`0` word a log of hash calls commits to under `root`**: at position `i`, word
`i mod width` of leaf `i / width` along the path the log computes from the root, `0` where the log
does not hold it. -/
def extractK (d : Nat) (r : Row) (log : RLog) (root : Bytes) (i : Nat) : GF2_64 :=
  let q := i / fiberWidth r
  match descendK d log q (d0 r - r.folds.headD 0) root with
  | none => zero
  | some dig =>
    match leafVals d log dig with
    | some vals => vals.getD (i % fiberWidth r) zero
    | none => zero

/-- The opening's statement is false for the word the log commits to. -/
def ExtractedFalseK (d : Nat) (r : Row) (log : RLog) (root : Bytes) (claims : List (Claim E)) : Prop :=
  ∀ m : Nat → GF2_64, Close r (extractK d r log root) m → ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m)

/-! ## The transform -/

/-- The event the statement bounds: accepted with `h`, and the committed word false. -/
def FsEventK (r : Row) (A : Strategy Output) (h : Bytes → Bytes) : Prop :=
  Accepts h r (A.run h).1 ∧
    ExtractedFalseK r.target.digestBytes r (A.run h).2 (A.run h).1.root (A.run h).1.claims

/-- A bound on the hash calls of one run of the bound verifier: the Merkle calls of
`OpeningFs.verifierCalls`, and two calls per transcript block of eight words (at most `2^19`
words). -/
def verifierCallsK (r : Row) : Nat := 2 ^ 20 * (1 + r.queries) + 2 ^ 17

/-- `(Q + openRounds r) · max_i err i + 4 (Q + verifierCallsK r)^2 / 2^(8 min(d, 32))`. -/
def fsBoundK (r : Row) (Q : Nat) (err : Nat → Frac) : Frac :=
  ⟨Q + openRounds r, 1, Nat.one_pos⟩ * maxErr err (openRounds r) +
    ⟨4 * (Q + verifierCallsK r) ^ 2, 2 ^ (8 * cmpBytes r.target.digestBytes), Nat.two_pow_pos _⟩

/-- **Named hypothesis: the Fiat–Shamir transform of the opening over the Keccak-256 hash chain.**
For every state function and per-round errors meeting `RbrPremises`, every strategy within `Q`
hash queries reaches `FsEventK` on at most `fsBoundK r Q err` of the oracles on the byte strings
shorter than `L`, for every `L` that bounds the run's frames and hashed nodes and leaves.

Assumed (module docs: what would prove it). Nothing in the tree discharges it. -/
def RbrFiatShamirChain (r : Row) (Q L : Nat) : Prop :=
  ∀ (St : (Nat → GF2_64) → List (Claim E) → Dsig.Spine.OpeningIop.OpTx → Bool) (err : Nat → Frac),
    RbrPremises r St err →
    ∀ A : Strategy Output, A.Within Q → oracleFrac L (FsEventK r A) ≤ fsBoundK r Q err

/-- An empty log commits to the zero word. -/
theorem extractK_nil (d : Nat) (r : Row) (root : Bytes) (i : Nat) (h : 0 < d0 r - r.folds.headD 0) :
    extractK d r [] root i = zero := by
  obtain ⟨k, hk⟩ : ∃ k, d0 r - r.folds.headD 0 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  simp only [extractK, hk, descendK, findCall, List.find?_nil, Option.map_none]

#assert_std_axioms Strategy.length_run_le hashes_keccak accepts_keccak extractK_nil

end Dsig.Spine.FiatShamirChain
