import Dsig.Spine.BinPcsVerify
import Dsig.Spine.OpeningRbr
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.FiatShamir` — the opening's verifier at a uniformly random permutation

The interactive statements of the opening (`BinPcsVerify.verify_opening_sound`,
`BinPcsBinding.verify_opening_sound_or_collision`) count accepting coins over uniform coin tapes.
The verifier that runs draws its coins from the word duplex over `Keccak-p[1600, 12]`. This module
holds the model the Fiat–Shamir statement is made in, the ideal-permutation model:

* `Strategy α`: a prover that queries a permutation of the 1600-bit state forward (`fwd`) and
  backward (`inv`) and then outputs an `α`; `Strategy.Within Q` bounds its queries on every path,
  `Strategy.run p pinv` runs it and returns the output and the query log `(x, p x)`
  (`length_run_le`: at most `Q` entries);
* `permFrac E`: the fraction of the permutations of the state space on which `E` holds, counted over
  the orderings of all `2^1600` states (`allStates`, `orderings`). It is a definition, never
  evaluated;
* `Output`, `stmtTranscript`, `Accepts p r o`: the strategy's output (the words its enclosing proof
  absorbed, the root, the claims, the opening proof) and the bound verifier over `p`
  (`BinPcsVerify.verifyBoundP`) on the transcript that absorbed those words and the statement
  (`bindStatement`); `accepts_keccak` is the deployed verifier;
* `romEnvelopeAt t digestBits ε = t ε + 4 t^2 / 2^digestBits`, at `t = 2^64` the accounting's
  `classicalEnvelopeAt digestBits`.

The Fiat–Shamir statement (what fraction of permutations a `Q`-query strategy's output is
accepted on while the word its query log commits to is false, `OpeningExtract.ExtractedFalse`) is
`Dsig.Spine.OpeningFs.opening_fs_sound`, from the named transform hypothesis
`OpeningFs.RbrFiatShamir` and the round hypotheses of `Dsig.Spine.OpeningRounds`.
-/

namespace Dsig.Spine.FiatShamir

set_option autoImplicit false

open Dsig.Emit Dsig.BinField Dsig.Piop
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-! ## Strategies that query a permutation and its inverse -/

/-- A strategy: query the permutation at a state (`fwd`), its inverse (`inv`), or output. -/
inductive Strategy (α : Type) where
  | done (a : α)
  | fwd (x : KeccakState) (k : KeccakState → Strategy α)
  | inv (y : KeccakState) (k : KeccakState → Strategy α)

namespace Strategy

variable {α : Type}

/-- At most `Q` queries on every path. -/
def Within : Nat → Strategy α → Prop
  | _, done _ => True
  | 0, fwd _ _ => False
  | 0, inv _ _ => False
  | Q + 1, fwd _ k => ∀ y, Within Q (k y)
  | Q + 1, inv _ k => ∀ x, Within Q (k x)

/-- Run against the permutation `p` with inverse `pinv`: the output and the query log, each entry
`(x, p x)` (an inverse query at `y` logs `(pinv y, y)`). -/
def run (p pinv : KeccakState → KeccakState) : Strategy α → α × List (KeccakState × KeccakState)
  | done a => (a, [])
  | fwd x k => ((run p pinv (k (p x))).1, (x, p x) :: (run p pinv (k (p x))).2)
  | inv y k => ((run p pinv (k (pinv y))).1, (pinv y, y) :: (run p pinv (k (pinv y))).2)

/-- A strategy within `Q` queries logs at most `Q` of them. -/
theorem length_run_le (p pinv : KeccakState → KeccakState) :
    ∀ (A : Strategy α) (Q : Nat), A.Within Q → (A.run p pinv).2.length ≤ Q
  | done _, _, _ => Nat.zero_le _
  | fwd _ _, 0, h => absurd h id
  | inv _ _, 0, h => absurd h id
  | fwd x k, Q + 1, h => by
    simp only [run, List.length_cons]
    exact Nat.succ_le_succ (length_run_le p pinv (k (p x)) Q (h _))
  | inv y k, Q + 1, h => by
    simp only [run, List.length_cons]
    exact Nat.succ_le_succ (length_run_le p pinv (k (pinv y)) Q (h _))

end Strategy

/-! ## The uniform permutation, by counting -/

/-- The state whose lane `i` is bits `64 i .. 64 i + 63` of `n`. -/
def stateOfNat (n : Nat) : KeccakState :=
  (List.range 25).foldl (fun s i => xorLaneKs s i (UInt64.ofNat (n >>> (64 * i)))) {}

/-- The number of a state, lane `0` lowest. -/
def natOfState (s : KeccakState) : Nat :=
  (List.range 25).foldr (fun i acc => (getLaneKs s i).toNat + 2 ^ 64 * acc) 0

/-- Every state, by number. -/
def allStates : List KeccakState := (List.range (2 ^ 1600)).map stateOfNat

/-- The orderings of a list: every arrangement of its entries. -/
def orderings {β : Type} : List β → List (List β)
  | [] => [[]]
  | a :: as => (orderings as).flatMap (insertAll a)
where
  insertAll (a : β) : List β → List (List β)
    | [] => [[a]]
    | b :: bs => (a :: b :: bs) :: (insertAll a bs).map (b :: ·)

/-- The permutation an ordering `σ` of `allStates` is: state number `i` goes to `σ[i]`. -/
def ofOrdering (σ : List KeccakState) (x : KeccakState) : KeccakState :=
  σ.getD (natOfState x) {}

/-- Its inverse: `y` goes to the state numbered by its position in `σ`. -/
def ofOrderingInv (σ : List KeccakState) (y : KeccakState) : KeccakState :=
  stateOfNat (σ.findIdx fun z => natOfState z == natOfState y)

open Classical in
/-- **The fraction of permutations on which `E` holds**: over the orderings of `allStates`, each the
permutation `ofOrdering σ` with inverse `ofOrderingInv σ`. A definition; never evaluated. -/
noncomputable def permFrac
    (E : (KeccakState → KeccakState) → (KeccakState → KeccakState) → Prop) : Frac :=
  Frac.ofDiv ((orderings allStates).countP fun σ => decide (E (ofOrdering σ) (ofOrderingInv σ)))
    (orderings allStates).length

/-! ## The verifier's decision at a permutation -/

/-- What a strategy outputs: the words its enclosing proof absorbed before the opening, the
commitment root, the claims and the opening proof. -/
structure Output where
  pre : List Nat
  root : Bytes
  claims : List (Claim E)
  pf : Proof

/-- The transcript the bound opening resumes: from `Transcript.new []`, the enclosing proof's
words, then the statement (`bindStatement`) at the row's digest width. -/
def stmtTranscript [Permutation] (r : Row) (o : Output) : Transcript :=
  bindStatement (.turboShake r.target.digestBytes) r o.root o.claims ((Transcript.new []).absorbWords o.pre)

/-- The bound verifier over `p` accepts the output, its digests the row's width
(`Target.digestBytes`). -/
def Accepts (p : KeccakState → KeccakState) (r : Row) (o : Output) : Prop :=
  verifyBoundP p (.turboShake r.target.digestBytes) r o.root o.claims o.pf (@stmtTranscript (Permutation.of p) r o) = .ok ()

/-- At `Keccak-p[1600, 12]` it is the deployed verifier's accept. -/
theorem accepts_keccak (r : Row) (o : Output) :
    Accepts keccakP12 r o ↔
      verifyBound (.turboShake r.target.digestBytes) r o.root o.claims o.pf (stmtTranscript r o) = .ok () := by
  unfold Accepts
  rw [← Dsig.Emit.Duplex.keccak_eq_of, ← verifyBound_eq_verifyBoundP]

/-! ## The envelope -/

/-- `t ε + 4 t^2 / 2^digestBits`: the round-by-round error at `t` hash queries plus the
`digestBits`-bit digests' collision term (`accounting::classical_envelope_at` at `t`). -/
def romEnvelopeAt (t digestBits : Nat) (eps : Frac) : Frac :=
  ⟨t, 1, Nat.one_pos⟩ * eps + ⟨4 * t ^ 2, 2 ^ digestBits, Nat.pow_pos (by decide)⟩

theorem romEnvelopeAt_two_pow_64 (digestBits : Nat) (eps : Frac) :
    romEnvelopeAt (2 ^ 64) digestBits eps = classicalEnvelopeAt digestBits eps := rfl

#assert_std_axioms Strategy.length_run_le accepts_keccak romEnvelopeAt_two_pow_64

end Dsig.Spine.FiatShamir
