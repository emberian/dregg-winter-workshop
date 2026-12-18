import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.Cost.PlanTable

/-!
# What a receipt of several proofs costs in bits

A receiver that checks `k` proofs (`Dsig.ConcreteSecurity.Join`) has, under Fiat–Shamir, three
terms per part: the prover's hash queries, each one attempt at one round of one part; the
verifier's completion of the rounds the prover did not compute; and hash collisions. With every
part's transcript opening with its own session identifier and absorbing its statement before its
first challenge, a query is a move in one part only, so the per-query term is `t ε` for the whole
join (`t` queries, `ε` the round-by-round level every part meets), whatever `k` is. What the way of
joining changes is the completion term, `Join`'s counts:

* `Form.inputs`: statements fixed by the receipt (`join_public`): the false part's completion,
  `K ε` (`K` its challenge rounds), as for one proof (`OpeningFs.fsBound`'s `(Q + rounds) ε`).
* `Form.crossing m`: a claim crosses proofs, no terminal check (`join_union`): the union over the
  `m` parts the claim touches, `m K ε`.
* `Form.sealed`: the same with a terminal check and a seal per part (`join_sealed`): at most one
  part's completion, `K ε`.
* `Form.naive`: the union bound over the `k` parts of each part's whole bound, queries included:
  what one gets by treating each proof as if the prover's queries were spent on it alone.
* `Form.tree n`: a tree of `n` recursive proofs, extracted one node at a time
  (`DagPcdQromUnionBound.dag_pcd_qrom_union_bound`, Binary Jolt Theorem 10.9): `n` times one
  proof's whole bound; no seal removes it.

The collision term grows with the verifier's own hash calls, `k V` (`V` per part, a call per
absorbed or drawn word and per Merkle node, `OpeningFs.verifierCalls`).

The tiers, at each part's round-by-round level:

* `classical128`: `(2^64 + C) ε + 4 (2^64 + k V)^2 / 2^384` (`classicalEnvelopeAt` with the
  completion `C`), `ε = 2^-192` (`BinPcsPlan.Row.rbrBits`).
* `everyday80`: the larger of the `[CDHZ25]` QROM envelope at `2^40` queries over the join's
  `k K` challenge rounds and `2^24` times the classical envelope at `2^64` queries and 32-byte
  digests (`BinPcsPlan.everyday80Envelope`), `ε = 2^-169` (`SecurityTier.everyday80`: rounds at
  most `2^-169`, which meets `2^-80`).

`K = 2^10` and `V = 2^28` are upper bounds for one part (the bank step's slab proof with its
opening has fewer rounds; `verifierCalls` is `2^20 (1 + queries)` with at most 255 queries); they
enter beside `2^64` and `2^40` only, so halving them moves no figure below by `0.01` bit.

## The table (`cost-model join`, bits = `-log2` of the bound)

The slot receipt is `k = 4` proofs: the epoch's key table, the certificate, the Ed25519 batch and
the bank step. Its parts' statements are fixed by `SlotReceipt.receive` except one crossing
claim: the epoch proof draws `zeta` after its table's root and the certificate proof absorbs
`(root, zeta, T~(zeta))` and opens `zeta` (`dsig-sidecar` `sidecar.rs`, `TableCommitment`,
`verify_chained`): `Form.crossing 2` as built. A seam between two slots is `crossing 3` with a
certificate per seam (the slot whose statement is false and the certificates on its two sides)
and `public` with each slot's own opening of the seam tables (no claim leaves a proof). A flat
window of `n` receipts is `k = 4 n` proofs.

| join | Classical128 | Everyday80 |
|---|---|---|
| one proof | 128.00 | 80.66 |
| slot receipt (k = 4): public / as built, crossing 2 / sealed | 128.00 / 128.00 / 128.00 | 80.66 / 80.66 / 80.66 |
| slot receipt: naive union | 126.00 | 78.66 |
| one seam (k = 3): own openings, public / certificate, crossing 3 / sealed | 128.00 / 128.00 / 128.00 | 80.66 / 80.66 / 80.66 |
| window of 2^8 receipts: public / crossing 3 / sealed | 128.00 / 128.00 / 128.00 | 80.66 / 80.66 / 80.66 |
| window of 2^8: naive union / tree of 2^9 - 1 nodes | 118.00 / 119.00 | 70.66 / 71.66 |
| window of 2^16: public / crossing 3 / sealed | 128.00 / 128.00 / 128.00 | 80.65 / 80.65 / 80.65 |
| window of 2^16: naive union / tree of 2^17 - 1 nodes | 110.00 / 111.00 | 62.66 / 63.66 |
| window of 2^20: public / crossing 3 / sealed | 128.00 / 128.00 / 128.00 | 80.64 / 80.64 / 80.64 |
| window of 2^20: naive union / tree of 2^21 - 1 nodes | 106.00 / 107.00 | 58.66 / 59.66 |

So at both tiers every flat join, public, crossing or sealed, is one proof's level to within
`0.02` bit (the `0.02` at a window of `2^20` is the QROM envelope's `(2^40 + k K)^2` with
`k K = 2^32` rounds, the same for all three forms): the completion term is a part's `K` rounds
beside `2^64` classical or `2^40` quantum queries, so the union over the parts a crossing claim touches does not show, and a seal and
terminal check buy nothing measurable at these tiers. They matter under an accounting that
charges no query budget (`common128`'s convention, where the completion term is the whole bound):
there a crossing claim costs `log2 m` bits (`1.58` for a seam certificate, `1` for the epoch's
table pin) and a seal with terminal checks removes it. What does cost bits is the naive union
(`log2 k`) and recursion (`log2 n`, which `qrom148`'s `+20` pays for trees of up to `2^20` nodes).

## What our two openings' transcripts would add for a terminal site and a seal

Neither the binary-field opening nor the native-field BaseFold has a check after its last
challenge: both grind before the query draw (`dsig-binfield` `pcs.rs`, the verifier's phases
"claims' lanes, sum-check rounds, last claim, grinding" then `draw_queries`; `dsig-sidecar`
`basefold.rs` `grind_pow`, `pow_ok`), and neither exports bytes of its final squeeze. A terminal
site is one nonce absorbed after the query positions are drawn and one check word squeezed, its
low `g` bits zero (`g ≥ 1`; `g = 4` in Binary Jolt), expected `2^g` hash tries for the prover and
one squeeze for the receiver; a seal is the next 32 bytes squeezed after the check word, in a
window no challenge uses, which the proof that receives the part's claims absorbs before its
first challenge. Wire: the 8-byte nonce per proof (the seal is recomputed, not sent).
-/

namespace Dsig.Cost.Join

open Dsig.ConcreteSecurity

/-- The two tiers the table evaluates. -/
inductive Tier
  | classical128
  | everyday80
  deriving DecidableEq, Repr

/-- Every part's round-by-round level: `2^-192` (`Row.rbrBits` of `classical128`) and `2^-169`
(`SecurityTier.everyday80`). -/
def Tier.rbrBits : Tier → Nat
  | .classical128 => 192
  | .everyday80 => 169

/-- How the parts are joined (module documentation). -/
inductive Form
  | inputs
  | crossing (touch : Nat)
  | sealed
  | naive
  | tree (nodes : Nat)
  deriving DecidableEq, Repr

/-- Upper bounds for one part: challenge rounds and verifier hash calls. -/
def partRounds : Nat := 2 ^ 10
def partCalls : Nat := 2 ^ 28

/-- The classical envelope at `2^64` queries with completion `C ε` and `calls` verifier calls. -/
def classical (digestBits C calls : Nat) (ε : Frac) : Frac :=
  ⟨2 ^ 64 + C, 1, Nat.one_pos⟩ * ε + ⟨4 * (2 ^ 64 + calls) ^ 2, 2 ^ digestBits, Nat.two_pow_pos _⟩

/-- The bound of a flat join of `k` parts whose completion is `C ε`. -/
def flat (tier : Tier) (k C : Nat) : Frac :=
  let ε := Frac.twoNeg tier.rbrBits
  match tier with
  | .classical128 => classical 384 C (k * partCalls) ε
  | .everyday80 =>
    Frac.max (Dsig.Spine.qromEnvelopeAt 40 (k * partRounds) 256 ε)
      (⟨2 ^ 24, 1, Nat.one_pos⟩ * classical 256 C (k * partCalls) ε)

/-- One proof's bound. -/
def single (tier : Tier) : Frac := flat tier 1 partRounds

/-- The bound of a receipt of `k` parts joined by `form`. -/
def error (tier : Tier) (k : Nat) : Form → Frac
  | .inputs => flat tier k partRounds
  | .crossing m => flat tier k (m * partRounds)
  | .sealed => flat tier k partRounds
  | .naive => ⟨k, 1, Nat.one_pos⟩ * single tier
  | .tree n => ⟨n, 1, Nat.one_pos⟩ * single tier

/-- `log2 n` for a natural number of any size, from its top 53 bits. -/
def log2Nat (n : Nat) : Float :=
  let e := Nat.log2 n
  if e < 53 then Float.log2 n.toFloat
  else let s := e - 52; Float.log2 (n >>> s).toFloat + s.toFloat

/-- `-log2` of a bound. -/
def bits (f : Frac) : Float := log2Nat f.den - log2Nat f.num

def show2 (x : Float) : String := PlanTable.fixed x 2

/-- The rows of the table: a label, the number of parts, the forms. -/
def rows : List (String × Nat × List (String × Form)) :=
  [("one proof", 1, [("single", .inputs)]),
   ("slot receipt", 4, [("public", .inputs), ("as built: crossing 2", .crossing 2), ("sealed", .sealed),
      ("naive union", .naive)]),
   ("one seam (two slots and a certificate)", 3, [("own openings: public", .inputs),
      ("certificate: crossing 3", .crossing 3), ("certificate, sealed", .sealed)])] ++
  [8, 16, 20].map fun e =>
    (s!"window of 2^{e} slot receipts", 4 * 2 ^ e, [("public", .inputs), ("crossing 3", .crossing 3),
      ("sealed", .sealed), ("naive union", .naive), (s!"tree of 2^{e + 1} - 1 nodes", .tree (2 ^ (e + 1) - 1))])

/-- One line per row and form: bits at Classical128 and at Everyday80. -/
def table : List String :=
  rows.flatMap fun (label, k, forms) => forms.map fun (name, f) =>
    s!"{label}\t{name}\tk={k}\tclassical128={show2 (bits (error .classical128 k f))}\teveryday80={show2 (bits (error .everyday80 k f))}"

/-! ## Checks of the table's claims, in exact arithmetic -/

/-- At Classical128 a flat window of `2^20` receipts, joined by public inputs or by crossing claims
of three parts, is within a factor `1 + 2^-20` of one proof's bound. -/
example : error .classical128 (4 * 2 ^ 20) (.crossing 3) ≤ ⟨2 ^ 20 + 1, 2 ^ 20, by decide⟩ * single .classical128 := by
  decide +kernel

example : error .classical128 (4 * 2 ^ 20) .inputs ≤ ⟨2 ^ 20 + 1, 2 ^ 20, by decide⟩ * single .classical128 := by
  decide +kernel

/-- At Everyday80 the same window is within a factor `1 + 2^-6` (`0.023` bit, the QROM envelope's
`(2^40 + 2^32)^2`). -/
example : error .everyday80 (4 * 2 ^ 20) (.crossing 3) ≤ ⟨2 ^ 6 + 1, 2 ^ 6, by decide⟩ * single .everyday80 := by
  decide +kernel

/-- One proof meets each tier: `2^-127.99` classical (`2^-128` plus the completion and collision
terms), `2^-80` at Everyday80. -/
example : single .classical128 ≤ ⟨2 ^ 20 + 1, 2 ^ 20, by decide⟩ * Frac.twoNeg 128 := by decide +kernel
example : single .everyday80 ≤ Frac.twoNeg 80 := by decide +kernel

/-- The naive union over the window's `2^22` proofs misses `2^-107` at Classical128. -/
example : ¬ error .classical128 (4 * 2 ^ 20) .naive ≤ Frac.twoNeg 107 := by decide +kernel

end Dsig.Cost.Join
