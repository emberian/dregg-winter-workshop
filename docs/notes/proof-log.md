# PanZK proof log · 15 December 2026

A contributor finds a better proof or implementation. Can a stranger
reuse it inside a larger proof, can a Lair decide whether it justifies a
change, and can the contributor get paid once? We have exercised those
operations separately. The next work is to connect them without replaying
every dependency or delegating the receiver's choice of authority.

## Forelog

**The next integration test is a fork in a payment history.** The
[working journal](semvm-journal.md) records two authenticated computations
from the same 100-unit account. One ends at 82 and one at 58. Order is
checked. Money has yet to move. This is an unusually useful fixture
because the journal should accept exactly the evidence that a sequential
payment consumer should refuse.

1. Register how an application statement identifies an operation, its
   old and new state, and any observable effects. For the payment book
   check the actual sponge over the account endpoints, entry, amounts
   and pre-root. Add a real successor starting at 82. Keep the sibling
   starting at 100 as a control. Check both against the same receiver.
   The general journal must still work for stateless applications.
2. Have the receiver consume one checkpoint under Lair policy. Race the
   siblings, restart after the winner, then retry both. Require one
   advance, one settled effect and a usable next checkpoint. Check the
   same rule through Anchorcall or Powercall, including any authority
   that changed while the work was parked.
3. Independently derive the local child claims inside the book while
   keeping the native verifier as a differential reference. Start with
   the [entry WordAnd producer](guest-claim-transfer.md). Bind its
   challenge locations, transferred weight, value and matrix source to
   the very transcript and bank the opening consumes. Remove each host
   input only once the guest can derive it and a changed input fails.
4. Price those changes together with the induction lane's
   [tiled bank](guest-bank-tiles.md). Start with the actual 27,539-mask
   q31 payment parent, then the q32 predecessor. Charge setup, Arena,
   peak memory, proof time, cold decision, registration and complete
   receipt. Keep the existing route as a matched control.

These are parallel questions. The first two establish what a receipt
may be used for. The other two establish which parts of its verification
can afford to run inside another proof.

## Horizonlog

| Frontier | Evidence required to close it |
|---|---|
| General induction | From acceptance of the serialized parent derive the registered local rule for each reachable vertex, with ordered child imports and quantified failure bounds. Connect the [ranked DAG theorem](guest-induction.md) and [journal theorem](semvm-journal.md) to that derivation. |
| Recursive capacity | Produce a registration closed under its own successor calculation for every admitted shape. Include the transcript, sparse queries, bank, routes, matrix groups and terminal verifier. Bound public proof size and decision cost independently of depth within a declared budget. |
| Joint hiding | State what shape, lengths, reuse and public claims reveal. Account for all parent and child observations together, including repeated openings and shared masks. Supply a joint argument before relying on privacy. |
| Proof linking | Let independent producers change the realization of a shared theorem. Reuse it in two branches, discharge both imports and deliver a recursively checked conclusion to a cold consumer. Pin the theory and remaining assumptions. |
| Certificate search | Search across direct execution, shared terms, verified rewrite or unification witnesses, sealed imports and recursive wrapping. Rank complete feasible plans under the recipient's requirements and distinguish measured cost from a proved bound. |
| Sovereign upgrades | Two Lairs use independently evolving proof libraries to evaluate one proposal. Require a checked bridge for each imported meaning, continuity for live work, and a separate argument for any promised cost reduction. |
| Availability and settlement | Recover after publisher exit, check the exact requested conclusion under local policy, and price settlement of that result. A committed release identifies bytes. It cannot supply a missing premise, promise retention, or authorize a payment by itself. |

The [transparent Sheetpan construction](general-induction.md) already
recurses over a registered flat word relation. The hiding SemVM path
covers richer programs and still carries native obligations. A 36-byte
application head and a repeated q32 width do not establish the
history-independent verification criterion in the
[Mina technical whitepaper](https://docs.minaprotocol.com/assets/technicalWhitepaper.pdf).
We have no basis for claiming superiority over Mina.

## Aftlog

* **What moved into recursion.** The [reflected zkLean upgrade](fp-pcs.md)
  produced a 1,484,312-byte parent. The two independently produced HOL
  proofs used two guest opening checks and folded 44 matrix claims into
  22 groups. The [positional compiler](guest-routes.md) reduced dynamic
  call sites from 53 to 17. Its 1,869,032-byte HOL parent still costs
  more to transmit than the 1,106,400-byte sealed inputs. With both
  derivations available, a direct 607,784-byte bundle was cheaper.
  Availability of private derivations changes the best plan.
* **What generalized.** The [successor calculation](successor.md) takes
  verifier-owned program, statement, shape and profile. A shared
  [journal checker](semvm-journal.md) handled eight independent cases
  across four applications. A separate two-entry registration checked
  the payment predecessor and next leaf inside the guest. The latest
  receipt reopened across machines using a 36-byte expected head.
  Reversing the statements failed. This route remains experimental.
* **What induction gives us.** The [five-step control](fp-pcs.md#five-steps-with-factored-slot-arithmetic)
  reached 33,169,142 words and 29,335 masks on both final steps. Receipt
  bytes still differed. Lean checks arbitrary finite history arguments
  with explicit local-failure and collision alternatives.
  [Counter refinement](guest-refinement.md) connects actual evaluation
  and projected descriptor checks under extraction hypotheses.
* **Who decides.** [Three Lairs](funded-upgrade.md) admitted the same
  replacement under different Lean, HOL and local bridge requirements.
  One waited for a reservation, installed the replacement and paid 25
  units. Recovery after payment delivered the parked answer once and
  allowed one spend. Local [Live Image ML](live-image-cut.md) forks
  produced identical updates with different permission histories. A
  receiver needed that history to decide delivery.
* **Where sharing helped.** [Seven HOL articles](hol-support.md) gave
  18,907 substitution requests. Sharing across environments cut rows
  from 94,692 to 58,044 and saved 612,188 live bytes after summaries.
  Host checking slowed from 0.499 to 0.851 ms. The experiment has yet
  to earn a place in the proof kernel.
* **What already composes outside recursion.** A [repository](proof-repository.md)
  admits multiple realizations, a [HOL linker](math-linker.md) consumes
  sealed conclusions and a [diamond](hol-diamond.md) reuses one parent.
  [Local paid pickup](proof-delivery.md) separated the theorem award
  from the recovery award. These were separate runs. They did not settle
  a recursively linked mathematical proof.

## Backlog

| Work item | Decisive check |
|---|---|
| Remove reference-dependent public framing | Derive each run header and omitted public zero check from the registered SemVM layout. Compare every offset against all eight recorded inputs and both payment parents. |
| Close bank and matrix derivation | Cover ragged regions, pointer links, channels and remaining producers. Derive absolute predecessor ordinals and compare every source and coefficient to native verification, including zero challenges. |
| Select routes before issuance | Compute the [complete successor budget](successor.md) before spending prover time. Refuse a same-width substitution with the wrong layout, query schedule or slot capacity. |
| Compile proof sharing | Connect [spine certificates](math-unification.md), [rewrite chains](math-rewrite.md) and projected substitutions to a real article. Measure whether crossing a padding boundary repays the extra checked lookups. |
| Keep setup deferral honest | [Akita setup deferral](akita-setup-deferral.md) shifted work but lost on native time. Count the final exact decision and retained state. Different challenge weights and witnesses forbid simply summing both sides. |
| Test receiver economics | Compare a direct bundle, downloaded sealed inputs, one recursive result and cached dependencies for the same deliverables. Include recovery traffic, registry reuse and settlement costs. Keep [direct payment settlement](direct-p3-payment.md) as a separate control. |
| Replace assumptions with proven exports | Pin elaborated types, dependency closure, theory and selected policy across releases. Recheck affected dependents when an assumption is discharged or a bridge changes. |

Keep a counter for width regressions. Judge new mechanisms on a named
consumer and a case where that consumer must decline the result.
