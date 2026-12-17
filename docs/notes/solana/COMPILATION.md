# Compiling a Powercall across execution, evidence and recovery

15 December 2026 · Cycle proposal for the workshop
[Forelog](FORELOG.md) · [Interchain runs](HANDOFF.md) · [History cursor](../solana-history.md) · [Bank investigation](../solana-bank-binding.md)

**First decision.** Can two very different applications share an executable
account of what was authorized, what happened, and what someone can still
do after the original process disappears? Test that before designing a new
language. Start the interchain payment, public worker lease and independent
wallet exit experiments concurrently. Let the first two disagree about
time, privacy and evidence. That disagreement is part of the test.

Keep the existing Lair policy boundary. A Powercall is an external request
into the Lair. The Lair decides whether and how to act. An Anchorcall is
the outbound frame for reading roots, burning nullifiers, emitting
commitments and performing host IO. Specify which effects each host can
actually implement atomically. No frame can make two chains atomic.
Use the [existing ABI](../../../panzk/crates/panzk-zkvm/src/anchor_powercall.rs).

## Cycle 0.5 · What the scouts found

### A spent input can have two different explanations

On Persvati, the [signed D12 test](../../../dreggference/crates/dreggference-sdk/tests/support/pool5_short.rs)
forked one funded Token-2022 lease at slot 500. Two signed transactions
consumed the same input at the same first output index. The entire
152-byte marker account was equal across forks. The pool roots differed.
Each branch's recovery rejected the other tree. The test reports marker
equality so a future richer record can deliberately change the result.

| Operation in the measured run | Signed v1 packets | Bytes | Total CU | Peak CU | Fee in lamports |
|---|---:|---:|---:|---:|---:|
| Worker earns 5,000 and buyer gets 7,000 | 1 | 1,904 | 379,803 | 379,803 | 5,000 |
| Alternative buyer timeout for 12,000 | 1 | 1,904 | 234,466 | 234,466 | 5,000 |
| Worker exits independently | 80 | 283,588 | 30,523,830 | 1,072,952 | 400,000 |
| Buyer exits independently | 81 | 284,649 | 30,542,422 | 1,067,694 | 405,000 |

The collection and exits total 162 packets and 61,446,055 CU. Pool
liability returned to zero. These totals exclude funding and verifier
registration. The marker locked 1,422,400 lamports. Fresh keys and proofs
change costs. This run used the warm local program and verifier artifacts.
Reproduce with those SBF paths exported as DREGG_PROGRAM_SO and
DSIG_SOLANA_SBF_SO.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-sdk \
  --test pool5_payword102_and_relayer_litesvm -- \
  short_close_d12 --exact --ignored --nocapture --test-threads=1
```

An authenticated spent marker proves consumption. An adjudicator still
needs evidence of the split. A wallet needs the actual output position,
a current opening and a check for subsequent spending. Those are three
different requests to the compiler.

### A callback can be reconstructed after the event

The [reverse harness](../../../dreggference/scripts/reverse_origin.py)
currently builds its 48-byte bus value from the deployment, target scope
and invoice pin. The [forward fixture](../../../dreggference/crates/dreggference-sdk/tests/support/named_forward.rs)
commits a nonce under SOL-ETH1. The [reverse observer](../../../dreggference/crates/dreggference-sdk/tests/support/intent_fixture.rs)
creates a new Lair and replays an open view from the terminal observation.
These are useful isolated controls. Neither demonstrates survival of
the original externally funded Powercall through the chain journey.

### A valid computation can consume an unrelated starting heap

[SemVM](../../../panzk/crates/panzk-zkvm/src/sem_vm.rs) declares an
existential heap. The [payment regression](../../../panzk/crates/panzk-zkvm/tests/sem_vm_payment.rs)
already shows why accepting a genuine proof with a chosen fallback
pre-root is insufficient. Reuse the independent reconstruction of the
settled digest. Require a pinned book, successful outcome and exact input
and effect binding before an application can use the proof.

## Cycle 1 · Parallel experiments

The following are proposed work packets. Each produces something a
different experiment can consume. The team names indicate relevant
expertise, without reserving files or assigning other windows.

**Launch order.** Start A with the original request and B with the two
same-slot forks. C and D can use the current branch vectors immediately.
E and F work independently until there is a real capture. G measures the
existing exits before changing their proof shape. H starts from the
one-free-leaf case and two-controller fee race. At the first integration
review, swap producers and consumers. Do not wait for a general theorem
or a new proof system to test recovery.

### A. Compile the actual request and retire duplicate assembly · Solana, market

1. Select the wrapper deployment and policy before order construction.
   Freeze both chain identities and scopes, typed payout address widths,
   recipient commitment, amounts, fee bounds, privacy choice, deadline,
   nonce, caller, method, callback and applicable era. Keep secret invoice
   material outside the public request. Include a domain and an explicit
   version for the projection.
2. Commit the independent fields first. Exclude the bus and every field
   derived from it. Allocate the real SoonId, compute the canonical
   `request_port_commit48`, insert it in the 376-byte terms and derive
   intent ID, PDAs, calldata and wallet approval. Detect cyclic dependencies
   at construction. Verify the full bus, including the last 16 bytes.
3. Let the SDK emit both packed terms and the ABI. Compare with the old
   Python encoder and the independently deployed contract before deleting
   duplicate production assembly. Keep independent vectors with asymmetric
   integers, 20-byte ETH payees and two SOL keys differing only in their
   upper 12 bytes. Never quote-match a standby by the original solver key.
4. Persist the original request, approved bytes, authenticated funded
   observation and callback handle before relying on a reply. Use a
   zero-local-asset observation for externally escrowed funds. Model the
   local callback expiry independently from chain time. Reattachment may
   create a new observation tied to the original right. It must never
   create another reservation or make a local refund spendable.

**Run** `scripts/check-solana-intents` with a directory rotation,
two recovered controllers, lost funding reply, lost terminal reply,
expired local watch and replacement solver. Restore from an independent
guard and refetch state. Require one debit, one authoritative outcome,
a separately observed collection when needed, and an independent exit.
The SDK already distinguishes pending collection in
[resume_reverse](../../../dreggference/crates/dreggference-sdk/src/payment_intent/reverse.rs).
A clock advance or a missing archive must never manufacture evidence.

### B. Recover a worker without transaction history · Solana, market

Race three readers on the same fork pair. Use the existing successful
transaction plus tree, enumerate candidate ticks against an authenticated
tree, and prototype a typed public close record. A matching public
commitment alone may have been appended by somebody else. Demonstrate
what the reader knows when a third party deposits a lookalike output
before the real close. Require a unique authenticated association.

The existing [record](../../../dreggference/crates/dreggference-wire/src/anon_pool.rs)
zeros seven tail bytes. Test two tag bytes, one tick and the actual first
append index as LE32. Preserve the meaning of ordinary nullifiers. Review
all readers and repackers, distinguish an unknown record from a timeout,
and keep this disclosure confined to the already public short lease.
Use [ShortClose::outputs](../../../dreggference/crates/dreggference-wire/src/pool5_short.rs)
to extract one pure calculation over lease, funding index and tick.
Take the append position from the committed insertion. Compare custody,
rent and CU against keeping a separate receipt.

Delete transaction history, sponsor and original service processes.
Reopen the buyer and worker separately. Try fractional, zero and full
payment, changed append order, missing tree, spent output, a stale path
and competing submission. Hold the one-packet close and unchanged rent
as the first target. If a new record buys no authenticated recovery,
keep the current format and document the irreducible archive dependency.

### C. Compile one decision into more than one backend · Solana, proof

Use [Order::accepts and Outcome](../../../dsig-v2/crates/dsig-solana-wire/src/row_order.rs)
as the differential reference. Generate a pure decision over the exact
101 bytes, expected intent and deadline. Compare Lean evaluation, emitted
sBPF, a Lean-emitted SemBook and the checks inside
[ReverseOrigin.relay](../../../dreggference/scripts/ReverseOrigin.sol.in).
Keep deployment and account authentication as explicit inputs to the
caller. Extend to invoice, scope, amount and deposit commitment only after
the pure branch agrees. Require actual integration into two consumers
and remove a duplicated decision before generalizing.

Run fill at expiry, expiry one second later, overflow at the u128-to-u64
boundary, swapped endianness, wrong kind, zero payer, wrong payee width,
wrong scope and a changed invoice. Compare acceptance, returned bytes,
failure class and resource use. Produce a genuine proof over a different
heap with the requested fallback and demand refusal by the receiver.
Replay the identical old outcome after a lamport top-up. It may be
observed again and cannot authorize another deposit or payment.

Start with [SemDSL](../../../panzk/lean/PanZk/Zkvm/SemDsl.lean) and
[PaymentBook](../../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean).
Use a length-delimited, domain-separated digest of the exact approved
request, deployment, authenticated inputs and effect. Recompute the
expected public digest outside the prover. Pin the entry, version and
outcome. Keep the full variable-length Keccak absorption where needed.
A fixed 64-byte hash cannot stand in for the 376-byte terms.

### D. Test the semantic bridge before embedding a VM · Solana, proof

Pin the actual trjitt and LeanSVM revisions, runtime, loader and feature
set. The local trjitt reference uses Lean 4.37.0-rc2 and the older
Persvati tree uses 4.36.0. Exchange exact byte fixtures before attempting
a combined build. Run a syscall-free generated kernel through trjitt
`Lcnf/LowerToSbpf`, LeanSVM `Verify/DiffOracle` and the pinned runtime.
Check loaded text, input serialization, return, writes, status and CU.
A compiler theorem about emitted code does not certify a separate Rust ELF.

Next replay [settle_order](../../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs)
with explicit Clock bytes, program-derived addresses, rent, memory,
Keccak and system-program CPI. Replace trjitt's deterministic default
Clock for this experiment. Exercise a prefunded marker, failing deposit,
a failing later instruction, insufficient CU and a successful transaction.
A transient marker during execution cannot justify payment. Tie every
surviving effect to transaction commit. State the remaining premises of
LeanSVM's step refinement and costed liveness lemmas, including safe steps
and raw halting. Compare specialized decision, trace checking and full
interpretation on the same cases. Stop broad VM work if the missing
obligation is actually bank authentication or host atomicity.

### E. Get one independently checkable bank witness · induction, Solana

Follow the [bank contract](../solana-bank-binding.md). Capture a private
Agave fork including the workshop program, complete pre/postimages of
changed accounts, fees, sysvars, rewards, signature count, parent inner
digest, raw parent lattice vector, child bank and footer. Compare against
the independently frozen bank. Hand off the precise 197-byte record and
policy digest. A matching public footer and an unrelated synthetic delta
cannot be joined. Keep replay from authenticated state as the competing
route if the signed-difference assumption cannot be justified.

Try a missed creation followed by an ordinary credit to the marker.
Check whether a later positive change recovers the exact historical
outcome. Retain the original outcome time and test an intervening program
upgrade. A policy accepting this route needs deployment history or an
independently pinned immutable implementation. Reject cancellation,
missing sysvar, duplicate key, wrong fork and changed postimage. Never
interpret absence from the list of changes as proof of absence in state.

### F. Price complete bank arithmetic · proof, induction

Reuse [BLAKE3 compression and XOF](../../../panzk/crates/panzk-xorand/src/blake3.rs).
For a 101-byte live account the encoded image is 174 bytes. Two internal
blocks and 32 root output counters give 34 compressions, or **382,976
unpadded rows** at 11,264 per compression before wiring and accumulation.
This is a structural estimate. The plain digest statement exposes too
few output bits. Bind the common chaining value, 46-byte final block,
length, flags, all counters and all 512 output bits per counter. Consume
all 1,024 wrapping u16 coordinates. Check the independent native XOF,
including a change to a high word, a duplicate counter and a spliced
chaining value. Add multi-chunk accounts before projecting block cost.

Compare the existing XOR/AND circuit, a specialized shared-root schedule
and a public computation with no hiding requirement. Measure one real
marker, the full changed set and multiple requested outcomes from that
same bank. Count proving time, peak RSS, raw and padded rows, complete
proof bytes, verifier work and archive retention. Authenticate the
resulting root inside a separate local verifier-gated adapter. The current
signer path stays a labeled control. No witness, no credited root.

### G. Attack the price of independent exits · Solana, settlement

The new short-close run spends over 99% of collection-through-exit CU on
the two private exits. Start there alongside the compiler work. Trace
the two actual proofs through staging, bank evaluation, opening and
vault execution. Compare a solo specialized schedule, an optional shared
public calculation, and consuming the note directly in another authorized
purchase. Report onward spending separately from cash withdrawal.

Borrow the [16-wallet experiment](../p3-joint.md) as a test design.
Compare the same proof bytes across eligible standalone and shared
routes. If a different proof family is required, fix the application
statement and report the change in assumptions. Include both JSP2 and
legacy D12 workloads without combining their measurements. Price widths
1, 2, 8 and 16, registration, all cranks, peak signed bytes, peak CU,
temporary and permanent rent, sponsorship fees and lost submissions.
Let one row go stale, remove the assembler and let a different party
finish from public inputs. No worker should need the buyer's witness,
a new signature or another order to exit. Keep direct P3 experimental.

### H. Compile progress and economic obligations · market, Solana

Prove the local effect law on the two actual branch tables. Then prove
that the admitted host preserves the action an owner needs, including
capacity, rent, account locks and compute guards. With one free Pool5
leaf a partial collection needs two appends and timeout needs one. Test
all-or-nothing rollback at the second append and a completely full pool.
Compare reserving capacity at funding against an alternative exit. If
neither works, expose the capacity precondition to policy and UI. At
the expiry slot both closes can compete. Do not promise worker priority.

At each durable state list the enabled actions, conflicting writes,
remaining successful steps, live capital, at-risk fees and required
external cooperation. Prove conservation and no double consumption over
arbitrary prefixes. Bound useful steps with a decreasing rank. State
the additional scheduling, inclusion and evidence delivery hypotheses
for eventual progress. Even an arbitrarily long finite run of unrelated
actions can defeat a claimed wall-clock bound under justness.

Exercise [the current funding limit](../../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
with two controllers racing to recover the same authorization. It caps
one attempt. Journal each fee exposure before dispatch, distinguish an
identical retransmission from a newly chargeable transaction and require
sunk fees plus maximum remaining simultaneous exposure to fit the user's
cap. Measure payment, refund, abandoned verification and replacement
relay as separate outcomes. Test this accounting with adaptive schedules
and explicit utilities. Keep UC simulation, incentive compatibility and
unconditional earning outside the claims of these tests.

## Cycle 2 · Join evidence without duplicating rights

Exchange small, versioned fixtures rather than a shared compiler rewrite.
The producer emits approved request bytes and deployment policy, the
authority and clock behind each observation, the exact pre/post roots,
committed or rolled-back effects, the obligations left to the receiver,
and costs by actor. Omit secrets. Keep original byte encodings alongside
decoded values. A second process derives expectations independently.
Record every caller-supplied assumption, including any answer supplied
by the harness.

| Join | Acceptance test | Failure changes the plan |
|---|---|---|
| A + C + D | The original live Powercall and deployed branch agree with the generated decision on both outcomes. A later failure rolls the writes back. | Retain a pure predicate compiler and isolate host effects until refinement closes. |
| B + H | A cold worker identifies the split without a transaction archive. Capacity loss is either covered or explicitly reported. | Preserve the archive or reserve capacity. Never infer the split from the consumed input. |
| E + F + C | One accepted chain head, one exact changed-account proof and one pinned program policy justify the same leaf seen by the paying host. | Keep the trusted-reader control visible. Measure replay and alternative attestations separately. |
| A + B + G | First solver, sponsor or assembler disappears. Remaining parties can reconstruct evidence and complete each independent exit at a stated cost. | Keep the direct route. Disallow shared plans that require a returning witness holder. |

Use [the evidence planner](../evidence-plans.md) to compare admissible
plans only after policy has excluded unavailable witnesses, unaccepted
trust roots, disclosure violations and unpayable routes. Test one shared
bank ancestor feeding a payment and a lease through a Join of a tree registration of the recursive cycle (`Cycle::register_tree`).
Substitute a different bank or deployment, present a child twice and
consume one right independently before the join. A fact may answer
multiple queries. An escrow, nullifier or payout may be consumed once.
Price the terminal verifier separately on each target. Receipt delivery
and cold native verification do not establish EVM or SBF acceptance.

## Cycle 3 · Earn the abstraction

Try a held-out operation such as a paid inference tick recovered after
controller exit. Require a new consumer to use the existing request,
evidence, effect and recovery machinery without copying a protocol
decoder. Count handwritten decisions deleted, assumptions discharged
and cost on identical workloads. If only the evidence boundary transfers,
share that and keep distinct runtime compilers. If emitted sBPF and guest
semantics both transfer, promote that common subset into a compiler pass.

Order the review by what became executable, what can be recovered after
deletion, and what still requires an authority. Keep Everyday80 as the
demo control, retain stronger explicit controls, coordinate shared files
and one warm build per target through xbus, and execute the Solana work
on Persvati with DSIG_THREADS=2 and at most two build jobs. No public
transactions, real keys or deployment are part of this cycle.
