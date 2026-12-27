# Restarting a delegated inference lease

Lean [generates Rust functions](../dreggference/crates/dreggference-lease/src/program/generated.rs)
for voucher delivery, collection, expiry and cold relay. Each function calls
a typed host effect and branches directly to a continuation. The compiler
shares common tails through ordinary function calls. A worker chooses
when to close the lease and which cumulative voucher to use. A relay can carry out that one signed
choice after the worker disappears. Its operation type excludes signing,
selection and legacy reconstruction.

## Check or inspect

Use Lean 4.37.1 via elan and Rust. The compiler gate checks the
same functions and tests as the lease crate against the standard library.
From the project root on a private build host run

```sh
swarm-build taskset -c 4,5 cargo test -j2 -p dreggference-lease --lib program::tests
swarm-build taskset -c 4,5 cargo test -j2 -p dreggference-lease --test absence -- --nocapture
swarm-build activities/build.sh --check
activities/.lake/build/bin/activity report
activities/.lake/build/bin/activity inspect worker -finished -early +earned
activities/.lake/build/bin/activity paths
```

The inspection above stops at `pin`. Signs indicate returned Booleans.
If an RPC fails the Rust `?` propagates the error without calling either
continuation. A restart begins at entry and rereads durable evidence. Use
`activities/build.sh --write` after editing a Lean program to regenerate
the functions.

The [Cargo test](CheckRust.rs) interrupts every native dispatch and
retries each prefix with both answers. Every visible worker prefix must
agree with the independently generated observer. That observer runs only
in tests. Cargo compares every path to the Lean source's `paths` and
invokes Lean to check the recovered trees against the original programs
with `decide +kernel`. The compiler gate also compares the emitted file
to the shipped file byte for byte and audits the proof dependencies.

That the two generated Rust files are what the programs print is checked by
[EmittedRust.lean](EmittedRust.lean) in every build of this project.

## What the proofs say

* [ChargedProjection.purchase](ChargedProjection.lean) composes the
  [authorized Bushel charge](charged-bushel.md), the compiled delivery
  program, the bank's authenticated statement and the detached reader.
  [ChargedLease](ChargedLease.lean) keeps an ordered history of the local
  debit and the external transfer. A successful external collection is
  observed at the bank. Publishing a local receipt file is a separate
  step. The two effects may be separated by a crash.
* [LeaseArguments](LeaseArguments.lean) proves that encoding all nine
  Bushel fields and the lease, times, choice and optional answer executes
  exactly the typed decision at the later of the two clocks. It assumes
  digest strings disjoint from the absence markers. Rust constructs these
  fields and authenticates the underlying records. The emitted decision
  executable is built and pinned by Cargo. To relocate it, keep that exact
  build's `OUT_DIR/decision` and set `DWW_LEASE_DECISION` to its absolute
  path. The independent `lake build lease-decision` target exercises the
  same source and may produce different executable bytes.
* [Statement](Statement.lean) shows why a retained transaction does not
  settle the question of how much of the deposit is still refundable.
  `reconcile` connects a confirmed transaction in an ordered history to
  the exact local debit, including the zero new debit upon lapse.
* [Conditional](Conditional.lean) is the executable decision for an armed
  request. The Rust [host](../dreggference/crates/dreggference-lease/src/host.rs)
  authenticates the payer's offer, observer and reply, and rereads live
  funding. It passes the corresponding digests, counters and clock
  observations to the compiled Lean function. The [build](../dreggference/crates/dreggference-lease/build.rs)
  checks the proofs and pins the executable's SHA-256 in the Rust host.
  The proofs cover the temporal choice, its connection to delivery and
  the post-commit use of retained evidence without another model replay.
  The host must implement non-replacing writes on a single ordered journal.
  See the [native exercise](../docs/notes/conditional-projection.md).
* [Core](Core.lean) compiles finite, Boolean-branching requests with shared
  tails. It preserves traces, host state and verdict, including prefixes and
  interruption after a host effect. Each invocation is finite. A supervisor
  may restart it arbitrarily often.
* [Native](Native.lean) links the compiler's graph into direct calls.
  `native_correct` proves equality with the source's relational semantics
  for any host, including an interrupted operation that changed host state.
  `native_execution` connects this result to the compiled execution rules
  used by the lease proofs. The numbering serves only to name functions
  while compiling.
* [Delivery](Delivery.lean) orders durable earned credit before ACK.
  [Lease](Lease.lean) defines worker and relay admission separately.
  [Projection](Projection.lean) reconstructs the visible schedule under a
  specified observation policy. Hiding the legacy wire probe works.
  Also hiding whether the transaction is known leaves indistinguishable
  histories requiring different next operations. This result quantifies
  over Boolean schedules and says nothing about payload secrecy or latency.
* [Safety](Safety.lean) checks the actual compiled guards. [Recovery](Recovery.lean)
  proves that retries preserve one published selection given a serialized,
  stable journal and the stated host semantics. [Handoff](Handoff.lean)
  compares the two entries when admission succeeds and subsequent replies
  agree. It also exhibits a cold jump that would send uninitialized data.
* [Settlement](Settlement.lean) settles a SolanaSquared batch on L1 by a payer
  who may stop at any transaction, or be replaced by another when the
  operator's lease lapses. `sent_when_allowed`, `ends_clean`, `work_is_kept`,
  `early_once`, `one_account` and `settled_once` hold of any history of interrupted attempts while others
  move the vault, and `restart_settles` says one attempt that L1 answers is enough. A payer who settles batch after batch keeps the
  account of the work (`next_batch_goes_in_the_same_account`), and the settlement goes out while the work is still landing.
  solana-squared-node compiles the [generated functions](../panzk/crates/solana-squared-runtime/src/l1_settlement.rs);
  its [driver](../panzk/crates/solana-squared-runtime/src/l1_settle.rs) answers the operations, and
  its tests stop it at every transaction of a run and of a proof's check against the real program.
* [Resources](Resources.lean) bounds fresh gas authorization by 2 × 10¹⁵ wei
  on selection and zero on reconciliation. A retry can still incur the
  original fee. A terminal success can mean an empty lease or expiry.
  Require a confirmed receipt and the safe paid tick to assert payment.

The Rust compiler, the Lean printer of the generated functions (checked
by the Cargo test, not proved), the code that records the calls and the
physical host operations still require trust. The schedule comparison includes neither
cryptographic payload verification nor filesystem behavior. No proof covers
rollback of the operator's whole disk, competing signers, network progress
or correctness of the inference.

## Private handoff

The selected transaction is an exercise of authority. Keep the signed
bytes private and authenticate the selected hash independently. Once a
copy has left the signer, the absence of a transaction at one RPC
provider cannot establish that no future submission is possible.

On persvati the native check audited 54 theorem dependencies for the
activity compiler and lease programs plus 11 for conditional decisions, compared
335 terminal traces and 331 interrupted dispatches, and checked 64
capacity cases including maximum-width values. A stateful callback test
preserved one selection after losing the publication reply, interrupted
the hidden wire probe, then restarted and broadcast once without signing
again. In a scratch copy we reversed the ACK branches and lowered the
lifetime budget by one wei. The Lean kernel rejected both changes.
The [buyer cuts](../docs/notes/conditional-inference.md)
explain what a handoff can and cannot achieve before the final voucher exists.
