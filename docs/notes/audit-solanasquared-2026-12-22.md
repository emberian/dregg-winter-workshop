# A cold reading of SolanaSquared (2026-12-22)

Someone who had not written it read the SolanaSquared ledger, its L1 vault and the `.zolean` floor checker, and wrote down ten findings. A second
reader then checked each against the code and the Lean statements. This note is the result: what held, what changed, and what did not hold.

**Read:** `dsig-solana-wire` (`vault_floor`, `claim_run`, `bridge_vault`, `wind_out`, `ledger_run`, `semvm/{machine,settle,key}`), the L1
program's `bridge`, `claims` and `semvm`, `panzk-zkvm`'s `solana_squared`, and in Lean `Zkvm/SolanaSquaredBook/{L1Vault,L1Claims,BatchSpan,WindOut,Program,Sound}`,
`ZkLean/{VaultFloor,VkRefinement,SemVmBook,KernelConsistency}`, `Zkvm/{BlindSequencing,ProofFission,PrivateL3Svm}`, `Pool/RoutedNullifiers{,Step}`.

| | Finding | Held? | Now |
|---|---|---|---|
| SSQ-01 | `Terms::begin` kept the numerals of the checker before | Yes, out of reach on L1 | Begins from zeros |
| SSQ-02 | `claim_run::open` and `Record::begin` kept what the bytes held; two closes did not wipe | Yes, out of reach on L1 | Begin from zeros; both closes wipe |
| SSQ-03 | A batch of more than 256 exits is proved and cannot settle | Yes | Refused when it is made |
| SSQ-04 | A committee member votes for another instance or epoch | Yes | Refused |
| SSQ-05 | A pool's receiver computes on terms and reserves Lean excludes | Yes | Refused |
| SSQ-06 | L1 reads messages the runtime does not | Yes | Refused |
| SSQ-07 | A child's order does not name the account that is paid | Yes | Named in the digest |
| SSQ-08 | A frozen vault locks accounts | For accounts with a floor. For keys L1 does not read the lock is older than the freeze | `ESCAPE` runs the program or one update of the treasury |
| SSQ-09 | A spend may name a late birth epoch | Yes | It names the validator's first |
| SSQ-10.1 | Members vote before a blind batch's fees have run | Yes, and nothing follows from it: an order that does not pay is left out | Lean says so |
| SSQ-10.2 | Two equal private calls show the same digest | No: each run's digest is salted. The salts repeated after 256 calls | A seed for each call |
| SSQ-10.3 | Pool orders and sealed orders are signed under one label | Yes; their lengths kept them apart | Two labels |

## What each was

**SSQ-01, SSQ-02.** Nobody could use either on L1. An account given to the program is all zeros, since the runtime lets an account change its owner only
then, and `open` is the one caller of `Terms::begin`. The code relied on that without saying so. Tests: `numbers_made_first_are_the_same_numbers`,
`open_wipes_dirty_head_and_record_begin_wipes_done`.

**SSQ-03.** The step book has no limit on exits and a settlement records 256, so an operator could promise a batch that no L1 transaction settles, and lose its
bond for it. A deposit that is paid back counts too. Test: `exits_past_settlement_cap_are_refused`.

**SSQ-04.** A member keeps where it stands by sequence number alone. A certificate of another epoch could lock it, or have it release. `Member::owns` compares
the committee, the lane and the round. Lean's `BlindSequencing` is about the votes of one sequence number of one instance, which is what this
makes true of the member. Test: `foreign_epoch_or_instance_cannot_draw_vote_or_poison_stand`.

**SSQ-05.** `Pool::take` and `replay` ask for Lean's `Terms.Ok` and `Pool.Ok`. Without them an unknown pool's rate stopped the receiver with a panic. Test:
`invalid_terms_or_overlimit_pool_are_refused_without_panic`.

**SSQ-06.** `claim_run` took lengths written in more bytes than needed or past 16 bits, and headers whose fee payer is read-only. Test:
`canonical_short_vec_and_message_header_bounds`.

**SSQ-07.** `Buy` names the shielded account, and an account whose floor no swap can meet is refused.

**SSQ-08.** `WindOut.no_permanent_lock_under_dead_committee` took "whoever may take the lamports" as a parameter, so it did not say that anybody may. For a treasury and
for a program's account with a floor nobody could: L1 settled their legs while the vault lived and had no way to pay them after the freeze.

The machine in `WindOut.lean` now has L1's own checks in that place (`Takes`):

* An account whose floor is a program leaves whole when the program runs on its settled state and its owner signs, which is what L1 asks of its legs.
* A treasury is paid by one update of its circuit after another. The owner signs each with the counts before and after, so it is good
  once. L1 keeps what the treasury was paid since the freeze.

| Theorem | Says |
|---|---|
| `who_could_move_it_can_leave` | Whoever could take lamports out of an account by a leg that L1 accepts can take at least as many out of the frozen vault |
| `frozen_treasury_keeps_its_floor`, `tooth_an_owner_does_not_empty_a_treasury` | No payment is more than the floor lets one update release |
| `treasury_has_a_next_update` | An admitted circuit has a next update from every count, and L1 can be shown it |
| `escapes_within`, `windout_solvent` | No account is paid more than it had, and the vault has the lamports of all of them |
| `unread_key_never_moves` | An account under a key L1 does not read gets nothing, and L1 accepted no leg of it before the freeze either |

The last row is where the finding did not hold. A post-quantum wallet, a guarded wallet, a pool, a shielded account, a payment channel or a private child in a
vault that L1 checks cannot be moved from the day it is made. The freeze changes nothing for it. Tests: `a_treasury_is_paid_by_its_updates`,
`a_floored_program_runs_once_more`, and against the L1 program `a_frozen_vault_keeps_the_floors`, `a_dead_committee_locks_nothing`.

**SSQ-09.** `RoutedVerifier::accept` requires the validator's first epoch, which its commitment has. That is a lower bound for every note it records, as Lean's `bornOk` asks.

**SSQ-10.1.** Lean's `blind_batch_is_a_kernel_batch` started from fees that all ran, and a member votes without running them. A node that assembles a locked batch
charges each fee and leaves out the orders that do not pay. `opened_batch_is_a_kernel_batch` now says that such a batch settles whatever its fees are, and
`unpaid_order_changes_nothing` that an order which does not pay does nothing.

**SSQ-10.2.** `prove_call`'s seed was a byte of the call's index, so calls 256 apart had one seed and one salt. Test: `no_two_calls_have_a_seed`.

**SSQ-10.3.** The labels are `solana-squared.pool-order/v1` and `solana-squared.order/v1`. The wallet and the receiver agree by `the_browser_wallets_signatures_are_the_receivers`.

## Looked for and not found

* **A span that settles and drops exits.** `Batch::flows` chains every exit it is told, `push_exit` refuses the 257th, and `is_whole` compares the chain with the
  proof's own output.
* **A floor's certificate taken for another statement.** `Checker::roots` writes the goal itself, with no imported hypothesis. The entry's public words are those of the
  sealed key. `satisfied` refuses a value past 64 bits, so an accepted witness is one over the naturals.
* **One private run answering two legs.** Each leg takes a nonce, and a run is of the account's data before and after.
* **Lamports read from the wrong place in a record.** Lamports are always the first balance.

## Open, and larger than a fix

1. **L1 reads three kinds of key.** An account under any other key in a vault that L1 checks holds what nobody can move. A proof on L1 of the claims
   themselves would let every kind settle and leave. Until then do not deposit to one there.
2. Taking the low 32 bits of an account key once let a deposit to a different address block account creation. The 2026-12-26 change hashes the whole key and follows
   shared digits through nested trees (`Places`, `Liveness.no_address_squatting`). Frozen-vault withdrawal records also use the whole key. Existing deployments need a new network to adopt this format.
3. **Published data rests on the quorum.** L1 checks what a batch did and not that its data can be had. Without the data nobody has the siblings an escape
   needs.
4. A treasury's numbers were unary in the kernel's statement, so L1 took none over 65,536. Closed on 2026-12-23: they are written by their bits (`VaultFloor.num`), and
   L1 takes any of 64 bits.
5. **A settlement records 256 exits**, and each is told to L1 again.
