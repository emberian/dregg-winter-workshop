# Architecture and trust

What runs where, what is proved about it, and what each person keeps when everybody else is gone.

## The pieces

```text
Solana (L1)     vault program: the funds, one 50-byte state root, the queue of entries, stakes
                  ▲ checks a proof of the batch
Solana² ledger  sequencer or producers → committee → provers → whoever settles
                  ▲ settles in one payment of its parent
Child ledger    an account of Solana² whose state is another ledger's root
```

In a vault that settles by a proof, that one proof is of the children too: a prover takes in the proof of what each did, at any depth, and Solana takes nobody's word for a child either ([Ledgers inside ledgers](ledgers.md)). Such a child has accounts under one-time keys.

* The **vault** is an account of the program `solana-squared-sbf`. It takes deposits into a queue, settles batches in order, and pays the exits that a settled batch names.
* The **ledger** records accounts under keys, including hash-based one-time keys, Ed25519 keys and treasuries. Check the manifest before sending [a Solana program account](solana-programs.md#before-you-send-anything-but-sol).
* A **batch** is a run of one program, `solanaSquaredStepBook`, which Lean emits. The program reads the actions and the old state and writes the new root.
* A **committee** or the **stakers** say which batch is next and that its data is published.
* **Provers** make the proof of a batch. Anybody may bring a proof, and a wrong one is refused from anybody.
* A **watchtower** keeps the operator's promises and hands evidence of a broken one to Solana. A **light client** checks certificates and answers wallets.

## Two kinds of vault

Every network settles by proofs, and `keygen` makes its vault for the `venues` room. The vault's rule is fixed when it opens. The committee orders batches, certifies data availability and opens sealed orders. Its signatures alone cannot settle a batch.

Two programs can settle a proof. Which one a network uses also determines what can leave it when it stops.

| | Checks proofs itself | Beside a verifier |
|---|---|---|
| Made with | `keygen` by default, or `--vault checks` in the staging script | `keygen` where the environment names the batches' circuit, or `--vault custody` in the staging script |
| Program | `solana_squared_sbf.so`, in Rust | `vault_node.so`, seven instructions written in Lean, with `last_proof.so`, `stake.so`, `trampoline.so` and, unless its operator names another circuit for the way out, `escape_item.so` |
| Which networks | Local proof networks by default, public Devnet and the network of several producers that takes its place | No public one. A local network [has settled a batch](../mainnet-evaluation/last-proof-settled-batch.md) |
| Solana checks | The proof of the whole batch, the queue, the totals and the quorum's signatures | A receipt of the verifier for a proof of the whole batch, the queue and the totals |
| A dishonest quorum can | Stop or delay batches or withhold data. It cannot settle a false state | The same |
| Without the quorum | **Nothing settles** | After the force window anybody may settle a proved batch that takes in the queue |
| Cost of a batch on Solana | [Some 24 times as much](monitoring.md#what-it-costs) on Devnet. [Batches that wait](provers.md#when-more-batches-come-than-solana-takes-one-by-one) share one proof | [2.46 million units in 64 transactions](../mainnet-evaluation/last-proof-settled-batch.md), on a local chain |
| Accounts | Public accounts under one-time and Ed25519 keys, a shielded pool, takers' orders at the pools and the house's book, ledgers inside. No Solana programs, agents or contracts | Public accounts without private notes |
| Theorems about its program | None. It is tested against the Lean program | Those of [what is proved](#what-is-proved) |

Run `solana-squared vault --manifest network.toml` to identify your vault. A vault beside a verifier lists `last_proof` among its programs. Both report `proof` in the `settledBy` field of `GET /network`.

## What is proved

For the seven-instruction proof vault, start with [what a settled batch proves](../mainnet-evaluation/settled-batch.md).
It follows the receipt to the verifier and lists the extra evidence needed to apply the ledger laws.
The step-book results below start with a run. The vault-model and full-program results have their own starting points.

| Statement | Lean | Of what |
|---|---|---|
| Given the starting ledger, logged hashes, matching deposits and required signature and claim checks, a step-book run gives kernel actions between the roots or a ledger hash failure | `SolanaSquaredBook/Sound.settles`, `settles_with_claims` | the step book |
| Supply changes by deposits less exits. For assets the vault counts, its balance changes by the same amount | `PrivateL3Svm.supply_gains`, `SolanaSquaredL2.solanaSquared_zero_inflation` | successful kernel runs |
| Starting from zero supply of a bridged asset, total exits cannot exceed deposits | `SolanaSquaredBook/Reserve.tokens_covered` | `Batches` with matching kernel runs and a valid final ledger |
| An existing verification-key account keeps its floor and changes only by its own key, a consented upgrade or a deposit | `SolanaSquaredL2.vkAccount_needs_its_key` | one successful kernel action |
| When each starting verification key has a history from the key that named its address (`AllHomed`), a run projects to a ledger of balances and preserves that property | `SolanaSquaredIdeal.every_run_is_ideal` | the ledger's rules |
| After the deadline, an entry has been taken in, has been returned or can be reclaimed. While it waits, the start of the lease stays within the bound known at posting | `SolanaSquaredBook/Boundary.taken_or_returned`, `lease_counts_from` | the vault's model |
| Outside a ledger hash failure, the vault covers remaining entries, exits and account balances in lamports | `SolanaSquaredBook/WindOut.windout_solvent` | a reachable vault with a ledger under its root |
| Under the run and slot bounds, a vault and its records match a reachable model state unless a hash or record-address exception occurs | `SolanaLift/Vault/ProgramWorld` (`every_handler`, `the_closed_world`) | the full emitted sBPF file with one copied account buffer |
| The voter, signer journal and one-time-key guards agree with their specifications on encoded inputs within their word and length limits | `PanZk.Zkvm.HonestCoresCSound` (`recordOnce_is_answer` for a valid journal, `signsOnceDecideC_eq_model`, `voterDecideC_eq_model`, `holderRecordDecideC_eq_model`, `holderPlanC_eq_planned`) | `HonestCoresC` linked into `solana-squared-node` via `lean-c-link` |
| For inputs shorter than 2⁶⁴ bytes and digest widths from 1 to 2³²−1 words, the parser accepts exactly what `decodeProof` decodes and recovers its reads | `Dsig.Verifier.BinPcsBytesCSound` (`parse_iff`, `parse_reads`) | `BinPcsBytesC` linked into `dsig-binfield` via `lean-c-link` |
| For a successful Surface compilation with matching memory layout and format bounds, checking the encoded circuit on the computed witness agrees with bounded execution without calls | `SolanaLift.Surface.Program` (`compileSlab_iff_meaning`, `compileSlab_check`, `compileSlab_runWords`) | the SLBC circuit and witness computed from the compiled definitions |

### The vault that Lean emits

`solana-lift/lean/SolanaLift/Vault` writes a vault program of 38 instructions as an sBPF file: 24 of the vault, and 14 by which L1 establishes the claims that a proof leaves. Its proofs start from the bytes of that file and a memory that has all the accounts in one copied buffer, and end at the model: whatever anybody sends, a run that succeeds is a move of the model, or none. Of the 14 it is proved that they leave every vault and its records alone, and of one, by which a leg is shown by a proof, that the claim it establishes is that leg's; not yet of the others.

**Solana does not lay accounts out like that any more.** Since `virtual_address_space_adjustments` and `account_data_direct_mapping` are on (Devnet from slot 463,536,000, mainnet from 473,472,000) each account is a region of memory of its own. The program is tested with both on. What goes through in that layout goes through in the older one too, with the same units and the same accounts afterwards: `SolanaLift/Layout/Transaction` (`instructions_today_are_the_older_ones`), about all instructions of a transaction and everything that they invoke. It leaves out by name programs whose file is of sBPF v0, a few of Solana's own programs, the calls that compute on curves and big numbers, and programs that shorten an account and leave bytes behind its end. What else they take as given is listed in [the note on the closed world](../notes/solana-squared-closed-world.md).

**The vault on Devnet is the Rust one**, and so is that of every network but one beside a verifier. No theorem here is about it. The two agree on every transaction of the test `tests/lean_vault`, and that is a test. The Lean program has every instruction but `RUN_OPEN`, with which Solana runs a batch itself. The instructions that check a proof piece by piece (`CHECK_OPEN`, `CHECK_WRITE`, `CHECK_CRANK`), the stakers' (`STAKER_*`, `CERTIFY`) and the one that makes the call that an exit is (`INVOKE`) are written in Lean and in the program that a node's tests run (`Vault/NodeProgram`), not in the 38 that the theorems are about. What is proved of the stakers' is that they leave the vault's other records alone (`StakersKept`), and not yet that a certificate they take is a quorum of the stake.

### The last proof

A batch's proof is cheap to make and dear to check on Solana, because one product in its field takes 1,241 units there. The last proof is a second proof, over a prime field, that the first was checked. Its verifier is written in Lean as sBPF and runs in two calls. A local network of nine processes has settled a batch by one, for 2.46 million units in 64 transactions: [the transactions, the theorem and what it assumes](../mainnet-evaluation/last-proof-settled-batch.md). No public network has, and the program on Devnet has no instruction for it. `accepted_verifier` starts from the algebraic checks and detailed circuit and opening conditions. For the multi-call verifier, `MultiExecution.accepted` relates a completed receipt to those checks given defined reads, transcript and opening evidence. [The settlement result](../mainnet-evaluation/settled-batch.md) still allows an accepted proof without a corresponding book run. See `docs/notes/last-proof.md`.

## What is hidden, and by what

A proof shows that something happened by the rules. Four separate mechanisms keep something secret:

* **Zero-knowledge proofs** hide what a spend of a shielded note opens. The batch's own proof hides nothing: a batch's data is public.
* **Hint-MLWE homomorphic flow curves (`FlowCurveOrder` at `POST /swap`)** encrypt multi-tick limit-order step-deltas so committee nodes sum the batch homomorphically and release only one 4 kB `FlowBatchShare` partial decryption of `AggregateExcessDemand` — no member of the committee decrypts an individual flow order. In a vault that checks proofs itself, every producer is [given its terms to settle it by](privacy.md#shielded-notes) (`PanZk.Pool.FlowCurve`, `FlowKeeperSettle`, `AmbientFlowPrivacy`).
* **Sealed orders and single-use GGM ticket envelopes** hide an order, and an envelope, until the batch that has it is locked. With single-use ~2 kB common-matrix GGM envelopes (`SealedGgEnvelope`, `GET /ggm/ticket`), honest members release and puncture keys only for tickets included in the locked batch, keeping excluded orders sealed (`excluded_single_use_ticket_stays_sealed`). A ticket is leased to one key before any key of it is given, and its envelope is signed with that key, so the node that hands out tickets cannot have a second envelope opened under one (`TicketLease.one_owner`). Legacy batch-wide slot encryption (`Construction S`) seals to a round and proves void ciphertexts without convicting honest senders (`SlotEncryption.honest_never_voided`, `SuccinctOpening.succinct_void_never_convicts_valid`), though excluded orders open with the batch's keys.
* **Consensus** decides which batch is locked. Until two votes of a quorum have ended a fork, no key of its sealed orders is out. Envelopes and the sum of private swaps open by the same lock: a member gives its keys and its share to whoever shows it the lock, and to nobody before ([how](consensus.md#private-orders-and-envelopes)).

The consensus rule is Ouroboros Samasika with certificates of the stake on top. See [Producers and committee](consensus.md) and [Privacy, path by path](privacy.md).

## What you keep when everybody is gone

If no batch settles for the lease and the wind time after it, the vault can be frozen for good. Nothing is taken in or settled after that. With the staging script's numbers that is 6,696,000 slots after the last batch: 31 days at 0.4 seconds a slot.

**Find out first which vault you have**: `solana-squared vault --manifest network.toml`. If its list of programs has `last_proof`, the vault is [beside a verifier](#a-vault-beside-a-verifier). Otherwise the vault checks proofs itself and this table applies.

The table is of programs and commands of this tree. **The Devnet network of 23 December 2026 is older**: leave it with [the build that it runs](following.md#a-build-for-the-public-devnet-network), which has no `escape --notes` and pays a Solana address by other options (`escape --help` there).

1. `solana-squared vault` says after which slot it may be frozen.
2. Later than that slot anybody runs `solana-squared wind-out`. `escape` and `reclaim` refuse until somebody has.
3. Then each takes out what is theirs. Every command needs `--manifest`, and what sends a transaction needs `--payer-key`: a Solana key that pays the fees and some rent.

| You have | You get it out by | Run to its payment by |
|---|---|---|
| A deposit that no batch took | `solana-squared reclaim`, sent by anybody. It goes to the address that the deposit named | `rehearsal::a_network_is_used_broken_and_ended` |
| A withdrawal that a batch settled | `solana-squared claim --seq <batch> --from <node or follower>`, sent by anybody, frozen or not | `solana_squared_e2e::a_dead_committee_locks_nothing` |
| An account under a one-time key: the web wallet's | `escape --address <it> --to <another Solana address>` with `--recovery-code <file>`, or `--one-time-key <file>` for a key that is no web wallet's | the rehearsal, with a key file. Of `--recovery-code` a test makes the keys and pays nobody |
| An account under an Ed25519 key | the same with `--signer-key` | `follow::a_network_of_proofs_ends_well_without_its_sequencer` |
| SOL that came to a key's address before the account was made | the same, with `--number` if the account's number is not 0, which `--recovery-code` does not take | `on_solana::what_waits_at_a_keys_address_goes_where_the_key_signs`, the instruction alone |
| SOL at a Solana address in the ledger | `escape --address <it> --signer-key <its key>`. It goes to that address and to no other: leave out `--to` | `follow::what_a_follower_kept_takes_everybody_out` |
| Private notes of SOL | `escape --notes --recovery-code … --to …`, with a node or a [follower](following.md) that has the notes' history (`--from`). `--kept` is not enough | `follow::a_private_note_leaves_a_dead_network_by_its_recovery_code` |
| A private order that did not clear | its note was never spent: as a private note | |
| An account under a one-time or Ed25519 key in a ledger inside, up to three deep | `escape --below <account>/<account> --below-state <copy of GET /ledger/…> --address <it> --to <another address>` with `--one-time-key` or `--signer-key`, and a node or follower for the outer ledger (`--from`). A bare Solana address there signs with its own `--signer-key` and is paid itself, without `--to`. A follower that was running and synced before the servers stopped keeps and serves verified child ledgers at `GET /ledger/…` (`below_count` in its `/status` is how many it has, retained across freeze rollbacks), so `--from <follower>` works without `--below-state`; keep `--below-state` if no follower did. `--recovery-code` does not do it | `ledgers::a_ledger_in_a_ledger_settles_by_its_own_proof`, `frozen_five::five_producers_all_off_everyone_leaves_through_follower_alone` |
| A program's account that came down from Solana | by the program (`crossing::ESCAPE`), to its old address. A token account has no command | `on_solana::a_dead_instance_gives_an_address_back` |
| An account that a passkey made, with its private notes of SOL | **Frozen exit** (`#/you/escape`) on the site that the passkey was made on. It opens with a recovery code too. No command signs for a passkey | `frozen_browser::passkey_leaves_the_proved_network`, in a browser |
| A payment link that nobody had claimed by the last settled batch | the same page, in the browser whose wallet made the link, or in any wallet that you give the link to. No command does it on this vault | the same run |
| A classic SPL token account of the web wallet that crossed over whole | the same page. It goes back to the address that it had on Solana | the same run |
| **A [wallet of three devices](http-api.md#a-wallet-of-three-devices)** | **Frozen exit** (`#/you/escape`), with all three devices: each signs once with a key that no turn uses, and the vault pays what is left to the wallet's one address. With a device lost the receipt program still pays turns of one or two within the wallet's limits, on the same count, but no page or command here asks it to. It needs the last state of the wallet, which its devices keep, and a receipt program with instruction 39. A vault made with an older one has no way out for such a wallet, and the page says so before anything is signed: pay it out while batches settle | `port::three_devices_exit_once_at_the_fixed_payee` and `port_routes`; `scripts/frozen-port.mjs`, in a browser |
| A treasury, an account of a program's key or of a [book](bound-programs.md) | the program would pay against the floor's own checks or proofs. No command asks it to | `a_frozen_vault_keeps_the_floors`, `a_books_account_leaves_a_frozen_vault_by_its_proofs` |
| SOL sent below to a key whose account was not made there; SOL in a program that you registered | **no way out** | |
| What is in a pool, an order book, a hall, a market, a contract with a bounty or an agent; collected fees | **no way out**: take it back into an account of a key while batches settle | |
| The network's test token | nothing on Solana stands behind it | |

`escape` reads your account's record and its path under the last settled root from a node, a follower (`--from`) or, for one account of the vault's own ledger, a file that the wallet saved (`--kept`). The address it pays has to be opened with the rent of an account or more: to take out less than that, send it the rest first. The command says how much.

`frozen_five::five_producers_all_off_everyone_leaves_through_follower_alone` freezes a network of five producers (stakes `30, 25, 20, 15, 10`) whose vault checks proofs itself, after all producers and network services stop, and pays an Ed25519 account, a one-time-key account, a private note, and an account inside a child ledger via the follower alone, refusing every second try. No test does this yet with a [vault beside a verifier](#a-vault-beside-a-verifier): those with a network have one sequencer, and several run single instructions on a state made for the test.

Older programs allowed anyone to send bare lamports to the ledger address on Solana. That could strand a balance waiting for an account that had yet to be created. On such a vault make the account as soon as its address receives money.

### A vault beside a verifier

No public network has this one.

**This vault** ([how one is made](localnet.md), seven instructions) keeps no count of what an account was paid. It pays an *item* once, on a receipt of the program that it pinned, `escape_item.so`, and the same command writes that receipt and has it paid. An account of the ledger is one item, whole; an account of private notes is not, and each of its notes and cleared orders is one:

| You have | You get it out by |
|---|---|
| Lamports at a Solana address | the address's own signature, to wherever it says: `--signer-key <its key>`, with `--to` if not to itself. Without that signature nothing leaves, so nobody can send what waits for another key to an address where nobody signs |
| An account under an Ed25519 or one-time key, made or not | the same options as above |
| An existing program key | [Use `--program-key`](following.md#program-keys-and-spl-accounts) and the owner’s signature. A key with a floor also checks the program on the settled state. |
| A treasury or a `WalletBook` key | [Use `--treasury` or `--legs`](following.md#treasuries-and-book-keys). One receipt pays all signed updates or checked legs. The holder marks the last step. Any remainder stays in the vault permanently. |
| A program account that came down | It returns to its old address through `crossing.so`. [Use `--home-below`](following.md#accounts-in-a-child-ledger) if it went on into one or two children. |
| A live classic SPL account created in the ledger | [Use `--spl-account`](following.md#program-keys-and-spl-accounts). The owner signs and receives the lamports. Tokens stay in the ledger. |
| A note in a partition market | [Run `escape --partition`](following.md#leaving-a-claims-market) with the market address and the wallet recovery code. Each unspent note receives its units times the price of its leg at the frozen outcome. An unresolved or failed market splits each set evenly. Open hall deposits and notes worth zero have no payment this way. |
| A private note, or the lamports that a cleared order is owed | `escape --notes --recovery-code <file> --to …`, or `--flow-order <file> --to …` with the order's file, on a vault that is frozen already and names the pool and its verifier |
| Tokens of Solana, whose mint is registered, in an account, a ledger inside, a private note or a cleared order | the same command as for the lamports there pays them too. For a cleared order add `--goods`. For a mint that was registered after the network began name it with `--mint` |
| A payment link that nobody has claimed | `escape --link <file with the link> --to …` |
| An account that a passkey made, with its tokens, private notes and payment links | **Frozen exit** (`#/you/escape`) on the site that the passkey was made on, or `escape --bundle <file>` with the file that page saves |
| An account up to three ledgers deep | [Add `--below`](following.md#accounts-in-a-child-ledger). Signatures and proofs name the child. Each ledger on the path pays at most what it holds, in receipt order. |
| A registered cover, ladder bin, venue cohort or dealer leg | [Use `escape --right`](frozen-rights.md) with the holder address and a wallet export. An Ed25519 signer takes the whole cell. A shielded holder proves one note. The issuer must cover the book in lamports. Other tokens and zero payouts stay behind. |
| An order book slot | `solana-squared escape --address BOOK --share maker:0 --signer-key KEY --to RECIPIENT` with the manifest and payer. Slots are numbered 0 to 7. The current Ed25519 signer of the maker account takes the remaining bid escrow rounded up, or the lamports already earned on an ask. Tokens and fees stay in the vault. This is for a maker with an Ed25519 key. **An offer in a book that an account opened under a one-time key has no way out yet** (`ownBookProofMode` in `GET /markets`): take it out while batches settle. |
| A concentrated range | Use `--share range:ID` on the pool with the range owner's `--signer-key` and `--to`. You get the lamports at the frozen price, fees and amounts owed. A closed range can still have a balance. Token amounts stay behind. |
| A basket deposit | Use `--share basket:DEPOSIT` on the hall with the owner’s `--signer-key` and `--to`. DEPOSIT is the 64-digit hex id. Only resolved payouts and passed-over deposits can leave, and only in lamports. Waiting and partially funded deposits stay. |
| A house | Use `--share house:FILE` on the house with the owner's `--signer-key` and `--to`. Only the house's free native balance leaves; cells (including escrows) stay behind. |
| A contract with a bounty | Use `--share bounty` on the contract with the owner's `--signer-key` and `--to` to take its remaining lamports. |
| A payment channel | The payee finalizes the last PayWord tick first with `--share payee:FILE` (including tick 0 with `finalize: true` in `FILE`), then the payer reclaims the remainder with `--share payer:FILE`. |
| A payment that an agent's episode decided on | Use `--share agent:NUMBER` on the agent with `--to` set to the Solana address named in that `Way::Above` payment (no `--signer-key` needed). What the agent did not owe on Solana stays in the vault. |
| An escrow inside a house, a contract without a bounty | no way out of a frozen vault yet: take it back into an account of a key while batches settle |
| Other accounts that a program made in the ledger | None yet: take it out while batches settle. The vault's program can pay an account under a bound key (`escape --program`), when the account's own program has a step that pays its holder, and somebody has a proof of that step made for the vault. No command makes that proof yet. |
| The reserves of a public constant-product pool | None is possible: no record says whose they are. A pool that records its owners' shares is written and no network has one. |

What all of them can take together is at most what the vault holds beside its queue and its exits (`FrozenVaultItems.frozen_vault_covers_every_item`), and whoever was not paid yet can be (`whoever_was_not_paid_can_be`).

To let holders leave a frozen vault beside a verifier, put the account under a bound key (`Closing.boundKey`) and give its book a leg that pays a holder in one of the three transaction forms (a direct exit, or two accounts with the holder second, in lamports or a bridged token); `escape_item.so` chains those legs by nonce and pays each once (`FrozenProgram`, `BoundLegBook`, `escape_program_modes_sol_spl_and_crash_recovery`), and `CpmmLp`'s burn step is an example of one.

### In every vault

**From the web wallet**, open **Frozen exit** (`#/you/escape`) on the site where you made your passkey. You can also open the wallet with its recovery code. The page checks the [saved state](following.md#the-browser-copy) or a surviving light client's answer against Solana.

On a vault that checks proofs itself, the browser needs a program that can read account and note openings from temporary accounts. Your one-time account, unclaimed payment links and private SOL notes pay the destination you choose. A classic SPL token account that crossed the bridge returns to its original address on Solana. Older deployments, the public Devnet network among them, keep their original program. Check which withdrawals they support before depositing.

On a vault beside a verifier, the browser can recover the account, bridged balances, private notes and unclaimed payment links. It can also export a signed file for `solana-squared escape --bundle`. An account does not run out of one-time keys: the wallet changes its key long before, and the last of each key is kept for the exit.

What you need for an exit is your account's record and its path under the last settled root. The light client has both at `GET /light/account/<hex>`, and any member or light client that kept the batches can give them. Solana does not have them: it has the root alone, and every batch changes the path. If nobody but the operator kept the data, nobody leaves without the operator. Run a [light client](operating.md) if that matters to you.

**On a vault beside a verifier you can withdraw without the operators' leave.** The queue on Solana takes a [sealed message](solana-programs.md#sealed-entries-of-the-queue) with your signed withdrawal, and the vault settles no batch that leaves an entry of the queue behind for longer than its lease. In the wallet it is under **Withdraw**, *The operators ignore you?* Nobody reads the message before its place in the queue is fixed. A quorum of the members has to open it: members who are dishonest or gone in such a number can keep it shut, and then the way out is that of a vault that has stopped.

On a vault that checks proofs itself nobody can force a withdrawal of an account under a key while batches settle. Its queue takes in deposits. A sequencer that leaves a withdrawal out for ever, and settles a batch now and then, keeps that money there.

The lamports of a public pool have no holder that the vault knows, and stay in it. `keygen --no-pool` makes a network without both; a vault where Solana runs each batch itself never has them.

## What you still trust

What the theorems assume is one list, with a name for each assumption: [What Solana² assumes](../mainnet-evaluation/what-solana-squared-assumes.md). Beside it, for whoever uses a network:

* **The Rust around the compiled Lean cores.** Critical state-machine and verifier cores are compiled from Lean 4 to runtime-free C via `lean-c-link` and proved against their specs — including the node's honest voter, committee `SignsOnce` WAL, and one-time-key holder guards (`HonestCoresC`), the opening verifier and its proof byte parser (`BinPcsC`, `BinPcsBytesC`), and the slab/wiring/intmul/claim-batch/seal/WHIR verifiers — and [the complete list of what compiled Lean takes from Rust](../notes/compiled-lean-trust.md) is generated and checked. The networked HTTP/P2P daemon, the vault program on Devnet, the wallet, the front, and the web app around those cores are Rust and TypeScript, tested against the Lean and not proved. Compiled Lean does not run where a member or a wallet checks the opening of one of the Devnet network's proofs: compiled Lean checks openings over the field of 320 bits, and those are over the one of 192, which Rust checks.
* **The proof system.** The passage from acceptance alone to a run of the custody book remains open. The ledger theorem explicitly allows this failure as `Groundless`. That a proof is accepted only when there is one is proved in parts, for a verifier that draws its challenges at random: the sum-checks, the multiplier, the memory, and the opening under named proximity bounds. That the parts together do it, with the challenges drawn from a hash, is argued and not proved. The random oracle is Keccak-256 in the proofs that settle on Solana, which computes it natively, and TurboSHAKE256 in those that the committee, members and wallets check. The Devnet network's proofs target 80 bits: a chance of at most 2^-80 for somebody who makes 2^40 quantum queries to the hash, and at most 2^-104 with 2^64 classical ones. The step from the proof system's rounds to quantum queries is a formula from a paper ([CDHZ25](https://eprint.iacr.org/2025/2166)), which Lean evaluates and does not prove.
* **Solana.** Its runtime does what its interface says.
* **The operator, on the Devnet network.** One operator holds the keys of every node that makes or signs batches, any relays, and the key that can replace or close the vault program. It cannot settle a batch that breaks the rules while the program stays what it is. It can leave a payment out, stop, replace the program, and close it with the money in it. On a network of several producers it can open every sealed order and envelope, since it has all the shares.
* **Your own device**, which holds your keys, and whoever serves the page your wallet is in.
