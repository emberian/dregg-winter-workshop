# Architecture and trust

What runs where, what is proved about it, and what each person keeps when everybody else is gone.

## The pieces

```text
Solana (L1)     vault program: the funds, one 50-byte state root, the queue of entries, stakes
                  ▲ settles a batch: a proof, or a quorum's signatures
Solana² ledger  sequencer or producers → committee → provers → whoever settles
                  ▲ settles in one payment of its parent
Child ledger    an account of Solana² whose state is another ledger's root
```

In a vault that settles by a proof, that one proof is of the children too: a prover takes in the proof of what each did, at any depth, and Solana takes nobody's word for a child either ([Ledgers inside ledgers](ledgers.md)). Such a child has accounts under one-time keys. In a vault that settles by a quorum's signatures the committee checks a child's proof, and the child runs Solana programs.

* The **vault** is an account of the program `solana-squared-sbf`. It takes deposits into a queue, settles batches in order, and pays the exits that a settled batch names.
* The **ledger** has accounts under keys (hash-based one-time keys, Ed25519, circuits, treasuries) and accounts of Solana programs that came down. Every member of the committee runs such a program again for each message; no proof is made of its run.
* A **batch** is a run of one program, `solanaSquaredStepBook`, which Lean emits. The program reads the actions and the old state and writes the new root.
* A **committee** or the **stakers** say which batch is next and that its data is published.
* **Provers** make the proof of a batch. Anybody may bring a proof, and a wrong one is refused from anybody.
* A **watchtower** keeps the operator's promises and hands evidence of a broken one to Solana. A **light client** checks certificates and answers wallets.

## Two kinds of vault

Whoever opens a vault chooses what it asks of a batch. The choice cannot be changed later. There are two vault programs in this tree, and three kinds of vault that networks are made with. Two of the three settle by a proof. What gets out of a vault when it stops depends on the program, and not only on whether it settles by a proof.

| | Settled by a quorum | Checks proofs itself | Beside a verifier |
|---|---|---|---|
| Made with | `keygen --execution committee-fast-path` (the default) | `--execution l1-proof`; in the staging script `--vault checks` | `--execution l1-proof` and the digests of its circuits; in the staging script `--vault custody` |
| Program | `solana_squared_sbf.so`, in Rust | the same one | `vault_node.so`, seven instructions, written by Lean, with `last_proof.so`, `stake.so`, `trampoline.so` and, unless its operator names another circuit for the way out, `escape_item.so` |
| Which networks | local ones | **public Devnet, and the network of several producers that takes its place** | none yet: no job emits the verifier of a network's batches |
| Solana checks | the quorum's signatures, the order of batches, that no more SOL leaves than came in | that, and a proof of the whole batch | a receipt of the verifier for a proof of the whole batch, the queue, the totals |
| A dishonest quorum can | settle a false state | stop, delay, or hold back data; not settle a false state | the same |
| Without the quorum | nothing settles | **nothing settles** | after the force window anybody may settle a proved batch that takes in the queue |
| Cost of a batch on Solana | 4,936 to 15,482 units | [59.1 million units in 134 transactions](monitoring.md#what-it-costs) on Devnet, whatever is in it. [Batches that wait](provers.md#when-more-batches-come-than-solana-takes-one-by-one) share one | [the last proof](#the-last-proof) |
| Accounts | public accounts, a shielded pool, Solana programs, markets, agents, contracts | public accounts under one-time and Ed25519 keys, a shielded pool, takers' orders at the pools and the house's book, ledgers inside; no Solana programs, agents or contracts | public accounts; no private notes |
| Theorems about its program | none | none: it is tested against the Lean | those of [what is proved](#what-is-proved) |

`solana-squared vault --manifest network.toml` says which one a network has: beside a verifier, its list of programs has `last_proof`. `GET /network` says `settledBy`, which is `proof` for both of the last two.

A third mode, `step-ledger-run`, has Solana run the batch's items itself. It needs the Rust program.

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

A batch's proof is cheap to make and dear to check on Solana, because one product in its field takes 1,241 units there. The last proof is a second proof, over a prime field, that the first was checked. Its verifier is written in Lean as sBPF and took 2.53 million units in three calls for a batch of 28 actions, on a test machine. One real batch has settled by one, in a vault on a test machine and by a run by hand; no vault on a network has, and the deployed program has no instruction for it. `accepted_verifier` starts from the algebraic checks and detailed circuit and opening conditions. For the multi-call verifier, `MultiExecution.accepted` relates a completed receipt to those checks given defined reads, transcript and opening evidence. [The settlement result](../mainnet-evaluation/settled-batch.md) still allows an accepted proof without a corresponding book run. See `docs/notes/last-proof.md`.

## What is hidden, and by what

A proof shows that something happened by the rules. Four separate mechanisms keep something secret:

* **Zero-knowledge proofs** hide what a spend of a shielded note opens. The batch's own proof hides nothing: a batch's data is public.
* **Hint-MLWE homomorphic flow curves (`FlowCurveOrder` at `POST /swap`)** encrypt multi-tick limit-order step-deltas so committee nodes sum the batch homomorphically and release only one 4 kB `FlowBatchShare` partial decryption of `AggregateExcessDemand` — no member of the committee decrypts an individual flow order. In a vault that checks proofs itself, every producer is [given its terms to settle it by](privacy.md#shielded-notes) (`PanZk.Pool.FlowCurve`, `FlowKeeperSettle`, `AmbientFlowPrivacy`).
* **Sealed orders and single-use GGM ticket envelopes** hide an order, and an envelope, until the batch that has it is locked. With single-use ~2 kB common-matrix GGM envelopes (`SealedGgEnvelope`, `GET /ggm/ticket`), honest members release and puncture keys only for tickets included in the locked batch, keeping excluded orders sealed (`excluded_single_use_ticket_stays_sealed`). A ticket is leased to one key before any key of it is given, and its envelope is signed with that key, so the node that hands out tickets cannot have a second envelope opened under one (`TicketLease.one_owner`). Legacy batch-wide slot encryption (`Construction S`) seals to a round and proves void ciphertexts without convicting honest senders (`SlotEncryption.honest_never_voided`, `SuccinctOpening.succinct_void_never_convicts_valid`), though excluded orders open with the batch's keys.
* **Consensus** decides which batch is locked. Until two votes of a quorum have ended a fork, no key of its sealed orders is out. Envelopes and the sum of private swaps open by the same lock: a member gives its keys and its share to whoever shows it the lock, and to nobody before ([how](consensus.md#private-orders-and-envelopes)).

The consensus rule is Ouroboros Samasika with certificates of the stake on top. See [Producers and committee](consensus.md) and [Privacy, path by path](privacy.md).

## What you keep when everybody is gone

If no batch settles for the lease and the wind time after it, the vault can be frozen for good. Nothing is taken in or settled after that. With the staging script's numbers that is 6,696,000 slots after the last batch: 31 days at 0.4 seconds a slot.

**Find out first which vault you have**: `solana-squared vault --manifest network.toml`. If its list of programs has `last_proof`, the vault is [beside a verifier](#a-vault-beside-a-verifier). If not, this table is yours, whether batches settle by proof or by signatures.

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
| An account under a one-time or Ed25519 key in a ledger inside, up to three deep | `escape --below <account>/<account> --below-state <copy of GET /ledger/…> --address <it> --to <another address>` with `--one-time-key` or `--signer-key`, and a node or follower for the outer ledger (`--from`). A bare Solana address there signs with its own `--signer-key` and is paid itself, without `--to`. **A follower does not have the ledgers inside**, so keep the copy yourself. `--recovery-code` does not do it | `ledgers::a_ledger_in_a_ledger_settles_by_its_own_proof` |
| A program's account that came down from Solana | by the program (`crossing::ESCAPE`), to its old address. A token account has no command | `on_solana::a_dead_instance_gives_an_address_back` |
| **An account that a passkey made**, and its private notes | the program would pay. **No command signs for it yet** | |
| **A payment link that nobody had claimed** by the last settled batch | the same: no command makes its key | |
| A treasury, an account of a program's key or of a [book](bound-programs.md) | the program would pay against the floor's own checks or proofs. No command asks it to | `a_frozen_vault_keeps_the_floors`, `a_books_account_leaves_a_frozen_vault_by_its_proofs` |
| SOL sent below to a key whose account was not made there; SOL in a program that you registered | **no way out** | |
| What is in a pool, an order book, a hall, a market, a contract with a bounty or an agent; collected fees | **no way out**: take it back into an account of a key while batches settle | |
| The network's test token | nothing on Solana stands behind it | |

`escape` reads your account's record and its path under the last settled root from a node, a follower (`--from`) or, for one account of the vault's own ledger, a file that the wallet saved (`--kept`). The address it pays has to be opened with the rent of an account or more: to take out less than that, send it the rest first. The command says how much.

**No test named here freezes a vault of several producers and pays anybody.** The program is the same. Those with a network have one sequencer, and several run single instructions on a state made for the test.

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
| An account up to three ledgers deep | [Add `--below`](following.md#accounts-in-a-child-ledger). Signatures and proofs name the child. Each ledger on the path pays at most what it holds, in receipt order. |
| A registered cover, ladder bin, venue cohort or dealer leg | [Use `escape --right`](frozen-rights.md) with the holder address and a wallet export. An Ed25519 signer takes the whole cell. A shielded holder proves one note. The issuer must cover the book in lamports. Other tokens and zero payouts stay behind. |
| An order book slot | `solana-squared escape --address BOOK --share maker:0 --signer-key KEY --to RECIPIENT` with the manifest and payer. Slots are numbered 0 to 7. The current Ed25519 signer of the maker account takes the remaining bid escrow rounded up, or the lamports already earned on an ask. Tokens and fees stay in the vault. |
| A concentrated range | Use `--share range:ID` on the pool with the range owner's `--signer-key` and `--to`. You get the lamports at the frozen price, fees and amounts owed. A closed range can still have a balance. Token amounts stay behind. |
| A basket deposit | Use `--share basket:DEPOSIT` on the hall with the owner’s `--signer-key` and `--to`. DEPOSIT is the 64-digit hex id. Only resolved payouts and passed-over deposits can leave, and only in lamports. Waiting and partially funded deposits stay. |
| A house | Use `--share house:FILE` on the house with the owner's `--signer-key` and `--to`. Only the house's free native balance leaves; cells (including escrows) stay behind. |
| A contract with a bounty | Use `--share bounty` on the contract with the owner's `--signer-key` and `--to` to take its remaining lamports. |
| A payment channel | The payee finalizes the last PayWord tick first with `--share payee:FILE` (including tick 0 with `finalize: true` in `FILE`), then the payer reclaims the remainder with `--share payer:FILE`. |
| A payment that an agent's episode decided on | Use `--share agent:NUMBER` on the agent with `--to` set to the Solana address named in that `Way::Above` payment (no `--signer-key` needed). What the agent did not owe on Solana stays in the vault. |
| An escrow inside a house, a contract without a bounty | no way out of a frozen vault yet: take it back into an account of a key while batches settle |
| Other accounts that a program made in the ledger | none is possible in general: only the program's code says who has what in it, and no program runs in a frozen vault |
| The reserves of a public constant-product pool | none is possible: no record says whose they are |

What all of them can take together is at most what the vault holds beside its queue and its exits (`FrozenVaultItems.frozen_vault_covers_every_item`), and whoever was not paid yet can be (`whoever_was_not_paid_can_be`).

### In every vault

**From the web wallet** an account leaves by `solana-squared escape --recovery-code` ([Following a network](following.md)). The wallet has no page that does it. For a wallet that a passkey made there is no command yet, and none for a payment link that nobody has claimed: take those back while the network runs. An account does not run out of one-time keys: the wallet changes its key long before, and the last of each key is kept for the exit.

What you need for an exit is your account's record and its path under the last settled root. The light client has both at `GET /light/account/<hex>`, and any member or light client that kept the batches can give them. Solana does not have them: it has the root alone, and every batch changes the path. If nobody but the operator kept the data, nobody leaves without the operator. Run a [light client](operating.md) if that matters to you.

**While batches settle nobody can force a withdrawal of an account under a key.** The queue on Solana takes in deposits, and messages for the ledger's Solana programs, which a vault that settles by proof has none of. A sequencer that leaves a withdrawal out for ever, and settles a batch now and then, keeps that money there.

The lamports of a public pool have no holder that the vault knows, and stay in it. `keygen --no-pool` makes a network without both; a vault where Solana runs each batch itself never has them.

## What you still trust

What the theorems assume is one list, with a name for each assumption: [What Solana² assumes](../mainnet-evaluation/what-solana-squared-assumes.md). Beside it, for whoever uses a network:

* **The Rust around the compiled Lean cores.** Critical state-machine and verifier cores are compiled from Lean 4 to runtime-free C via `lean-c-link` and proved against their specs — including the node's honest voter, committee `SignsOnce` WAL, and one-time-key holder guards (`HonestCoresC`), the opening verifier and its proof byte parser (`BinPcsC`, `BinPcsBytesC`), and the slab/wiring/intmul/claim-batch/seal/WHIR verifiers — and [the complete list of what compiled Lean takes from Rust](../notes/compiled-lean-trust.md) is generated and checked. The networked HTTP/P2P daemon, the vault program on Devnet, the wallet, the front, and the web app around those cores are Rust and TypeScript, tested against the Lean and not proved. Compiled Lean does not run where a member or a wallet checks the opening of one of the Devnet network's proofs: compiled Lean checks openings over the field of 320 bits, and those are over the one of 192, which Rust checks.
* **The proof system.** The passage from acceptance alone to a run of the custody book remains open. The ledger theorem explicitly allows this failure as `Groundless`. That a proof is accepted only when there is one is proved in parts, for a verifier that draws its challenges at random: the sum-checks, the multiplier, the memory, and the opening under named proximity bounds. That the parts together do it, with the challenges drawn from a hash, is argued and not proved. The random oracle is Keccak-256 in the proofs that settle on Solana, which computes it natively, and TurboSHAKE256 in those that the committee, members and wallets check. The Devnet network's proofs target 80 bits: a chance of at most 2^-80 for somebody who makes 2^40 quantum queries to the hash, and at most 2^-104 with 2^64 classical ones. The step from the proof system's rounds to quantum queries is a formula from a paper ([CDHZ25](https://eprint.iacr.org/2025/2166)), which Lean evaluates and does not prove.
* **Solana.** Its runtime does what its interface says.
* **The operator, on the Devnet network.** One operator holds the keys of every node that makes or signs batches, any relays, and the key that can replace or close the vault program. It cannot settle a batch that breaks the rules while the program stays what it is. It can leave a payment out, stop, replace the program, and close it with the money in it. On a network of several producers it can open every sealed order and envelope, since it has all the shares.
* **Your own device**, which holds your keys, and whoever serves the page your wallet is in.
