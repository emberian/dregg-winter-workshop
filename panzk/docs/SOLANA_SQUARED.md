# SolanaSquared: running it, who does what, and which theorem is about which code

SolanaSquared is a ledger of Solana accounts and of accounts that belong to a verifier key, settled in a vault on Solana.
An instance can be an account of another instance. The engine is `panzk_zkvm::solana_squared`, the L1 vault is an
instruction family of `solana-squared-sbf`, and what the two agree on is `dsig_solana_wire::bridge_vault`.

`solana_squared` runs all of it in one process, with fixed keys and the L1 program in LiteSVM: a demonstration. The network is
`panzk/crates/solana-squared-node`, where each role is a process with its own key and log (section 7).

## 1. Build and run

Run these from the checkout's root.

```sh
# 1. The Lean-emitted programs the engine loads (once a clone; one job is refreshed by its name).
scripts/emit-all
scripts/emit-all panzk/zklean-vaultfloor panzk/solana-squared-l1

# 2. The L1 program. Build it again after any change to dsig-solana-wire or solana-squared-sbf.
(cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)

# 3. The program. The feature brings LiteSVM in, which nothing else that uses the crate needs.
cargo run --release -p panzk-zkvm --features devnet --bin solana_squared -- demo
cargo run --release -p panzk-zkvm --features devnet --bin solana_squared -- self-upgrade
cargo run --release -p panzk-zkvm --features devnet --bin solana_squared -- slash-demo
```

On hbox or persvati, put `swarm-slot` before the build (`~/swarm/RULES.md`). `--profile measure` builds faster than `--release`.

| Option | Environment | Default |
|---|---|---|
| `--root DIR`: the checkout, for artifacts and the Qwen model root | `WORKSHOP_ROOT` | where the program was built |
| `--gpu`: prove on the Vulkan device | | off; needs a build with `--features devnet,vulkan` |
| `--program SO`: the L1 program | `SOLANA_SQUARED_SBF_SO` | `dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so` |
| `--certs DIR`: cache for the committee and L1 admission proofs | | `ROOT/target/solana-squared-certs` |

A failed step ends the run with status 1. To check the resulting accounts, payments and refusals, run
`cargo test -p panzk-zkvm --test solana_squared_zolean_self_upgrade -- --test-threads=1`.
`SSQ_ADMISSIONS` selects the test's proof cache. For the operator cases run
`cargo test -p panzk-zkvm --features devnet --bin solana_squared -- slashing_and_late_settlement_with_a_checked_proof --exact`.

All three commands use proof-settled vaults in LiteSVM. Each vault pins the Step instance and verifier when it opens.

* In `demo`, the committee replays the Solana kernel and checks the ML-DSA-65 wallet aggregate, child proof
  and optimistic gate. The demo uses a separate one-time signing key for each affected Step account.
  Each signed update commits to the corresponding kernel account and kernel state root. The header binds
  both the Step data and the published kernel data. L1 verifies the Step proof of the signed balance changes,
  fees, deposits and exits. The committee remains responsible for checking the kernel computation behind those
  commitments. A light client opens the payee's two SOL under the second settled Step root. A separate
  example proves a deposit, transfer and exit directly on a Step ledger.
* In `self-upgrade`, L1 also checks the treasury claims described below.
* In `slash-demo`, an operator loses its bond for conflicting blocks, conflicting promises or breaking a promise.
  It keeps the bond when another payer settles a proved batch during its absence.

**Historical measurements.** These figures from persvati (`measure` profile, 2026-12-22) predate mandatory
proof settlement. The old timings omit proof work that the current commands perform.

| Run | Time | Peak memory |
|---|---|---|
| `demo` | 5.0 s | 0.4 GB |
| `slash-demo` | 0.6 s | 0.1 GB |
| `self-upgrade`, the first time: four `.zolean` certificates at Standard128, padded, take 273 s of it | 275 s | 9.8 GB |
| `self-upgrade` with the certificates kept | 4.2 s | |

| In them | |
|---|---|
| A certificate: size, time to prove | 1.07 to 1.23 MB; 11 s (never pays), 56 s (v1), 60 s (one lamport over), 146 s (v2) |
| A treasury batch: proof, time to prove, a member's whole check | 294 to 434 KB; 0.14 to 0.56 s; 31 to 200 ms |
| Legacy signature-only settlement and exit payment | 4,936 units (15,482 for one that takes a deposit in); 3,464 to 9,464 units |
| L1 checks a batch's proof itself | 37.3M units in the room `small`, 43.1M in `large` (Common128, in LiteSVM: `docs/notes/proof-size.md`); 59.1M in `open` at Everyday80 on the public Devnet network, median of 158 batches |
| A light client's check of one account: treasury; Solana account | 1.7 to 2.1 ms, 33,656 B of samples and 1,128 B of path; 0.9 to 1.5 ms, 17,672 B and 167 B |
| L1 slashes: two blocks for a slot; a broken promise; a false strip | 133,426 units; 131,708; 143,816 (LiteSVM; twenty levels of the table are hashed again) |
| A stake; one that leaves the table; its release | 138,690 units; 136,224; 7,981 |

## 2. `self-upgrade`: a treasury that replaces its own key

A treasury is a `VkAccount` whose commitment is the count of lamports it has released. It is made under a floor that no later
key of it can leave. The floor is a relation, not a program, so a new key may do what the old one could not.

    VaultAdmits (Claim.mk floor vk) := VaultSafe floor vk ∧ VaultLive vk        -- PanZk.ZkLean.VaultFloor

* `VaultSafe`: every update the circuit accepts adds at most `unit * count` lamports to the count.
* `VaultLive`: from every count, some update the circuit accepts releases a lamport or more.

That what leaves the account is what the count gained, in lamports and nothing else, is checked of every leg by the receiver
(`Verifier::check_vault`). With it, `treasury_conserves` says that lamports held plus lamports released stay the same through
every action but a deposit to the account, across any number of changes of key.

| Batch | What happens | Claims shown beside the batch's proof |
|---|---|---|
| 1 | Made under v1 (exactly 3,000 lamports an update) with the floor of 20,000; funded from L1; pays one person | v1's `.zolean` certificate; the leg |
| 2 | `Action.upgrade` to v2 (four payments of 0 to 5,000 each). Address, floor, balance and count stay | the owner's consent under v1; v2's `.zolean` certificate |
| 3 | v2 pays four people 5,000, 1,234, 4,321 and 2,500 in one update | the leg |

The committee checks each draft with its claims. Three of four members sign the header. L1 checks a transparent
Step proof of the same draft, matches deposits and exits, and establishes the claimed admissions, signatures and
updates before advancing the root. Each recipient claims on L1. A light client opens the treasury under the last header.

A valid batch proof identifies the claims that still need evidence. The committee refuses these attempts even when
the batch proof itself verifies.

| Attempt | Why it is refused |
|---|---|
| A circuit that pays one lamport over the floor, with a genuine proof for the floor of 21,000 | a proof of another floor |
| The same circuit named for this floor, with v2's proof | the proof admits v2, not it. Lean: `over_not_admitted` |
| A circuit that accepts nothing, with a genuine proof that it is safe | the proof is of the statement without liveness. Lean: `dead_weak_only` |
| v2 with one bit of its proof changed, and with no proof | the certificate does not verify; the circuit is not admitted |
| v2 with its genuine proof and a thief's signature | the present key does not consent |
| A payment under v1 after the upgrade | the account has another key |

For each of those attempts, all four members sign a header and the demo omits the proof account.
L1 rejects the request at the account check, before inspecting the signatures or the disputed claim.
In separate checks on the valid batches, L1 refuses a missing claims account, an admission proof for
the other circuit, and a completed proof with just one valid committee signature. The instance pins
a *checker of floors* (`StepChain::floors`, `vault::Checker`), including
the verifier key for the `.zolean` book, the environment root and the identifiers used in the statement.

| Claim | What L1 does |
|---|---|
| The floor of a circuit (`CLAIMS_ADMITTED`) | Checks a certificate, a proof of the `.zolean` book's run over GF(2^192), call by call (`CHECK_*`); writes `VaultAdmits` of the floor and the circuit it is given as the kernel's term, hashes it, and compares with what the certificate is of |
| An update (`CLAIMS_LEG`) | Reads the owner's signature and evaluates the circuit's gates on the wires it is given; the lamports moved out are what the count gained |
| The consent to an upgrade (`CLAIMS_CONSENT`) | Reads the signature under the present key |

`solana_squared_e2e` (`treasury::`) settles the three batches above as one span in such a vault. It also has four of four members sign an upgrade to
the circuit one lamport over the floor, beside its genuine certificate for the larger floor, beside v2's and beside an unfinished check, and one
to the circuit that never pays: L1 refuses each. Two things differ from the committee's check. A proof for L1 hides nothing it opens of the
Lean proof, and an update's wires are public. And a circuit has to be small, some fifteen gates a row, for L1 to write its statement in one call.

## 3. The public statement

**A batch's proof** is of the Lean-emitted program `solanaSquaredStepBook`, with `StateAbi { nargs: 4, nouts: 13 }`:

| Words | What |
|---|---|
| `pre_root` (4), `settled_root` (4) | the ledger's root before and after |
| `args[0..4]` | the instance's name, made of its identity and the program's digest |
| `outs[0]` | how many actions |
| `outs[1..5]` | the claims' digest: a chain over the digest of each claim, in order; zero with none |
| `outs[5..9]` | the deposits taken in, chained |
| `outs[9..13]` | the exits paid, chained |

Digests are four 64-bit words, of the Keccak permutation at 12 rounds (`HashSpongeKind::TurboShake12`). A **claim** is a statement the program leaves to be checked
(`step::claims::Claim`): a leg under a key it does not read, such a key's consent to its successor, a floor, or the evidence of what
Solana programs wrote. A `ClaimBundle` has one proof for each. None can be left out, since the digests would differ.

**Accounts do not run out of one-time keys.** A key is a tree of 1,024 of them. The account's nonce says which one signs, by its remainder, and by its quotient of which generation the key is;
what a one-time key is the digest of begins with that number. A change of key (`Batch::upgrade`, `MempoolAction::ChangeKey`) goes on to the first nonce of the next generation. The present key
signs it, and the program and L1's own run check that signature as they check a leg's, so it leaves no claim. The first 1,022 of a generation sign legs, the next at most a change of key, and the last
only where the account's lamports go when the vault has ended. So whatever an account signed, a change is left to it and after that its way out, and no one-time key signs for two nonces, though an old key
come back.

**A one-time key signs one message, ever, in one ledger, and a payment needs one.** The statement of a leg names a slot. What a program's proof or an Ed25519 key shows is of the slot of its batch: a program may
read the time there (a guardian's delay, a deadline). A one-time signature names the last slot that it is good in, and the program, L1's run and the verifiers take it in every batch up to that one
(`Program.lean` `GoodIn`, `Step.leg`; `TakesSigs.leg`; `Rotation.a_leg_is_taken`). Whoever signs does not know which batch will have the leg: a wallet takes seconds to sign, batches follow one another, and
with a signature of one slot most payments came too late and each try used a key (25 members, 19 people, five minutes: 141 signatures of a slot that was over). The item of a leg says how many slots
after the batch's that slot is (`ledger_run::leg_how`), and an action carries it after the signature, in eight bytes (`Signature::to_bytes_until`); without them the signature is of the batch's own slot. It is
taken once, since the account's nonce goes on with the leg and its transaction is done, and whoever signs again for a later nonce makes it void before its slot is over.

A payment that did miss its last slot is another message when it is signed again. It is signed for a
later nonce, with a one-time key that signed nothing: the program and L1's run take a leg or a change of key for any nonce of the key's generation from the account's on, the account goes on after that one, and whatever was signed for
the nonces between is void (`ledger_run`'s item says how many are left out; the signature carries its nonce). The salt stays, so all the tries are one transaction, and it is done once whichever arrives.
Whoever signs keeps the nonces it signed for before it gives a signature away, whether a batch takes it or not (`step/keys.rs` `plan`; `Holder.lean` `one_message_a_key`, `the_next_is_taken`). Each ledger has
keys of its own from one secret. Whoever has the secret and not that list, on another device say, changes the key first, with a nonce that signs no leg: a change names no batch, so it is the same message
however often it is signed.

**What whoever makes a batch chooses, and nobody signs.** The tape has more in it than what is signed or shown. Of each such thing, what holds it:

* *The nonce of a leg that a proof shows*, a pool's or a venue's, or one that a program takes without a signature. It is of the generation the account is in, and so is every nonce (`ledger_run::update_of`, Lean
  `inKey`). So an update takes an account at most to its next generation, of which there are 2^54, and a leg and a change of key are left to it (`Rotation.always_a_next`). A pool's leg that missed its batch is
  made again for the nonce the pool then has: its proof names none.
* *The salt, the exits and the fee* of a transaction. They are in its digest, which each signed leg names; the fee is what the legs leave. Where no leg is signed, what a program's proof says its account gave or
  got is all that moves.
* *The slot that an order is filled in*: no later than the order's last. *What it was paid*: what the market's proof says, and no less than the order asks.
* *That an entry goes back*: another account has its place, or that it cannot run is a claim. *What an entry carries*: the digest that L1 has of it.
* *Which keys are registered and which accounts are made.* An account is made at the address of what it is made of. Whoever does enough work, some 2^32 digests, can take the place of a key, of an address or of what is
  done before its owner comes. Then the owner takes another key (`step::keys::CHOICES`), another number, or another salt.
* *How many ticks a batch has*, which is the ledger's clock. **The program does not hold this one.** A staker makes each batch again and signs no other, and a node's batch has one tick. An operator alone, as of a
  ledger below, can let its ledger's time pass in one batch: orders end, and a gate's review is over.

Everything here that signs changes keys by itself when 768 are used, with what it signs next, in one batch: the browser wallet, the node's commands (`holder.rs`), and the directory's own
account. One secret makes the keys of all generations, and the address stays. A holder signs legs with the first 1,007, and keeps the sixteen after them for its change, one for each next key it may choose.

**The header** the committee signs and L1 settles (`bridge_vault::Header`, 410 bytes): the instance (32), epoch (8), number (8),
state before and after (50 each), the published data's **144-byte ZODA commitment**, how many deposits are taken (8) and their
chain (32), the exits' Merkle root (32) and total (8), and the chain's tip after the batch (38: length, slot, and the blocks in each of the last eleven sub-windows). The claims' digest is not in the header: it is in the batch's proof.

**The published data** of a step ledger's batch is its run's advice (`Batch::published`). A committee member runs it again before it
signs, so the header cannot commit to something else. Who holds the data has every record the batch touched.

**A span** (`step::span`) is consecutive batches settled on L1 by one proof. Their tapes one after another are one tape, and its run is from the
first batch's root to the last's, with one digest each for all their claims, deposits and exits. L1 sees one batch, under one header.

**A closed batch** (`step::closed`, Lean `SolanaSquaredBook/Closed`) leaves no claims: `outs[1..5]` is zero, and L1 settles it by its proof alone. The program
`closedStepBook` has the step book's regions, an entry that runs the step and then walks the claims, and a region for each kind of claim that it checks itself.
Two are messages of an entry of the queue, whose signer signed them on L1: one System transfer, or one `Transfer` of the SPL Token program by the account's owner. The second is
a run of deployed bytecode: the region checks what the program's certificate asks of the accounts, and `paid_is_execution` says that `Svm.executeInstrN` of the ELF then leaves
what the batch wrote. The others are what a key says (Lean `Says`, `step::closed::Shown`). A leg under a key of several one-time keys (`key_of_several`), of which as many sign
as the key asks, each with its one-time key for the account's nonce; a key of one signs in the step itself. The present key's consent to a change of key, by its one-time
signature or by those of its several: what they sign is the claim with the instance (`seal`), a claim of consent naming none. And a floor that is a list of the keys an account
may have (`KeyList`), in which the next key is shown at its place. So an account under such keys moves, and has another key, in a batch that L1 settles by its proof alone.

A key may also be a program (`step::closed::program`, Lean `ClosedProgramSpec`, `ClosedProgram`): a verifier of the machine of `AgileVerifier` (`Code`), which reads its key, the
commitment before and after with the leg's digest, what comes in and goes out at two ports (lamports and one asset), and a message. Each program of the list `programs` is
compiled into a lane of the book (`compileCode`), and that lane takes a leg when the program accepts it (`Ran`): the message, and each signature the program asks for, stay with
the maker of the batch. The lane reads the machine's symbols as the book has them (`bookInterp`): the book's hash, the 64-bit unit `alu64`, and one-time signatures. The two
programs there are the wallet's verifiers of one message (`directCode`, `treeCode`: two assets and a guard key), whose admission is a theorem, so `wallet_kept` says of a leg
that a closed run took: no asset left the wallet and its key stayed, but in a step that the holder of the key signed. A lane stops at a product, a shift by a word, a carry-less
product and a sum past 256 bits, and the programs are of one message: a treasury's circuit (`circuitCode`, which multiplies) and a verifier of several rounds have no lane yet,
and neither room of L1 has a leg of a program.
A batch with any other claim is settled as before. It is one run and no recursion: a proof that verifies the proof of the step and those of its claims
would be of a program of 31 MB for two of them (`step::fold`), which no key on L1 has room for; this one has 252 kB, and the step book 166.
It is proved for L1 in one of two rooms (`closed::ROOMS`), and a vault names the key of each that it takes. `closed` is for orders alone: eight of lamports and eight of tokens.
`keyed` has four of each, and beside them four transactions with eight legs between them, half of those under keys of several, four exits, four registrations, and four changes of key, two by a key of
one and two by a key of several, each under a floor: thirty members of keys, of whom eighteen sign. A batch that has both orders and claims of keys is one proof there. The
rows of `keyed`'s circuits serve both rooms, so L1 holds them once.
Measured in LiteSVM at Common128. In `closed`, two transfers of tokens by mainnet's program and two of lamports: proved in 1.2 s, checked with 56.2M units in 57 transactions, told and
settled with 0.13M in three. In `keyed`, an order of lamports, a treasury's payment under a key of five of whom three sign, to another account and to a payee on L1, and a change of key
of both accounts, the treasury's under its floor: proved in 1.7 s, checked with 79.5M units in 80 transactions, told and settled with 0.13M in four. In neither is a transaction about a claim.

## 4. What crosses between Solana and the ledger

One shape goes both ways (`ledger_run::Crossing`, Lean `Crossing`): lamports, for whom, a kind, and the digest of what comes along.

| | Down: an entry of the vault's queue | Up: an exit of a settled batch |
|---|---|---|
| Lamports (kind 0) | `DEPOSIT` | `CLAIM` pays the address it names |
| A call (kind 1) | `POST`: a Solana message. Whoever signs the instruction signs the message, as the same address below; a program signs by invoking `POST` | `INVOKE`: the instruction the exit names, signed for the account that asked by the address `[SSQCALLR, vault, account]` |
| An account (kind 2) | A program sends its own account away, with its data (`crossing::TAKE`, `SEAL`), and whoever owns a token account sends that (`SEND_TOKEN`) | `LAND`: the account is at its address again, as it now is |
| Given back (kind 3) | | `CLAIM` pays whom the entry named, by the entry's number |

* **A message runs as it is taken in.** The batch that takes a call either runs its message as the next transaction, with evidence that says it was ordered
  above and not signed here, or gives the lamports back (Lean `calls_answered`). That it could not run is a claim, which the committee checks
  or L1 establishes (`claim_run::stuck`).
* **In time.** A vault has a window (`V_WINDOW`). No batch settles that leaves behind an entry older than that. An entry is counted from the slot `t` it was made in, or
  from `V_GAP` slots after the one before it is counted from, if that is later; the vault says which in `V_NEXT`, and the record in `D_SLOT`. So whoever sends many has them wait, and does not
  stop the batches: a settler that takes an entry in `V_GAP` slots is never refused (`many_entries_stop_nobody`). An entry counted from slot `t` is taken in, or can
  be had back, from slot `t + window + lease + wind` on, whatever the operator and the committee do (`taken_or_returned`).
* **Once.** An exit has one bit in its batch's record. A call that its program refuses has not happened, and waits. Whoever sends `INVOKE` pays for its compute.
* **Who is calling.** The vault signs no call itself, because it owns the stakers' bonds. A program that has never heard of the ledger sees an ordinary signature
  of an address that only that account below can have used. One that wants more asks to be told: the batch, the exit's number, the lamports and the
  account follow the instruction's data (`bridge_vault::ORIGIN`).
* **Reading.** `READ` takes a path under the settled root and returns, as return data, the record of an account or the salt of a message that ran (`read_true`,
  `ran_true`). Any program can invoke it.
* **Between a promise and a settlement** a program on Solana may assume nothing: the vault has no root for it to read against yet. What the operator's promise is worth is
  its bond.

### An account that lives on either side

A Solana program's account can go down, be run on there by the program that is deployed on Solana, byte for byte, and come home. It is in one place
at a time, under a number that it wears while it is away (`AccountHomes.lean`: `one_place`, `moving_changes_nothing`, `a_run_is_a_run`, `can_come_home`).
A program links `solana-crossing` and writes one `if let` in its entrypoint, with its own rule of who may send an account away. The crate's
documentation says what the program and the account have to be.

* **While it is away** its address on Solana is the bridge's, so the runtime lets nobody write to it or make another account there. Its bytes are kept beside it.
* **On the instance** it arrives where nothing is or lamports alone, or goes back as it left (`Step.arrive`, `account_never_waits`). A program there gives it up with
  the same instruction it uses on Solana.
* **What Solana takes it on**: the batch's proof, and its own run of the program on the account (section 6). For a vault of the first kind, the committee's certificate.
* **Further down.** An account that came down can go on into an instance settled on this ledger, by the bridge's instruction 5 there, and come back up by 6, in the
  transaction that settles that instance's batch. It keeps its number, so its digest is the same on every layer below Solana (`own_number_is_fresh`).
  A node settles it as `SettleChild` (`solana-squared-runtime/src/child.rs`): the message of this ledger, the child's own messages, and the proof of its batch.
  **Nobody operates a child.** Whether a batch of it settles is asked of the proof alone, and every node here does the child's messages again and has all of its state
  (`GET /child/<number>`). So when whoever collected its messages is gone, the holder signs the way home and anybody makes the batch. What was run and not settled has not happened.
  `solana-squared localnet up --layers crossing_counter.so` shows it on a page.
  A vault of the first kind settles this. One that takes nobody's word has no Solana programs on its ledger, and settles the ledgers inside it as the next item says.
* **Ledgers under keys, in one proof** (`step::child`, `step::closing`, Lean `ChildSettles`, `SolanaSquaredClosingTree`). A batch of a child is a leg that the step book leaves as a claim. The closing takes the batch's proof
  and beside it the child's, a proof under the same keys which leaves nothing, by the one verifier; compares the instance, the roots, the entries and the exits with the leg; and states the batch without the claim. The child's
  own children went into its proof in the same way, so one program serves every depth, and Solana checks one proof and hears of no child. The key of a child's account names the program and the keys (`ledgerKey`). The salt of
  the parent's transaction is of all that the child took in and paid. An exit of the child is an exit of that transaction, or with the data `LANDING` it is for the one other account in it. A node has it as `settle_below`
  (`solana-squared-runtime/src/below.rs`), does the child's acts itself and gives its state (`GET /ledger/<account>/…`); `solana-squared ledger` runs one ([the guide](../../docs/guide/ledgers.md)).
* **When the committee is gone**, and the vault is wound out (section 6, either kind), `crossing::ESCAPE` lands it out of the last settled state, following it through up to two instances further down, out of
  none of which more is paid than the ledger above it holds for it; and `crossing::RECLAIM` one that no batch took in. Both are anybody's.
* **As what it became.** An account comes home with the owner it has then. Where that is another program than the one it left with, that program's accounts have to cross to this
  vault too: the record that says so goes with `LAND`.

### Token accounts

The token program has a token account and knows nothing of layers, so its owner sends it (`crossing::SEND_TOKEN`, Lean `TokenHomes.lean`), a program that owns one by signing for it.

* **While it is away** its tokens are in the vault's reserve for the mint, and it stays at its address, empty and the vault's (the token program's `SetAuthority`). Nobody can spend from it, close it or make another
  there. The payer lends it the lamports that it has below, since its own cannot leave it.
* **Below** it is at the same address, with its tokens and its owner, and the token program's own code runs on it where the instance has that program. It leaves by the same instruction. It is not closed below:
  it comes home and is closed there.
* **Home.** `LAND`, `ESCAPE` and `RECLAIM` are as for any account. `FETCH_TOKEN`, anybody's, then pays it what it has now and makes it its owner's, who may be another by then. Tokens that somebody
  paid into it on Solana meanwhile are in it as well.
* **The reserve** of a mint is the sum of what its accounts that are away have (`token_away_balances_sum_eq_reserve`), so whichever comes home first is paid (`reserve_pays`). No more comes out of it than went in,
  whatever an instance says, and each vault has its own.
* **What the ledger's own counts see** is not these tokens: they are in the digest of the account. So a payment from such an account to a token account that was born on the ledger, or the other way, does not balance, and
  no batch that has it has a proof. Both have to have come down.
* **Refused at the start** (`crossing::Unfit`), since it could not be given back as it was: an account or a mint with an extension of Token-2022, which every associated account of that program has (an owner that
  cannot change), as well as hooks, fees and permanent delegates; a frozen account; wrapped lamports, which cross as lamports; one with a delegate, which its owner revokes first, on either layer; and on Solana one that
  somebody else may close. Out of a dead instance an account comes home all the same, and a delegate that it had there is forgotten.
* **The mint's authority** can freeze the account or the reserve meanwhile, as it can any account. Fetching then waits.

On Solana, with the token program of today, leaving is 36,442 units, landing 21,426, being fetched 5,828; with Token-2022, 40,055, 21,428 and 8,947.

### A program makes accounts on either side

That an address is empty is something a program reads, and it can be true on one layer only (`AccountBirths.lean`: `one_ledger`, `one_home`; `tooth_empty_in_two_places` is what
happens otherwise). So an empty address is sent down as an account is, and a program makes its account there with the bytes that make it on Solana.

* **Who sends it** is whoever may make an account there, for the bridge asks for the signature of the address: a program signs for an address it derives, through `solana_crossing::empty` with
  its own rule of who may ask, and a holder for a key, by one `crossing::TAKE`. The address needs one lamport, which the payer gives if it has none.
* **Below**, the System program creates, allocates and assigns, invoked or in a message, on Solana's conditions, and with one more: the address came down. At another address it
  refuses, as it refuses on Solana at one that is away. `CreateAccount` refuses an address that has lamports, so programs do there what they do on Solana then: transfer, allocate and assign, or
  `CreateAccountAllowPrefund`. An account may also be given by one program to another where it came down, but not to a token program: on Solana the bridge could not make a token account of it.
* **Rent** is a constant of the instance (`cpi::Programs::rent`, in the digest that names it). A program asks for it as on Solana. The execution book computes no
  sysvar: the answer is a call record, checked beside the proof (`SbpfSysvarRecord.lean`: `runRec_answers`).
* **Exempt when it is home.** No transaction leaves an account that came down with less than the instance's rent asks for, unless it has as many bytes as before and no fewer lamports
  (`crossing::kept`). It left Solana exempt (`SEAL`), and `crossing::MOVER` records a program only while Solana's rent is no higher than the instance's. So a returning account is exempt as long as Solana does not
  raise its rent, which it has only lowered. An instance below this one has to be opened with no less rent than this one, which nothing checks.
* **Closed below**, an account is an empty address again when the transaction ends. The program may make another there, or send the address home, where one `BACK`, which is anybody's, frees it.
* **An address looked for.** A program below finds its address by `sol_try_find_program_address`, which is what Anchor's `seeds, bump` does, or asks for one by `sol_create_program_address`. The execution book computes
  no hash; the answer is a call record (`SbpfAddressRecord.lean`: `runRec_answers`). Solana passes every bump whose digest is a point of Ed25519 and takes the first whose digest is none. Whoever checks the record hashes as
  often, and is shown each decision by one square modulo 2^255 - 19 and not by a power (`Ed25519Square.shows_sound`): a root of `(y² - 1)(d y² + 1)` for a point, a root of twice that for the one that is none. On
  Solana the program's run is with the runtime's own derivations.
* **Absence.** A program below is given no derived address where nothing is unless it was sent down, because an account may be above; the instruction is refused.
* **Signing.** A program that signs with a derived address of its own sends that address down once, too. The one exception is its signing address for the crossing, which in the hook's own
  instruction reads as an account of the bridge, so that nothing is said of what is at it.

`crossing-counter-sbf` is the smallest program that does this. Its tests take it down and home on Solana's half alone, `solana_squared_crossing` on the
instance's, and `solana_squared_e2e` `crossing::` all the way: leaving, 29,972 units; landing, 18,358; being fetched, 7,025; the program run again by Solana,
486,719. For an address that goes down empty and comes home as the counter made there: 25,832, 22,605, 7,083 and 527,327. Freeing an address that comes home empty is 903.

An instance below this ledger has the same boundary with nothing left waiting (`below_is_a_port`): the parent's transaction that makes the entries settles
the batch that takes them. The bridge's instruction there takes lamports (0) or a message (3), and a message may itself carry one for an instance further down.

`solana-squared-caller-sbf` is a small program that does all three, and `solana_squared_e2e` `calls::` runs it.

**Not there yet.** A network of section 7 whose vault settles by proofs runs no Solana programs, so it gives every message back. It shows L1 that it had to (`l1_shown.rs`),
as it does for an account whose place is taken. Nobody's entry stops the batches behind it. An instance cannot call a program of its parent; it pays
accounts. A program of the ledger cannot make a call above by invoking the bridge: the message names it. A vault settled by L1's own runs of its batches gives every call back on its
quorum's word that it had to; one settled by proofs establishes that.

### A vault whose mempool is Solana

A vault opened with `Mempool { entries: true, .. }` takes entries of its queue and nothing else. Whoever wants something done posts it on Solana, with `DEPOSIT`, `POST` or
`SEAL`. The vault program has all of this, and `solana_squared::mempool` the reader, the key holders and the settler. The node has none of these roles and `keygen` opens no such vault: what is here is
run by the tests `solana_squared_e2e` `mempool::`. Solana's order is the order, and the ledger is what the entries make of its first state, whoever proves the batches and wherever they are cut
(`Mempool.settled_is_replay`, `readers_agree`). `solana_squared::mempool` is a party that reads Solana's history and has the ledger.

* **What L1 compares.** A proof says how many actions its batch has. An entry is one, and a call that ran is two. `CHECK_FLOWS` adds up what the entries come to, and a batch
  with anything else in it has more (`MempoolBook.acts_at_least`, `entries_alone`). It settles on that proof, for whoever brings it: no certificate, no staker, no published data.
* **Nothing is given back that stays.** `BOUNCE` leaves a claim: in the state with this root, this message does not run, or this account cannot be let in (`stuckOf`).
  `claim_run::stuck` establishes it by carrying the message out until it stops. This holds in every vault, not in this kind alone.
* **Sealed entries** (`SEAL` 84, `RESOLVE` 85). The entry shows who signs it, its lamports, a commitment and an envelope, and the
  envelope's length shows that of the message to 32 bytes, which can tell a transfer from a call. The vault names `n` key holders, `t` of whom open it together. A
  holder never gives a key out. Once the entry's place on Solana is final it gives out the 32-byte pad of that one envelope, so there are no tickets, rounds or votes, and an
  order that never landed stays shut (`unplaced_stays_sealed`). L1 takes the key and the message on `t` signatures against the commitment. An envelope that is not sound is refused on
  `t` signatures, and one nobody opened in `V_KEYS` slots is void by anybody's call. Both go back.
* **What the holders can do** to a sound entry is open it or be silent until its time is over (`holders_open_or_are_silent`). The entries behind it wait as long, and keep their places.
* **An entry is taken or returnable** by slot `t + window + keys + lease + wind`, where `t` is the slot it is counted from.

What it asks of a message is that its effect is fixed when it is posted (`a_law_there_is`). One that needs a leg of a verifier key's account does not run here: that account's holder picks the next
commitment later (`tooth_a_leg_picked_later`). So such an account takes lamports in this kind of vault and does not act. The ledger's clock stands still too: only a tick moves it, and that
is no entry.

No account comes down to such a vault (`crossing::TAKE` and `SEND_TOKEN` refuse): who reads it has Solana's instructions, and an account's bytes are in none of them.

What has to be kept is Solana's history from the vault's first slot. A validator keeps some days of it. Whoever joins later needs an archive, or a copy of the ledger from
somebody, which its root checks.

**What it costs.** Measured on LiteSVM with the program as deployed (`solana_squared_e2e` `what_an_action_costs`, a message of 150 bytes, three holders of whom two open), rent and
limits as mainnet has them on 2026-12-23: 2,575 lamports a byte, 50M units a block and 20M an account in one, a block every 200 ms.

| | Units | Bytes of transaction | Lamports |
|---|---|---|---|
| A message in the clear | 28,191 | 474 | 5,000; 1,297,800 held in its record, returned when that is closed |
| A sealed one | 8,463 | 3,924 | 5,000; 1,076,350 held |
| Opening it, by itself | 23,638 | 983 | 15,000: a signature, and two holders' |
| A batch of 16 entries, half of them messages: checked, its claims shown, settled | 62.2M, at most 1.16M in one | 115 transactions | 575,000, or 35,900 an entry |
| The same of 2 entries | 60.0M | 79 transactions | 395,000 |

* **How many a second.** Every post writes the vault, so one vault can be sent 3,500 messages a second in the clear or 3,100 sealed. It cannot settle them: 60M units of a batch are the proof's
  check, whatever is in it, and an entry adds 0.16M. With a tenth of all that Solana computes, batches of 16 settle six entries a second; with one hundredth, one in a second and a half.
* **What moves that** is the fixed part. A room for 128 entries would settle 40 a second on the same tenth (*estimate*: the same check and 128 times 0.16M), and the last proof, at the
  2.6M units that one took (`docs/notes/last-proof.md`), some 75 with 16 entries, if one could be made for every batch: one took a core 132 s.
* **How long.** Whoever has read the queue makes a batch of 16 in 0.16 s and proves it in about half a second (eight threads). The check writes one account, so it takes four blocks or more. On top
  of that is the time until a post is final, and for a sealed entry its opening, or `V_KEYS` slots when its holders are silent. The delay over a network was not measured.
* **Historical measurement.** The legacy vault spent 4,936 to 15,482 units per batch in one transaction. It accepted a quorum certificate without verifying execution.

A posted entry is signed on Solana, so a batch of entries has none of the lanes that check one-time signatures, which with their hashing are 59% of what the room `large` commits: the `queue` room proves 38 actions in a
table of `2^25` bits, which has room for 11 actions with signatures (`docs/notes/proof-size.md`).

## 5. The roles

| Role | Holds | Does | Can do wrong, and what then |
|---|---|---|---|
| **User** | A Solana key, or any verifier key: hashes (`step::Keys`), Ed25519, a circuit, a quorum of ML-DSA-65 devices, a treasury's, a gate's | Deposits on L1 (`DEPOSIT`), signs or proves legs, claims exits (`CLAIM`) | Nothing about its own state mints anything: the kernel balances every action |
| **Sequencer** (a staker) | A `$DREGG` stake of its own on L1 (`STAKER_BOND`, `STAKER_UNBOND`, `STAKER_RELEASE`), beside any number of others | Orders actions, proves the batch, publishes its data | What it signed, and nothing else: two blocks for one slot, two promises for one slot or number, two certified blocks for one number, or one promise where L1 settled another batch. (L1 also judges a strip that is not the header's, but by `samasika::Strip`, which no node signs yet: `core::strip_message` is another message, so a watchtower only warns.) Its whole stake goes, 90% burnt and 10% to the finder; and for two certified blocks what stood behind it when it signed. Nobody else's. To be away costs it nothing. It can leave a user out of a batch |
| **Settler** (anybody) | The batch with its certificate, or its proof | `SETTLE` | L1 refuses what the certificate or the proof is not of, and a tip that no blocks lead to |
| **Committee** `(t, N)` | A roster on L1 (`Handoff`); quorum by the two-thirds rule | Checks batch, claims and data; signs the header; signs the next roster (`HANDOFF`), and none while a batch it locked is not settled: the next roster would not know the lock, and could break the operator's promise of it | A dishonest quorum can settle a false batch in a vault of the first kind (section 6) and can withhold data in any |
| **Watchtower** (anybody) | Signed promises and statements it has seen | `STAKER_SLASH`; `WIND_OUT` when the committee is dead | Evidence that convicts nobody is refused by L1 |
| **Light client** | One roster it trusts | Follows hand-offs, checks a certificate, checks one opening of the 144-byte commitment to the data, opens one account | It takes the batch's execution from the committee, and their word that the data was published: the opening's places follow from the header, so it shows only that the batch's maker had the data |
| **Child instance** | An account of its parent, whose commitment is the child's state | Settles its batch in a leg: one proof, which Solana checks itself where it takes nobody's word, or its actions run again | It takes no more than its port, whatever it proves. Its account's key names its code, and which child of that code it is its account says: `child_id` of the parent and the address, which is itself of the key, the first state and a number (Lean `ChildIdentity`). So its first owners know its name before the account is there, and what they sign there is good in no other child |

**Stakes.** Each staker has an account of its own at `[SSQSTAKE, vault, staker]` (`samasika::Staker`): the key its wins of a slot are drawn with, the token account it is paid
back to, what is in the table and what is on its way out. An instruction reads no other staker's but that of whom the stake stands behind, and goes on if that one has left or was
convicted. So none can hold up another: anybody stakes the least or more at any time, and
whoever asks has a staker paid back whose window is over (`STAKER_RELEASE`), to the account the staker named. The table is the Merkle tree of the active stakes, twenty levels
deep, under the compression that the ledger's circuits have; its leaf is `H(vrf key, [stake, 0, 0, 0])`. L1 keeps the root and the total as they were when each of the last four epochs
began, and epoch `e` is drawn with those of `e - 1`. A stake that leaves the table is at risk until the second epoch after is over
and then for the vault's window.

**Certificates.** A vault opened with a committee of zeros is its stakers' (`finality.rs`). A stake stands behind a staker, itself unless it names another in `STAKER_BOND`, and that
staker's account says what stood behind it when each of the last four epochs began. `CERTIFY` takes a statement that the next block is certified, signed by stakers behind whom stood more
than two thirds of all the stake, by the table that the block certified before it was drawn with. A statement names the one before it. It is of the block as its producer signed it and of the
batch's header on L1, since the block alone says nothing of the state after its sealed orders. Then `SETTLE` takes that batch with no more signatures, and no other batch of the
number, whatever run or proof there is of it. Certificates may be 128 batches ahead of settlement. One transaction takes 24 signers (3,960 bytes, 82,842 units).

L1 takes certificates by the table of epoch `e` until epoch `e + 3` begins, so whoever signed two statements of one number has what it had in the table at risk for the whole window after. If
nothing was certified for that long, anybody has the next statement measured by the table of these days (`CERTIFY` without data). The statement stays the same, so nobody signs a number
twice.

**Convicted stake leaves the total.** A convicted staker signs nothing more, so with a third of the stake convicted no quorum of the whole could form until a later table. Beside each of the four tables it
keeps, the vault has the weight in it of the stakers convicted since its epoch began, and `CERTIFY` measures a quorum against the rest. The lottery's slots are drawn with the whole table still. Two
certificates that conflict show all the same that more than a third of the whole table is convicted or signed both.

**Stake behind a staker shares its conviction** for two statements of one number. Its weight is mostly others' stake, so if only its own were taken, two certificates that conflict would cost little. The
evidence shows the statement before the two, whose slot says by which table they were signed, and `STAKER_SLASH` notes that table in the convicted account, once for each such table, also when the
staker was convicted before. Everybody's account says behind whom its stake stood when each of the last four epochs began. `STAKER_SHARE` takes all that stood there from one such stake, 90% burnt and 10% to
whoever sends it. Until then that stake cannot be moved, taken out or paid back: those instructions come with the accounts of whom it stood behind and are refused while it owes. Whoever left before the
table, or came after it, owes nothing, and neither does who stands behind itself. The unbonding window has to be shorter than an epoch, so no account forgets what can still be asked for. This is the
one rule by which one staker's signature costs another.

**What a node has signed is on a disk before it is sent**, and there it is whole, the old or the new, whenever the machine stops (`durable.rs`). The last statement a staker's key signed is
beside the key's file (`operator.key.signed/`) and not in the node's directory: a node whose directory is lost or made anew goes on after the last number and sends that statement again, and a
second node with the same key does not start. Move the two together.

**A committee hands over** by `solana-squared hand-over --config committee-i.toml --entry-hex ...`, with the member's node down. The entry is on the disk, then the member's seed is written over, and
only then it signs. It refuses while L1 may still settle a batch whose header it signed. Once L1 has another committee, a node of the old one erases its seed by itself. Until the end of its epoch
that seed is on the member's disk, so whoever takes the disk before then can open what a batch of the epoch left sealed: a node forgets a number's keys in memory alone.

### One step across instances

Two instances that know nothing of each other do one step together, or neither does it (`solana_squared/atomic.rs`, Lean `CrossInstanceAtomicCommit`, `ArbiterPanel`): Alice's deed in one for Bo's money in another.
Each moves what it gives into an account under the step's key, and confirms it when shown that the others' are there. A panel of `m` arbiters, which are instances too, decides, and `l` of them are enough. Each writes in its
book that it is for a commit, before its deadline, and then that it accepts it, shown `l` that are for it. An account pays when shown `l` that accepted one outcome. From the deadline on the arbiters go
through views, in each of which another of them speaks first, for what one of `l` accepted last, or for a fail.

* **Two accounts pay by one outcome** if `2 (m - l) + 1` arbiters are on the rules (`atomic`), whatever the others do; no fewer do (`price`). Where all have to answer, one is enough.
* **Up to `m - l` that are gone hold up nobody**: from every state the others can end the step (`panel_never_deadlocks`). With `l = m` one that is gone locks everybody's money for good.
* What is shown is an instance's own certified statements, one after another from the one that the parties signed, and accounts in the states they are of. When the stakes change on the way, the
  next table is in the book of the statement that ended the last one's term. More than 4,096 statements are shown in parts (`Follow`).
* **An arbiter that says two things** is convicted by two signatures of one number for each of more than a third of its stake (`forks_convict`): `STAKER_SLASH` takes those bonds. Where the parties agreed
  so, the conviction does for its word and nobody waits for it, also with `l = m`. The other ways to break one's word (`audit::AuditCase`) convict too, but L1 has no call for their evidence yet.
* **Stakers who are gone.** A staker signs statements with one key and keeps it, so this rests on the stake of a table staying on the rules after its term. `ClosedEpochCrossRoot.closed_epochs_are_sound` is what would do
  instead: the end of a term signed by a key of its own, with every other key of the term lost before.
* A node takes these legs as `AcrossInstances` and gives a certified account by `GET /light/certified/<number>/<account>`. A table of stakes that a batch writes in the book is in its public part, and
  a member votes for it only as it sees that table on L1. Nobody but the parties drives a step on: there is no command for it.
* These legs depended on the retired certificate-only path. The vault cannot establish them, so a batch containing one cannot settle (section 6). Two accounts on one ledger can still use one transaction with a leg for each.

**The numbers of the slot lottery** (Lean `Samasika/Parameters.lean`, with the argument). A slot in forty has a winner when all stake draws; a sub-window is `2^14` slots, a window ten of them, an epoch 63,
and the seed is gathered in the first 42. They are made for a block that reaches every producer within four slots, its proof made and checked: then the inequalities that Theorem 2 of Ouroboros Samasika
(ePrint 2020/352) asks of the parameters hold with two thirds of the stake honest while half of it is awake, and with three fifths while all of it is. Lean's `Theorem2` asks for a pivot in every 22,118 slots beside them, whose odds are not proved: in a simulation of 45 million slots two thirds always had one, and three fifths lacked one about once in 1.5 million slots. How long a slot is, the vault says (`slot_len`, in slots of L1; `keygen --slot-len`):
a quarter of the longest delay. Five of L1's 200 ms make a second, for four seconds. On 2026-12-23 a slot's proof took under 0.3 s on one core (0.12 s on four) and 8 ms to check, and a megabyte took 1.1 s, 150 KB 0.25 s, over an
open connection to a host 112 ms away. The rest is for longer ways, new connections and clocks that do not agree, none of which was measured: a network that knows its delay to be shorter can take shorter slots. Everything below is in proportion to that delay.

| One block in | Slot; latest block | A block every | Safe from a fork made off the rules at 2^-40; 2^-80, two thirds honest | The same, three fifths honest | Epoch |
|---|---|---|---|---|---|
| **40 slots (what runs)** | 1 s; 4 s | 40 s | 9.1 h; 15.2 h | 29.7 h; 48.7 h | 11.9 days |
| 40 slots | 0.4 s; 1.6 s | 16 s | 3.6 h; 6.1 h | 11.9 h; 19.5 h | 4.8 days |
| 64 slots | 1 s; 4 s | 64 s | 14.0 h; 23.3 h | 44.1 h; 71.8 h | 8.7 days at least |
| 4 slots, outside that theorem | 4 s; 4 s | 16 s | 2.6 h; 4.6 h | 7.8 h; 13.5 h | not covered by it |

At one block in 40 slots the hours are Lean's (`MarginNumbers.final_two_thirds_delay4`: 32,652 and 54,664 slots; `final_three_fifths_delay4`: 106,959 and 175,333); the other two rows are from a script, in floating point. They are the odds of `FinalAfter`: the race of a block's chain against every fork whose blocks since it parted were all made off the rules. They are not the odds of Theorem 2's premises: `Pivots` asks for a pivot in every 22,118 slots, `ForkFloor` counts each window without its ends, no theorem says how likely either is, and so none says after how long the lottery alone is final. A batch that the committee has locked, or L1 has settled, does not wait for any of it.

What an epoch costs is a staker's way out: a stake that leaves is at risk until the next epoch's end, so up to two epochs, 24 days at a second a slot. Sub-windows of `2^13` slots would halve that. Two thirds honest would still be
covered, with 60% of all stake awake, and three fifths no longer by the theorem.


**Time on L1.** A batch names the tip its blocks end in. L1 takes a later slot than the vault's and none that its own clock has not come to, checks the counts of the last eleven sub-windows
against the ones it had, and works out the least window density itself; the batch does not say it. A batch whose blocks lie in more sub-windows than are counted settles in parts. A block that lost
its slot to another winner's convicts nobody: only a promise, which is made after the committee's lock, says that a batch will settle.

**What a promise is worth.** The vault keeps the digests of the last 256 batches it settled (`bridge_vault::HISTORY`). One promise with the operator's
signature is enough to take the bond if L1 settled another batch at its number, until 256 more have settled. An honest operator promises only the header of a
batch whose lock it holds. No other header of that number gets a quorum's signatures, so its promises are kept whatever others do.

Settling by proof (`CHECK_*`) needs no role to check the proof: anybody may open a check of it and carry it, and every call of one is
signed by the key that opened it. Another cannot go on with it; they open their own.

**Orders from an EVM chain.** Somebody who wants lamports in this ledger for ether locks the ether in an escrow (`OrderEscrow.lean`, a Jaune program)
under terms that name a deposit: lamports, the account in the ledger, and who has them back should the vault be frozen first. A solver makes the
deposit with `vault_order::FILL`, and the program writes one permanent record of the order; after the order's time `EXPIRE` writes that it expired. The
escrow pays the solver by the first record and gives the ether back by the second. It takes a record on the word of its gate, today `t` of some
members. It never gives ether back without a record, so it waits for as long as Solana or the gate does.

**Pay for settling.** An exit addressed to the 32 bytes `SSQ exit to whoever settled this` (`bridge_vault::SETTLER`) is paid to the key that carried
the check beside which its batch settled. Signing `SETTLE` or `CLAIM` does not redirect that payment. So a batch the committee certified with such an exit pays whoever brings it to L1. Anybody can pay for it with a transfer that leaves the ledger (`TransferOrExit`) for those 32 bytes. No node makes this exit by itself, and
the fees the kernel collects cannot be drawn to fund it.

So a batch that nobody pays for is a gift of whoever settles it, and a deposit of one lamport asks for one. The sequencer of a public network gives them out of an allowance (`[purse]` in its
configuration, `purse.rs`): so many at once, and one more every so often. A batch with enough lamports for the settler in it (`settle_lamports`) is made at once and takes nothing out. What comes in when the allowance is used up
shares the next batch. By Lean `SettlingPurse.spent_is_bounded` strangers make the operator settle at most `burst + t / every` batches by time `t`, however many deposits they make, and by
`nobody_waits_longer` nobody waits longer than `every`. With the numbers that `keygen` writes that is 0.06 SOL of fees in the first hour and 0.014 in each later one.
The allowance does not hold back a batch when the oldest entry of the queue has waited for half of the vault's window: past the whole of it, with more behind it than a batch takes, no batch would settle
(`Boundary.tooth_too_far_behind_for_any_batch`). The other half is time for whatever keeps the settler away (`the_other_half_is_time`), and strangers have one batch in every four entries' time by it (`pressed_are_bounded`).

**One committee after another.** A committee has the batches of one epoch, and which those are the manifest says (`max_seqs_per_epoch`, `first_epoch_seqs`). While the epoch runs each member makes its keys of the
next one from a new secret, and the sequencer's batches carry the registrations, so that everybody with the state has them. When L1 has settled the epoch's last batch every node can work out the next entry. Each member
writes down that its epoch is over, loses the secret, and signs the entry; the sequencer shows L1 a quorum's signatures (`HANDOFF`); and the next batch is the new epoch's. It takes the time of a settlement and a transaction. A
quorum does it without the others. A member that was away asks for the entries it missed and checks them from the last one it has; it makes its keys of the running epoch then, has a vote again as soon as a batch has brought its
registration, and no part in that epoch's tickets. A light client walks from the entry it pins by the same signatures. The numbers stay the manifest's. Keys of slot
encryption are of the first epoch, and orders are sealed to reserved tickets after it. A wallet reads 255 hand-overs in one package, and needs a newer entry to pin after so many.

**A seat goes to whom its holder names** (`seats.rs`, Lean `CommitteeSeats`). The state has who holds each seat, by epoch. The next holder signs that it takes a seat at its address, the present one that the seat is that one's, and a batch of
epoch `e` brings both words for epoch `e + 2`, once a seat, and to no key that has another. So the roster of the coming epoch is fixed when this one begins, and members register under it. The next entry that members sign has
the root of the state's roster, and a node goes by no other. A holder who is not the operator has no token: it signs what it sends to `/peer`, and is sent what the operator's key signed (`peers.rs`).

## 6. What the vault requires

`OPEN` requires a nonzero execution identity and wind-out period. `SETTLE` requires a completed proof check.
An old vault with a zero execution identity cannot advance. A dishonest quorum can withhold data or stop,
but its signatures alone cannot install a false state.

| Batch | What L1 checks |
|---|---|
| Step with claims | The proof and the matching claims in order (`CLAIMS_*`, `claim_run`). These can include legs and consents under Ed25519 keys, program transactions, treasury updates and upgrades, private notes and pool trades. |
| Step without claims | The proof under a pinned key. The batch needs no `CLAIMS_*` calls. Both examples in `demo` use this path. |
| Closed batch | The proof includes its claim checks. The vault can pin the key for `closed`, `keyed`, or both. |
| Unverified claims | The batch cannot settle. See `Env::shows` and `step/l1_claims.rs`. |

When the committee stops, anybody can wind out the vault after the lease plus `V_WIND_SLOTS`.
`RECLAIM` returns deposits. `ESCAPE` pays accounts that can demonstrate their right to leave, with treasury
updates still subject to the floor. An unsupported key may have no escape path. The `solana_squared_e2e`
tests (`ssq26-*`, `ssq34-*`) cover spans, treasury claims and wind-out.

## 7. The network

`panzk/crates/solana-squared-node` has two programs: `solana-squared`, which makes a network's keys and runs its processes, and
`solana-squared-node`, which is one node.

```sh
cargo build --release -p solana-squared-node
# L1 in LiteSVM, four members, a sequencer, two provers, a watchtower and a light client: ten processes.
target/release/solana-squared localnet up --dir /tmp/ssq --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
target/release/solana-squared localnet status --dir /tmp/ssq
target/release/solana-squared localnet down --dir /tmp/ssq
# In place of one sequencer, four producers with stakes of 30, 25, 25 and 20, a block about every 16 seconds, and sealed orders.
target/release/solana-squared localnet up --profile samasika --dir /tmp/ssq4 --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
```

`localnet up` takes `keygen`'s `--producers`, `--slot-orders`, `--seats`, `--slot-len`, `--max-seqs` and `--no-pool` too, and they go before what a profile says.

| Role (`--role`) | Holds | Does |
|---|---|---|
| `sequencer` | The operator's key, and the faucet's; of many producers each has its own | Takes actions, proposes each batch to the committee, promises its header, hands out proving jobs, publishes and settles |
| `committee` | One member's Ed25519 key and the seed of its votes and ticket keys | Votes twice on a batch, releases the keys of its tickets, makes the header again from what was locked, checks the proofs, signs; serves the published data |
| `prover` | A key that pays for L1 transactions | Asks the sequencer for a batch and proves it. When L1 has waited long for a batch, settles what the committee certified |
| `watchtower` | The same, for the finder | Keeps the promises it is shown in its log, compares them with each other and with what L1 settled, and sends again what L1 did not get; sends `STAKER_SLASH`, `WIND_OUT` |
| `light-client` | Nothing | Follows certified headers and answers wallets |

**A batch.** The committee locks it by two votes of a quorum before anybody can read its sealed orders. The lock opens them. The batch is then a
function of what was locked, so its header is known before its proof is, and a member signs no other: an operator that leaves out an order,
moves one or adds one gets no certificate.

**Many producers** (`core/producers.rs`; `keygen --producers 40,25,20,10,5`). Then each of them stakes on L1 under a key of its own (`STAKER_BOND`), and none has a seat. L1's
clock counts the ledger's slots, `--slot-len` of its own to each. In every slot each producer draws in private against its stake (`samasika::draw`), so nobody knows beforehand whom
to hold up. An epoch is drawn with L1's table of stakes as the epoch before it began, which every node makes of the stakers' accounts there and checks by the root. One slot in forty has a winner, who proposes a batch in a block: a header that says the whole chain in 352 bytes, a proof that it follows the last block and that the slot was won (146 kB, a
tenth of a second to make), and a signature.

* **A slot without a winner** has no block. A producer that is away owes none and loses nothing.
* **The chain does not wait for a lock** (`Chain`, Lean `Samasika/CertifiedGrowth`). A producer builds in every slot it wins, on the tip it holds. Nobody knows the state after a batch whose
  orders are sealed, so only a block right after a locked one has orders or actions. Every other block is empty, and an empty batch is a function of the blocks before it (`producers::empty`): whoever
  has the chain sees whether a block may stand where it does, without the batch.
* **The tip a node holds** is the best by `samasika::better_with` among the chains that have its last locked or certified block, and the last block that a quorum prevoted after that, since somebody may be locked on it. Among
  chains that parted lately that is the longest, by an order in which no two tie, so all that have seen the same blocks hold the same one. Of three or more that parted long ago the pairs are compared one after another, and that
  their order never matters is not proved (Lean `ForkChoice.one_by_one_is_canonical` is of chains that parted lately). So two winners after one block end in one chain, and the other producer's actions go into a later batch.
  The chains decide which of the two it is, and not the two blocks: a producer that wins again before it hears of the other goes on from its own block, and its chain is then the longer one (`canonicalTip_longest`).
* **The lock** is a vote of the stake. The producers are the committee, each with one key for its blocks, its votes and its registration, and a vote weighs what stands behind its staker in the
  table by which the block is certified (`Common::weigh`, Lean `Finality.one_lock`). So the quorum turns over with the table, and a member that has left, or was convicted, has a vote of no
  weight. A staker whom the manifest does not name has registered no keys for votes: its stake is in the total and votes for nothing. The votes of the first number without a lock are for a block of that number or any above it, and a lock at a block is
  of all the blocks up to it. A member prevotes only a block on the chain it holds; once it
  knows that a quorum prevoted one, only that block or one it is shown a quorum's prevotes for, and in later rounds. In a round up to the one it is locked in it prevotes nothing. Lean `Samasika/StakerProgram` is this program, and has the rules that
  `Finality` asks of a staker as theorems about it. It goes on to the next number by a lock and never by a certificate, which may be of a block in the middle of what one
  lock has (`VotesAtLocks`).
* **A round of votes** is the slot of the block voted on, so there are always more, and nobody uses them up. The maker of the last block asks for the votes, and every other producer does when nothing came of that in four rounds' time. A
  block that a quorum prevoted is proposed again in the round of a later slot. The rounds that orders are sealed to are others: the number of blocks known for the batch's number.
* **Less than a quorum.** Then the chain grows under Samasika alone and nothing more is final, for as long as it takes. When the quorum is back it locks the last block, and all before it with that. The stakers then sign the
  statements of all those blocks in turn, and L1 takes them one after another. The blocks, the locks and the last prevotes of a quorum are on the disk, so all of it goes on when every node was down.
* **No key opens an order** until two votes of a quorum have ended the fork. Every producer opens the locked batches one after another and has the same
  state after each. The maker of a batch promises it against its own stake, has it proved, certified and settled; another does when the maker has not in twelve rounds.
* **The certificate of the stake** (`core/finals.rs`, Lean `Samasika/Finality`). A producer that holds the lock of a batch and has opened it has made the header with which the batch
  settles. It signs the statement that the block and that header are the next final ones, after the statement before, so all that hold the lock sign the same 120 bytes. The signature is on its
  disk first, and it signs one statement a number. When stakers with more than two thirds of the stake have signed, by the table that the slot lottery uses at the block before, the
  block is final: no node takes a chain without it, however long or dense (Lean `certified_stays`), and a node that was away for long begins again at a final block after which a lock begins,
  and at no other. With a third of the stake away nothing more is final and nobody loses anything. The producers keep every batch that is not final, and one that comes back takes them one after another
  and signs each. `/status` has the number of final blocks (`final_blocks`).
* **The certificate establishes finality.** A producer presents the quorum certificate to L1 (`CERTIFY`). On the default proof network, settlement also requires a proof of execution.
  The vault checks it against the pinned room. A producer can take over if the block maker misses the deadline.
* **Two statements of one number** with one staker's signature: whoever gets both hands them to the watchtowers, and L1 takes the stake, and what stood
  behind that staker in the table (`STAKER_SHARE`). What a quorum is
  measured against is then the stake that is left, so the others go on, also where that staker had a third or more.
* **Two blocks for one slot** with one producer's signature: a member that gets both hands them to the watchtowers, and L1 takes the stake (`STAKER_SLASH`).
* **Actions** go to any producer and it passes them on.
* **Another history** (`Chain::consider`). A node that comes late is told chains and takes the better one (`samasika::better_with`): the longer of two that part late, and of two
  that part early the one with more blocks in one window after the fork, which the headers of both show (`Chain::fork_cert`). So whoever has the keys of producers that left, and fills every later slot, still does not make up for
  the slots right after they left. A node gives up no block whose lock it saw, and takes no block without the proof of its slot.

**Orders without a ticket** (`slots.rs`, `slot_encrypt`). Where the members registered keys of slot encryption (`keygen --slot-orders`, and always with many producers) an order is
sealed to a round, over the batch before: 2.3 kB beside what it holds for four members, 2.6 kB for 128. The sender asks for no ticket. It takes the members' keys for that batch from
`GET /slot-keys` and checks each against the root in the manifest (`SlotSender`). A payer has one a round, and its ticket is a function of the round and the payer. It signs two fees for one
nonce: the order's, and that with the price of the batch's key set. The ledger takes the second when nothing makes the ciphertext, so the order that was spoiled pays for the bytes that show
it, and it costs the others nothing. With many producers the keys are of equal seats, shared out by stake
(`--seats`, `slots::Seating`): as many open an order as every quorum has, and no third of the stake has them. The seats are those of the stakes at the start. When the stakes have moved so far that this is
no longer so, the network takes no such orders until its members register keys for new seats, which is not built. Nor are more keys for the same seats: each has 256 (`slot_encrypt::EPOCH_SLOTS`), one for each batch
with such an order in it, and after those the network takes none. Two things to know. An order that was sent, and that the batch of its round leaves out, is opened by the batch's keys all the same: a ticket's own key
keeps such an order shut. And with fewer than 85 members, one honest member's key for the locked batch may by chance fit an order sealed to a round that failed
(`sealed_across_rounds` in `/status` is false); at four members it takes two such chances, about one in 90,000 a failed round.

**The log** (`wal.rs`). What a node promises, votes, releases or signs is in a log on its disk, with `fsync`, before it is sent. A node that is
killed starts again from it and answers as it did. A record that was half written when the power went is cut off. A second process that is started on the
same log stops at once.

**The published batches** (`core/shelf.rs`). Each member and the light client keep every certified batch under `wal/batches`, and the ledger after each from the last
that L1 settled. So a light client that starts again when the committee is gone still shows every account. In a frozen vault it shows them as L1 ended with them,
whatever was certified after that. A light client that was away asks the members for the batches it lacks. Nobody deletes old ones: `<number>.batch` may be
moved away once all it pays is claimed.

**Running it.** `/health` answers while a node runs. `/ready` answers 200 when it can do its work, and 503 with the reasons when L1 has gone quiet, the vault is
frozen or holds less than it owes, a light client lacks the settled state, or a sequencer has a batch that has not settled for three minutes or that nobody can prove; `rollout.sh` waits for it at each host. `/status` is JSON and `/metrics` the same for Prometheus.

**Who made a batch, and what became of its orders** (`core/standing.rs`). Each node says what it checked itself, and `null` where it did not. `/status` has `producers`: their stakes in the
table that counts for the next certificate, what of it is needed, the last eight blocks with slot, producer and whether this node checked the proof of the slot (a node that began again at a
certified block took that one on the certificate), and the last final block with its signers and their stake. `sealed` has the seats, the threshold, and for the last eight batches how many
orders were locked, opened, void (nothing makes the ciphertext) and empty (it opens to no action). `/light/batch/<seq>` has the same of its batch as `block`, `final` and `sealed`. A producer
sends each batch that it opened with its key part to the light clients (`OpenedBatch`), and a light client that lacks one asks (`FetchOpened`). It takes it for a batch that it has seen locked, and reads the
orders by the key part as the members do. The round that is being filled is a producer's own to say: `sealed_round` in its `/status`, and in `/next`, which a light client passes on.

```sh
solana-squared check --config sequencer.toml          # before a start: manifest, keys and who can read them, log, port, vault, the payer's lamports
solana-squared status --manifest network.toml         # every node: ready or why not; fails when one is not (--json for all of it)
solana-squared vault --manifest network.toml          # the vault, from L1 alone
solana-squared wal --dir wal/committee-0 [--records]  # reads a log, also of a node that runs
solana-squared deposit | claim --seq N                # in and out (--manifest, --payer-key)
solana-squared wind-out | reclaim | escape --address A [--to B --signer-key K]   # out of a network whose committee is gone
```

`claim` lands what batch N pays: lamports and accounts of Solana programs. `submit` and `account` send an action and show an account. A treasury leaves a frozen
vault by its circuit, and these commands do not do that (`L1Action::EscapeAccount` does).

**L1** (`l1.rs`). The nodes speak Solana's JSON-RPC, to a cluster or to `solana-squared l1-server`, which is LiteSVM with the vault program behind
the same calls and one more that moves its clock. Every batch settles by a proof that L1 checks.
The manifest pins the `venues` room and its sealed key. On a cluster `bootstrap` makes the token, seals the proofs' key
and opens the vault, `localnet up --on-cluster` starts the nodes, and `journey` does what a user does and checks each step.
[`solana-squared-devnet.md`](../../docs/notes/solana-squared-devnet.md) is the network on Solana Devnet, and how to make another.

**Private notes on a network that settles by proofs.** The step book's proof says that every batch balances, and names a leg of the notes' account by a claim. L1 establishes it in
two parts. The owners' proofs, one for each note that is spent and one for a clearing, are checked by the slab verifier's program (`dsig-solana-sbf`), each in an account of its own
(`l1_slab.rs`); the account's key names that program and the digests of its two circuits, so nobody who settles chooses them. The rest is carried out by the vault's program
(`claim_run::shielded`): the tree of notes, the nullifiers with their histories, the rate, and the pool's order, which it runs itself. So neither the operator nor the committee is
believed about private notes. It costs units and transactions on L1 for every note that is spent. A clearing takes six offers at once there and sixteen where a committee
checks it, for the circuit of eight has more words (2^14) than the verifier's program takes. `L1` in LiteSVM needs that program too: `DSIG_SOLANA_SBF_SO` names it.

**Between nodes** (`net.rs`). A message is a `POST /peer`, and what the receiver has to say to it at once comes back in the answer. So a prover
needs no address: it asks for work. `auth_token` in a node's configuration, one for the whole network, keeps others from that endpoint;
`keygen` sets none. It is sent as it is: between machines, put the nodes on a private network or behind TLS. Votes, headers, releases and promises carry
their own signatures and do not rest on it.

**Solana programs on legacy networks.** The default proof network rejects guest programs. A legacy manifest names the programs that the ledger runs (`programs`; `keygen --solana-program <address>=<its .so>`, once for each). They are
in the instance's name. `localnet up` puts them on its L1, and opening the vault lets their accounts cross. Then:

* An account that its program sends away on L1 arrives in the next batch, with its bytes, which every node reads from L1 and checks against the queue's digest.
  One that finds its place taken goes back, and that it is taken is one of the batch's claims.
* A `message` action is a legacy Solana message made for this ledger (`evidence::message`; what stands for the blockhash begins with the 24 bytes of `solana` in
  `GET /network`) with its signatures. A message that comes through L1's queue runs as it is taken in, or goes back.
* Nobody proves a run. The evidence of a message is the message with its accounts as they were, and each member of the committee runs it itself, when it makes
  the batch again from what was locked and when it checks the batch's claims.
* A batch's published data has, after the tape, the bytes of each account that came, changed or left in it (`book::accounts_of`). So whoever has the data can land an
  account that left (`L1Action::LandAccount`); its program then fetches it.
* When the committee is gone, `GET /light/account/<key>` has what lands an account as it last was (`L1Action::LandEscaped`), and `L1Action::ReclaimDeposit` gives
  back one that no batch took in.

**The other venues** (`markets`). Check `genesis_markets` before relying on these accounts. When `proof_shapes` is present, a taker can trade against the concentrated pool and the house book under the two registered keys.
The ordinary proof network leaves the demo purse unfunded. Its seeder checks that both venues report `takersOnly` and `l1_proof`.
A legacy network with these markets begins with a pool with concentrated liquidity, an order book whose offers are the house's, and a hall
for baskets of three test goods. Each pool or book moves once a batch, by one proof of all its orders. The hall is an open market: an order is public when it is paid
for, and the first batch of the ledger after the hall's window resolves it with every order that waits, at one price a good. Nobody signs the result: the
receiver checks the certificate, and that nobody is left out (Lean `PanZk.Zkvm.BasketStores`). The money is in the hall's account and each good in a store
of its own, which moves only as a leg of the hall in the same transaction says. An owner has an account for each good, at the good's number.
`keys/house.key` signs the house's orders, which answer everybody else's in the same batch of the hall, and its gifts of test money, once an account and less as their purse empties. The
operator who has it could trade against orders it has seen: it is for test networks. Nobody can add liquidity to the pool: its proved program trades against
ranges and has no step that changes them.

**For wallets.** The light client serves what the Solana² Cipherclerk and the web desk ask (`dreggference/web` finds it on this machine, or by `VITE_SOLANA2_NODE`).
Answers are `{"ok": …}` or `{"error": "…"}`. What changes the ledger goes on to the sequencer.

| Request | Answer |
|---|---|
| `GET /network`, `GET /state` | What a wallet pins; the shielded account, the pool, the private offers that wait (`window`), the last clearing (`cleared`), and the last header with its certificate and a sample |
| `POST /quote`, `/faucet`, `/swap`, `/exit` | As `solana-squared-desk` answers them; the last three once the batch is certified. An offer that the batch does not fill is answered `{waits, until, met}` and tried again when the price moves, until its last slot; `met` says that the pool alone would have paid its limit, and that the search for the batch's one price missed |
| `GET /markets` | The pool with concentrated liquidity, the order books and the hall of baskets (`markets::view`): prices, offers, who waits, and the last batches of the hall with their certificates. `null` where the network began without them |
| `POST /markets/quote` | What an order there would come to now, if nobody else came: `{venue: "clmm" \| "book" \| "hall", …}` |
| `POST /market` | An act on them (`markets::MarketAct`), answered once the batch is certified: `order`, `quote`, `basket`, `collect`, `fund` |
| `POST /submit` `{"kind": "shield", …}` | A public account's payment into private notes, on a network that has them. The payment is public |
| `POST /renew` | A shielded note into a new one of its owner. It takes back an offer of the note that waits |
| `POST /submit` | Any action. The operator's receipt, with its promise when the bond covers it |
| `GET /ticket-keys?seq=&round=&ticket=` | The members' keys for a ticket, which the wallet checks against their registered roots |
| `GET /next` | The number and slot of the batch that takes what is sent now, and how many sealed orders wait for it, as a producer says |
| `GET /slot-keys` | The members' keys of slot encryption for the next batch, each with its path to the root in the manifest |
| `GET /light/account/<key>` | An account with its opening, the header's evidence, and what `ESCAPE` takes for it if the vault is wound out; for a Solana account that came down, its program, data and number too |
| `GET /pool/buckets?from=&to=` | The shielded account's nullifiers by epoch, with its proof. A wallet makes its own openings from them (`global_nullifiers::GlobalSync`) |
| `POST /watchtower/preconf` (at a watchtower) | Takes a promise that somebody holds |
| `GET /names`, `/names/v2`, `/names/v2/snapshot`, `POST /names/v2/submit`, `/names/v2/blind-eval`, `/names/v2/ask/<commitment>` | The directory of handles: the ledger's account that commits to it, with the frame that opens it; its records, or private queries of them; an operation of a name's owner |
| `GET /studio`, `/studio/whole`, `/studio/proof/<process>` | The studio's generative pieces, whose root is in the same account's state; and the proof of a mint that went through this node |
| `GET /ws` | Promises, locks, certificates and settlements as they happen |

**The directory of handles and the studio's pieces.** One account of every ledger, from genesis on, commits to both (`names.rs`, `names/bound.rs`). Its key takes proofs alone, of six
shapes that the key pins: an edit of the directory with or without a payment, its seal at the end of a batch, and a mint or a handover of a piece. Each change is a claim of the batch and the closing
book takes its proof in, so L1 settles no batch whose directory or studio is another. A mint shows that a RISC-V program (`rvlift/guests`, one of three that draw) drew the picture from some private seed and
settings; a wallet's browser makes the proof and can check anybody's (`dreggference/web/wallet-ext/art-wasm`). Each piece takes 5 KB of every state, and a studio takes 512.

**On several machines**, `solana-squared keygen` writes the keys and a `cluster.toml`. Fill in its hosts, and
`solana-squared deploy-systemd` writes a systemd user unit for each node and a script that rolls them out over ssh, one at a time. Each
host gets its own nodes' keys and no others. There is no container and no orchestrator.

**What is tested.**

| Test | What it runs |
|---|---|
| `chaos_netsim` | The nodes' state machines, the ones the programs run, in one process under a simulated network that loses, delays and reorders messages, splits, and kills nodes |
| `samasika_consensus` | Five producers of unequal stakes with the proofs of their slots, over three epochs: two winners after one block, two producers and a member away, a maker that goes down with its batch locked, an order opened and a spoiled one that pays, a longer chain that was sparse, two blocks for one slot that cost the stake, nodes that were away for seventy batches, a quorum that is away for more than two epochs while the chain grows, two chains that grew apart meanwhile, a block with orders on one that is not locked, stakes that leave L1's table and come into it, and nodes that crash on a network that loses, doubles and delays packets |
| `chaos_netsim` `committees_hand_over_on_a_bad_network`, `multi_node_e2e` `committees_change_hands_and_wallets_follow` | Three hand-overs under loss and doubling, and two between processes: a member away at one and needed at the next, a sequencer started again at an epoch's end, wallets that pin the first entry, and no secret of an epoch that is over |
| `multi_node_e2e` | Ten processes over sockets with the L1 program. Transfers, a sealed order, trades with the pool in the open and shielded, a treasury's upgrade, exits paid on L1, an operator that promises twice and loses its bond. In a second network the committee and the sequencer stop for good, the watchtower winds the vault out, and it is left with its rent. In a third a counter leaves Solana, is counted on by messages, and comes home to its program. In a fourth the committee stops with one counter below and one in the queue, and both come home |

**What it does not do.** Where one sequencer has the seat the network does not choose another: when it is gone, provers settle what was certified and
nothing new is sequenced. Somebody who stakes on L1 and is not in the manifest is in the draw, and the slots they win stay empty: nodes take blocks of the manifest's producers. The committee hands over to itself with new keys (section 5), and nobody changes its members but by hand; where the vault is its stakers' there is no hand-over, and tickets end with the first `max_seqs_per_epoch` batches. A vault that asks for a run
of each batch takes no action that leaves a claim. One that asks for a proof of each takes those that L1 can be shown (`l1_shown.rs`), and refuses the rest with the reason: a public account's own order for the pool, a treasury. **`ESCAPE` pays accounts of a key or of L1's own.** The lamports
of a public pool and of shielded notes have no holder it knows, and the fees that the ledger collected are nobody's: they stay in a vault that is wound out. `keygen` gives a vault no pool or notes with `--no-pool`. A vault that no batch settles in for the lease and
`--wind-slots` more (216,000, which is 14 hours at 0.24 s a slot and a day at 0.4 s, unless `keygen` is told another number) can be frozen by anybody, for good, and the watchtower does it.

## 8. Lean and Rust

The table pairs each theorem with the code it is about. It does not say that a network runs that code. These have no caller in
`panzk/crates/solana-squared-node`, and run in the tests and demonstrations of `panzk-zkvm` alone: `mempool.rs`, `sealed_queue.rs`,
`gate.rs`, `home.rs`, `clock.rs`, `simulator.rs`, `refutes`, `step/span.rs`, `step/closed.rs`, `step/l1_floor.rs`, `step/fold.rs`, and the
proof of a span of draws in `samasika_span.rs`. The default network checks proofs of execution. On a legacy
network with Solana programs every member runs a message's programs again.

| Theorem | Says | Rust |
|---|---|---|
| `SolanaSquaredL2.solanaSquared_zero_inflation`, `solanaSquared_bridged` | What the ledger holds of an asset that the vault's balances count changes by what the vault took in less what it paid, for every backend. For tokens of a registered Solana mint see `PrivateL3Svm.supply_gains` and `SolanaSquaredBook/Reserve.tokens_covered` | `solana_squared.rs`, `State::apply` |
| `SolanaSquaredL2.vkAccount_needs_its_key`, `no_foreign_tx_squatting` | An account changes by its own key, a consented upgrade or a deposit; nobody uses up another's transaction | the same |
| `SolanaSquaredL2.no_stranger_can_squat_derived_account`, `lamports_before_the_account`, `SolanaSquaredBook/Sound.tooth_an_account_at_anothers_address` | An account of a key is made at the hash of its key, floor, first commitment and a number its maker chose, and nobody makes another there. Lamports that came first are the account's | `ledger_run::home_of`, `Batch::create` |
| `SolanaSquaredL2.solanaSquared_upgrade_preserves_floor` | An account with a floor keeps it, and every update is one the floor allows | `Action::Upgrade`, `Verifier::check_floor` |
| `SolanaSquaredL2.solanaSquared_court_never_slashes_honest`, `SolanaSquaredBook/Court` | The court refutes no honest trace, or a hash collision is at hand | `refutes` |
| `SolanaSquaredBook/Sound.settles`, `settles_with_claims` | An accepted run of the book is a run of the kernel between the two roots, given the claims | `step.rs`, `step/claims.rs`, `StepChain::verify` |
| `SolanaSquaredBook/Liveness.deposit_never_blocks`, `Pays.step_pays` | No deposit blocks the queue; who signs a leg signs who is paid | `Batch::deposit`, `tx_of` |
| `SemVmHiddenSolanaSquared.solanaSquared_hiding_proof_settles`, `hiding_settles_with_claims` | From the hiding proof's checks to the kernel, but for a stated share of the coins | `sem_vm`'s verifier |
| `SolanaSquaredClosingTree.tree_runs`, `a_ledgers_leg_is_its_own`, `ChildSettles.no_more_out_than_in` | A ledger settled in another inside its proof, at any depth: it runs, its account above moves by its batches alone, and it pays out no more than it took in | `step::closing` |
| `FractalSolanaSquared.zoda_header_is_da_and_pcs`, `handoff_chain_from_anchor_unique` | The 144 bytes serve for the opening that a light client checks and as a commitment; one chain of rosters from an anchor | `batch.rs`, `operator.rs`, `step/settle.rs` |
| `FractalSolanaSquared.broken_promise_is_convicted`, `History.at_settled`, `BlindSequencing.honest_operator_breaks_no_promise` | One promise convicts the operator that settled another batch, while the vault has its digest; the promise of a locked batch is always kept | `staking.rs` `slash`, `bridge_vault::settled_digest` |
| `FractalSolanaSquared.honest_staker_convicted_only_by_forgery`, `capacity_law_on_burn` | The judge convicts an honest staker only by a forgery; value at risk against the bond | `operator.rs`, `staking.rs` |
| `Samasika/Slashing.offline_or_ddosed_staker_never_slashed`, `others_do_not_matter`, `released_by_anyone`, `slash_takes_its_own`, `covered` | In every run of the vault: a staker that is away has all it put in, if it stood behind nobody that signed twice; no staker waits for another; a conviction takes one staker's stake; the vault has what it owes to all | `staking.rs`, `solana_squared_e2e` `staking::` |
| `Samasika/Slashing.slashable_while_drawn`, `Tables.table_at_start` | A stake is at risk while an epoch is drawn with it and for the window after; the vault has the table of each of the last epochs | `samasika::released_after`, `table_at` |
| `Samasika/Certify.weights_within_total`, `weight_at_start`, `takes_is_certified` | What stands behind all stakers together is within the table's total, at the beginning of every epoch; signatures that L1 counts to two thirds are a quorum as `Finality` has it | `samasika::Staker`, `finality::quorum` |
| `Samasika/Certify.slashable_while_certifying`, `evidence_takes_it`, `Slashing.share_takes_it_all`, `what_stood_is_there` | Two statements of a number, shown before the window after the last certificate by their table is over, take the signer's stake and exactly what stood behind it in that table, whatever was done with it since | `finality::liable_until`, `STAKER_SLASH`, `STAKER_SHARE` |
| `Samasika/Certify.conflict_costs_a_third`, `convicted_weight` | Behind those convicted by the second of two certificates that conflict, and those who signed both, stood more than a third of all the stake; what the vault takes out of a table is what the convicted had in it | `finality::quorum`, `samasika::left_at` |
| `Samasika/Certify.settles_as_certified`, `one_statement_a_number_is_no_fault` | Each batch that settled is the one certified for its number; a staker that signs one statement a number is convicted by nobody | `finality::certified_at`, `operator::judge` |
| `Samasika/Checkpoint.span_exact`, `one_block_settles`, `span_goes_on` | The least window density that L1 works out is the whole chain's; a batch of one block settles after any gap; what settles is longer and later | `samasika::Tip::span` |
| `SolanaSquaredBook/ClosedSound.closed_settles_on_l1`, `SolanaLift/SolanaSquaredClosed.closed_write_is_execution`, `paid_is_execution` | A proof without claims settles whoever signed: each Solana account written is written by a transfer that ran, whose message the queue carried for this instance, and what it wrote is what the runtime leaves, the Token program's bytecode included. No function that stands for L1's own execution (`Native`) is in the statement | `step/closed.rs` |
| `SolanaSquaredBook/ClosedProgramSound.compileCode_bwp`, `ClosedProgramLane.prog_region`, `ClosedProgramMeaning.bookH_inj`, `Ran.kept`, `wallet_kept`, `ClosedProgramKey.program_is_not_one` | The lane compiled from a program does what the machine does on the tapes of the leg, so a leg that a closed run took under a key that is a program is one the program accepts (`accepts`), and a step of any cell the program is an admitted verifier of; for the wallet's two programs with no hypothesis. A one-time signature under such a key shows a block with the digest of one of the key's own two | `step/closed_program.rs` |
| `SolanaSquaredBook/ClosedSound.shown_blocks`, `Members.signed`, `ClosedKeys.member_region`, `tooth_consent_names_its_instance` | A claim that a closed run checked is the evidence of an order that runs, a leg or a change of key that the account's key says, a leg that the program its key is takes, or a key that its floor lists. Of a key of several, as many keys as it asks signed, each a different one of its list and for the account's nonce; what is signed of a change of key names the instance | `step/closed.rs` |
| `SolanaSquaredBook/Rotation.each_one_time_key_signs_once`, `old_keys_are_silent`, `never_out_of_keys`, `a_change_is_taken`, `change_keeps_the_account` | In the life of an account no one-time key signs twice, whatever changes of key lie between; whatever batches without claims do, an account that can change its key still can, and the ledger takes the change; it changes the key and the nonce and nothing else, on the word of the key before | `step/keys.rs`, `ledger_run.rs` |
| `SolanaSquaredBook/Rotation.always_a_next`, `SolanaSquaredL2.Example.tooth_the_last_count_is_not_named` | Whoever makes the batches, and whatever verifiers there are, an update takes an account at most to the next generation of nonces, of which there are 2^54: so a leg and a change of key are left to every account, a pool's too, whose legs nobody signs a nonce of | `ledger_run.rs` `update_of` |
| `SolanaSquaredBook/Holder.one_message_a_key`, `the_next_is_taken`, `a_new_holder_changes_its_key`, `tried_again_is_done_once`, `tooth_one_tree_in_two_instances` | A holder that signs each message for a nonce it signed nothing for, and has other keys in each ledger, signs one message with each one-time key, taken or not; the ledger always takes its next leg or a change of key; of two tries of one payment one is done. With one tree in two ledgers the first is false | `step/keys.rs` `plan`, `wallet-ext/src/wallet.ts` |
| `SolanaSquaredBook/L1Claims.corrupt_committee_cannot_settle_unverified_claim`, `WindOut.windout_solvent`, `no_permanent_lock_under_dead_committee` | In a vault that names a step ledger: no quorum settles a claim L1 has not established; a frozen vault has the lamports of everybody, and each move that pays them out needs neither the committee nor the operator | `claim_run.rs`, `wind_out.rs`, `bridge.rs` |
| `WindOut.who_could_move_it_can_leave`, `unread_key_never_moves`, `frozen_treasury_keeps_its_floor`, `treasury_has_a_next_update` | Whoever could take lamports out of an account by a leg on L1 can take as many out of the frozen vault; an account under a key nobody can show anything of moved in neither; a treasury is paid by updates no larger than its floor lets one be, and has a next one from every count | `wind_out.rs`, `bridge.rs` |
| `WindOut.every_vk_account_can_escape_frozen_vault`, `proved_exit_keeps_the_floor`, `only_lamports_are_owed` | An account under any key goes on out of a frozen vault by proofs under that key, leg after leg, and each is one its floor allows. Whatever leaves it is one count (`Went`): what its key takes, and for a child ledger what comes home from below it too (`WindOut.Moves.home`). The vault holds lamports alone, so what else an account's port has is of the ledger's own mints | `wind_out.rs` `Escape::leaves`, for keys that are a `SemVm` book's (`claim_run::book_vk`). A wallet, a pool or a child ledger whose key is of another kind has no such book yet |
| `MempoolLive.silence_never_freezes`, `every_posted_entry_progresses`, `solana_alone_opens_the_vault` | Key holders who say nothing stop no batch: anybody voids what is old, and what is left is inside the window. An entry pays, runs or goes back. Whoever leaves a frozen vault of entries alone makes its ledger from Solana | `sealed.rs`, `bridge.rs` `settle`; `mempool.rs` |
| `SolanaLift/SolanaSquaredTop.solana_squared`, `settled_batch_is_the_runtimes`, `accounts_have_one_home` | The whole of it over the Lean semantics of the Solana runtime: accounts written in a checked batch are the ones `Svm.bpfExecute` left, one program is the same on every layer, and a vault moved by checked batches can pay everybody and does | `StepChain::verify` with its bundle. The L1 program carries messages out itself, which is compared with the runtime in tests |
| `SolanaSquaredBook/Pays.calls_answered`, `Boundary.taken_or_returned`, `port_once`, `read_true`, `caller_reads_true`, `ran_true`, `below_is_a_port` | Section 4; what a program on Solana takes out of a record it read is that account's lamports | `bridge.rs` `post`, `invoke`, `read`, `settle`; `Batch::call`, `Batch::bounce` |
| `SolanaSquaredBook/Mempool.settled_is_replay`, `anybody_can_settle`, `nobody_is_needed`, `sender_has_no_choice`; `MempoolBook.solana_settles` | A vault of entries alone has the state that Solana's entries make; anybody can settle the next one and resolve an old one; a sealed entry opens to what its envelope says or to nothing | `mempool.rs`, `sealed_queue.rs`, `sealed.rs`, `semvm/settle.rs` |
| `SolanaSquaredBook/BatchSpan.span_is_one_run`, `span_settles_on_l1` | Batches one after another are one run of the book; one proof settles them, and the kernel goes through each one's root. A batch's claims or exits left out do not settle | `step/span.rs` |
| `SolanaSquaredBook/OrderFill.records_agree`, `filled_is_delivered`, `expired_is_not_delivered`, `solver_takes_nothing_back` | An order from another chain has one record: filled, and its deposit is in the queue as its terms say, or expired, and it never is; a frozen vault gives the deposit to whom the terms name | `vault_order.rs`, `order.rs` |
| `Dreggference/Evm/OrderEscrow.escrow_outcome`, `vouch_said` | Of the EVM escrow's bytes: a call that finishes funds a new order with its amount, or closes a funded one and pays once, by a record its gate knows; the members' gate knows what `t` of them sent | `evm-order-escrow` |
| `Dreggference/Evm/WhirOrderGate.whirOrderGate_outcome`, `grounded_reached`, `settled_grounded` | Of the bytes of a gate the escrow can ask in the members' place: it marks the root of a tree of records when its pinned verifier accepts a proof of the statement of it, and a leaf opened under a marked root; an order the escrow settled showed a record under such a root. What an accepted proof says is the pinned verifier's: an opening verifier accepts any statement, and no verifier of Solana's finality is written | `evm-order-gate` |
| `SolanaSquaredBook/SettlerPay.settler_is_who_carried`, `paying_the_signer_robs` | The settler's exit goes to a key that signed every call of the work, and nobody else signed one; paying the settlement's signer instead lets another take it all | `bridge.rs` `settle`, `claim`; `bridge_vault::paid_to` |
| `SolanaSquaredBook/ChildIdentity.child_is_one_account`, `child_is_what_was_made`, `signature_is_for_one_child`, `tooth_a_key_that_names_its_account` | A child's name is of one account of one parent, and of what that account was made of; a one-time signature made in one child is taken in no other; a key that named its own account could have none | `evidence.rs` `child_id`, `Chain::code`, `StepChain::code` |
| `CommitteeHandover.settled_by_its_own_roster`, `handed_over_at_the_end`, `no_batch_is_left_behind`, `a_quorum_hands_over`, `tooth_a_member_that_closes_early` | Each batch settles under the entry L1 holds, whose epoch has its number; L1 has an entry from its epoch's first number on; a batch that a quorum signed is settled before its roster is gone; whoever is away stops no hand-over; a member that closed early would strand a certified batch | `terms.rs`, `handover.rs`, `core/committee.rs` `close`; `bridge.rs` `hand_off`, `settle` |
| `CommitteeSeats.a_seat_goes_by_its_holders_word`, `a_seat_stays`, `the_next_roster_stands`, `nobody_sits_twice`, `a_walk_names_each_roster`, `the_roster_or_a_collision` | A seat goes only where its holder signed that it goes, to a key that took it; what an epoch's batches bring moves neither its roster nor the next; no key has two seats; whoever walks the entries from the first has the root of each roster | `book.rs` `Seats`, `core.rs` `next_entry`, `terms.rs` |
| `SettlingPurse.spent_is_bounded`, `nobody_waits_longer`, `who_pays_does_not_wait` | What strangers can make the operator settle for nothing | `purse.rs` |
| `SolanaSquaredBook/L1Vault.l1_treasury_conserves`, `corrupt_committee_cannot_upgrade_unadmitted` | Where L1 checks the certificates, a treasury keeps its floor and its books whoever signs; no quorum upgrades one to a circuit without a finished check for that floor | `vault_floor.rs`, `claim_run.rs`, `step/l1_floor.rs` |
| `VaultFloor.Proofs.fixed_admitted`, `split_admitted` | The two treasury circuits are safe and live | exported as `.zolean`; `vault.rs` admits by them |
| `SolanaSquaredVault.treasury_conserves`, `release_capped`, `admitted_can_pay` | Section 2 | `Verifier::check_vault` |
| `UpgradeFloor.floor_upgraded`, `dead_not_floor`, `weak_admits_regression` | The same shape of floor for a tab escrow, on the `BushelHost` | `floor_checker.rs` |

**What no theorem here covers:**

* That a proof which a verifier accepts is of an accepted run of the `.zolean` book: the soundness of the proof system, which `L1Vault`
  takes as the hypothesis `Sight.checked`. From the run on it is proved. `zkLeanSemBook_regions_sound` gives a derivation in the kernel,
  and `VaultFloorConsistency.vault_admits_below_three` that one which types only `Prop`, `Type` and `Type 1`, over the treasury's own
  environment, makes `VaultAdmits` true; `AgileVerifierConsistency.agile_admits_consistent_below_three` says the same of a replaceable
  verifier. For a statement in another environment the model has to be built first, and a derivation in higher sorts needs a set model of
  their height.
* The Rust writer from a `CircuitDesc` to the word circuit that is proved (`vk_refine.rs`), and the Rust decoder of a statement's
  public words. Lean's circuits are over the naturals and the proved ones over 64-bit words, so `VaultLive` holds of the proved
  circuit only up to counts near `2^64`.
* That what L1 carries out of a leg of the private notes' account (`claim_run::shielded`) is that account's rule. `GlobalNullifiers`, `Pool5Spend`, `SwapClear` and
  `ProofFission` have its parts, `L1Claims` takes the whole as `Native.proves`, and the theorem between them is still to be written. Tests compare it with the engine's check.
* The Rust receivers and the L1 program are compiled Rust. The theorems are about the Lean kernel, book and judge they follow.

**The gate in `demo`** uses the recorded Qwen model root and an optimistic verdict backed by a bond.
The separate `solana_squared_qwen24l_gate` tests verify the recorded receipt for its own ledger. LiteSVM's Ed25519 precompile is a builtin that decides as the real one does and costs one unit.
