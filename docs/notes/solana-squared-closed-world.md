# What is proved of SolanaSquared against everybody, and what is not

Two defects of 2026-12-23 contradicted no theorem. One posted message left a claim that the network did not bring to L1, and no later batch settled. An account could be made under one party's key at
another's address. Both lay in what the theorems did not range over: every instruction that anybody can send, and who may act at an address. This note says what ranges over that now, which definition each
statement is about, and what no statement covers.

## The one statement, what it leaves out, and what it takes for granted

`SolanaLift.SolanaSquared.Whole.solana_squared_holds` (`solana-lift/lean/SolanaLift/Whole/Solana.lean`): for a vault of the program that Lean emits, after any runs of it by anybody and whatever else happened on
Solana, `Assumes d` gives `Broke d.setup ∨ Holds d.setup`. What happened is told in the words of a specification of Solana's runtime (`Svm`), which others can compare with Solana: a list of transactions that `Svm.runInstructions` took
(`Ran.History`). That the runs of the program in them were runs of the model that its proofs are about is a theorem (`Ran.life_of_history`) and no longer a premise.

**What it leaves out.** It is about one program on Solana, the ledger that the program keeps, and the rule by which blocks become final. It says nothing of:

* **the network that is up.** Devnet runs the vault that is written in Rust, and a node's own L1 runs the emitted program with more instructions (`Vault/NodeProgram`). Neither is the program of this statement;
* **the node**: what it puts in a batch, when, what it tells Solana, and whether it does so at all. Nor of the prover, but for the proofs that Solana took;
* **the wallet, the web app, the faucet and the front.** If a wallet shows a wrong balance or signs what its user did not mean, no premise here is false;
* **the operator's machines**: their keys, who can log in, and the key that can put another program in the vault's place;
* **the units of a transaction.** Each transaction in `Out` is taken if Solana's budget is enough for it (`Setup.Fits`). The tests measure that; nothing proves it;
* **accounts under a key of the ledger's own**, in a vault that ended: `Out.account` is of Solana's accounts. The program has no proved way out for the others, for an account that crossed, or for one in a ledger below;
* **who agreed to a message that an entry of the queue ordered.** It comes without signatures on the ledger; whoever posted the entry signed on Solana. Nor does it say that a posted message is carried out when it is taken,
  or that the ledger credits an entry to the address that its sender named.

**What `Holds` says.** *Safe*: the vault's account is a port of the model whose records are true, it has what it owes, and under its root there is a ledger that actions led to from the empty one, each taking from those
alone who agreed to it. Where Solana ran the message itself, a wallet that was debited had signed. *Final*: the settled state is that of a certified block, no two certified blocks conflict, and the chain grows above one.
*Out*: whoever has something in the vault has it out by transactions that need nobody else, each written out with its accounts and bytes. An exit is paid by one at any time. A vault that nobody settled for its lease and
the slots after it is ended by one, which nobody has to sign, if it was opened to end some day (`wind` is not 0). Then one pays back each entry that no batch took, and one pays each Solana account of the ledger all that it
has there. An entry's sender knows, when it is sent, the slot by which that is so.

**What `Broke` says.** One of four things happened, each found in what there was: two hashed inputs have one digest (`Broken`, `Met`); two records of these vaults have one address (`Setup.OneAddress`), which are
SHA-256 of the vault, the kind and the number; a proof that Solana took had coins in one of the fifteen cases of `accepted_whole`
(`Unlucky`); or its binary proof is accepted and is of no run of the book (`Baseless`). They are no premises, for no theorem will ever say that they cannot happen. What is owed for each is a bound.

**What it takes for granted.** Every premise, and who meets it. A field of `Assumes` goes when its proof is there.

| Premise | It says | Who meets it, or what is missing |
|---|---|---|
| `emitted` | the deployed program is the one that Lean writes | **False of Devnet today.** The check of a binary proof and most claims are written in Lean since 24 December, in `NodeProgram` and without a theorem of what they mean; the newer ways out have none either. Then a deployment |
| `happened` | what happened on Solana is a `Ran.History`: transactions that the specification of its runtime runs with success, and between them what the runtime does to accounts | bookkeeping of Solana, but for these fields of `Ran.Fair`, asked of each run of the program. `file`, `alike`: its account holds the emitted file, and the specification's loader reads that as the proofs do (a computation, which came out true). `vas`: the accounts were one buffer; for a transaction of today `Ran.History.today` has that from the layout theorem, with what that leaves out. `tokens`, `steady`: a token program changes no owner and no length, and an invocation asked the same twice did the same. `careful`: the program wrote over no address in its input, and gave no program to be written in an invocation. `signs`, and `Quiet` in `Ran.Log`: nobody signs for a vault's or a record's address, or finds a seed for it. `words`: what a run made at a record's address has its name, and `Q` has what its input opens. `clean`: what the runtime keeps of every table |
| `instructions` | the account of a transaction's own instructions is no vault's and no record's | as `system` |
| `one`, `system`, `program_` | the runtime derives one address for one record; the System program's address, which is 32 zeros, is no record's, and is not the program's | the first about Agave, and `OneRuntime` does it; the second is open for good: it would be an input of SHA-256 with that digest |
| `few`, `soon`, `accounts` | fewer than 2^36 runs; a slot below 2^62; accounts have all their bytes, no more than 16 MB, and nobody has 2^62 lamports | bounds on Solana, and stay |
| `up` | Solana goes on, and its calls do what they are for: they hash, derive addresses, tell the slot and the rent, copy, and make accounts | about Agave. Compared with the source of 4.3.2, and `Vault/OneRuntime` is a runtime that does all of it at once |
| `genesis` | the vault was opened over the root of a ledger in which nobody has anything | a fact of each vault, that anybody can compute from its first transaction. Not computed in Lean for the one on Devnet |
| `shown` | A movement of the root, inbox or exits is backed by a listed proof, or `Broke` holds. | Open for deployment. `Setup.shown_of_archived_calls` uses the history of the eighth account, pinned execution keys, a matching verifier receipt and ledger effects. The archive must cover the movement. Key conflicts and failed openings are separate outcomes below. |
| `indexed` | Every listed proof shown for a movement has a receipt for its input digest in the queue before the run. | `Setup.indexed_stationary` covers an unchanged inbox. On an advance, `Setup.indexed_of_queue_calls` needs the prior queue, recorded FLOW calls, a stable starting inbox and chain at the sequence number, query and count bounds, and digest agreement for **every** shown check. A conflicting link is a separate outcome. |
| `certified` | The new root of each movement is the state of a certified block, or `Broke` holds. | `Setup.certified_of_committee_calls` reads the four words written by SETTLE. It needs committee coverage, previous finality, a stake threshold for the signed roster indices, and agreement between the signatures, producer chain and state. The entries-only branch skips certification. The staker branch needs evidence connecting the history ring to the certified stake history. |
| `carried` | a message that Solana carries out for a claim is a transaction of Solana's, on the ledger's accounts, of a packet whose signatures were checked | open. The claims' run is a program of its own, compared with the runtime in tests |
| `third` | at most a third of each table's stake is off the rules | the assumption on people, and stays |
| `votes`, `signs` | the others vote and sign by the rules | the node's to keep, which has no definition in Lean |
| `Setup.producers` | producers follow the rule, the lottery gives a pivot in every 22,118 slots and enough slots on the rules, and no two of their blocks have one digest | the first is the node's; how likely the second fails is counted in `Samasika/MarginNumbers`, and the two are not joined |
| `Fits`, of each transaction in `Out` | the transaction's units are enough, and what it hashes is among what `Broken` ranges over | the first by measurement (for the seven instructions of the custody program `Clean.Budget.clean_afford` has it, under a tariff for the runtime's calls); the second is a choice of what is counted |

**The recorded settlement theorem.** [`holds_of_recorded_settlement`](../../solana-lift/lean/SolanaLift/Whole/RecordedSettlement.lean)
uses a program life and the other fields of `Grants`. For the verifier over `Ext`, it derives the three movement fields from the records above, or yields
`Broke`, a failed verifier opening, a conflicting execution-key encoding, or a conflicting queue link. The latter two outcomes identify
distinct byte strings with equal digests. The result is conditional on record coverage. A life with no movements satisfies coverage vacuously.
For a movement outside `Broke`, `RecordedSettlement.listed` gives the certificate and a listed receipt. No particular deployment is shown to meet coverage here.

**What meets the premises.** On the day of deployment, before any run, they all hold together (`Whole/SolanaWorld.a_first_day`), and there is no vault yet. That the specification does run the emitted file
is computed and not proved: `solana-vault-runs` has it open a vault, take an entry of five lamports, end and give them back, each taken. A history with those runs is not written down as a proof, for that needs the other direction, that what the
program accepts the specification takes. With a life of the program's model in place of `happened` (`Supposed`, of which `holds_of_life` says the same), they hold of a world with a vault (`Whole/Witness.a_world`): on one chain a vault was opened over the root of a ledger in which nobody has anything, took an entry of
five lamports, and ended, by three runs of the emitted file. What is counted as hashed there is the first ledger's commitment and what these runs open, and no more; if it were everything, two of it would have one digest
and the statement would say nothing. The statement then says of that world that the five go back. What stands beside it is that no call of the runtime costs more than a tariff (`Meter.Rates`); that the units are then enough is a theorem (`Vault/Enough`). That world has no settled batch, for one needs a last
proof that was taken, and none is in Lean; so of `shown` and `certified` it shows only that they hold where nothing was settled, and of `carried` where nothing was carried out. A batch that is proved, by itself, is in
`Whole/Fields` (`a_tick_is_proved`), with what several premises fail of.

**Two transactions after one another.** `Whole/Deadline.an_entry_comes_back`: after a vault was ended, what the statement takes for granted holds of the world after it, so the two steps compose. An entry that no batch took
comes back by two transactions that nobody else has to agree to, at any slot past the end of its window (or the vault's first slot), the lease and the slots after it. Its record is there while it waits: `Unsaid` says of an entry whose record is gone that a batch
took it or it was given back, and of a batch whose record is gone that all it paid was claimed, and every instruction keeps that.

That the program does not refuse a vault's end, nor a payment, were two more premises until 24 December. They are theorems now (`anyone_freezes`, `anyone_reclaims`, `anyone_claims`, `anyone_escapes` in `Vault/`), and
`Whole/Leaving` joins the last to the ledger: whoever has the ledger under the root has the bytes that open each account in it.

For the bounds: `Broken`, `Met` and `OneAddress` have the birthday bound over what was asked, and of a vault's records there are fewer than 2^66. Each of the fifteen cases of `Unlucky` is counted by a theorem of `Dsig.LastProof`, and the sum is not written down for a room. For `Baseless`
the pieces are there (`accepted_binary`, the soundness of the opening and of the book's checks, `closedStepBook_sound`), and nobody has composed them.

## Three statements

**A settlement of many batches is one of these.** A vault with the key of roots takes up to 64 batches by one proof of their proofs. `SolanaSquaredClosingTree.root_settles_on_l1`: if the proof is the root of a tree of
batches, folds of them and closings that take in the proofs of markets, of orders and of ledgers inside, in any order and to any depth (`Proofs`, `tree_runs`), then some actions of the kernel lead from the vault's root to the one after the last batch, with all their
entries and all their exits, on what L1 saw itself and on what the proof showed, and through the root that each batch left. Each leg of a ledger inside is of batches of which the same holds. For the vault it is one step of the model, with all the exits in it. What it takes for granted beyond a batch's proof is `Proofs`: that a proof which a fold's program
accepted inside a circuit has a run behind it, also where the verifier's hash is the one computed there. `StraightlineTreeReduction` extracts the tree under the assumption `NodeSound`, which nobody has proved. The certificate that comes with it is the last batch's.
Its header has a rolling hash over the digests of all batches before it, and the vault asks that the digests it is given come to that, so whoever signed it signed each of them, or two hashed inputs collide.

**1. The actions are the program's own.** `SolanaLift.Vault.ProgramWorld`, about the vault program that Lean emits. `Life` is the life of the whole program: all accounts of Solana, from the day that the program is
deployed and owns none. A step is a successful run of the emitted file, sent by anybody with any accounts, or anything else that happens on Solana. `the_closed_world`: at each moment of such a life every vault of
the program is a port that the model's instructions led to (`Boundary.Since`), and every account at an address of one of its records says what the port says. The other outcome is a hash collision, or a digest that
is zero: among the blocks that the ledger's own hash was asked of (`Broken`), or among what was hashed for one claim of that life (`Met`). `every_vault_is_solvent` draws from it that a vault has what it owes and pays
nothing twice.

`handlers` is the program's table, and `the_table_is_whole` is decided over it, so an instruction that is added there and nowhere else fails the file. Thirty instructions have a vault. `OPEN` begins one
(`open_port`), and each of the other twenty-nine has a theorem (`every_handler`): from true records a run is one move of the model, or none, and leaves all the vault's records true (`Kept`). Three have none
(`ProgramLife`), one makes the record of a sealed program (`Shown.program_foot`), and eighteen are on an account of claims, in which L1 establishes what a batch's proof leaves to be claimed (`Shown.handled`, `Shown.handled_foot`). Each says what its run did to every account that it was given (`Vault/Foot`, `Did`), and that is enough for the records of every other vault (`did_spares`).

Nothing is taken for granted of what a record or a check says. A handler is run on symbols to its end (`Vault/Sweep`), through its loops, writes at an index and accounts of a size that is not known before, and
`sweep_sound` says that the machine's memory is one of the states that the run comes to. Whoever sends an instruction may give one account twice: the run is made for every way in which those that the handler writes
can coincide. Some pairs are never one in an honest instruction, as a claim's vault and who paid for the batch's record: the program refuses them by comparing two addresses.

**What `the_closed_world` takes for granted.**

* *The runtime* (`Host`, `Turn`). It lays the accounts out as they were, takes them back as the program left them, hashes, tells one slot in one run, and makes an account as the System program does. A call
  of a token program writes, of the accounts that it is given to write, the lamports and the data, and of none the owner or the length (`SystemDoes.token`). The runtime of
  each run is its own, and all derive the same addresses. One function does all of this at once (`Vault/OneRuntime.one_runtime`).
* *Addresses* (`Names`). No two of the vaults that there are, or of their records, have one address, and nobody signs for one. It is asked only of the vaults of that life: of all possible ones it would be false.
* *What else happens* (`Life.other`). An account of the program that has data and lamports keeps its data and has no less. One without lamports is gone when its transaction ends, or is as it was. Of the other programs of a
  transaction this is a theorem about the specification (`Ran.others_inv`, `Ran.told_all`).
* *The price of a byte* (`Host.price`). What the runtime says that a byte costs is neither nothing nor more than 2^32 lamports. So an account that the program makes has some, which its records need to stay (`Turn.paid`).
* *The layout.* All accounts are in one copied buffer (`Flat`, `Whole`). Solana hands them over as regions of their own since `virtual_address_space_adjustments` and `account_data_direct_mapping` (Devnet from slots
  463,536,000 and 463,968,000, mainnet from 473,472,000 and 473,904,000). `SolanaLift.Layout.instructions_today_are_the_older_ones` has a run in the one layout as a run in the other: when all instructions of a
  transaction go through today, with everything that they invoke, they do over the one buffer, with the same units left, and leave the same transaction. It is about the specification of the runtime (`Svm.runInstructions`). It asks
  that no account is longer than an account may be, that an executable one is a loader's, and that the account of the instructions is the runtime's. It leaves out by name, of an instruction and of each that it invokes (`Skips`): the vote
  program, the ZK ElGamal program and the loader's own instructions; files of sBPF v0, whose stack moves with the layout, of the deprecated loader, or in an account that is no loader's; calls that compute on curves, pairings and
  big numbers (a check that some bytes are a point of a curve is covered), or ask for an epoch's rewards or an instruction that ran before; an
  invocation in Rust's form of the arguments; and an invocation by a program that says that an account is shorter than it is, with bytes other than zero past that end, which the older layout shows again when the account grows. The
  converse is false: a program that reads the padding after an account's data, or goes to the next account from there, runs over the one buffer and fails today (`the_layouts_differ`).
* *The file stays.* Every run is of one file. The program on Devnet has an upgrade authority, one key, and whoever holds it can put another program there. `Life` has no such step.
* *The name in a new record* (`Turn.made`). What a run makes at the address of a record has that record's name. The program makes each record at the address that its name and seeds give, so another
  name there would be two lists of seeds with one address. That is a fact about the program and about hashing, though it stands among those of the runtime, and is not proved.
* *Time.* The slot is below 2^62, and the program ran fewer than 2^36 times.

The escape of an account that crossed pays what the account had in an instance further down together with what it had here, for which the model had no move; now `Moves.home` charges the second to the instance's own
account in the vault's ledger. That could not be proved of the program as it was: the instance's key and the accounts below it had a count each of what is held for it, and a frozen vault paid it twice (`750ea41d2`).

Two things that an earlier statement took for granted of the records were false of some real lives until `a563eb1de`, and the theorem said nothing of those: the 2,048 places around an instance's, once an account had come home out of it, and the count of
what left a place whose own account was paid. The program was right in both.

**2. Safety, seen from an address.** `SolanaSquaredIdeal`, about `apply`, the ledger's kernel, whose `Action`s are all that a batch can do. `every_run_is_ideal`: any
actions, by anybody, in any order. A key's account has less after an action only by a proof under its key about that action. A Solana account has less only by a run of Solana's programs that was shown and wrote it
(`Agreed.program`): that is not yet its holder's signature. For a message that an entry of the queue ordered, the vault asks the signers when it is posted, and no theorem says so. Of each asset nothing is made or lost but by
what crosses. This is an invariant of every step of `apply`. `Ideal` has no steps of its own that `apply` would be shown to follow.
`an_address_names_its_key`: the key of an account came by consents from the key that its address is the hash of. Below it are the step book (`Sound`, `Refine`) and L1's check of its proof
(`SolanaSquaredTop.settled_batch_is_the_runtimes`), which have a settled batch as a run of `apply`; `settled_batch_is_ideal` puts them together.

**3. One user with nothing but Solana gets out, and nobody stops the settler.**

* An entry is taken in or returned by a slot that its sender knows when it sends (`Boundary.taken_or_returned`). A vault may be opened with a first slot that is still to come, up to 2^26 slots; until 2026-12-23 this
  counted from the entry alone, which is false of an entry made before that slot. It counts from the later of the two now, and `lease_counts_from` says that this does not move away from who waits.
* Whatever others send, a settler that keeps the pace of the queue is never refused for what it leaves behind (`many_entries_stop_nobody`); nor are the key holders' silence and a late key a reason
  (`MempoolLive.silence_never_freezes`).
* A frozen vault pays each deposit that no batch took, each exit, and each account whose holder shows what its key asks (`SolanaSquaredTop.nobody_holds_it`), one transaction for each. That is of the model.
* The emitted program does it, and each is one transaction that is taken. That a handler goes through when a user has what can be seen on the chain is `Vault/Accepted` and `Vault/SettleAccepted`, on `Vault/Progress` (`walk_goes`): when a
  memory has every fact that one way through a handler needs, and the runtime answers its calls, the handler ends well. The runtime lays out the accounts that a transaction names (`Vault/InputOf`), the walk goes through them
  (`Vault/Given.starts`), and `Vault/Carried.one_more` has the run as one more step of the program's life, with its `Turn` proved, after which the vault's books are those of a port that one move of the model led to. So `anyone_opens` a
  vault, on terms that a check of the instruction's bytes takes, `anyone_deposits`, `anyone_freezes` a vault whose time is over, and `anyone_reclaims`: an entry that no batch took goes back to whom it names, who has that much more
  afterwards; `anyone_claims` an exit of a settled batch, and by `anyone_escapes` an account of a frozen vault's last state is paid at its own address, which signs where its record is of lamports alone. `anyone_settles`: **strangers do not stop a settler.** Whoever holds a finished check of the next batch, which takes what is due and which pays no more than what came in, settles it, in a vault that takes batches of
  entries alone. Lamports that somebody sent to the address of an account that is to be made stop none of them.

  `Vault/Witness.a_whole_life` shows that the premises are met together, by a world with a vault: on one chain, for any hash, a vault opens, takes five lamports, ends and gives them back, by four runs of the emitted file.
  `Vault/OneRuntime` is the runtime. Writing it found that some premises had been met by nothing. `Answers` compared a handler with the runtime also on lists of arguments of the wrong length, which no handler of Solana's meets, so
  `the_closed_world` spoke of none; `Pays` and `SystemDoes` contradicted each other where the payer's header lay in the bytes of the account that is made. They were repaired on 2026-12-24, and `Serves`, `Pays` and `Rents` compared with the
  source of Agave 4.3.2.

  What they do not say. **That the units of a transaction are enough** is a premise of each (`Affords`), measured by the tests and not proved: the compiler's theorem says that a run ends well or for want of units, and counts neither.
  A settlement where the stakers certify or a committee signs has no such theorem, for its signatures and the chain's tip are not gone through, and the life that was shown has no settled batch in it. Two settlers can hold checks of two next batches:
  the first that lands makes the other's one of the past. Nothing is said of an exit to whoever settled, of an account of a
  key, or of an account's way home. That the record of an entry which waits is there, and that of a batch with something still to claim, is part of the books since 24 December (`Records.Unsaid`). After the program the runtime asks once more: an address that has nothing yet cannot be paid less than what an empty account must
  hold, so a small payment to one waits until somebody funds it. `Life` has that run all the same.

## Is this universal composability?

Not where nothing is hidden. Each statement above is about all runs, against parties that do anything, and says that a run of the real thing is a run of the ideal one or that two different inputs with one hash
are among those that the run hashed (`Broken H Q`, found in the run and not merely said to exist). Such refinements compose: one after another, with the two lists of hashed inputs put together. A probability enters
once, at the end, for finding a collision among `Q`.

A composition theorem in the sense of universal composability is needed in three places, and none is proved here:

* **Proofs that others are built on.** `Checks` takes it that a check that finished is of a run that exists. The hash that turns those proofs non-interactive is also the hash of the trees and the
  signatures, so extraction has to hold with all of them asking one random oracle. One game over all queries would do instead.
* **What the pool and sealed orders hide.** That is an indistinguishability, for which the tree has `ProbabilisticRelationalHoare` and the CryptHOL developments. A simulator that answers for the oracle and an
  extractor that reads it have to live together, which is where hiding and the item above meet.
* **Sealed orders whose keys come later.** The simulator has to open a commitment after it made it, against parties that are corrupted on the way.

## The search

`veil/ClosedWorld` runs the bounded model checker of Veil on these definitions themselves: `Search.machine` makes its transition system of a step function, and `reachable_iff` says that what it reaches is what that
function does. There is no model for the search. `Ledger` steps by `apply`. `Vault` steps by `Svm.executeTxn` on the bytes of a vault program, Lean's or `rustc`'s.

| Searched | Found |
|---|---|
| the kernel before accounts had addresses of their own | an account of one party's key at another's address, in 2 actions |
| the kernel with `Config.home` | nothing in 5 actions |
| the Rust vault before `844b0ad46` | eight deposits at once, or one message where the settler does not bring L1 the claim it leaves, and nothing settles any more |
| both vaults with a gap between entries | the deposits stop nobody, in 6 rounds. A message stopped the Lean one, whose `CHECK_SETTLE` took no claims; it does since `5f4fde76e`, and the search has not been run on it again |
| both vaults to their end (`ClosedWorld/Ends`), over the kernel's ledger and an instance on it: people send, post, seal, pay and take out, an account crosses, goes on into the instance and comes home by every way. In each state a copy is frozen and drained, and everybody must have what is due | nothing on the program that Lean writes, in the honest part of the lives below. The Rust one has not been run since the settlement has a committee's signatures and the chain's next block |
| the program that Lean writes, among people who send anything (`ClosedWorld/AdversarialVault`): in five states of a life, everything of some forty kinds that a thief could send, a settlement whose whole quorum lies among them, with each two of its accounts one, each of her addresses, forged copies and records of a vault of her own in the place of each, its lamports at every edge, and each that is taken sent twice. After what is taken nobody else has less, the vault has what it says it owes, only a settlement that a quorum signed changed the ledger, and everybody gets out what is due | nothing, in 56,855 transactions. Without one of nineteen checks of the program, or with a vault opened without an end, something each time (`closed-world-adversary faults`) |
| the same in random lives, of some ninety tries each | nothing, in 32 |
| an agent without a key (`SovereignAgent.step`), among people who write, pay, cut, crank, collect, answer its calls and wait | nothing in the rule in 5 actions, with a mind of each kind and with one that asks for a call twice; a run for each of eight planted faults (`veil/ClosedWorld/SovereignAgent.lean`) |

A search finds things. That it found nothing says nothing of what is deeper, or of actions it was not given. The thief has one of the committee's four seats, an empty address that crosses, and a stake; the terms are one set (window 50, gap 1, lease
100, wind 10, sealed entries open for 4 slots). She was not given: the claims that a batch leaves (`CLAIMS_*`, laid out as they would be when shown), orders, certificates and shares of stakers, programs' and token accounts that cross, nor the ways
out for accounts of keys, which are in `NodeProgram` alone. Every proof counts as good.

What a check is worth is told by taking it out (`census`). Of 109 that were taken out one at a time, most of those that compare accounts or bind one thing to another, the first version of the sweep noticed 9. Six that it missed for want of a state or of a
question are among the nineteen now. Of the others nothing is said here: some hold up nothing by themselves (without 120, that a roster has as many keys as the committee, its hash is still compared), and for some the sweep may lack what
would show it. Among them are all that ask of two accounts that they differ (226 to 228, 242, 292, 332, 333, 373, 374, 559, 562, 563, 569, 595, 599, 604, 605, 613, 643, 718, 725, 734, 742, 752, 845, 853). The theorems need them; no theft without one was found.

Until 25 December the search of `Ends` settled as a vault of entries alone, by a flag that it turned for one transaction, and showed a message's claim as another program's account. The vault takes neither any more, so its random lives stopped at their first
message on every program, with a fault or without. No gate ran them. Two do now (`closed-world`).

Veil depends on Lean bindings of the solver cvc5, whose release brings an object that somebody else compiled. Lake pins the source by its commit and does not check that archive. For Linux on x86-64 its sha256 is
`832069ae293791e1b2f3584ee24e8a91354bf54bc242dbde716a6062be94b46e` (`sha256sum veil/.lake/packages/cvc5/.lake/*.tar.gz`). The search asks the solver nothing, but its process has the object in it, so what the search found rests on that too. No theorem
and nothing that is deployed does.

Veil's generator of verification conditions was not used: it reads the bodies of actions in Veil's language, so the system would have to be written again there and proved equal to this one. The proofs here are by
hand over the definitions, and the handlers' by running the program's text on symbols (`Vault/Trace`).

## The ways out, run to their end on the program that Lean writes

Each row was run to the payment on `vault_node.so`, and a second try is refused. The tests take the program that `SOLANA_SQUARED_SBF_SO` names, and without it the Rust one; the gate lines `ssq-node-on-lean`, `ssq-follow` and `ssq-child-ledgers`
name Lean's. A test of `lean_vault` lays the settled state out by hand and gives the same transaction to both programs; the others have a ledger settle first.

| What is in the vault | Its way out | Test |
|---|---|---|
| an entry that no batch took, a message among them | `reclaim` | `multi_node_e2e` `faults::a_committee_that_shrinks`; `solana_squared_e2e` `a_dead_committee`, `calls::a_message_is_taken_or_returned` |
| an exit of a settled batch | `claim` | `a_dead_committee` |
| an exit that is a call | `INVOKE` | `calls::a_program_sends_a_message_and_is_called_back`; `lean_vault` `invoke::` |
| lamports at an address of Solana | `escape` | `follow::what_a_follower_kept_takes_everybody_out`, `a_dead_committee` |
| an account of an Ed25519 key | `escape --to --signer-key`, `--from` or `--kept` | `follow::`, `faults::a_committee_that_shrinks` |
| of a one-time key, or of a program's owner | `escape` | `a_dead_committee` |
| a treasury with a floor; an account whose floor is a program | `ESCAPE` | `a_frozen_vault_keeps_the_floors` |
| an account under a book's key | `ESCAPE`, by proofs | `proved::a_books_account` |
| lamports at a key's address whose account was not made | `ESCAPE_UNMADE` | `lean_vault` `out::what_waits_for_a_key` |
| a private note | `escape --notes` | `follow::a_private_note_leaves_a_dead_network`, `notes_leave_the_frozen_vault` |
| an order of a flow curve that no settled batch cleared | nothing of it is in the settled state: its source note is a private note as before, with the same way out | `shielded_amm` `an_uncleared_order_leaves_a_frozen_vault` |
| a program's account that came down | `crossing::ESCAPE`, `RECLAIM` | `faults::a_committee_that_shrinks`, `mempool::solana_alone`; from two ledgers further down `lean_vault` `crossing::out_of_two_instances` |
| a token account that came down | the same, then `FETCH_TOKEN` | `lean_vault` `tokens::a_token_account_leaves_a_dead_vault` |
| an account in a ledger inside the network | `escape --below` | `ledgers::a_ledger_in_a_ledger`; at every depth and of each kind `lean_vault` `out::an_account_below` |
| a stake | `STAKER_UNBOND`, `STAKER_RELEASE` | `staking::a_stake_leaves_a_dead_vault` |

## What no statement covers

* **The program that a node's own L1 runs** (`SolanaLift.Vault.NodeProgram`) is the emitted one with more instructions: written bytes, consent by a one-time key and the ways out for accounts of
  keys. Those have no theorem, so none is about that program as a whole. It is tested: beside the Rust program by `node::` and `out::` of `tests/lean_vault`, and under `solana-squared-node`, where a
  committee's vault is opened, settled, paid out of, handed over and slashed, and five producers certify their chain on it.
* **The vault program that is deployed** is the Rust one. The Lean one agrees with it on every transaction of `tests/lean_vault`; that is a test. It runs against the build that is deployed for all but `TAKE`, by which a batch settles on a
  last proof: only the Rust program built with `last-proof` has that. How a batch's proof is checked on Devnet (`CHECK_OPEN`/`WRITE`/`CRANK`, `SolanaLift.Crank`) is in `Vault/NodeProgram` alone, and is compared there; that a check
  which came to its end says what the key's program says of the proof (`Crank.Meaning.Good`) is a definition and no theorem yet. The one instruction that Lean does not have is
  `RUN_OPEN`, by which Solana runs a batch itself. No network that settles by a committee or by proofs asks for it, so its vault runs on Lean's program unless somebody names another (`vault_program.rs`). `INVOKE` is
  written (`Vault/Invoke`) and only in `Vault/NodeProgram`: it calls whatever program an account of the ledger asked for, and `Turn` has the System and the token programs. `SEND_TOKEN` is written (`Vault/Tokens`) and in `Vault/NodeProgram`: the reserve that it makes for a mint is given to the token program, and that nobody but the
  vault's program makes an account at the address of a record is no premise of `Turn` yet. The `CLAIMS_*` are written (`SolanaLift.Shown`), those on private notes among them (`Shown/Notes`: a leg of an account of notes and
  of the pool that they are traded with, carried out in the memory of the account of claims), and all of them are among
  the instructions of `the_closed_world`: whatever is sent, a run of one, the interpreter of a program's bytecode among them, writes the heap and the claims account behind its name and leaves every other account as it was
  (`Shown.handled_foot`). And no other instruction, and nothing else that happens on Solana, makes such an account or writes one: at each moment of a life its data is what a run of one of these left
  (`ProgramWorld.claims_are_of_runs`). What the instructions put there is proved of one. The first piece of that: the hash of a framed message that the handlers compute is TurboSHAKE256 of its bytes (`Vault/AbsorbSound`). Then: a run of `CLAIMS_PROVED` chains the claim of the
  leg that `finds` finds from its data, and only beside a check that came to its end, of that leg's statement, under the sealed key that the account's key is the digest of (`Shown.proved_says`, `proved_finds`). That the others chain what `finds` finds is tested against the Rust program. `STAKER_*` and `CERTIFY` are in the table (`Vault/Stakers`): each leaves the vault's port and all its records as they were (`Vault/StakersKept`).
* **The runtime under the emitted program.** That its calls do what `Tidy'`, `Hashes` and `SystemDoes` say, that its input is laid out and written back as `Turn` says, and that the other programs of a transaction leave its accounts alone is
  proved of the specification (`Ran.plain_answers`, `Ran.system_does`, `Ran.found`, `Ran.written`, `Ran.told_all`). That Solana does what the specification says is not a theorem; it is tested against Firedancer's vectors. What becomes of
  accounts between transactions (fees, rent, the end of a slot) is asked in `Ran.History.between`.
* **Whose signature a debit of a Solana wallet needs.** `Agreed.program` says that a run of Solana's programs was shown that wrote the account. Where L1 ran the message, and that run is one of the runtime's
  (`Whole.RunsAsSolana`, a premise), the wallet's key signed (`Whole.a_debit_is_signed`). Of a message that an entry of the queue ordered nothing is said.
* **Accounts that stay in a frozen vault.** The model pays a shielded account's notes, each by a spend of it and once (`WindOut.Moves.note`,
  `NotesOut.a_frozen_vault_pays_every_note`, on `ShieldedFrozenExit`; that a cleared flow curve keeps the notes covered is `ShieldedFlowFrozenExit.flow_is_an_act`), and the accounts of ledgers below, at any depth (`Moves.below`, `Nested`); accounts that came
  down from Solana go home (`Moves.home`). `LedgersOut` counts what is paid out of every account below, by its key and through what lies in it together, and proves that none is paid more than it has
  (`nobody_below_has_more_than_theirs`). Both programs pay an account of a key below by what its kind asks, where its holder signs for the ledger it is in, and lamports alone that were sent below to a
  Solana address (`ESCAPE_BELOW`, `bridge.rs` `escape_below`, `OutFrozen.below`), up to three ledgers deep. That what a program's records count is what `LedgersOut` counts is tested and has no theorem. An account
  there under a book's key stays, and so does a Solana account with data that was made below. Both have the instructions for a note (`dsig_solana_wire::note_out`,
  `Shown/NoteOut`, opcodes 90 to 93: a run that reads the settled notes, then the payment on the slab verifier's receipt). A shielded account whose key names no verifier (`ShieldedKey.out` is `None`) has no way
  out by a proof: its notes stay. **An account under a keyset of ML-DSA devices or under a guarded wallet stays**, and nothing that there is could let it out. L1 checks neither signature, and takes a proof
  only for an account under the digest of a book's key (`claim_run::book_vk`); those two kinds are under digests with labels of their own (`vk.pq-wallet/v1`, `vk.guarded-wallet/v1`), so no book is theirs.
  A holder who may give the account another key can put it under a book's before the freeze, and not after it. What would let them out is a check on L1 of a quorum's signatures, or of a proof of one
  under a key that the program fixes.
* **The ways out for accounts of keys, in the program that Lean writes.** They are written (`Vault/OutKeys`, `OutFrozen`: an account by an Ed25519 key, by a program's owner with or without a floor, by a
  treasury's updates, by proofs under a book's key; `ESCAPE_UNMADE`; `ESCAPE_BELOW`) and agree with the Rust program on their tests and on 4,900 changed transactions (`tests/lean_vault/out.rs`). They
  are not proved, so they are not in `handlers`, but in `Vault/NodeProgram`; so are those for a one-time signature (`Vault/Consent`) and for a note (`Shown/NoteOut`).
* **Lamports sent to an address of a key** (`Config.home`) whose account was not made yet. The rule is: *lamports at an address of a key are the key's, whether its account was made or not*. While the vault lives
  anybody can make the account, and `create` gives it what waits there. A frozen vault takes no action of the ledger, and pays what waits as it would pay the account, shown the key, the floor, the first
  commitment and the number that the address is of (`WindOut.Takes.unmade`, `whoever_could_make_it_has_what_waits`, `tooth_what_waits_is_no_other_keys`; `ESCAPE_UNMADE`, `bridge.rs` `escape_unmade`). The record there
  looks like a Solana account's, and nobody can sign at that address. So `ESCAPE` pays lamports alone only to an address that signs (`Life.signsBare`, `Takes.itself`, `lamports_alone_are_signed_for`), and nobody else can send what waits for a key where it would be lost. The price: lamports
  alone at the address of a program leave when that program signs for it by a call. Existing vaults keep their deployed programs. Earlier committee programs accepted unsigned requests. Three things are
  open. What waits for a book's key stays, as
  its legs go on from an account that is there. So does what waits in an instance below, which the model pays and neither program does. And a wallet does not yet show such an address as one to pay to
  only when a settled batch has its account.
* **That a claim can always be shown.** A batch that takes an entry in leaves a claim that L1 has to establish within its limits. That it can, for every message that anybody can post, is tested and not proved.
* **The node**, which has no definition in Lean: what it puts in a batch, when, and what it tells L1. Both defects of the settlement were there or in what it assumed. That includes the
  hand-over: `CommitteeHandover` says what a quorum's signatures of the next entry do, and that honest members who are up give theirs is the program's to do. The nodes of the public network did it on 23 December.
* **The web app, the wallet, the faucet and the front.**
* **Stakers**: that their instructions harm no vault is proved (`Vault/StakersKept`), and that `CERTIFY` goes through only with a certificate (`Vault/StakersCertify`). Not proved is that a bond, a conviction and a share change the accounts as `Samasika.Certify.Seats.move` says (`Speaks`, in `Vault/StakersTakes`).
