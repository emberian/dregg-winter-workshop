# Replaceable verifiers

An account of the ledger belongs to a verifier. Usually a verifier can be replaced only by a key that somebody holds, and then that somebody can take everything. Here an account can also say what every later verifier must keep, and take a new one on a proof that it does.

The proof is checked by `.zolean`: Lean 4's kernel rules as a program of the VM, in 25 regions, so that a zero-knowledge proof can say "this theorem has a proof in Lean". 

## An identity that names no verifier

`PanZk.ZkLean.AgileVerifier` separates two things:

* The **identity** never changes: the account's ports (its assets and meters), its way out, and the assumptions it permits.
* The **implementation** of the moment is a verifier's program, its key `vk`, how the state is committed, how the state is read as port values, and what every state keeps.

A verifier is a small program over words with bounded loops. The hash, the arithmetic unit, the signature check and any external verifier are *variables* of the statement. So a proof holds for every hash there is, and an account can move to another hash, another layout of its state, or another proof system.

```lean
AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels :=
  Within labels permitted ∧
  ∀ H alu sg ex, Lawful alu → Holds labels → Cage ∧ FireExit
```

| Part | Says |
|---|---|
| `Cage` | The verifier is round-by-round sound for the floor. An accepted proof goes to a state that keeps the ports' rules, or a hash collision is at hand |
| `FireExit` | From every state there is a step in which everything leaves, once the holders it asks have signed |
| `Within labels permitted` | The verifier relies on no assumption that the identity does not permit |

**The labels are the trust base.** A verifier that relies on something the kernel cannot see, such as another proof system, carries a label: "external verifier `k` accepts exactly what this program accepts". An account that permits no label takes only verifiers proved with no assumption. A label that is not permitted is refused, with that very program (`unpermitted_label_refuted`, `relabelled_refuted`).

Related statements:

* `Refines code spec` is about a proof system alone, with no account in it. `admits_of_refines` puts it under any account that admits `spec`.
* `Migrates` is about a change of layout: the new root opens to a state that reads the same at every port.
* `ParetoEquiv` is about two verifiers of one message and six programs. The programs take every state and every accepted proof of one to the other, and back, with the signatures of the same holders.
* `genealogy_chain_sound` is about any number of replacements. The state that opens the last root was reached from the first by steps within the floor, or a bad challenge is named at the step that drew it, or two blocks that the run hashed have one digest (`replacements_keep_the_identity`, with deferrals or not; `genealogy_kept` for any hash that has no two pairs of one value). That is the theorem at the hash that the ledger computes; for a hash in general its last alternative can only be a second preimage of some block, which nearly every block of a hash that shrinks has.

**What is proved about the proof.** A derivation in the exported environment that types only `Prop`, `Type` and `Type 1` makes the Lean statement true (`agile_admits_consistent_below_three`). It rests on a set model of those three universes and on no hypothesis.

## Who may replace a verifier

An admission says that the way out *has* a proof. It does not say that anybody can find it: a verifier that also asks for two factors of a number is admitted whenever the number has them (`existential_exit_ransom_counterexample`), and the certificate hides them. So the ledger has two moves, and a third for private accounts:

| | Signed by | Certificates | Earns |
|---|---|---|---|
| Replacement | The holders of all the keys | `AdmitsVerifier`, `Migrates` | Nothing. The new verifier may do something else within the floor |
| Improvement | Nobody | `AdmitsVerifier`, `ParetoEquiv` | The account's reward for each step saved, out of its bounty |
| Improvement without the state, of a committed account | Nobody | `AdmitsVerifier`, `ParetoEquiv`, `Migrates` | The same |

An improvement publishes its programs. The ledger runs the first of them on the account's state, and whoever has a proof for the old verifier runs the others to have one for the new, or two blocks that the run hashed have one digest (`an_improvement_needs_nobody`). An improvement to the verifier that asks for the factors would have them in its own programs (`pareto_lock_is_public`). Both verifiers take a proof of one message.

Lean's statement is about numbers of any size, and a machine has 1,024 bits for each. The ledger bounds every run of a verifier before it takes it, and refuses one that could go past that.

**Who sees the state.** An account is made either way, for good:

* *Opened*: every move shows the state that its root opens to.
* *Committed*: the ledger has the root alone. The stewards sign for each new one, so nobody holds a root that he did not agree to. The first stewards are the keys of the account, and a step that all of them sign, with any new ones, changes them. The flows of each asset are public either way, and a verifier whose proof opens the state shows it.

**Improving on a verifier without the state.** Whoever improves on the verifier of a committed account does not have its state, and cannot write the root anew. `agile improve` without `--state` puts the better verifier in force and leaves the root where it is, in the layout of the one before. It also needs a verifier of the change of layout, with its `Migrates` certificate. From then on:

* Steps are taken by the verifier that the root is written for, as before. So nothing that the improver keeps to himself holds the holders (`deferred_way_out`).
* The stewards move the root when they like, with `agile replace` to the verifier in force. The next step is the new verifier's.

A history with such deferrals is a history without them (`run'_run`), so the account keeps what it is. The improver learns nothing of the state. The holders' own proofs show what their verifiers show: those of `chain` and `tree` open the state, in a step and in a change of layout.

**Paying in.** Anybody pays into the account's inbox, which is outside the root. A step takes what waits there into the balance. What the ledger has of an asset is what the port reads, what waits, and for lamports the bounty.

```sh
solana-squared agile offers  --artifacts <dir> --finder <account in hex> --out offers
solana-squared agile create  --network net/network.toml --artifacts <dir> --kept <certificates> --holder-key owner.key --reward 1000 [--committed]
solana-squared agile fund    --network net/network.toml --address <address> --key payer.seed --lamports 5000000 [--bounty]
solana-squared agile sweep   --network net/network.toml --address <address> --holder-key owner.key
solana-squared agile replace --network net/network.toml --address <address> --offers offers --name rounds --holder-key owner.key
solana-squared agile improve --network net/network.toml --address <address> --offers offers --name tree --key me.seed
```

The certificate of an improvement is of its finder: the goal that it proves has the address of `--finder` in it (`PanZk.ZkLean.NamedGoal`), and the leg's transaction pays that address or is refused. So
`agile improve` takes only `--key` of the finder's account, and a copy of the certificate earns nobody else anything. Whoever has a proof of the equivalence can make a certificate that names themselves.

`agile offers` proves the certificates. They are much larger than those of a floor: by the count of their facts `AdmitsVerifier` of the smallest verifier takes some 50 GB, and `ParetoEquiv` more than 100. Nobody has made one yet, so no network has an account of this kind.

## Floors for a treasury

`VaultFloor` is the simplest case and the one that runs end to end. A treasury counts the lamports it has released. A circuit takes the count before an update to the count after.

```lean
VaultAdmits (Claim.mk floor vk) := VaultSafe floor vk ∧ VaultLive vk
```

`VaultSafe`: no update releases more than `unit * count` lamports. `VaultLive`: from every count some update releases a lamport or more. An upgrade needs the owner's signature and a certificate of `VaultAdmits` for the new circuit. See it work, refusals included:

```sh
scripts/emit-all panzk/zklean-vaultfloor panzk/solana-squared-l1
(cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)
cargo run --release -p panzk-zkvm --features devnet --bin solana_squared -- self-upgrade
```

The first run makes four certificates and takes minutes and about 10 GB. The next ones take seconds.

## Paid improvement

A contract with a bounty pays whoever makes its circuit cheaper. The certificate is of `Ratchets`: the new circuit accepts the same updates, has fewer constraint rows, and no more gates or private wires. No owner signs, since nothing that anybody could want to keep has changed.

* The floor proof about the first circuit does for all that follow (`ParetoBountyAccount.keeps_floor`).
* A certificate says that every payment has private wires, and not that the owner can find them. So the ledger takes a circuit only if they all follow from the counts before and after, gate by gate, in 64-bit words (`DirectCircuit.direct`, `owner_finds_the_way_out`). Without that, a stranger's improvement could lock the owner out (`locked_ratchets`).
* Prizes never come out of the principal (`books`), and going there in more steps earns nothing more (`prizes_bounded`).
* **What is paid into a bounty comes out as a prize or not at all.** Nobody can take it back, the owner and whoever paid it included. Nodes refuse a bounty of more than the reward for every row that the circuit in force has, since the rest could not leave (`surplus_stays`). What nobody finds an improvement for stays too. They also refuse a principal that the circuit's payments cannot take out.
* A certificate does not say who found the circuit. Whoever sees it before it is in a batch, the sequencer for one, can hand it in as their own.

```sh
solana-squared bounty offers  --artifacts <dir> --out offers        # minutes, about 14 GB
solana-squared bounty create  --network net/network.toml --offers offers --artifacts <dir> --owner-key owner.key --reward 1000
solana-squared bounty fund    --network net/network.toml --contract <address> --key payer.seed --principal 5000000 --bounty 100000
solana-squared bounty improve --network net/network.toml --contract <address> --key me.seed --offers offers --name <a circuit of offers.json>
solana-squared bounty show    --network net/network.toml
```

`--artifacts` is where `scripts/emit-all panzk/zklean-vaultfloor` wrote the statements: `panzk/crates/panzk-zkvm/artifacts`.

### A contract whose moves are shown by proofs

The commands above are for a network whose committee checks each move. On a network that settles by proof (`provenContracts` in its description), legacy committee-checked `Proof::Floor` creation is disabled and a contract is instead an account under a `ProvenKey::bound_vk` of the program `PanZk.Zkvm.SolanaSquared.Contract` (Rust `step::contract`). A payment evaluates the circuit's gates inside the proof. An improvement runs the `.zolean` kernel there on a derivation of `Ratchets` whose goal has the finder's account in it, so whoever copies the derivation cannot be paid for it. The batch's proof takes these proofs in through the closing book's bound program lane, and no member's word counts.

* An accepted run is a move of the contract that its words commit to, or two hashed blocks show a hash event (`contract_moves`).
* A payment and an improvement are between the contract and one other account. That account signs a salt with the contract's commitments before and after, its count and what it gains, so whoever makes the batch cannot take more and keep the rest as a fee (`Agreed`).
* Each principal deposit must leave a whole number of payments of a size accepted next, with room below 2⁶² for the released count plus all remaining principal. For an exact rule that accepts the same increment at every count, `principal_comes_out_bounded` gives a full payout within the ledger's amount bounds. The bounty is capped by the prizes for all rows in force (`bounty_is_earned`).
* The owner can always be paid by the first circuit too, so an improvement need not have wires that the owner can find (`owner_can_pay`).
* **A proof names the slot of its leg, and every batch has a new slot.** Measured on an 8-core x86_64 host, a `fund` or `pay` proof takes ~3.6 seconds and a `.zolean` `upgrade` proof takes ~33 seconds. Submit against a slot window wide enough to cover the proving time (and check the account's nonce before retrying if a batch closed first).

`book::tests::across_tests::a_contract_is_paid_improved_and_drawn_on_under_the_vault_proof` exercises every move and L1 proof-vault settlement.

### The bounty that every network begins with

A network that settles by proof begins with one such treasury, funded (`seed-demo`, and so `localnet up --demo`; the step `bounty` of `scripts/stage-helius-devnet.sh deploy`). Its circuit is four passes of `w0 = 1,000,000 × 5; out = in + w0`: each payment is 0.02 SOL and checks 12 constraint rows. Its owner is the faucet's account in the ledger (`faucet --purse-key`): for every visitor that the faucet gives coins to, it draws one payment of the treasury, proved by the circuit in force, and takes it out to the key it pays visitors from. So a cheaper circuit is what pays for every visitor after it.

The bounty is 9 times the reward per row saved: four rows folded to one save 9, and that is all the prizes can take. Run again once it is taken, the step opens the next treasury.

How it is taken:

* **On the page** (Apps, Optimization bounties, the treasury): the page offers one pass of `1,000,000 × 20`, shows in the browser that it pays the same 0.02 SOL in 3 rows, and sends it. The node builds the derivation of `Ratchets` for that fold, naming the visitor's account (`fold_ratchets`), proves the move, and the treasury pays the prize into the visitor's account (`/praod/prepare` with `next`). The page also offers half of the passes, which pays 0.01 SOL: the kernel's type check refuses its derivation, and the node says what each circuit pays.
* **From a terminal**: `solana-squared praod-hunt --network net/network.toml --artifacts <dir> --key me.secret --once` finds the fold and proves it on your machine, or `treasury upgrade` with a theorem of your own for any other circuit.

The improvement is the obvious one, and the sums are small: what this shows is a contract with no key whose circuit changes only by a proof that the payments stay the same, paid to whoever brings it.

### Word64 kernel bounties

A kernel bounty pays for a cheaper implementation of the same public relation. The node calls this account a `KernelContract`. Its Lean model is `PanZk.ZkLean.SkewRatchetBounty`. Run the hunter with the network manifest and your **32-byte L1 payout address in hex**. The address is public. Keep the signing key private.

```sh
solana-squared hunt-bounties --network net/network.toml --finder "$FINDER_HEX" --least 100000 --every 30
```

Omit `--every` for one scan. The hunter looks for funded Word64 programs on `/bounties`. It prices each candidate with the listing's weights. The prize in lamports is `min(bounty, reward * (old_weight - new_weight))`. A sponsor can reclaim funds beyond the remaining possible prizes (`refund_leaves_prizes`). The principal stays separate.

A finder earns the prize through an L1 exit. `Offered` means the node confirmed opening the submitted ticket. Check the settled exit for payment. A missing ticket or an unconfirmed opening produces `Failed`. A single scan exits unsuccessfully on a failed handoff. Monitoring mode tries again on the next scan.

The node also takes a `.zolean` certificate of `WordRatchets` (`PanZk.ZkLean.WordRatchetFloor`) in place of the passes, for circuits of sums and products of words. It names the finder in its goal and shows no reason.

**Agents.** An agent made with `agent create --brain-reward <lamports>` pays for a lighter brain itself, out of what its reserve and its epoch's cap leave (`self_paid_ratchet`). `/state` lists it under `brains`, and a
hunter's sealed offer for its address puts the brain in force and pays the finder on L1 in one transaction. The agent decides nothing: the new brain thinks what the one before it would have.

The certificate binds both programs and the finder. Someone who sees the new program early could reissue the passes under another name. The hunter therefore sends only a sealed envelope. Protection depends on the committee keeping the contents hidden until the batch is fixed (`PanZk.ZkLean.SealedBounty`).

#### Try a circuit locally

```sh
scripts/emit-all dsig/structured-kernels
base=dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths
solana-squared hunt-bounties --slbc "$base.slbc" --slrn "$base.slrn" --out cheaper
```

This program decodes two variable-length integers and multiplies both by a common unit price. The hunter can add the quantities before multiplying, saving one product modulo `2^64`. That factorization requires both high halves to be unused. File mode uses the default weights and sends nothing. When it finds a saving it writes `cheaper.slbc`, `cheaper.slrn`, and `cheaper.passes`.

To replay those files in Lean, give the number of public input words from the original contract. This program takes three.

```sh
root="$PWD"
(cd dsig-v2/lean && lake exe structured-emit check-upgrade 3 \
  "$root/$base.slbc" "$root/cheaper.slbc" "$root/cheaper.slrn" "$root/cheaper.passes")
```

The command runs `Dsig.Compiler.SlabSupercompileCodec.checkUpgradeFrom` and prints the two cost vectors. For a live offer the hunter binds the passes, both programs and the finder in an `SLPASS01` certificate. The node applies the listing's weights and settlement rules.

Each pass preserves the public statement (`Dsig.Compiler.SlabSupercompile.replay_same`). A separate check requires the submitted order to compute every word from the given public prefix. A live replacement must fit `maxSteps` and `maxNodes` and use at most as many definitions as the previous order. For policies compiled with checked slotted rewrites and loop driving, `SlabSupercompilePolicy.upgrade_iff` connects the submitted schedule to the original source outputs.

## Write a certificate

To have a theorem of yours checked in a proof you go from Lean to witness tables to a certificate.

**1. State it for the kernel.** The statement is a constant applied to closed terms. Its definitions are public and are part of what the receiver pins. Put helper lemmas in a namespace `Proofs`: the export keeps those private, inside the proof term. In exported definitions apply recursors directly, and write large numbers by their bits: the kernel book has no literals. `PanZk/ZkLean/VaultFloor.lean` is the model to copy.

```lean
/-- One update releases at most `unit * count` lamports. -/
def VaultSafe (f : FloorSpec) (vk : CircuitDesc) : Prop :=
  ∀ (i o : Nat) (wit : Nat → Nat → Nat), CircuitSat vk i o wit → Allows f i o
```

**2. Check it as Lean.**

```sh
cd panzk/lean
lake env lean -M 8000 PanZk/ZkLean/VaultFloor.lean
```

**3. Export it.** An exporter lowers the statement and the proof, runs the rules of ZkLean on them, and writes three files. `ZkLeanVaultFloorEmit.lean` is a whole one.

| File | |
|---|---|
| `.zlface` | The interface: the public constants and the root of their environment. The receiver pins it |
| `.zlpub` | The public words: the environment and the goal |
| `.zlwit` | The witness tables: the derivation |

```sh
scripts/emit-all panzk/zklean-vaultfloor     # the floors
scripts/emit-all panzk/zklean-agile          # verifiers
```

**4. Prove and verify.** `ZoleanCert` in `panzk/crates/panzk-vm/src/zolean.rs`: `prove_zklean_zk` makes a hiding certificate, `prove_zklean_zk_padded` one whose size says nothing of the proof's, and `verify_closed` checks one against an environment and a goal. A certificate of a floor is about 1.1 MB and took 11 to 146 seconds to make.

**What can go wrong.** The certificate is refused if the goal is another floor's, if a constant of the interface differs in one bit, or if the proof cites a constant that is not public. The kernel book checks a derivation. It does not search for one, so a proof that Lean's elaborator finds by unfolding for a long time has to be written out more directly.

## What is assumed

That a certificate implies its Lean statement goes by four steps: the proof system is sound; the book's run is a derivation (`zkLeanSemBook_regions_sound`); the derivation types only the low sorts, which the book checks; and the set model reads it as the statement. The exporter and the prover are not trusted. The Rust that verifies is.
