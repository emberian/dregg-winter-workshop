# Ledgers inside ledgers

A network whose vault checks proofs can hold ledgers of its own, and each of those can hold more. What a ledger inside another did is proved, and that proof goes into the proof of the ledger above it, up to the one proof that Solana checks. Nobody vouches for a ledger: not the network's operator, not its committee, not whoever runs it.

You can run one with a key and a laptop. The people who use it keep their keys.

## What a ledger inside is

It is an account of the ledger above it. The account's state is the inner ledger's root, and its lamports are what the outer ledger holds for it. A batch of the inner ledger is one payment of the outer one.

* **Lamports go in** from an account above, whose holder signs a transaction that names the address below and the amount.
* **Lamports come out** to an account above, or to a Solana address. In the second case each ledger on the way passes them on in its own batch, and the vault pays them.
* **Each batch has a proof** of its own, which whoever runs the ledger makes. A prover of the network checks it inside the proof of the network's batch, and Solana checks that one. It hears of no ledger, and its check costs the same for none and for many. A ledger inside a ledger goes into the outer one's proof in the same way, by the same program at every depth.
* **A batch must leave no unchecked claims.** The step book reads one-time signatures. A closing can also check a proof of a registered program's state transition.
* **Every node of the network has its state.** The batch carries what was done, and each node does it again.

Whoever runs a ledger can leave out what somebody hands in. They cannot move anybody's lamports, and they cannot stop the ledger: when they are gone, anybody makes the next batch from the state that a node gives.

## Run one

You need the program (`cargo build --release --locked -p solana-squared-node`, with the artifacts that [a local network](localnet.md) lists), the network's `network.toml`, and a file with a secret of 32 bytes in hex, such as `openssl rand -hex 32 > me.key` makes.

```sh
N="--network network.toml --node https://<a node of the network>"

# Your account in the network. It pays the fees: deposit to the address that this prints.
solana-squared ledger open $N --key me.key

# The ledger. This prints its account, which is its name from now on.
solana-squared ledger new $N --key me.key

# Run it. --every is how many seconds an act waits for others.
solana-squared ledger serve $N --in <account> --key me.key --bind-addr 0.0.0.0:8890 --dir ./my-ledger --every 10
```

`ledger new --number 1` makes a second one. Your key signs for the fees and for nothing else: a ledger is under its code and not under a key.

The network asks 200,000 lamports for a batch of a ledger, for the prover that takes its proof in. The fee does not depend on how many acts the batch has, so wait for more of them with a longer `--every`. One batch has room for 20 transactions with 31 signatures, 8 deposits and 2 new accounts.

How long things take, from the command to its end, on a desktop of 24 threads that did other work too, with a Solana of its own beside the network: a deposit into a ledger 10 s, one into a ledger inside that 56 s, and lamports from two ledgers down to Solana 36 s. Each level adds a proof that takes in the one below it, 25 to 45 s of eight threads and 5.5 GB. A proof of a batch in which nothing settled takes 2 s.

Put TLS in front of the port if people reach it over the internet. What they send is signed, and nobody can change it, but it is not secret.

## Use one

```sh
L="--network network.toml --node https://<a node> --in <account> --to https://<whoever runs it>"

solana-squared ledger deposit  $L --key you.key --lamports 400000000   # from your account in the ledger above
solana-squared ledger open     $L --key you.key                        # your account there, with what you sent
solana-squared ledger withdraw $L --key you.key --lamports 1000000000  # back to your account above, less the fee
solana-squared ledger withdraw $L --key you.key --lamports 5000000 --solana <address>
```

One secret makes other keys in each ledger, so your account has another address in each: `open` prints it. Beside the secret's file the program keeps which keys have signed (`you.key.signed`). **Do not lose that file, and do not use the secret from two machines at once**: a key that signs twice gives itself away.

### Pay an invoice on a child ledger

Bob wants 50,000,000 lamports from Alice for order 14. Both have run `ledger open` in the same child. Each sets `CHILD` to the path printed by `ledger new`, such as `<outer>/<inner>`. They confirm each other's **child account addresses** independently and set `ALICE` and `BOB` to those addresses. Alice needs enough lamports there.

Use a trusted local `network.toml` for a network with recursive proof roots and its matching verifier files. The node supplies account openings. The CLI checks them against the finalized vault through the Solana RPC in the manifest or your own `SOLANA_SQUARED_L1_RPC_URL`. Choose that RPC independently of the node and the invoice. Only the operator's address is needed to submit.

1. Bob signs the exact credit, keeps the request and sends Alice **invoice.json**. The second command checks the request and packages it without signing again.

   ```sh
   solana-squared ledger request $N --in "$CHILD" --key bob.key --payer "$ALICE" \
     --lamports 50000000 --reference "order 14" > request.json
   solana-squared ledger envelope $N --in "$CHILD" --request request.json > invoice.json
   ```

2. Alice reviews the invoice in the browser or with the first command below. She checks Bob’s identity, the child, amount, reference and fee against their agreement. She signs locally and returns **payment.json**. It includes Bob’s original signed request and her answer.

   ```sh
   solana-squared ledger review $N --in "$CHILD" --request invoice.json
   solana-squared ledger pay $N --in "$CHILD" --key alice.key --request invoice.json \
     --payee "$BOB" --lamports 50000000 --reference "order 14" --max-fee 0 > payment.json
   ```

3. Bob matches the returned payment to his original and submits it. Anyone with the signed payment can submit it with just `--payment payment.json` and the network, child and operator options.

   ```sh
   solana-squared ledger accept $N --in "$CHILD" --to "$OPERATOR" \
     --request request.json --payment payment.json
   ```

4. Submission only puts the payment in line. After the child batch settles through its parent, either party can reopen the same file and check the receipt without contacting the operator.

   ```sh
   solana-squared ledger receipt $N --in "$CHILD" --payment payment.json
   ```

The files are public. Use a short, unique reference without private details. Both `--fee` on the request and `--max-fee` on payment default to zero. An agreed child fee comes out of Alice's account on top of the credit. The operator pays the parent proof fee separately.

Each signature uses a one-time key. Once both have signed, the payment may settle even if nobody tells you. If a submission is interrupted, check the receipt and reuse the same payment file. The ledger can take that transaction only once. If the node is ahead of the finalized vault, let it catch up. Check promptly, before either account is used again. The receipt checks the transaction and both resulting balances and nonces, so a later movement may make the exact effects impossible to confirm from the current state. A missing receipt alone is no reason to sign a replacement.

**Already have two files?** Paying a plain `request.json` still produces a separate answer. Keep using `--request request.json --payment answer.json` with `accept` and `receipt`, or combine them without another signature.

```sh
solana-squared ledger envelope $N --in "$CHILD" --request request.json --payment answer.json > payment.json
```

### Check and submit from the browser

Open **Apps → Child ledgers** (`#/apps/ledgers`) on a trusted copy of the application. Make your own public pin once per child and proof network from the trusted local setup you use for signing.

```sh
solana-squared ledger pin $N --in "$CHILD" > pin.json
```

In **Check a child payment**, choose your pin and enter your trusted Solana RPC. Obtain both independently of the sender. Keep your secret key and signing journal on the signing machine. Choose the invoice or payment file and select **Check payment**. The browser checks the finalized vault directly with the RPC, then verifies the parent opening, every child in your pinned path and the signatures.

* **Signed by the payee** means you can download the invoice, even if you opened a plain request. Use the downloaded filename in step 2 and send the payer’s output back to the payee.
* **Both parties signed** means you can download or return the complete payment. Compare the transaction ID with the original invoice. For separate files, open the request, choose **Add a separate answer** and check the pair. To submit, enter the child operator’s HTTPS address and select **Submit signed payment**. Only the two signed legs and transaction details go to the operator.
* **Settled through the parent** means the reader checked the transaction and its exact effects under the finalized vault. The file contains the signatures. Opening it later checks the current state again, even on another device with its own pin and RPC.

If browser access to the RPC or operator is unavailable, use the CLI with the same files.

### Direct payment

For a direct payment without an invoice, Alice signs first and Bob signs the credit at acceptance.

```sh
solana-squared ledger pay $N --in "$CHILD" --key alice.key --payee "$BOB" --lamports 50000000 > payment.json
solana-squared ledger accept $N --in "$CHILD" --to "$OPERATOR" --key bob.key --payment payment.json
```

**What you sign.** A deposit, or a withdrawal to an account above, is part of one transaction above with the whole inner batch in its digest. Whoever runs the ledger makes and proves the batch first and then shows you what it is of. The program checks that it takes what you asked and no more, and signs. If the network has moved on by then, it asks again.

`solana-squared ledger show $N --in <account>` prints what a node of the network has of the ledger. Ask a node and not whoever runs it.

## Prove a program call in a child ledger

For a Rust contract that keeps a sparse map and moves funds with signed callers, see [A timed token vault](rv-kv.md).

A program account can change its own state without moving lamports or tokens. The network must accept recursive roots. This path uses the child ledger's proof. The custody vault's separate batch circuit does not accept these calls.

The following local example registers a Surface payment program and proves one call. Its loop updates three balances held in program state. Start in a checkout with the usual node artifacts and the files from `scripts/emit-all solift/surface-slab`.

```sh
stem="$PWD/dsig-v2/crates/dsig-slab/descriptors/surface_pay3"
work=$(mktemp -d)
(cd panzk/lean && lake exe panzk-verifier-emit --mosaic-leg "$stem.slbc" 3 "$work/call.semstate")
cargo run --locked -p panzk-zkvm --example ssq_mosaic_leg -- record "$stem" 3 "$work"
(cd panzk/lean && lake exe panzk-verifier-emit --descriptor "$work")
cargo run --locked -p panzk-zkvm --example ssq_mosaic_leg -- prove "$stem" 3 "$work"
```

The number `3` is the length of each state in 64-bit words. The public words of the circuit are arguments, old state and new state, in that order. The example uses the first call in `surface_pay3.calls`. It makes a local proof and submits no transaction.

**Derive the account key yourself.** The four terms of `ProvenKey` are all 32 bytes of the circuit's `SSQMOSVK1` key. Its single shape is the digest of the verifier descriptor compiled for that state book. Compare the whole account key, including the shape. A matching circuit digest alone tells you nothing about a descriptor supplied by somebody else.

**A program that pays somebody needs the other kind of key.** `ProvenKey::vk` is for programs whose account only changes its own state, and for markets, whose orders name who is paid. A proof under it does not say which transaction it was made for, so whoever makes the batch could put it beside another recipient. Open the account of a program that lets value out under `ProvenKey::bound_vk`. Its proofs state the transaction, the account's count, the slot, the account and the ledger (`closing::Place`), and the closing refuses a proof in any other place.

**Bearer rights under one proof.** A venue that issues claims or shares (`DRGRIGHT/v1`) moves them in a transaction built with `rights_proof::RightsTx`. Its salt is a record: every owner, with a digest of the changes of its cells. Whoever signs a leg of it, or proves one as a program, speaks for that record. It ends with one reserved account, `rights_proof::home()`, whose leg only the proof of the rights shows. `rights_proof::prove` makes that proof, and `Shown::Rights` closes the batch with it.

A venue's program has to read this. It states its place as above, opens the transaction it states, and checks two things: that the last account is `home()`, and that the record has its own account with exactly the units it issued or took back. Without the first check, anybody could write a record of claims that never came back and be paid for them. The key's list of shapes ends with `rights_proof::MARK`, which says that the program does this; the proof accepts no other program as an owner. Take the venue's leg and the rights in one closing (`Discharge::Rights`), because the proof reads the claim before it.

One proof has at most 4 owners and 32 cells, so a trade with one holder moves at most 16 kinds.

**What the transaction does not say.** Its digest names its accounts in order, and its exits with their amounts. It names neither the fee nor what another account in it gains. An exit is paid as named, and an account whose holder signs its own leg gets what the holder signed for. But a program that pays another program's account cannot tell from the digest that the other one was paid: whoever makes the batch could show a leg of it that gains nothing, and the lamports would be the fee. Let the salt commit to the payment and let both programs open it, as `closing::cpi` does for a pair of joined accounts.

For a network submission, use the Rust API in `solana_squared_node::below`. Open the account with `Act::Open`. Include an `Act::Program` for each call in the settlement, with its descriptor digest, terms, account, new commitment and transaction salt. Give `Settle::prove_programs` the parent chain, child code, current child state, proofs in call order and a fresh seed source. Submit the resulting settlement with the ordinary fee and authorizations above it. A bare program act sent to the ledger's queue is refused.

The prover sees the transparent witness. The outer statement commits to the state change. The program must enforce any authorization it needs on its arguments. The emitter accepts call-free SLBC v1 and v2 circuits without lookup tables, and each proof has to fit one closing room.

## A ledger inside that one

The same commands, with the path to the new ledger and the address of whoever runs the one above:

```sh
solana-squared ledger new   $N --in <outer> --to https://<outer's operator> --key me.key      # prints <outer>/<inner>
solana-squared ledger serve $N --in <outer>/<inner> --above https://<outer's operator> --key me.key --dir ./inner
```

The inner ledger's batches go to the outer one's operator, who checks the proof, puts the batch into the outer one's next, and takes the proof into its own. An inner operator needs no account in the network. In one batch of a ledger at most four ledgers inside it settle; the others wait for the next. Ledgers go three deep and no deeper, because that is how far down Solana can look in one transaction when it pays out a frozen vault.

## When whoever runs it is gone

Run `ledger serve` for the same account with any secret whose account has lamports in the network. It takes the state from a node and goes on from there. What people had handed in and no batch had taken, they hand in again.

## When the network is gone

Solana's vault can be frozen once nothing has settled for its lease and wind time, 18.6 days on the public network, and pays everybody out after that ([Architecture and trust](architecture.md)). What you have in a ledger, at any depth, leaves by your own signature. No operator is asked for anything:

```sh
solana-squared escape --manifest network.toml --payer-key fees.json --address <your account> \
  --below <outer>/<inner> --one-time-key you.key --to <a Solana address>
```

The command asks a node for the ledgers' states. A [follower](following.md) that ran while the network did has them as well: name it with `--from`. **Without one keep a copy**, for the day when no node answers: `curl https://<a node>/ledger/<outer> > outer.json` has the outer ledger and everything inside it, and `--below-state outer.json` reads it. A copy is good as long as nothing has settled after it.

Lamports that were sent below to a Solana address, where nobody opened an account, leave by the same command with that address's own `--signer-key`, and go to that address. Those sent to a key whose account nobody made there do not leave. Each payment is counted at the account, and at every ledger that it is in, so nobody takes what is somebody else's.

## What is proved, and what is not

| Statement | |
|---|---|
| If Solana took a proof of the network's batches, then those batches ran by the ledger's rules, and so did every batch of a ledger inside that they settle, at any depth, each between the roots that its account says | **Proved**: `SolanaSquaredClosingTree.tree_runs`, `root_settles_on_l1` |
| A ledger's account above moves by its own batches alone, by what each took in less what it paid. Nobody signs for it | **Proved**: `a_ledgers_leg_is_its_own` |
| A ledger pays out no more than it took in, and none has more than the one above it holds for it | **Proved**: `no_more_out_than_in`, `covered_stays`, `no_ledger_below_has_more` |
| What leaves for Solana is paid by every ledger on the way, and what is for an account above goes to it | **Proved**: `ups_are_paid`, `landing_is_paid` |
| Out of a frozen vault, no account at any depth is paid more than it has, whether by its key or through what is in it | **Proved**: `LedgersOut.nobody_below_has_more_than_theirs` |
| The program that takes the proof in compares all that the theorems take as compared | **Proved** of the program that Lean emits: `closingBook_run`, `Below`. **Tested** on real proofs with every word changed, and in a network of processes with a ledger in a ledger, `multi_node_e2e ledgers::` |

The theorems take the soundness of the proof system as a premise, as the rest of the ledger's do, that the hash is not broken, and one thing more: that a proof stays sound when the hash that its check draws from is computed inside another proof. Nobody has proved that of any hash.

The public Devnet network runs an older vault, which does not take ledgers inside it.
