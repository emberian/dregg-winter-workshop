# Ledgers inside ledgers

A network whose vault checks proofs can hold ledgers of its own, and each of those can hold more. A ledger inside another settles by its own proof, which Solana checks. Nobody vouches for it: not the network's operator, not its committee, not whoever runs the ledger.

You can run one with a key and a laptop. The people who use it keep their keys.

## What a ledger inside is

It is an account of the ledger above it. The account's state is the inner ledger's root, and its lamports are what the outer ledger holds for it. A batch of the inner ledger is one payment of the outer one.

* **Lamports go in** from an account above, whose holder signs a transaction that names the address below and the amount.
* **Lamports come out** to an account above, or to a Solana address. In the second case each ledger on the way passes them on in its own batch, and the vault pays them.
* **Each batch has a proof** of its own, made for Solana. The network's batch says which roots it goes between, and Solana takes the network's batch only with a finished check of that proof. What the inner batch leaves open, signatures or batches of ledgers inside it, Solana establishes in the same way. So a ledger three deep needs no program that a ledger one deep does not.
* **Every node of the network has its state.** The batch carries what was done, and each node does it again.

Whoever runs a ledger can leave out what somebody hands in. They cannot move anybody's lamports, and they cannot stop the ledger: when they are gone, anybody makes the next batch from the state that a node gives.

## Run one

You need the program (`cargo build --release --locked -p solana-squared-node`, with the artifacts that [a local network](localnet.md) lists), the network's `network.toml`, and an Ed25519 key such as `solana-keygen new` makes.

```sh
N="--network network.toml --node https://<a node of the network>"

# Your account in the network. It pays the fees: deposit to the address that this prints.
solana-squared ledger open $N --key me.json

# The ledger. This prints its account, which is its name from now on.
solana-squared ledger new $N --key me.json

# Run it. --every is how many seconds an act waits for others.
solana-squared ledger serve $N --in <account> --key me.json --bind-addr 0.0.0.0:8890 --dir ./my-ledger --every 10
```

`ledger new --number 1` makes a second one. Your key signs for the fees and for nothing else: a ledger is under its code and not under a key.

A proof takes some eight seconds on eight threads, and a graphics card is faster (`--gpu`, in a build with the `vulkan` feature). The network asks 1,200,000 lamports for each proof in a batch, because Solana checks each in some 130 transactions. The fee does not depend on how many acts the batch has, so wait for more of them with a longer `--every`. One batch has room for 20 transactions with 31 signatures, 8 deposits and 2 new accounts.

Put TLS in front of the port if people reach it over the internet. What they send is signed, and nobody can change it, but it is not secret.

## Use one

```sh
L="--network network.toml --node https://<a node> --in <account> --to https://<whoever runs it>"

solana-squared ledger deposit  $L --key you.json --lamports 400000000   # from your account in the ledger above
solana-squared ledger open     $L --key you.json                        # your account there, with what you sent
solana-squared ledger withdraw $L --key you.json --lamports 1000000000  # back to your account above, less the fee
solana-squared ledger withdraw $L --key you.json --lamports 5000000 --solana <address>
```

A key has the same address in every ledger, and what it signs is good in one of them.

A payment needs both holders, as everywhere in Solana²:

```sh
solana-squared ledger pay    $N --in <account> --key you.json --payee <account> --lamports 50000000 > payment.json
solana-squared ledger accept $L --key them.json --payment payment.json
```

`pay` sends nothing: it prints the payment, for whoever is paid to sign as well and hand in.

**What you sign.** A deposit, or a withdrawal to an account above, is part of one transaction above with the whole inner batch in its digest. Whoever runs the ledger makes and proves the batch first and then shows you what it is of. The program checks that it takes what you asked and no more, and signs. If the network has moved on by then, it asks again.

`solana-squared ledger show $N --in <account>` prints what a node of the network has of the ledger. Ask a node and not whoever runs it.

## A ledger inside that one

The same commands, with the path to the new ledger and the address of whoever runs the one above:

```sh
solana-squared ledger new   $N --in <outer> --to https://<outer's operator> --key me.json      # prints <outer>/<inner>
solana-squared ledger serve $N --in <outer>/<inner> --above https://<outer's operator> --key me.json --dir ./inner
```

The inner ledger's batches go to the outer one's operator, who puts them in the next batch and pays the network for both proofs. An inner operator needs no account in the network. One batch of the network has at most eight such proofs in one payment. Ledgers go three deep and no deeper, because that is how far down Solana can look in one transaction when it pays out a frozen vault.

## When whoever runs it is gone

Run `ledger serve` for the same account with any key that has lamports in the network. It takes the state from a node and goes on from there. What people had handed in and no batch had taken, they hand in again.

## When the network is gone

Solana's vault can be frozen once nothing has settled for its lease and wind time, 18.6 days on the public network, and pays everybody out after that ([Architecture and trust](architecture.md)). What you have in a ledger, at any depth, leaves by your own signature. No operator is asked for anything:

```sh
solana-squared escape --manifest network.toml --payer-key fees.json --address <your account> \
  --below <outer>/<inner> --signer-key you.json --to <a Solana address>
```

The command asks a node for the ledgers' states. **Keep a copy**, for the day when no node answers: `curl https://<a node>/ledger/<outer> > outer.json` has the outer ledger and everything inside it, and `--below-state outer.json` reads it. A copy is good as long as nothing has settled after it.

Lamports that were sent below to a Solana address, where nobody opened an account, leave by the same command without a key and go to that address. Each payment is counted at the account, and at every ledger that it is in, so nobody takes what is somebody else's.

## What is proved, and what is not

| Statement | |
|---|---|
| If Solana took a batch of the network, then at every ledger inside it, at any depth, the ledger's rules take its last root to the one it is settled at | **Proved**: `ChildSettles.every_ledger_runs` |
| A ledger's account above moves by its own batches alone, one after another | **Proved**: `child_goes_by_its_batches` |
| A ledger pays out no more than it took in, and none has more than the one above it holds for it | **Proved**: `no_more_out_than_in`, `covered_stays`, `no_ledger_below_has_more` |
| What leaves for Solana is paid by every ledger on the way, and what is for an account above goes to it | **Proved**: `ups_are_paid`, `landing_is_paid` |
| Out of a frozen vault, no account at any depth is paid more than it has, whether by its key or through what is in it | **Proved**: `LedgersOut.nobody_below_has_more_than_theirs` |
| The vault program compares what the theorems take as compared | **Tested**: `claim_run::child`, and a network of processes with a ledger in a ledger, `multi_node_e2e ledgers::` |

The theorems take the soundness of the proof system as a premise, as the rest of the ledger's do, and that the hash is not broken. The vault program that checks this is the Rust one. The one that Lean emits does not have this instruction.

The public Devnet network runs an older vault, which does not take ledgers inside it.
