# Ledgers inside ledgers

A network whose vault checks proofs can hold ledgers of its own, and each of those can hold more. What a ledger inside another did is proved, and that proof goes into the proof of the ledger above it, up to the one proof that Solana checks. Nobody vouches for a ledger: not the network's operator, not its committee, not whoever runs it.

You can run one with a key and a laptop. The people who use it keep their keys.

## What a ledger inside is

It is an account of the ledger above it. The account's state is the inner ledger's root, and its lamports are what the outer ledger holds for it. A batch of the inner ledger is one payment of the outer one.

* **Lamports go in** from an account above, whose holder signs a transaction that names the address below and the amount.
* **Lamports come out** to an account above, or to a Solana address. In the second case each ledger on the way passes them on in its own batch, and the vault pays them.
* **Each batch has a proof** of its own, which whoever runs the ledger makes. A prover of the network checks it inside the proof of the network's batch, and Solana checks that one. It hears of no ledger, and its check costs the same for none and for many. A ledger inside a ledger goes into the outer one's proof in the same way, by the same program at every depth.
* **Its accounts are under one-time keys**, which the ledger's own program reads. So a proof of a batch leaves nothing for anybody else to check.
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

A payment needs both holders, as everywhere in Solana²:

```sh
solana-squared ledger pay    $N --in <account> --key you.key --payee <account> --lamports 50000000 > payment.json
solana-squared ledger accept $L --key them.key --payment payment.json
```

`pay` sends nothing: it prints the payment, for whoever is paid to sign as well and hand in.

**What you sign.** A deposit, or a withdrawal to an account above, is part of one transaction above with the whole inner batch in its digest. Whoever runs the ledger makes and proves the batch first and then shows you what it is of. The program checks that it takes what you asked and no more, and signs. If the network has moved on by then, it asks again.

`solana-squared ledger show $N --in <account>` prints what a node of the network has of the ledger. Ask a node and not whoever runs it.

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

The command asks a node for the ledgers' states. **Keep a copy**, for the day when no node answers: `curl https://<a node>/ledger/<outer> > outer.json` has the outer ledger and everything inside it, and `--below-state outer.json` reads it. A copy is good as long as nothing has settled after it.

Lamports that were sent below to a Solana address, where nobody opened an account, leave by the same command without a key and go to that address. Each payment is counted at the account, and at every ledger that it is in, so nobody takes what is somebody else's.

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
