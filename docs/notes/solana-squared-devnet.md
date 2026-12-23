# SolanaSquared on Solana Devnet

A network whose vault takes no batch without a proof that L1 checks. What it is and where is in
`dreggference/web/ops/network/devnet.json` under `solana_squared`, and nothing in that file is secret.

| | |
|---|---|
| Vault program | `Aoii4d3uEpiii7ghKw9ZRb7gvDn2KgdTWicFczRFH2T4`, upgradeable by `B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY` |
| Vault | `5Ya1rLbFJXmAXgTDY5Hkoad1K6MdeZH9ueUECsGwFhav` |
| What a batch needs | A quorum of 3 of 4 members, and a proof in the room `open` under the sealed key `7DhbpTbsFKMg4HF6z1osDA2r5hHMnWkwZku3fsSL5BCB` |
| Lease, unbonding | 216,000 slots each, about a day |
| May be frozen | By anybody, for good, 6,480,000 slots after the lease, about a month without a batch |

**Why the room `open`.** A vault names one key, and its queue is taken in order. `small` has no room for a deposit to a new address or for a new
account, so the first of either would have been the last thing the vault saw. `open` takes every kind of entry. The
sequencer stops a batch where its proof is full.

**Keys.** A vault that checks proofs takes accounts of one-time keys, whose signatures the proof checks. An Ed25519 signature is a claim beside the
proof, and the network refuses it there.

## Make one

The provider's key is in a file that only its owner reads. `HELIUS_API_KEY_FILE` names it (`~/.helius-key` if it is not set). It goes to
`*.helius-rpc.com` over https and nowhere else, and is in no error. `SOLANA_SQUARED_L1_RPC_URL` is the RPC of this machine's own nodes. The manifest
has another, for everybody: wallets read it. A manifest with a query in its `l1_rpc_url` is refused.

```sh
export SOLANA_SQUARED_L1_RPC_URL=https://devnet.helius-rpc.com HELIUS_API_KEY_FILE=~/.helius-key
(cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)
cargo build --release --locked -p solana-squared-node
scripts/emit-all panzk/solana-squared-l1     # the verifiers that the keys are made of

# 1. The program. The deploy key pays about 2.7 SOL of rent, and 2.7 more until the deploy is over.
solana -ud -k <deployer.json> program deploy --program-id <program.json> --upgrade-authority <deployer.json> \
  --with-compute-unit-price 1000 --max-sign-attempts 20 target/deploy/solana_squared_sbf.so

# 2. The network's keys and its manifest. Back up <dir>/keys: nothing makes them again.
solana-squared keygen --out-dir <dir> --l1-rpc-url https://api.devnet.solana.com --program-id <program> \
  --execution l1-proof --no-pool --provers 1 --lease-slots 216000 --unbond-slots 216000 --wind-slots 6480000 --max-seqs 512

# 3. The token, the sealed key, the vault and the bond. It looks before each step, so after an error run it again.
solana-squared bootstrap --dir <dir> --funder-key <deployer.json>

# 4. The nodes: on this machine, or on several with `deploy-systemd` from <dir>/cluster.toml.
solana-squared localnet up --dir <dir> --on-cluster
solana-squared localnet status --dir <dir>

# 5. What a user does, each step checked against the committee's certificates and L1.
solana-squared journey --dir <dir> --payer-key <dir>/keys/payer.key
```

`bootstrap` does not run on mainnet: the token it makes is one for tests.

A checkout is where the binary looks for the room's verifier. Elsewhere `SSQ_L1_DIR` names the directory
(`panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1`).

## Look after it

* **Restart**: `localnet down`, then `up --on-cluster`. Nodes go on from their logs, and a settlement goes on from what L1 has of it.
* **Upgrade the program**: step 1 again with the same program key. A vault's sealed key stays good while the check's layout does. If a change moves the
  vault's own layout, make a new vault.
* **Money**: `payer.key` settles. It lends L1 the account of the check, and has it back with each batch. `bootstrap` tops it up.
* **An idle network** makes an empty batch every half lease, so that no lease lapses: two a day. The committee has keys for 512 batches.
* **One RPC for all of it**: each node looks at L1 every two seconds, eight nodes at four calls a second. While a batch settles there are two to three more.

## What it costs

Measured on Devnet on 2026-12-23, at 2,575 lamports a byte of rent.

| | |
|---|---|
| The program, 1,028,856 bytes | 2.65 SOL of rent |
| The sealed key (124,600 bytes) and its circuits (64,320), once for a payer | 0.49 SOL of rent |
| A batch, whatever is in it | 116 transactions, 78.2 million units, 595,000 lamports of fees, 2 minutes 13 seconds |
| A deposit; an exit claimed | 10,919 units; 3,998 |

A batch takes that long because its transactions go one after another, each when the one before is confirmed. An action has its receipt, and its batch
the committee's certificate, in two to five seconds.

The first run: two accounts opened, 20,000,000 lamports paid in, 5,000,000 paid on, 3,000,000 taken out and paid on L1. Five batches in 680 seconds,
621 transactions of the payer, none of which failed. Then the vault had 17,000,000 lamports more than before. The transactions are in the manifest
(`first_batches`).

## What a real cluster showed that LiteSVM did not

| What | Now |
|---|---|
| The lease was 100 slots, 40 seconds, whatever the vault. A batch settled by its proof takes minutes, so every one would have lapsed | `--lease-slots` |
| One thread watched L1 and settled. While a batch settled the sequencer saw no deposit and no slot | Two threads |
| A settlement still going on was asked for again every six seconds, and each of those ran after it | It is asked for once more after the next look, if it is still wanted |
| A dropped transaction was waited for 90 seconds and never sent again | It is sent again every two seconds until its blockhash is too old |
| Each node asked for the least balance ten times a second, and as often for the vault | The first is remembered for ten minutes; a remote L1 is asked every two seconds |
| A transport error has the whole URL in it, with a provider's key | The key is no part of the URL that is kept, and of no error |
| A batch could have more in it than its proof has room for. It would never have settled, nor any after it | The batch is closed there |
| `keygen` could not make a vault that checks proofs, and only LiteSVM could be given a token and an open vault | `--execution l1-proof`, `bootstrap` |

Transactions of the v1 format, up to 4,096 bytes, are taken by Devnet and by `solana-test-validator` 4.5.0.
