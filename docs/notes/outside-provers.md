# Provers outside a SolanaSquared network

A network's own provers are peers: they are in its cluster, and have the peers' token. A prover outside has an Ed25519 key and the
sequencer's address. It opens every connection itself, keeps nothing, and may be stopped at any moment, so a rented GPU behind a NAT will do.

## What a prover can and cannot do

| | |
|---|---|
| Ask | `GET /v1/prover/lease?wait_ms=N`, held up to 25 s until there is a job |
| Answer | `POST /v1/prover/submit` with the proof |
| Who | each request is signed for the vault, method, target, time and body; the sequencer reads no body of a stranger's |
| A lease | 30 s, or twenty rounds where that is longer. Asking again returns the same job and does not lengthen it |
| Gone or wrong | the job goes to the next that asks; that prover is passed over for that batch for as long as a lease |
| Late | a good proof is taken whenever it comes, if the batch has none yet |

The sequencer checks every proof before it keeps it. A batch's proof is checked as a committee member checks it. A proof for L1 is run through the
vault program's own check on the sequencer's machine (`l1_proof.rs`), against the batch's header, deposits and exits: before this, a wrong one was kept and
paid for on L1 again and again. A prover can waste its own lease and nothing more. It does see the batch before it is published.

## Setting one up

On the prover: `solana-squared prove --sequencer https://… --vault <address> --key-file prover.key --gpu`. It makes the key if there is none, and
prints the public key. A network with many producers has a `--sequencer` for each, asked in turn: the maker of a batch gives out its job. In the
configuration of each:

    auth_token = "…"            # required with prover_keys: without it everybody is a peer
    prover_keys = ["<public key>", …]

The HTTP server has no TLS. Between machines, put a TLS proxy or an SSH tunnel in front of it, and publish only `/v1/prover/`.

`scripts/gpu-prover bundle out.tar.gz` packs the program and the rooms' verifiers for x86-64 Linux with glibc 2.35 or later. Unpacked on the machine,
`gpu-prover/gpu-prover start` finds the Vulkan driver, times a full batch with `prove-bench`, and proves for `$SEQUENCER` and `$VAULT`.
The GPU has to offer compute subgroups of 32.

`prove-bench` on a Radeon RX 6750 XT against 24 threads of the same busy machine (load 30, 2026-12-23), with the check of each proof, first run left out:

| Room | For | GPU | CPU |
|---|---|---|---|
| `small` | the committee | 0.8 s | 1.6 s |
| `small` | L1 | 0.8 s | 1.2 s |
| `large` | the committee | 1.5 s | 5.8 s |
| `large` | L1 | 1.4 s | 7.1 s |

No NVIDIA card has run it yet.

## Colab

`scripts/gpu-prover colab-bench out.tar.gz L4` times a batch on one VM of the account that `colab` is logged in to, and stops the VM however it ends.
It uses one account on purpose. Colab's FAQ, which its terms make binding, disallows on every managed runtime, paid ones too, "using multiple accounts
to work around access or resource usage restrictions", "connecting to remote proxies" and "mining cryptocurrency"; without a positive compute-unit
balance also SSH and "running distributed computing workers" (read 2026-12-23). A fleet belongs on machines rented for it: the bundle runs the same there.

`colab --config` separates sessions, not logins: the CLI keeps one OAuth token per OS user, in the keyring.
