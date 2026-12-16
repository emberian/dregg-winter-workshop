# Buy confidential Bonsai tokens on Solana Devnet

Choose **1–64 paid tokens**. Your computer runs Ternary Bonsai 2B on
your prompt and picks the first token locally. For each following token,
the [worker](confidential-operator.md) performs 96 encrypted matrix
projections. The buyer checks signed answers in groups of 24. Each
verified group earns one Devnet lamport. The buyer saves the verified
text before authorizing the fourth group of each token.

**Running `buy` signs one public deposit per lease of up to four paid
tokens.** The service costs four lamports per paid token. Transaction
fees on each deposit and any initial vault rent are extra. The payer
address and deposits are public. The gateway and worker see payment
details, encrypted inputs, sizes and timing. Keep the prompt, local
verification data and wallet files on a computer you trust. Read the
result in a private terminal.

## Install on your computer

Use a Unix machine with Git, curl, a C compiler and linker, rustup and
Python 3.11+ with venv and pip. The workspace pins Rust 1.99.1. The CPU
buyer works without a graphics card or operator account. Keep the same
terminal open and run the following from a new checkout.

```sh
git clone https://github.com/emberian/dregg-winter-workshop.git
cd dregg-winter-workshop
cargo build --locked -j2 -p dreggference-node \
  --bin inference-tab --bin payword-settlement --example confidential_buyer

umask 077
export JOB="$HOME/.dregg-bonsai"
export PRIVATE_SKETCH_DIR="$JOB/sketches"
mkdir -p -m 700 "$PRIVATE_SKETCH_DIR"
python3 -m venv "$JOB/venv"
"$JOB/venv/bin/python" -m pip install 'websockets>=15'
export PATH="$JOB/venv/bin:$PWD/target/debug:$PWD/target/debug/examples:$PATH"
export DREGG_BONSAI_2B_GGUF="$JOB/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
curl -fL --proto '=https' --proto-redir '=https' \
  -o "$DREGG_BONSAI_2B_GGUF" \
  'https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf/resolve/a6032a5089ac27e96be3a80c7b42d1ad0bd89887/Ternary-Bonsai-2-2B-PTQ1_0.gguf'
```

The buyer checks the 429,183,456-byte GGUF against SHA-256
`36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa`.
Keep the checkout's [worker and pool pins](../../dreggference/web/src/flows/service-pins.json)
with the [launcher](../../scripts/buy-confidential).

## Prepare privately

Save a UTF-8 prompt in `$JOB/prompt.txt` using a local editor. Whitespace
counts. The limit is 16 KiB and 1–256 tokens. Text uses longest matches
from the model vocabulary. For an exact tokenization, save a JSON array of
token IDs instead and add `--ids` to every command that takes a prompt.
For example, the IDs for “The capital of France is” are `[760,6511,314,9338,369]`.

```sh
scripts/buy-confidential prepare "$JOB/prompt.txt"
```

This checks the model and prompt offline and builds private verification
data. The first run can take several minutes. Reuse the sketches only on
your own trusted machine. If a failed check retires a sketch, set
`PRIVATE_SKETCH_DIR` to a new private directory and run `prepare` again.

## Fund and read the result

Use a funded **Devnet-only** Solana keypair, a local JSON file with mode
0600. Set `DEVNET_PAYER` to its actual path. Give the
[Devnet faucet](https://faucet.solana.com/) only your public address.
The launcher checks a fresh [offer](https://fi-demo.dregg.pro/v1/inference/offer)
against the installed pins before each deposit. The worker can become
busy before admission. Use a new purchase directory for each new order.

For two paid tokens and one local token, set an eight-lamport service cap.

```sh
export DEVNET_PAYER="$HOME/.config/solana/devnet.json"
scripts/buy-confidential buy "$JOB/prompt.txt" "$JOB/purchase" \
  --devnet-payer "$DEVNET_PAYER" --tokens 2 --max-lamports 8 \
  --worker-owner 1ee8420d7fa211d27f34b1403ae5e3e355976299f26b0b9b06393089eab69191
```

Set `--max-lamports` to four times `--tokens`. Five paid tokens use a cap
of 20 and two deposits of 16 and 4. The buyer waits up to ten minutes
for the next offer after an acknowledged lease. It keeps its private
model state across leases and uses fresh encryption for each token.
Only the current lease is funded. Keep the process running throughout.

Each JSON line shows the continuation so far. For the example prompt,
two paid tokens gave `[11751,13,198]` and `" Paris.\n"`. The last line reports
whether all requested tokens verified. Acknowledgment and settlement
are separate. To replay the saved text offline, keep the prompt and all
`outbox/step-*` directories and run

```sh
scripts/buy-confidential verify "$JOB/prompt.txt" "$JOB/purchase"
```

## If the connection drops

**Keep the directory and avoid another deposit.** Run `verify` on the
original directory to recover all completed tokens. A partial result
has `"complete":false`. Losing an acknowledgment can still leave an
earned payment. Each lease has its own wallet. Check the first under
`$JOB/purchase`, then any later ones under `$JOB/purchase/lease-2`,
`$JOB/purchase/lease-3` and so on. Substitute that lease directory in
the commands below.

```sh
scripts/buy-confidential status "$JOB/purchase"
```

* **Live.** If the worker never admitted this lease, there is no outbox
  and at least 8,000 of the original 12,000 slots remain, use
  `scripts/buy-confidential use-funded "$JOB/prompt.txt" "$JOB/purchase" --tokens 2`.
  Supply the exact paid count for this lease (1–4). This starts one
  session on the existing deposit. An admitted lease cannot restart.
  Reusing a later unused deposit starts from the supplied prompt and
  cannot restore a lost model session.
* **Uncertain.** If competing appends made the saved opening stale, run
  `inference-tab refresh "$JOB/purchase"` and check status again.
  An RPC failure or `spent_unknown` leaves the payout unclear.
  Retain the deposit signature and all records.
* **Expired and unspent.** Run `scripts/buy-confidential refund "$JOB/purchase"`.
  This prepares `$JOB/purchase/settlement.json`. A
  [separate fee sponsor](solana-payword-rpc.md#driver) must submit it.
  Sponsorship may cost more than the reserved amount. A worker claim can
  still win the race.
* **Partial or refunded.** After a confirmed close, run
  `inference-tab proceeds "$JOB/purchase"` to recover a positive private
  Pool5 note in `proceeds.json`. A fully paid lease has no buyer remainder.

Keep the [wallet and settlement backups](inference-sponsor.md) until
settlement is confirmed and you have recovered any private funds.
Destroying `owner.prf` can strand them. When you no longer need offline
replay you may discard your prompt and result records. Private sketches
can be discarded between purchases and regenerated before the next one.
