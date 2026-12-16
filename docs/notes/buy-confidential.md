# Buy one confidential Bonsai token on Solana Devnet

Your computer runs Ternary Bonsai 2B on your prompt and selects the first token.
The [worker](confidential-operator.md) helps compute the **second** token.
Your buyer checks 96 encrypted matrix projections in four groups. Each completed
group earns one Devnet lamport. Your buyer replays the continuation locally
and saves it before authorizing the last group.

**Running `buy` signs a public deposit of four Devnet lamports.** Transaction
fees and any initial vault rent are extra. The payer address and deposit are
public. The gateway and worker see payment details, encrypted inputs, sizes
and timing. Keep the prompt, local verification data and wallet files on a
computer you trust. Use a private terminal to read the result.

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
0600. Set `DEVNET_PAYER` to its actual path. For test SOL, give the
[Devnet faucet](https://faucet.solana.com/) only your public address.
The launcher fetches a fresh [offer](https://fi-demo.dregg.pro/v1/inference/offer)
and checks it against the installed pins. Availability can change before
the worker admits you. Use a new purchase directory for each new order.

```sh
export DEVNET_PAYER="$HOME/.config/solana/devnet.json"
scripts/buy-confidential buy "$JOB/prompt.txt" "$JOB/purchase" \
  --devnet-payer "$DEVNET_PAYER" --max-lamports 4 \
  --worker-owner 1ee8420d7fa211d27f34b1403ae5e3e355976299f26b0b9b06393089eab69191
```

On success you see four acknowledgments and a verified JSON result such
as `{"tokens":[11751,13],"text":" Paris."}`. The worker settles separately.
To replay the saved answer offline, keep the same prompt and the original
`outbox/result.bin` and `outbox/result.pin` together under the purchase directory.

```sh
scripts/buy-confidential verify "$JOB/prompt.txt" "$JOB/purchase"
```

## If the connection drops

**Keep the directory and avoid another deposit.** A lost acknowledgment
can leave an earned payment. Run `verify` if a result was saved. Check the
reservation against Devnet with the original directory.

```sh
scripts/buy-confidential status "$JOB/purchase"
```

* If the reservation is live and the worker never admitted you, retry
  promptly with `scripts/buy-confidential use-funded "$JOB/prompt.txt" "$JOB/purchase"`.
  It reuses the original deposit. The worker requires at least 8,000 slots
  remaining on the initial 12,000-slot lease. An admitted session cannot
  restart. An existing outbox also blocks another attempt.
* An unavailable RPC or a failed status check leaves the outcome uncertain.
  Retain the deposit signature if present and check again. Previously earned
  groups can still settle after disconnect.
* At expiry, if the channel remains unspent, run
  `scripts/buy-confidential refund "$JOB/purchase"`. This prepares
  `$JOB/purchase/settlement.json`. A [separate fee sponsor](solana-payword-rpc.md#driver)
  must submit it. Sponsorship may cost more than the reserved amount.
  A worker claim can win the race. A successful refund creates a private
  pool note for this purchase wallet.

Keep the wallet and purchase files protected until settlement is confirmed
and you have recovered any private funds. Destroying `owner.prf` can strand
them. When you no longer need offline replay you may discard your prompt
and result records. You can discard the private sketches between purchases
and regenerate them before the next one.
