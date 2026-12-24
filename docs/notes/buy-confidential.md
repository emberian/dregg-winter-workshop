# Buy confidential Bonsai tokens on Solana Devnet or Ethereum Sepolia

**Retired, 2026-12-22.** The markets and the site that this describes are wound down ([record](fi-operations.md)); links to `fi-demo.dregg.pro` answer `410 Gone`.

For a private local purchase with automatic worker recovery, see [buy-local](compute-automatic.md). It accepts local text or exact token IDs and uses fixture funds.

Choose **1–64 paid tokens**. Your computer runs Ternary Bonsai 2B on
your prompt and picks the first token locally. For each following token,
the [worker](confidential-operator.md) performs 96 encrypted matrix
projections. The buyer checks signed answers in groups of 24. Each
verified group releases a voucher. The buyer saves the verified
text before authorizing the fourth group of each token.

**You approve a public deposit for each lease of up to four paid tokens.**
Network fees are extra. A partial token can cost one to three groups.
Check which network holds the funds before approving.

| Settlement | Per group | Per paid token | What you need |
| --- | ---: | ---: | --- |
| [Solana Devnet](https://fi-demo.dregg.pro/#buy) | 1 lamport | 4 lamports | Devnet SOL for the deposit, fees and any initial rent |
| [Ethereum Sepolia](https://fi-demo.dregg.pro/#buy/ethereum) | 0.000001 ETH | 0.000004 ETH | Sepolia ETH for the deposit and gas, in a wallet that can receive direct ETH refunds |

The payer
address and deposits are public. The gateway and worker see payment
details, encrypted inputs, sizes and timing. Keep the prompt, local
verification data and wallet files on a computer you trust.

## Buy in the browser

Open [Compute](https://fi-demo.dregg.pro/#buy) directly in a browser
with WebAssembly, shared memory and WebAuthn PRF support. A recent
desktop Chrome and a platform passkey are a good starting point.

1. Choose the paid token count. Select **Load model · 429 MB** to check
   the browser cache and download [Bonsai by Prism ML](https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf)
   if missing. The browser checks the SHA-256 before use and saves a
   verified copy when supported. **Cancel** stops the transfer.
   **Delete cached model** removes that copy and leaves your local
   orders alone. The browser may evict the file between visits. If you
   already have the GGUF, use the file picker to skip the download
   and cache. See the [license](https://fi-demo.dregg.pro/models/LICENSE)
   and [notices](https://fi-demo.dregg.pro/models/NOTICE.txt).
2. Enter a prompt of 1–256 tokens, up to 16 KiB of UTF-8. Choose
   **Prepare locally**. Initial verification data can take several
   minutes to build. Preparation costs nothing. CPU is the default.
   If you enable WebGPU, your graphics hardware processes private
   verification data. In two separate Chrome runs on an Apple M2 Max,
   first preparation took about 84 seconds with WebGPU and 9½ minutes
   with CPU. Both runs included the file hash check and WebAssembly startup.
   Times vary with hardware and load. An unavailable adapter falls back to CPU.
   After a GPU error, turn off WebGPU and prepare again.
3. Create or unlock a passkey to encrypt the orders in this browser.
   Connect the payer separately.
   * **Solana** supports Wallet Standard signing or a temporary address.
     If using the latter, fund it with test SOL and check the balance.
     **Reloading or closing the tab loses access to any balance left at
     the temporary address.** Allow up to 5,000 lamports per deposit
     in fees plus a rent reserve.
   * **Ethereum** uses an injected browser wallet on Sepolia. The escrow
     charges the public account directly. No vault deposit is needed.
     Use an RPC with safe or finalized block support. For **one paid
     token**, the current worker can start once it independently verifies
     the exact opening in a canonical block. Payment is provisional and the
     operator bears the risk of a reorganization. For **two or more paid
     tokens**, each deposit waits for safe or finalized confirmation.
     This can take 6–16 minutes or longer. The order shows both heights.
4. Review the cap, select **Fund and run** and keep the tab open.
   An offer does not reserve the worker. After a long wait, the buyer
   checks availability again before sharing the admission secret.
   Changing views keeps the active computation in this tab.

**Local orders** shows verified output, authorized groups and worker
acknowledgments. After an interruption, unlock with the same passkey in
the same browser profile. Choose the original order and **Check deposit**
on each lease before considering another purchase. A spent marker shows
that the lease closed. A matching settlement also shows what the worker
collected and what returned to the buyer. Unconfirmed deposits may still
land. A stopped order cannot resume generation.
On Solana the browser can check expired deposits but cannot submit
refunds. The terminal procedure below needs the original native buyer
directory and does not import browser orders. On Sepolia, check the
deposit and select **Refund** to return any unused funds after collection
or expiry. This needs gas. See [recovery using just a public deposit
receipt](eth-inference-lease.md#recover-from-the-deposit-receipt).

Open a deposit in Activity, a signed projection in Image or a settlement
in Explorer. **Lock buyer** clears the prompt, private sketches and
visible order data for that buyer. Wallet and buyer locks are separate.
Solana Activity looks for the deposit in the latest 1,000 finalized pool
signatures. Sepolia Activity lists the newest 100 direct calls
within the last 4,000 blocks. A recent payment may still be finalizing. Downloading
public receipts can link deposits and worker activity. Settlement references
link a payer to a close. Both exports omit the prompt, output text, token
IDs, secret payment material and private verification data.
In Image, **Check signatures and saved hash** checks the two Ed448
signatures, worker key pins and the exact bytes loaded from the local
order. The buyer checks the ML-DSA signature during the purchase.
Clearing site storage removes local orders even if you keep the passkey.

## Install the Solana terminal buyer

Use a Unix machine with Git, curl, a C compiler and linker, and rustup. The workspace pins Rust 1.99.1. The CPU
buyer works without a graphics card or operator account. Keep the same
terminal open and run the following from a new checkout.

```sh
git clone https://github.com/emberian/dregg-winter-workshop.git
cd dregg-winter-workshop
cargo build --locked -j2 -p dreggference-node \
  --bin buy-confidential --bin inference-tab --bin payword-settlement \
  --example confidential_buyer

umask 077
export JOB="$HOME/.dregg-bonsai"
export PRIVATE_SKETCH_DIR="$JOB/sketches"
mkdir -p -m 700 "$PRIVATE_SKETCH_DIR"
export PATH="$PWD/target/debug:$PWD/target/debug/examples:$PATH"
export DREGG_BONSAI_2B_GGUF="$JOB/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
curl -fL --proto '=https' --proto-redir '=https' \
  -o "$DREGG_BONSAI_2B_GGUF" \
  'https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf/resolve/a6032a5089ac27e96be3a80c7b42d1ad0bd89887/Ternary-Bonsai-2-2B-PTQ1_0.gguf'
```

The buyer checks the 429,183,456-byte GGUF against SHA-256
`36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa`.
The [buyer](../../dreggference/crates/dreggference-node/src/bin/buy-confidential.rs)
compiles in the checkout's [service terms](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/flows/service-pins.json)
(pool, model and price) and its [network description](../../dreggference/web/ops/network/devnet.json)
(the registry program, cluster, RPC and serving root). No operator is pinned.

## Prepare privately

Save a UTF-8 prompt in `$JOB/prompt.txt` using a local editor. Whitespace
counts. The limit is 16 KiB and 1–256 tokens. Text uses longest matches
from the model vocabulary. For an exact tokenization, save a JSON array of
token IDs instead and add `--ids` to every command that takes a prompt.
For example, the IDs for “The capital of France is” are `[760,6511,314,9338,369]`.

```sh
buy-confidential prepare "$JOB/prompt.txt"
```

This checks the model and prompt offline and builds private verification
data. The first run can take several minutes. Reuse the sketches only on
your own trusted machine. If a failed check retires a sketch, set
`PRIVATE_SKETCH_DIR` to a new private directory and run `prepare` again.

## Fund and read the result

Use a funded **Devnet-only** Solana keypair, a local JSON file with mode
0600. Set `DEVNET_PAYER` to its actual path. Give the
[Devnet faucet](https://faucet.solana.com/) only your public address.
The buyer reads a fresh [offer](https://fi-demo.dregg.pro/v1/inference/offer)
before each deposit and accepts it only if the operator's registered key
signed it, the Devnet registry lists that operator with an active bond, the
model and the endpoint it names, and its terms are the installed ones. It
pays the owner root and dials the endpoint the offer names. The worker can become
busy before admission. Use a new purchase directory for each new order.

For two paid tokens and one local token, set an eight-lamport service cap.

```sh
export DEVNET_PAYER="$HOME/.config/solana/devnet.json"
buy-confidential buy "$JOB/prompt.txt" "$JOB/purchase" \
  --devnet-payer "$DEVNET_PAYER" --tokens 2 --max-lamports 8
```

Add `--worker-owner HEX` to accept only the payee the Compute page showed
for the offer it checked. Set `--max-lamports` to four times `--tokens`. Five paid tokens use a cap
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
buy-confidential verify "$JOB/prompt.txt" "$JOB/purchase"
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
buy-confidential status "$JOB/purchase"
```

* **Live.** If the worker never admitted this lease, there is no outbox
  and at least 8,000 of the original 12,000 slots remain, use
  `buy-confidential use-funded "$JOB/prompt.txt" "$JOB/purchase" --tokens 2`.
  Supply the exact paid count for this lease (1–4). This starts one
  session on the existing deposit. An admitted lease cannot restart.
  Reusing a later unused deposit starts from the supplied prompt and
  cannot restore a lost model session.
* **Uncertain.** If competing appends made the saved opening stale, run
  `inference-tab refresh "$JOB/purchase"` and check status again.
  An RPC failure or `spent_unknown` leaves the payout unclear.
  Retain the deposit signature and all records.
* **Expired and unspent.** Run `buy-confidential refund "$JOB/purchase"`.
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
