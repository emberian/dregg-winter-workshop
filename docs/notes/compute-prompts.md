# A private prompt, a replacement worker and an offline check

16 December 2026 · private hbox · Ternary-Bonsai-2-2B-PTQ1_0.gguf
· Vulkan RX 6750 XT with CPU scan · R1 Everyday80 · local D12 Pool5

## Buy and verify

[Configure the native binaries](compute-automatic.md#configure-once).
Keep the original prompt and the digest returned by the purchase under
buyer control. A file supplied by a provider cannot authenticate itself.

```bash
set -eu
umask 077
printf 'Café ☕\n東京' >input.txt
scripts/buy-confidential buy-local order-1 --prompt input.txt >receipt.json
pin=$(python3 -c 'import json;print(json.load(open("receipt.json"))["result_sha256"])')
result=$(python3 -c 'import json;print(json.load(open("receipt.json"))["result"])')
scripts/buy-confidential verify-local "$result" --pin "$pin" --prompt input.txt
```

For exact tokenization replace `--prompt input.txt` in **both** commands
with `--ids ids.json` where the file contains an array such as `[760]`.
Text uses the model vocabulary's longest match over its byte alphabet
and must round-trip exactly. The input limit is 16 KiB and 1–256 tokens.
The node checks this before creating a lease. Each purchase selects one
token locally and buys the next one. Both are returned in order, including
special tokens. This is a fixed token count, with no automatic chat stop.
Use `bytes` for exact output. The `text` field is null if the bytes do
not form complete UTF-8.

To recover, repeat `scripts/buy-confidential buy-local order-1`. The
order has its own copy of the input token IDs. A different token
sequence is refused. A new order without a prompt uses the older sample.
The node entry point is `market-node buy-encrypted ORDER --prompt FILE`.

The offline verifier needs the original input, 144-byte result file,
independently retained SHA-256, pinned GGUF and confidential_buyer.
It recomputes both passes locally and checks the entire encoded answer.
It can run with no worker, wallet, sketch, order directory or ledger.
This verifies the answer against the model. It cannot establish who
ran the projections, whether computation was confidential or who got paid.

## What changed

A one-token prompt has exactly the same row count as the subsequent
decode. Row count alone used to route that prefill to the worker.
The [shared decoder](../../dreggference/crates/dreggference-node/src/market/private_decoder.rs)
now prefills with no worker attached. For local purchases the encrypted
pass and the exact control each receive a copy of the private model
state and transcript. A single continuation row enters the connected
backend. No payment, encryption session or authorization is cloned.
An independent process still recomputes both passes after collection.

The [private request](../../dreggference/crates/dreggference-node/src/market/private_prompt.rs)
stores DRGREQ01, 32 random bytes and the exact little-endian token IDs.
A domain-separated SHA-256 of this record binds each paid lease and
the signed [successor request](compute-tender.md). The original 34-byte
state format remains valid only for the sample. A custom lease appends
the 64 hexadecimal digest characters. A mismatched or missing request
cannot resume that lease. An earlier completed sample replayed unchanged.

The order contains **plaintext** token IDs, outputs, private proofs and
payment state. Its directory must be buyer-owned and private. The local
controller and its helpers are trusted. The compute subprocess receives
neither the prompt file setting nor its tag. This is process separation
on one machine with a shared account. It supplies no OS isolation against
hostile local operators. Timing and traffic can reveal metadata. Keep
the receipt private too. No browser, public service or live funds changed.

## Reproduction and results

```bash
for mode in one unicode text; do
  swarm-build taskset -c 4,5 scripts/check-prompt-order "test-$mode" "$mode"
done
python3 -c 'import json;print(json.dumps([760,6511,314,9338]*64))' >long.json
swarm-build taskset -c 4,5 /usr/bin/time -v scripts/buy-confidential buy-local long-order --ids long.json
```

The [check](../../scripts/check-prompt-order) uses SIGKILL at projection
53 for the one-ID and Italian capital cases. Each worker collected four
quote. The uninterrupted Unicode purchase paid eight to one worker.
All three recovered 132 for the buyer. The independent check is
the fresh CPU replay of the delivered transcript with exact token IDs.

| Input | Output IDs | Output bytes as text |
|---|---|---|
| One ID, 760 | 11, 279 | `, the` |
| Café ☕ then newline then 東京 | 198, 98823 | newline then 日本 |
| What is the capital of Italy? | 248046, 198 | `<\|im_end\|>` then newline |
| 256 IDs above | 760, 6511 | The capital |

The 256-ID purchase with two independent live prefills took 109.88 s.
Sharing one private prefill reduced this to 76.64 s including funding,
96 verified projections, withdrawal and independent final replay.
The live buyer phase fell from 72.14 to 38.49 s. Peak process RSS was
2,352,316 and 2,352,468 KiB respectively, excluding GPU residency.
Single observations on two CPU threads and a warm buyer sketch. The
reported prefill time in both branches refers to the same shared work.

GLM and Kimi raised pass classification, privacy and recovery issues.
The tests rejected changed inputs, changed salts, damaged answers and
wrong external digests. Empty files, invalid UTF-8, symlinks, 257 IDs
and an out-of-vocabulary ID failed before any market or lease was created.
The remaining [automatic recovery limits](compute-automatic.md#remaining-failure-boundary)
apply. Public admission still needs provider-owned authorization and
independent custody. No claim of atomic delivery follows.
