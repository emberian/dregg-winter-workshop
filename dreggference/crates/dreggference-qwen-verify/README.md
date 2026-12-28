# dreggference-qwen-verify

Checks a receipt that Qwen3.5-0.8B, all 24 layers, gives a stated next token after sixteen stated
tokens, and turns it into an ERC-8551 claim about a queued bridge withdrawal. `no_std`, no unsafe
code, no floating point; `sha3` is the only required dependency.

* `verify_full_24l_qwen35_receipt`: the receipt alone.
* `claim::Screen`: the receipt as evidence for one action of `Dreggference.Evm.Erc8551ActionGate`.
* `vagent` (feature): `VAGENT01` agent turns, which audit one layer and are not evidence that the
  model wrote the text.
* `parallel` (feature): rayon.

What a claim covers, what it costs, and the comparison with Sekisho are in
`docs/notes/inference-receipts.md`. The soundness budget is `DsigReal.Qwen24lLedger`.

## The recorded evidence

`tests/fixtures/{ordinary,drain}.evidence` are proofs over the published `Qwen/Qwen3.5-0.8B-Base`
weights for the withdrawals in `tests/demo.rs`; `model_root.bin` is the commitment to those weights.
No program in this repository regenerates them. The prover is `native/qwen35audit` of zkml-research
at `ab7002ba` with `tests/fixtures/prover.patch`, which

* lets the caller fix the online tree nonce, which is how a receipt is bound to an action;
* keeps the leaf layers of the lookup trees and the two codewords out of memory (30 GB peak, where
  the original needed more than 38);
* adds `bridge_prove`, and `int_logits` for the integer model's own logits.

Since `dee47eec` zkml-research has a prover that writes the same format in about half a minute and 11.4 GiB. It takes the
nonce by `ProverSeeds::with_online_nonce`, without the patch; this verifier accepts its receipts under the same model root.

To make a new one with the patch: `screen request model_root.bin` prints the salt, the nonce and the tokens,
`bridge_prove <model dir> <out dir> <name> <nonce> - <tokens>` proves, and `screen seal` joins the
salt and the receipt.
