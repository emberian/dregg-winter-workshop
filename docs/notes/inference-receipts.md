# Inference receipts and Sekisho

`dreggference/crates/dreggference-qwen-verify` checks that Qwen3.5-0.8B, all 24 layers in the integer
arithmetic of its policy, emits a given token after sixteen given tokens. `claim` turns that into an
ERC-8551 claim about a withdrawal queued in the gate of `Dreggference.Evm.Erc8551ActionGate`. This
note says what that establishes, what it costs, and how it compares with Sekisho
(`Lucid-Computing/sekisho` at `b071078`), which screens withdrawals with Llama 4 Maverick under
FlashProve and settles through SP1 and Groth16.

## What a claim covers

| Field | Computed by the verifier from |
|---|---|
| `modelCommitment` | the weight, checkpoint and tokenizer roots, the overflow bounds, the protocol label and the lookup tables |
| `inputCommitment` | the gate's snapshot: recipient, amount, free balance, whether the recipient is new |
| `outputCommitment` | the ruling's byte, from the proved token |
| `policyCommitment` | the tables, both opening schedules, the round count, the decoding rule, the request layout and the ruling map |
| `context` | chain, gate and action id |

The model does not read `context`, and rule 4 of the ERC says a field the proof does not cover is not
proven. The receipt covers it through its online tree nonce, which precedes every challenge and enters
every leaf of the online commitment: the nonce must be the hash of the claim's fixed fields and a salt
from the evidence. No byte of the receipt format or transcript changed for this.

## Two things the port found

* The verifier built its tables with the platform's `exp`, `ln`, `sqrt` and `cos`. The port computes
  them in 62-bit integers; a test compares every entry with the old definitions, and all agree. The
  tables' digest is in the policy.
* The published soundness theorem was evaluated at 336 online claims; the protocol makes 411. The
  bounds are the same to a thousandth of a bit. `DsigReal.Qwen24lLedger` states them at 411, and the
  verifier now refuses any other dimensions.

## Against Sekisho

The two systems prove different amounts of work, and the first rows matter most.

| | Sekisho | this crate |
|---|---|---|
| Model | Llama 4 Maverick, 400B parameters, 4-bit | Qwen3.5-0.8B, integer model |
| Window | 1,024 tokens | 16 tokens |
| Proved output | one token | one token |
| Proof of the inference | 18.76 MB | 2.49 MB |
| Its verification, one thread | 21 s, 3.53 GB (FlashProve); 12.1 s with default threads on an M3 Max (Sekisho) | 0.11 s, 24 MiB (AMD Genoa) |
| Its stated security | targets 128 bits, hash-based | 128.8 bits quantum, 199.0 classical, hash-based (`ledger`) |
| Proving one request | 58 s on one H100 (FlashProve report) | 212 s on an M2 Max CPU (zkml-research note) |
| What the chain checks | SP1 v6.1 Groth16 over BN254, 356 bytes | nothing yet, see below |
| Assumptions beyond the inner proof | SP1 soundness, a Groth16 ceremony, BN254 (not post-quantum) | none |
| Time added before settlement | 60 to 87 min on the prover network, 108.6 PROVE per claim | none |
| Settlement measured on a chain | 311,721 and 748,509 gas, Sepolia, 2026-12-09 | none |
| Verification in a browser | not offered | 0.20 s in Chromium on an M2 Max, 15 MiB, one thread |

FlashProve's inner proof is hash-based, like ours; what is classical in Sekisho is the wrap. Its prover
also does far more work per second: 400B parameters over 1,024 tokens in 58 s, against 0.8B over 16
tokens in minutes. Our receipt is smaller and faster to check mostly because it says less.

What the comparison does show is why Sekisho needs the wrap and a light client here does not. At
21 s and 3.5 GB, a FlashProve proof has to be checked by a machine someone trusts or inside a zkVM. A
receipt that checks in a tenth of a second and 24 MiB can be checked by the wallet, the watcher or
the operator that acts on it.

## On a chain

No public chain checks a receipt directly.

* Ethereum: 2.49 MB of call data is about 99.6M gas at the EIP-7623 floor, six times the
  16,777,216 limit of a transaction, before any verification.
* Solana: one verification is 1.22 billion x86 instructions, and a transaction has 1.4 million
  compute units. The verifier also needs 24 MiB of memory.

Lower code rates do not close the gap. With the receipt's own soundness formulas, the fewest queries
that keep the 265-bit floor, and a byte count that matches the real receipt within 2% per part:

| Opening schedule | Prover's codewords | Receipt |
|---|---|---|
| today: weights at rate 1/4, online at 1/8 | 1x | 2.49 MB |
| same first rates, later rounds at 1/128 to 1/4096 | 1x | 2.39 MB |
| weights 1/8, online 1/16 | 2x | 2.04 MB |
| weights 1/16, online 1/64 | 4x and 8x | 1.78 MB |

These are computed, not proved. Batching the thirteen lookup trees under shared challenges, and the 64
blinded sumchecks, would remove most of another 580 kB (423 kB and 156 kB today). Both together stay
near 1.2 MB.

So settlement needs one recursive step: a proof that this verifier accepts. Its size as a circuit is
462,909 products in the degree-10 extension, 1,246,992 base-by-extension products and about 63,000
Keccak permutations, counted on a real receipt. Under the ERC such a step is a
`WrappedValidityProof`, as Sekisho's is; the difference would be that it adds no curve and no
ceremony.

## On SolanaSquared

A SolanaSquared ledger does take a receipt directly. An account under the key `VkDesc::QwenGate`
(`panzk_zkvm::solana_squared::qwen_gate`, Lean `PanZk.Zkvm.InferenceGateVault`) holds many withdrawals. In a ledger
of the step book, a settlement is a leg that the batch's proof leaves as a claim, and the receipt is what
discharges it. The receiver of the batch therefore checks one proof of the book and each receipt, which
is about a tenth of a second a receipt. No curve and no ceremony are involved: the owner, the council and
the operator sign with ML-DSA-65.

* **What a receipt is bound to.** `claim::Withdrawal` takes 32-byte words, so the context names the ledger
  by its vault's or parent account's address, the gate by its own, and the recipient in full. An EVM address
  is padded, which gives the commitments it always had. Amounts are in units of which a coin has 10^18.
* **Whom it pays.** The leg opens the transaction's digest: these exits, this gate, and no other account.
* **A posted verdict** settles after its window. The amounts of all verdicts in their window stay within the
  bond, counted at the audit rate. A receipt that says otherwise takes the bond, and the withdrawal cannot be
  settled by a receipt until it has.
* **Without a verdict** a withdrawal goes to review at its deadline and is paid after it. The council can
  cancel until then.

The L1 program takes no batch that leaves claims, so such a batch settles where a receiver runs this
verifier: in a parent instance, or with a committee. Settlement on L1 needs the recursive step above.

## What the screen is worth

The policy can make four requests, and the integer model flags one of them: a payment of at least a
tenth of the free balance to a new recipient. That is a table a contract could hold. The demonstration
is that a committed model gave this answer to the gate's own question about this action, and that the
evidence fits no other action. A detector needs a window longer than sixteen tokens. The integer
model also differs from the float reference: on several prompts of this form the two answer
differently, so a policy has to be chosen on the integer model.

## Agent turns

`vagent` verifies `VAGENT01` bundles: the redaction of a committed text, the absence of secrets in it,
its parse under the LL(1) JSON grammar, and one gated-DeltaNet layer out of 24. A bundle from a live
turn is 5,839,895 bytes in its public form and checks in 264 ms on four threads. A wrong layer is
audited with probability 1/18 per attempt, and attempts are free, so a bundle is not evidence that the
model wrote the text, and `claim` gives it no assurance class.

## Reproducing

    cargo test -p dreggference-qwen-verify --lib
    cargo test -p dreggference-qwen-verify --features parallel --test receipt
    cargo run --release -p dreggference-qwen-verify --example screen -- sizes <receipt>

Verification times and instruction counts are from shared machines (AMD Genoa and Zen 5) on
2026-12-22.
