# Direct Plonky3 settlement on Osaka

**Chrome proved the payment directly. The local EVM accepted it in a single call, and the recipient independently withdrew in a single call.** One public statement, one bit commitment and one Plonky3 WHIR opening per spend. The smaller verifier bill was 12,984,841 gas. The browser-friendly configuration used 14,311,894 gas with about one fifth the proving time.

The demonstration uses synthetic credentials, local Anvil and a synthetic cross-chain fill. It exercises actual vault balances. **No production privacy or security designation follows.** The masks passed a [joint fixed-challenge test](p3-native-hiding.md) on the four folded browser proofs and three native fixtures. General zero knowledge of the Fiat–Shamir transcript, general soundness of the composed proof, quantum accounting, implementation security and side channels remain open. Keep real keys and funds out of this experiment.

## Compare complete actions

The sender used a 100 wei deposit and a 100 wei target fill. It paid a 150 wei invoice, retained 45 wei change and created a 5 wei relayer note. The recipient's initial browser context closed before payment. The sender context closed before submission. After publication, the recipient reopened in a fresh context, found the expected note, rebuilt the path from the public commitments and proved a 150 wei withdrawal with a dummy second input. The harness checked both the recipient's gain and the vault's loss. The recipient retained the original invoice. No general encrypted delivery infrastructure is assumed.

| Direct proof | Transfer | Root publication | Independent exit | Total gas | Calls |
|---|---:|---:|---:|---:|---:|
| Rate 5, folded | 14,311,894 | 76,021 | 14,381,362 | 28,769,277 | 3 |
| Rate 8, folded | 12,984,841 | 76,021 | 13,034,922 | 26,095,784 | 3 |
| Rate 5, unfolded | 18,637,799 | 76,021 | 18,699,393 | 37,413,213 | 5 |

Each rate number is the log base two of the inverse code rate. The unfolded control verifies the original 192-term ring expression by direct calculation. Its first transaction stores a pending obligation. It grants no spending authority. Its second transaction verifies the opening and applies the live vault effect. The folded versions put the entire decision and vault operation in one transaction under Osaka's 16,777,216 limit. The [archive](direct-p3-payment.json) includes the actual byte counts, zero bytes, floors and one-time verifier setup costs where recorded. The 76,021 publication call includes a four-byte selector. The totals exclude deployment, funding and background deposits. The transfer paid no extra registry fee.

| Folded build | Proof bytes, payment / exit | Proving ms, payment / exit | WASM memory |
|---|---:|---:|---:|
| Rate 5 | 69,504 / 69,728 | 1,245 / 1,251 | 86.4 MiB |
| Rate 8 | 59,328 / 59,008 | 6,471 / 6,361 | 618.3 MiB |

These times were measured at the actual browser proof calls. Memory is the linear allocation measured with the [same direct wallet builds](p3-native-browser.md) in an isolated Chrome control. It excludes the renderer and JavaScript. Each observation used a fresh proof. Sizes vary slightly with multiproof shape. No claims about a phone or network confirmation time follow. The lighter rate is my default for local experiments.

The earlier [four-call wallet](incremental-sharing.md) took 58,962,985 gas to transfer. The new transfers are approximately 76% and 78% cheaper on these samples. The earlier [hybrid](p3-settlement.md) cost 65,528,618. The direct approach removes both the old proof and its on-chain replay. It changes the proof protocol and security analysis, so these are application cost comparisons, not equal-assurance performance claims. Both new folded runs clear the **20M milestone**. Neither reaches the 8M stretch goal.

## What Ethereum checks

```text
wallet credentials + payment witness
              │
       Boolean constraints  ─── canonical 352-byte spend statement
              │                              │
      one masked bit table                   │
              │                              │
      Keccak commitment ─── gate sumcheck ───┤
              │                              ▼
              │                  wiring sumcheck and fixed map
              │                              │
              └────────── one 23-coordinate opening
                                             │
                          Plonky3 transcript, roots and WHIR
                                             │
                          live root, nullifiers and payout
```

**No wrapper.** The [isolated browser build](../../dreggference/web/scripts/p3-native-build.py) removes the original EVM proof methods from its temporary wallet. The new WASM module exports only the direct spending method for this flow, and the browser rejects one with the legacy proving export. It reuses the existing note formats and witness builder. The [compiler](../../dreggference/scripts/p3_native_trace.py) reads static public placement and constraint data from the existing Lean-emitted circuit descriptor. That is circuit data. It never reads an old payment proof. The harness does not deploy or call the old statement verifier, row stages, residual, PCS, or a secondary proof of them. No operator vote or challenge window is involved.

**One program.** The second fixed plan serializes to 94,966 bytes, with SHA-256 `07340c5a7d93b81857cbd52a6c348c692cebba58ca11f5e59eeca07c8a683e48`. The program key binds a direct-proof domain, the Keccak hash of the plan, the rate and the folded flag. The public statement encodes the authoritative pool scope, historical input root, two nullifiers, three outputs, public asset, amount, recipient and memo. The prover and the EVM absorb the key, statement and witness root before deriving gate challenges.

**All active gates.** The logical table has 65,536 words of 64 bits. Place a Keccak lane at `1024 × port + 32 × round + lane`. There are 42 full and six short permutations. The short ones begin at round 12. A full round uses 25 simultaneous 64-bit AND equations on the linear theta, rho and pi images, with the fixed iota offset in the result. The remaining active words include 2,195 application equations, 384 copies and 45 public or zero bindings. Together these are 29,624 active word gates, or 1,895,936 bit equations. This is a different layout from the [earlier proposed dense AIR](p3-direct-payment.md). The private membership paths, hash carries, credential derivations, checked integer balances and dummy rules remain those of the existing payment circuit.

**Blinding.** The wallet fills unused positions with fresh randomness. It commits two XOR shares of the logical table in 131,072 words. The 71 field masks occupy fixed logical positions and are themselves subject to the wiring check. The second layout moves 48 ordinary words to leave free coordinates in three previously dense blocks. The [gate reduction](../../dreggference/scripts/p3_native_gate.rs) uses terms that vanish at Boolean endpoints and a mask with zero Boolean sum. The [wiring reduction](../../dreggference/scripts/p3_native_wire.rs) folds both shares before the other 22 dimensions. The [prover](../../dreggference/scripts/p3_native.rs) checks its own resulting relation and upstream opening before returning public bytes. The base Plonky3 commitment is not inherently hiding. The evidence for the additional masks is expressly limited to the tested challenges.

**Two reductions, one authenticated answer.** Let u be the gate point. The outer sumcheck checks all Boolean products. The verifier combines the three endpoint claims and the inferred mask value after the messages are fixed. A second sumcheck pulls those readings back through the actual wiring to a single evaluation of the committed bits. It uses a linear first message and 22 quadratic rounds. There are 1,632 bytes of gate messages, 72 bytes of masked endpoints, 1,080 bytes of wiring messages and one 24-byte closing claim. Including the root and format marker, the prefix is 2,848 bytes.

The [EVM arithmetic checker](../../dreggference/lean/Dreggference/Evm/P3NativeAir.lean) derives all challenge coordinates. It calls a [regular hash evaluator](../../dreggference/lean/Dreggference/Evm/P3NativeRegular.lean) for the repeated structure and an [ordinary evaluator](../../dreggference/lean/Dreggference/Evm/P3NativeOrdinary.lean) for the fixed sparse forms, public inputs, copies and zero constraint. The wire values are not accepted on the prover's say-so. The closing claim is verified with the [upstream Plonky3 bit commitment](../../dreggference/scripts/p3_native_pcs.rs). The [Lean-emitted decision](../../dreggference/lean/Dreggference/Evm/P3NativePCS.lean) binds the exact point, value and root to the transcript, ring evaluation, Merkle checks, query folds and final equations. The original timing table used some generated Yul kernels. The current payment driver emits all eleven programs from Lean EvmDsl. See the [updated Osaka receipts](direct-p3-jaune.md). The Lean compilation theorem is distinct from a proof of the payment relation or the soundness of all generated code.

**Optional folding.** The folded mode adds 3,624 bytes and six random challenges to reduce the ring-switch evaluation from 192 terms to three. Its [advice](../../dreggference/scripts/p3_native_ring.rs) is computed in the wallet from public opening fields. It is checked inside the same proof decision. It is a custom reduction, with further Fiat–Shamir analysis due. The unfolded control removes this shortcut. The two compiled keys differ.

**Live state.** The [application router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean) checks the pool scope, encoding and memo route, computes the exact vault digest, and obtains a pending reading from the arithmetic decision. Only successful verification of that reading lets the configured vault consume the digest during its own call. The vault checks roots, fresh nullifiers and reserve liability and applies all effects atomically. Neither the bare opening verifier nor a receipt from an earlier stage can move funds.

## Controls and remaining work

The recorded folded spends each refused 19 invalid calls including a naked vault call, altered program-envelope data, altered statement words, a changed PCS, a changed folding message, trailing bytes and replay. Separate [circuit controls](../../dreggference/scripts/p3_native_trace.rs) rejected recomputed but disconnected hash traces and checked the full statement and all copy gates. Two independent implementations evaluated the wiring. Three synthetic witness cases included a partial token withdrawal. The funded browser round trip here is ETH.

This is an implementation result on local Osaka. The [finished-system requirements](../foundations/direct-plonky3-settlement.md) additionally call for a composed security proof, independent review, production browser isolation, robust recovery beyond prearranged invoices, token and trade lifecycles, and stronger-profile validation. No production key or default route changed. The next cost target is to lower both the opening and the ordinary wiring evaluator. At the measured higher redundancy the standalone folded opening already consumed 7.39M gas, leaving too little for today's complete relation under 8M.

## Reproduce

From the repository root, use the [wallet prerequisites](p3-native-browser.md) and [local checkout](https://github.com/Plonky3/Plonky3/tree/0d803737b681774186cd283b1fd2d8e493655c82). The [driver](../../scripts/check-direct-p3-payment) reuses the single-threaded browser release and computes the programs in an isolated directory. Point NODE_PATH at the local Playwright installation if the package is not installed under the web client. It never submits to an external RPC.

```sh
scripts/check-direct-p3-payment --archive
scripts/check-direct-p3-payment --p3-target "$P3_TARGET"
scripts/check-direct-p3-payment --p3-target "$P3_TARGET" --rate 8
scripts/check-direct-p3-payment --p3-target "$P3_TARGET" --unfolded
```

P3_TARGET is the isolated WASM dependency target from p3-native-deps.py. Omit --p3-target to prepare those dependencies from the pinned source and local Cargo cache. Use --wasm for a matching prebuilt direct wallet instead. The default target checks both spends individually against 20M. The same test with --target 8000000 should currently fail. Use --export-public with a fresh directory to retain the public test packets for the rank diagnostics. Their only inputs are the program key, public fields and proof. No note credentials belong in the export.

The final single-command rebuild with warm dependencies produced a fresh 14,335,159-gas transfer, 76,021 publication and 14,380,391 withdrawal. The recorded one-time deployment total for the verifier in that run was 24,777,744 gas across ten deployments, plus 5,194,315 for the vault. None of these deployment costs are charged again per spend.
