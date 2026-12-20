# What succinct structures buy a verifier

Literature pass on 15 December 2026 using Kagi through `~/swarm/research.py` and primary texts. This is a selected set of results. The most relevant new combination is an independent random row check folded with a structured claim. The implementation change below is simpler and can be used immediately.

## Measured now · finding ranks during WHIR query sampling

Each query needs its rank among the distinct indices already drawn. The [Lean EVM verifier](../../dreggference/lean/Dreggference/Evm/WhirKeccakVerifier.lean) used to scan from the start on each draw. In `fPowSample`, binary lifting now finds that rank in five comparisons for at most 31 queries or eight for up to 152. A 32-bit index is always below the 2³² sentinel. Doubling copies fill 32 or 256 words in the existing QA and unused MI workspace. No extra addresses enter the proof.

At each descending power of two n, skip the next n sorted entries iff the last of them is strictly below the key. This determines one bit of the number of smaller entries. All probes fit the padded region because the steps total 31 or 255. On equality the key is already present. Otherwise MCOPY shifts the suffix one slot right and the key replaces its first word. Before insertion the prefix contains fewer keys than the draw budget. This preserves both sorted uniqueness and a sentinel for the next draw. This invariant is an argument on paper. The existing compiler refinement theorem is a separate result.

| Seeded WHIR opening | Execution gas at 4820ad5f | Binary rank search |
|---|---:|---:|
| Primary n20 ZK, original capacity schedule | 10,533,856 | 10,145,042 |
| Late n16 ZK, original capacity schedule | 7,895,672 | 7,564,164 |
| n16 Johnson106 ZK | 1,799,366 | 1,793,530 |
| n16 Johnson128 ZK | 2,216,344 | 2,201,644 |
| n16 Unique80 | 12,416,492 | 11,359,700 |

The two capacity calls save **720,322 gas** together, 3.91%, with identical proof bytes. The small schedules are regression controls. No soundness upgrade follows. See [capacity assumptions](whir-capacity.md). The first variant with unconditional eight comparisons cost 2,978 extra gas for Johnson106 ZK, motivating the short path. The two emitted standard runtimes occupy 23,189 and 23,504 bytes. The 14 stock tests and both capacity cases passed.

Reproduce after generating fixtures according to [the EVM README](../../dreggference/evm/README.md). Use the original n20/n16 profile pair for the capacity comparison.

```sh
(cd dreggference/lean && lake exe emit-dreggfi-evm --only WhirKeccakVerifier && lake exe emit-dreggfi-evm --only WhirKeccakVerifierWide)
(cd dreggference/evm && forge test --offline --use 0.8.30 --match-path test/WhirKeccakEvmBench.t.sol -vv)
scripts/whir-capacity.sh
```

## Which research changes the next experiment?

1. **Try a joint low-degree test across commitment times.** [Khodaiemehr, Bagheri and Feng, §4.2, 2 December](https://arxiv.org/pdf/2612.06368#page=6) combine a structured row projection carrying evaluation claims with an independent random combination covering every row. Both enter one folding proof. The group roots remain distinct and every group still authenticates columns at the common query locations. For [the bivariate bridge](bivariate-layout.md), align primary and late rows at a common width, bind the late root before the mixed test and price the two path sets plus one shared fold chain against independent schedules. Test an unused row explicitly. A structured projection alone can ignore it. The paper targets 64 quantum bits and conditional masking. Its numbers cannot be transplanted to Standard128.
2. **Check whether the transpose in a packed binary opening can be masked cheaply.** [Kochergin, §§4.1–4.3](https://opencryptology.org/2026/2754/text) groups equal Frobenius powers in a trace expansion. The cost is n−1 quadratic constraints plus affine checks for a degree-n binary field, given a hiding backend for these checks. Test this where the code already packs a power-of-two number of bits. Inventory the original pads, auxiliary masks, squares and transmitted masked vector. This deals with binary-field transposition. The odd-characteristic bridge still needs its own argument.
3. **Use rank/select where indices persist.** [Kurpicz, Rigi-Luperti and Sanders, ESA 2026](https://doi.org/10.4230/LIPIcs.ESA.2026.8) report static constant-time rank/select with below 1% overhead in some configurations. [Domingues, November revision](https://arxiv.org/abs/2610.01853) analyzes dynamic sparse dictionaries under word-RAM assumptions. A persistent live-note bitmap or UMEM allocation index can amortize an index across reads. In the primary proof's first round, a 2²⁰-position bitmap alone would cost 128 KiB for 127 draws. An EVM rank operation on this ephemeral set needs no persistent index. A public, deterministic block map also requires zero transmitted positions.
4. **Measure authentication across repeated state changes.** [Reckle trees](https://opencryptology.org/2024/493/text) maintain recursive evidence for a batch under leaf updates. The candidate use is a long-lived validator with cached proofs. Measure the changed-path work, retained evidence and cold-start cost. For one-off proof compression [Canopy, §§8–9](https://opencryptology.org/2026/2790/text) has different premises, including root encoding and extra proximity claims. The workshop [already evaluated those premises](../../dsig-v2/notes/structure.md). Its results for many oracles do not predict savings on one small tree.

The key distinction is which object is large. Faster rank reduces control work. Sharing a proximity test can remove repeated authentication in later rounds. Compressing a list of query indices saves no proof bytes when both parties already derive those indices from the transcript.
