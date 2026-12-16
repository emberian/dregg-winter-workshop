# Exact greedy certificates for speculative proposals

[Decision kernel](../../scripts/epoch27/speculative_head.check.rs) · [Draft capture](../../scripts/epoch27/speculative_head.rs) · [Measurements](epoch27-speculative-head.json)

A proposed token is cheaper to refute than to replace. We need only one strictly better token, or an equal score with a smaller ID. To accept it we need to exclude every such challenger. A speculative **decoder** also needs a replacement token at the first rejection, or a bonus token when all drafts pass. An **auditor** can stop at the first wrong token.

## Two-sided bounds

Use the [signed ten-bit head](cox-decision.md) and write x = 4h + r using floor division. Each r lies in [0,3]. For each vocabulary row wⱼ compute the one-byte product pⱼ = h·wⱼ and the two precomputed corrections

    Lⱼ = 4pⱼ + 3 Σ min(wⱼᵢ,0)
    Uⱼ = 4pⱼ + 3 Σ max(wⱼᵢ,0).

The exact dot lies between Lⱼ and Uⱼ. Convert both with the same nonnegative scales, binary64 multiplication order and binary32 rounding as actual logits. Compare pairs (score, −ID) lexicographically. This also handles equality caused solely by float rounding.

For proposal c, discard j when Uⱼ cannot beat L꜀. Immediately reject c when Lⱼ beats U꜀. On overlap compute the exact score for c once and tighten its interval to that single value. Refine j only if it is still ambiguous. No exact score is required when the initial intervals separate. During verification each challenger needs to beat only c. The checker never has to identify the best challenger. In contrast, generation chooses a coarse incumbent, computes its exact score and improves it by scanning challengers.

Use several proposal rows in one coarse product. Process decisions in causal order. A proposed stop token is just another candidate until checked. On acceptance it terminates the answer. On rejection the mismatch is at that position, even if EOS is claimed. Stopping immediately saves later decision work. A previously issued dense batch is already paid for.

## A veto before the full head

Before scheduling a dense pass, score the candidate and a small panel of alternatives exactly. One winning alternative establishes rejection independently of all unseen scores. This can cap the dense pass at the row needing a replacement. All earlier proposals still need certification. An auditor can skip the rejected row too. A panel with no winner proves nothing.

We compare fixed low-ID panels, the first 2,048 plus last 320 IDs, and one small adaptive panel. The latter contains prompt IDs, earlier generated IDs, earlier candidates in the same round and five fixed IDs (EOS 248046, 248068, 13, 198, 271). The panel was chosen after looking at the examples. Its hit rate is exploratory. Incorrect panels can miss a veto, but cannot authorize a proposal.

The experiment replays actual block-64 draft IDs against independently captured **portable** hidden rows. The live MTP engine uses platform arithmetic. We check every emitted token against the portable answers, without assuming identical head inputs. Rows after a first incorrect draft are counterfactual and absent from the archive. We measure vetoes only through that first mismatch. If the panel misses it, we charge the full proposed width for dense work. This gives a conservative saved-row count, but panel time excludes any additional panel probes on a wrong suffix. Exact-dot panel work, variable batch widths, padding and bandwidth can outweigh the reduction. A veto never saves the trunk work already spent.

## Three 24-draw 27B examples

All 72 emitted token IDs matched the portable answers. In 24 live block-64 rounds with width capped at eight, the drafter proposed 145 IDs. Of those, 45 passed, 20 were the first mismatch, and 80 followed a mismatch. Four rounds reached the bonus without a rejection. These counts exclude the three initial prompt predictions. The checker used a separate replay after generation.

| Decision task | Median ms | Exact dots |
|---|---:|---:|
| Recover all 72 winners from coarse scores and bounds | 27.92 | 84 |
| Certify the 72 supplied correct IDs with two-sided intervals | 18.99 | 30 |
| Recover winners on the 65 visited proposal rows | 25.25 | 76 |
| Accept or reject only, two-sided intervals, token-ID order | 12.37 | 34 |
| Same, prioritize first 2,048 and last 320 IDs | 12.04 | 34 |
| Same, increasing column scale | 38.81 | 33 |
| Include all 24 bonus or replacement decisions by winner generation | 26.99 | 81 |
| Check proposals first and generate the bonus or replacement separately | 21.70 | 67 |

Of the 65 checked proposals, 40 accepted and seven rejected without an exact dot. The 21.70 ms path computes both the failed check and the new winner on the same row at each rejection. These are decision times after preparing coarse scores. The separate nine-batch coarse-product control took 825 ms on cores 3–5. Sorting contenders by scale reduced dot count slightly but hurt locality.

The original schedule needs 145 + 24 = 169 target head rows, including speculative suffixes. The small adaptive panel vetoed seven of 20 first mismatches, leaving 130 rows to schedule (1,117 exact dots in 1.87 ms). The 2,368-ID panel caught 19 and left 76 rows (121,924 exact dots in 198 ms). Both count correcting the token even when the very first draft is wrong. These are row counts on the recorded prefixes, **not measured reductions in dense work or wall time**. An unconditional scan of a fixed-width eight-row tile could save nothing.

## Evidence boundaries

The 72 portable rows are the coffee, garden and ice captures, 24 draws each. A fresh VNNI pass over nine eight-row batches reproduced every stored p, and each exact reference logit fell in the computed interval. Timings for decisions use already materialized coarse rows. The tables are trusted locally. A remote protocol would also need to authenticate p, bounds, openings, hidden states, prefix and model identity. Prefix acceptance does not authenticate the speculative branch's later state. The results establish no sampled-decoding claim, provider privacy or end-to-end latency benefit.

The negative controls edit each of eight offsets in each of nine contiguous groups. They independently try XOR-one and premature EOS for 144 altered windows. All stop at the first wrong claim. None of the original 72 tokens is EOS. The earliest accepted EOS and rejection precedence are tested separately at all eight offsets. An exhaustive pair of signed one-coordinate columns checks 425 examples, including 105 exact ties, with both ID orders.

## Reproduce

Use Linux with AVX512 VNNI, the pinned GGUF and matching debug node dependencies. Generate the private local `capture` via the [readout experiment](cox-decision.md). Use a new directory. If the compatible `p.i32`, `h.i8`, `order.u32` files are absent the checker regenerates them there. No raw operand files are needed in version control.

```sh
set -eu
umask 077
s="$PWD/scripts/epoch27"
export SWARM_MEM_MAX=14G RAYON_NUM_THREADS=3
for src in speculative_head speculative_head.check; do
    swarm-build taskset -c 3-5 rustc --edition=2021 --crate-name study -O \
        -C target-cpu=native -C overflow-checks=yes -L dependency="$deps" \
        --extern dreggference_node="$node" "$s/$src.rs" -o "$private/$src"
done
cd "$private"
swarm-build taskset -c 3-5 ./speculative_head "$model" >draft.log
swarm-build taskset -c 3-5 ./speculative_head.check "$model" draft.log
```
