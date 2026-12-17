# Which public Bonsai projections should a buyer keep?

A **2 GiB buyer still waits for 190 serial replies per new token** in the
one-worker [M31 mask protocol](../epoch27-service.md), at 20 ms RTT and
100 Mbps each way with nine fresh rows in reserve. Transport alone takes
5.493 s. Getting under one second on this link first takes **6,312,628,672
bytes** of buyer arrays and leaves 30 calls. All-local takes 7,634,563,072
bytes in this layout. A one-second network budget leaves no time for
computation if fully spent.

[Run the optimizer](../../../scripts/epoch27/syndropil/public_placement.py)
from the repository root with Python 3.10 or later.

```sh
p=scripts/epoch27/syndropil/public_placement.py
python3 -B "$p" --check --stock 9 --budget-mib 2048
python3 -B "$p" --stock 9 --csv
python3 -B "$p" --stock 9 --rtt-ms 1 --up-mbps 20 --down-mbps 500
python3 -B "$p" --batches 70 --budget-mib 4096 --target-s 64
```

## A placement depends on the link

Each row here prices one target row with nine stocked positions, zero prior
context and no scratch reserve. Counts give one optimum. GDN and attention
inputs differ in width. The JSON lists actual zero-based layers.

| MiB | RTT ms | Up/down Mbps | GDN in | Attention in | Mixer out | Gate/up | Down | Remote turns | Network s |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2048 | 20 | 100/100 | 0 | 2 | 63 | 0 | 1 | 190 | 5.493 |
| 4096 | 20 | 100/100 | 46 | 16 | 63 | 0 | 43 | 88 | 2.747 |
| 6144 | 20 | 100/100 | 48 | 16 | 63 | 37 | 64 | 28 | 0.909 |
| 2048 | 1 | 20/500 | 0 | 0 | 59 | 0 | 4 | 193 | 3.191 |
| 2048 | 1 | 500/20 | 15 | 13 | 0 | 0 | 0 | 228 | 5.905 |

With a slow download, keeping wide mixer inputs beats removing the largest
number of calls. For the 6 GiB row the same placement meets one second up to
23.262 ms RTT at 100/100, or down to 79.24 Mbps symmetric at 20 ms. For the
2 GiB first row, even zero RTT costs 1.693 s and infinite bandwidth leaves
3.8 s. A null threshold means impossible with that fixed placement, or
unneeded when all local. Rerun to optimize for a different link.

For each of the [256 fused projections](../trajectory-precision.csv), keep
or delegate the entire matrix. After each choice discard any point with
another using at most as many bytes and at most as much network time. Every
suffix adds the same costs to either prefix, so this preserves the exact
two-objective frontier. Integer ticks price each remote matrix for P passes
and R total rows as P RTTs, 2P + 4Rk bytes up and 4Rn down, serialized. CSV
bit i means local projection i. There are 2,408 nondominated pairs on the
first link. Checks compare both [recorded traces](../epoch27.json) and
exhaustive subsets, including stock large enough to make delegation consume
more memory than keeping weights. No compute, overlap, protocol setup, proof,
transport overhead or WAN measurements enter these times.

## Budget before selecting a matrix

* The [checkpoint](../../../scripts/epoch27/bonsai_catgrad/check.py) needs a
  local 278,118,400-byte PTQ embedding, [328,775,680-byte packed untied
  head](fast-head.md), and 104,953,856 bytes of other FP32 weights.
  Each decision row costs 1,271,398,400 head multiply-adds, including
  speculative rows checked then rejected. A prompt needs only its final
  head row for greedy generation.
* Reserve 603,979,776 bytes for [ChunkBuf](../../../hfhss/crates/bonsai-model/src/layer_rns.rs)
  base and residual, 25,313,280 for eight buffered steps and decays,
  5,898,240 for convolution tails and 131,072 per cached position for
  both FP32 KV arrays. Include prior positions via `--past`. Reserving
  capacity for all input rows and all stock concurrently is conservative.
* A local k × n [packed matrix](../../../scripts/epoch27/kernel.rs) takes
  33kn/128 + 4n bytes. A remote one takes 4n for local scales, 16(k+n)
  for four private probes and images, and 32 + 4n per [single-use
  packet](../../../scripts/epoch27/buyer.rs). At 325 stocked rows both mixer
  input shapes are cheaper to keep. Gate/up crosses at 326, mixer output
  at 387, down at 1,103. Stream smaller inventories to trade storage for
  refills. Reusing a mask exposes input differences.
* The 2 GiB first row uses 573,186,048 local trunk bytes, 14,172,160 remote
  scales, 84,656,128 check bytes and 127,604,160 stock bytes. The buyer
  still needs authenticated access to the **full 6,232,818,944-byte GGUF**
  for initial preparation, including 88,436,899,840 multiply-adds for probe
  images. Filling nine rows costs 198,983,024,640 further buyer multiply-adds.
  Every remote row consumed needs another equivalent buyer product to refill.
  Verify responses before use, retire compromised checks and burn slots
  before transmission even on failure or rollback. This is private checking
  of public weights under the [mask assumptions](mask-preparation.md).
* These are proposed resident array budgets with a single copy per scale.
  The measured driver keeps the original model for audits. Real allocations
  add scratch, metadata, tokenizer, rotations, activations, logits, rollback
  and any drafter. Use `--extra-mib` to reserve space. Neither peak process
  memory nor a working reduced-memory client follows from these numbers.

## What batching can remove

The next remote input depends successively on local attention or GDN, the
residual and normalization, SiLU and gating, then the next residual and
normalization. The next unknown ID also depends on the whole local readout.
The four maps already fuse projections sharing an input. Within this RPC
interface, reordering independent requests or refreshing masks early cannot
remove that dependency chain.

For [known coffee IDs](../trajectory-replay.md), seven prompt rows and 63
feedback rows check all 64 decisions. At 4 GiB with 70 stocked rows, 20 ms
and 100/100, reoptimizing from 64 passes (7 then 63 singles) to one causal
70-row pass cuts 7,360 calls to 119 and 230.12 s to 85.02 s. The latter
still transfers 1,033,052,398 bytes. The current M31 worker caps batches at
five. Wider batches here require implementation. The measured replay ran
locally. The buyer would need the claims already, and the worker cannot
supply guesses by reading a private prompt.

For unknown IDs, a local drafter can propose three successors before a
four-wide target pass. Holding the first placement fixed, four rows cost
10.573 s, so mean emitted IDs including correction or bonus must exceed
**1.925** to beat sequential transport. This ignores draft time and memory.
A [measured rollback](../../../scripts/epoch27/rollback.md) retained
626,982,528 additional bytes on one four-row crossing. Rebudget before
choosing a placement. Cap or pad rounds to the public leakage contract,
charge every issued row and check exact cache rollback. The measured
acceptances on short fixtures do not predict this deployment.
