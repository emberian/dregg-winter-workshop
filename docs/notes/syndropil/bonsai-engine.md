# Public replay for the equilibrium reranker

The public 27B model can reconstruct every reranker input from a fixed
prompt and 256 answer bytes. In this fixture a fresh buyer process
read the 64 chosen token IDs and rebuilt the same 41,216 bytes as the
producer. The private rule changed 17 of the 64 choices from the
highest public score on their **actual** prefixes. Those choices
determine the later model inputs.

[Adapter](../../../scripts/epoch27/trajectory_adapter.rs) ·
[Portable engine](../trajectory-replay.md) ·
[Proof experiment](adapter-proof.md)

## Which result is being checked?

Use the [pinned GGUF and seven-ID coffee prompt](../trajectory-replay.json).
At each draw take the highest 128 finite public logits in descending
order with lower vocabulary ID first on exact ties. Compute in binary64

    u[i] = clamp(round_away(127 − 24 (best − logit[i])), −128, 127).

The private signs d[i] are indexed by **rank**, shared for all 64
draws. Start x at zero for each draw, define

    G(x)[i] = max(0, 256 u[i] + d[i] x[(i+1) mod 128]),

and perform 15 simultaneous updates x ← floor(G(x)/2). Compute signed
residuals r = 2x − G(x), each in [−2,1]. The real fixed point of G/2
lies within R = max |r[i]| ticks of x in every coordinate. This follows
from the 1/2 contraction and the one-step error R/2. Accept only a
strict winner with gap greater than 2R. A tie fails even at R = 0.
Feed the winner's vocabulary ID back to the public model for the
next draw. No end-of-sequence stop is used.

The original conservative rule demanded a gap greater than four at
every draw. With public test seed v1 this stopped at zero-based draw
31. The top two candidates, token 271 at rank 0 and token 1049 at
rank 2, were exactly four ticks apart. Independent rational arithmetic
gave the same unfloored fixed point after 15, 32, 128 and 140 iterations.
Its first six coordinates were 18740, 4968, 18736, 12128, 6336 and
1920, with all other coordinates zero. Thus R = 0. The tighter test
certified this close winner and admitted exactly one additional row.

## What the verifier reconstructs

The producer follows the chosen IDs serially. Its own second pass
uses those IDs without signs, batching 70 causal positions through all
64 layers. The last chosen ID is never an input. Every candidate list
and feature byte matched. The comparison also covered every logit,
all reconstructed hidden boundaries and final model state.

The separate buyer starts from the fixed model and prompt in a new
process. Each record contains 128 signed feature bytes in two's
complement, 128 little-endian u32 vocabulary IDs in rank order and
one little-endian u32 claimed choice. The 644-byte records are
concatenated without a header. The signs and equilibrium states never
enter this file.

A buyer must verify the proof against the independently reconstructed
file. The reconstruction mode intentionally makes no claim about which
candidate should win. For seed v2, changing the very last ID from 369
to the next candidate 9149 preserved the first 41,212 bytes exactly.
Only the four-byte final choice field was replaced.

## Measurements

| Public seed | Winners by zero-based rank | Minimum gap | Minimum gap − 2R | Serial s | Buyer replay s | Buyer process s |
|---|---|---:|---:|---:|---:|---:|
| v1 | 47 at 0, 17 at 2 | 4 | 4 | 22.30 | 14.77 | 24.86 |
| v2 | 50 at 0, 8 at 1, 1 at 2, 5 at 7 | 59 | 57 | 22.27 | 14.54 | 24.62 |

Both seeds had 46, 17 and 1 decision rows with R = 0, 1 and 2
respectively. Seed v2 was generated with the conservative check before
the improvement. A Python evaluation of all 128 signed residuals per
row confirmed both seeds under the tighter check. Each measurement is
one CPU run with six pinned threads on the shared Ryzen host. Replay
includes shortlist selection. Process wall time also includes model
loading and packing. Proof work is separate.

The producer and buyer files matched these SHA-256 digests.

* v1 `77814acb2e6858cb9557847fb3739ec07189bd7d6b7e38ead02d5f3e1d01e0af`
* v2 `a683d71097081f8bad237c3fd5f5d85723c98700b45526867c1287b7c3fbe870`

## Reproduction

Build the [portable replay executable](../trajectory-replay.md#reproduction)
as `$private/check`. Use a fresh directory for each run. The seeds below
are entirely public test vectors. They measure the mechanics of hiding
a reranker, without claiming secrecy for these particular signs.

```bash
export SWARM_MEM_MAX=19G RAYON_NUM_THREADS=6
engine=(swarm-build taskset -c 0-5 "$private/check" "$model" 64)
for seed in 1 2; do
  python3 - "$seed" <<'PY' | "${engine[@]}" --adapter "$private/provider-$seed"
from hashlib import sha256
import sys
sys.stdout.buffer.write(bytes(sha256(f"syndropil-v{sys.argv[1]}-{i}".encode()).digest()[0]&1
                              for i in range(128)))
PY
  python3 - "$private/provider-$seed" <<'PY' > "$private/ids-$seed"
import sys
data = open(sys.argv[1],"rb").read()
assert len(data) == 64*644
sys.stdout.buffer.write(b"".join(data[i+640:i+644] for i in range(0,len(data),644)))
PY
  "${engine[@]}" --features "$private/buyer-$seed" < "$private/ids-$seed"
  cmp "$private/provider-$seed" "$private/buyer-$seed"
done
```

The engine refuses invalid sign bytes, wrong input lengths, invalid
vocabulary IDs and existing destination files. The producer's aggregate
diagnostics are local. Only the answer and separately checked proof
need travel to the buyer.
