# Catgrad wiring for the complete Bonsai 2.5 27B trunk

The [compiler](../../scripts/epoch27/bonsai_catgrad/main.rs) builds a real [Catgrad Qwen3.5 text model](https://github.com/hellas-ai/catgrad/blob/7629a506680fdd9380706bd31b43017d1bf153fc/catgrad-llm-models/src/models/qwen3_5.rs) with the dimensions of the pinned GGUF. It uses Catgrad's SSA scheduler twice. The first pass handles the native term. The second handles a typed [open hypergraph](https://github.com/hellas-ai/open-hypergraphs/tree/d746affdc347b9a6137f34feeaf4bd97c4a8334b) with the workshop's fused ternary weights and explicit causal state.

The first pass checks **syntactic dependency**. The second emits an executable order of **opaque operations** for the portable engine. The [runtime comparison](epoch27-graph-trace.json) separately records and checks the portable Rust engine on the actual weights. We have no theorem equating floating-point Catgrad kernels with the portable arithmetic, and Catgrad never loads the tensor payloads here.

## Composition and checks

The instantiated `Qwen3_5Model` has 63,935 nodes and 55,210 top-level operations, counting each nested conditional as one operation. We read the model's parameter declarations in SSA and use each layer's actual mixer family to select the grouping. The source model reports two caches of shape [16,1,4,0,256], a convolution buffer [48,1,10240,4], recurrent matrices [48,1,48,128,128], and a scalar multimodal offset. The offset simply passes through in this text-only configuration.

The lowering propagates 401 parameter ancestry bits through the source SSA. At each residual addition it looks for precisely the two expected prefixes of the parameter sequence. At each feed-forward product it requires independent gate and up branches with the corresponding ancestry. All 128 residual joins and 64 products passed. Swapping the first two same-shape down matrices left the full output ancestry intact, but broke the first FFN join. This tests a real distinction between final-output consistency and local wiring. An ancestry set alone cannot distinguish all rewrites or prove a numerical operation.

The [grouped manifest](../../scripts/epoch27/bonsai_catgrad/graph.json) contains 902 operations and 1,160 wires. Each input bundle carries token IDs, a starting position, and two state wires for each of the 64 layers. The result bundle carries the greedy answer, next position, and states in that same order. A caller composes steps by wiring each state output to the next step's corresponding input, keeping the layer and state role fixed. The token may instead come from the caller for teacher forcing.

| Per layer | First projection | Second projection | State ports |
|---|---|---|---|
| 48 GDN layers | 5120 → 10240 + 6144 | 6144 → 5120 | Previous three pre-convolution rows and a complete ChunkBuf state |
| 16 full-attention layers | 5120 → 12288 + 1024 + 1024 | 6144 → 5120 | Key and value caches, four heads of width 256 |

GDN also consumes the original normalized hidden state for the two dense alpha and beta projections. Each FFN uses a 5120 → 17408 + 17408 grouped gate/up projection, SwiGLU and 17408 → 5120 down projection. Both skip wires refer to their producer's existing node. A rotated activation has its own wire type. Projection inputs to the worker use that rotated wire. Shapes are per position and independent of batch size. Readout selects the applicable row or rows for output normalization, rotation, projection and argmax.

Across all layers there are 256 grouped trunk projections with 24,326,963,200 weight entries. The separate 5120 → 248320 local output head adds 1,271,398,400. The [checkpoint check](../../scripts/epoch27/bonsai_catgrad/check.py) matched the full SHA-256, dimensions, names, types, group widths and listed rotation targets against the actual GGUF. It accounted for all 402 PTQ1_0 tensors including the embedding and all 449 F32 tensors. The remaining 15 tensors are in the optional draft block 64, which is outside this trunk.

## Reproduce

The [runner](../../scripts/epoch27/bonsai_catgrad/run) uses the two Hellas checkouts linked above. Set `HELLAS_ROOT` if they are outside `~/hellas`. It uses a temporary Cargo manifest, local path dependencies and a shared compiler cache. Use Python 3.11+ for the hash-pinned GGUF check. To test runtime values follow [graph_trace.rs](../../scripts/epoch27/graph_trace.rs) and [graph_trace.py](../../scripts/epoch27/graph_trace.py).

```sh
cd scripts/epoch27/bonsai_catgrad
./run | cmp graph.json -
python3 -B check.py "$model"
```
