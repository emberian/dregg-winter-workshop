# A Catgrad circuit with shared field wires

This small backend extracts a scalar circuit from a typed [Catgrad](https://github.com/hellas-ai/catgrad/tree/7629a506680fdd9380706bd31b43017d1bf153fc) term and the local [open-hypergraphs](https://github.com/hellas-ai/open-hypergraphs/tree/d746affdc347b9a6137f34feeaf4bd97c4a8334b) implementation. It exercises the shared-wire condition needed for checking hidden computations.

Each of the 64 residual blocks computes

    h[i+1] = h[i] + (h[i] + a[i]) * (h[i] + b[i])

The 129 inputs are `h[0], a[0], b[0], …, a[63], b[63]` in order. Each operation in [chain.json](chain.json) is `[symbol, left_id, right_id, result_id]`. Both branches and the skip refer to a single incoming field variable. The last output is wire 384. The JSON includes wiring only. A proof consumer has to bind the ordered graph, field, input and output roles, and any independently registered commitments. The example implements no cryptography by itself.

## Reproduction

Use Rust 1.87+ and Python 3.10+. `HELLAS_ROOT` defaults to `$HOME/hellas` and points to the directory containing both checkouts. The run script creates a temporary Cargo manifest with path dependencies. It uses the local open-hypergraphs 0.3.2 via a Cargo patch and leaves both project workspaces unchanged. The first run may download registry dependencies. Set `CATGRAD_CIRCUIT_TARGET` to choose the build cache.

```sh
cd scripts/epoch27/catgrad
./run | cmp chain.json -
./run --rewired
python3 -B check.py
```

## What gets checked

[main.rs](main.rs) defines a `DynModule` using Catgrad tensor variables. Catgrad checks the scalar shapes and lowers tensor operations to core. The backend assigns prime-field meaning to the ring operations Add, Sub and Mul. U32 labels serve only as a scalar sort. This makes no claim that wrapping U32 arithmetic or floating-point Catgrad inference implements prime-field arithmetic.

* At a split, carry later private inputs through identity wires beside the left graph. Compose that graph with the right graph and quotient the interface identifications **before** typechecking. Skipping the quotient reproduced `MultipleRead(NodeId(647))` for the three-block composition.
* Apply the open-hypergraphs `forget` functor to turn explicit copy operations into shared nodes. Quotient before reading boundary IDs, then use Catgrad's acyclic SSA scheduler. Single assignment and bound input IDs are enforced.
* Compare the unsplit graph with both parenthesizations of the 17-, 29- and 18-layer blocks. Separately compile those blocks and glue the resulting field circuits, identifying each incoming state with the preceding output. All five versions have identical operation lists and interfaces. Either identity composition also agrees. This exercises these particular acyclic diagrams. It does not prove functoriality for arbitrary graphs or preservation of every possible SSA order.

[check.py](check.py) compares all 64 blocks against a direct recurrence on 512 deterministic inputs in each of three fields, including the Ristretto scalar field. Changing the skip in block 37 from wire 276 to wire 75 changed every tested random answer. Setting `a[37] = h[37]` deliberately makes both circuits return the same answer with all wire values equal. A check that only observes those values cannot distinguish the graphs on that input.
