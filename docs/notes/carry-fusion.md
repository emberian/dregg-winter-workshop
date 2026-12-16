# One path supplies three ordered traces

[CarryFusion.lean](CarryFusion.lean) proves the [fixture rewrite](evm-read-pricing.md)
for **every depth and every valid next insertion index**. Check it with
`cd panzk/lean && lean -j2 ../../docs/notes/CarryFusion.lean`.

`joint` equates an executable shared computation with the insertion write,
the changed-count publication, and an independent consumer of a flat sibling
list. Each trace records ordered tuples of four words and their outputs.
The theorem works for any deterministic function on those tuples.
It requires the consumer's sibling list to equal the occupied words of the
prestate in order. Final root agreement alone cannot establish that premise.

For depth `D`, `i < 4^D`, let `t` count the trailing base-four threes of `i`.
The public table contains each empty tuple and its hash. With this table,
`shared` evaluates the hash once per row. The projections in `fused` reuse
the results as follows.

* Insertion hashes the first `t` path tuples and writes path state `t`
  (the leaf itself at zero) to relative slot `3*t + (i / 4^t) % 4`.
* Publication hashes the first `t` empty tuples then the remaining path
  tuples. At capacity it computes an entirely empty chain, then loads
  the root from the overflow slot. See `vault`, `isFull` and `full`.
* The consumer parses exactly the supplied words and hashes the whole path.
  `counts` gives `4*D + t` literal quad evaluations including both empty
  chains, versus `D` shared evaluations with the public table.

## Which storage reads survive

`tape_slots` identifies the exact addresses behind the sibling list.
`accesses` splits them into the first `3*t` words read by insertion, the old
words at the target row, and the higher words. Publication reads the latter
two groups with the newly written slot **between** them. That slot was absent
from the sibling list. Thus the two vault loops read exactly one more frontier
word than the consumer (`read_count`).

| Index | Insertion loads | Publication loads | Forwarded slot |
|---:|---|---|---:|
| 5 | none | 30, 31, 33 | 31 |
| 255 | 30 through 41 | 42 | 42 |
| 4^16 − 1 | 30 through 77 | 78 | 78 |

The model follows [insertion](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean),
[publication](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean)
and [receipt verification](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs)
at the word level. Connecting these equations to execution still requires
proving code and call order, authenticating the prestate and write, preserving
relevant slots between calls, and constraining the same index, leaf, count,
sibling encoding, hash domain and root. Gas, logs, timestamps, failure paths,
bytecode refinement and proof-system costs remain outside this result.
