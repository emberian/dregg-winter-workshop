# Retention decisions from checked interval trees

A receiver who kept the policy cursor at each end of a finalized history
can use a different tree shape from the worker who supplied the updates.
The tree checks absolute update ordinals, the full intermediate point and
the effective window on every edge. A change at a slot admits both the
old and new window at that slot. The root closes the tail through the
receiver's selected horizon exactly once.

[RetentionTree.lean](RetentionTree.lean) imports the existing
[consensus cutoff and journal theorems](../../../consensus/compiler/PolicyHistory.lean).
The new statements connect the arithmetic to a receiver-selected stream.

* `no_skips` counts exactly the ordinal advance, including same-slot updates.
* `Trace.witness` and `decide_iff` show that a cutoff can be accepted
  exactly when the selected endpoints have a consecutive authenticated
  trace covering the lookback and the cutoff agrees with that trace.
* `rotate` proves reassociation preserves the entire result, including
  rejection. Joining two checked subtrees adds the counts and takes the
  minimum at a common horizon.
* `retention` proves the accepted cutoff decides every issue slot under
  the historical time rule and the journal's separate 53,430-slot floor.

## Exercise the receiver

Build the receiver once and run its controls from the workshop root.

```sh
(cd consensus && lake build retention-tree)
swarm-build cargo run --manifest-path consensus/Cargo.toml --offline --locked -j2 --bin policy-history -- tree
```

The reader invokes the built executable, or the path set by
`DWW_RETENTION_TREE`. It checks 43 tree cases and rejects eight invalid captures using the two
[LiteSVM captures](../../../consensus/policy/fixture/) and the distinct
[receiver pins](../../../consensus/policy/receiver.json). At slot 65,000
for issue 10,002 the two histories have identical first and last
configuration bytes and the following outcomes.

| History | Last possible defense | Earliest live issue | Journal clock | Retain |
|---|---:|---:|---:|---|
| Steady | 63,432 | 11,570 | 65,000 | No |
| Temporary extension | 71,030 | 1,570 | 55,000 | Yes |

The Rust reader derives the first column from the full capture and
checks its own flat reduction against the Lean interval tree. The
controls cover cutoff boundaries,
future skew, omitted and reordered updates, and a synthetic case in which
several writes share one slot. The temporary window in that case matters
even though its only opening slot is 32,000. Both bracketings of the
three edges yield the same cutoff. Dropping the middle edge fails.

For an independent capture, provide a start pin and a terminal pin from
the trusted receiver store. `--plan` is optional. The postfix notation
uses zero-based positions in the verified segment, with `+` joining
the two preceding subtrees in order. For a segment without updates use
`empty`. The default builds a balanced tree.

```sh
swarm-build cargo run --manifest-path consensus/Cargo.toml --offline --locked -j2 --bin policy-history -- \
    tree "$CAPTURE" "$START_PIN" "$END_PIN" 10002 --plan '0,1,+'
```

## Evidence still required

The [tree adapter](../../../consensus/src/bin/policy_history/tree.rs) first runs the
[consensus reader](../../../consensus/src/bin/policy_history/log.rs)
on the full capture. It derives the points, update ordinals and hash
seals, then passes those values to [Run.lean](Run.lean). The endpoint
pin for the last actual write and the end pin through the horizon
differ when the last update predates the horizon. The reader binds the
latter before the Lean adapter closes that gap. A proposed tree controls
only the reduction order.

The live program does not store this complete cursor. The authenticity
of the stream, exact active set, program and instance, validated postimages,
order, and absence of later updates through the horizon must come from
an independently trusted capture or a future transition proof. The Lean
theorems are conditional on that oracle. The check does not prove
finality, justify dropping an actual unresolved case, or compress
the history into a peer-verifiable scalar. Changing the horizon requires
a fresh fold.
