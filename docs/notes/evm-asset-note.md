# Fit a vault note in one Keccak block by encoding the asset differently

[Pool5](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs)
already hashes four children and a seven-byte domain in 135 bytes. The
[Lean vault](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean)
keeps three frontier slots per level and an overflow slot. Depth 16 means
2^32 leaves and 49 slots. Depth 8 means 2^16 leaves and 25 slots. Neither
changing arity nor halving depth at fixed capacity yields a saving here.

The ETH deposit uses zero and the ERC-20 deposit uses an ABI address.
The [Rust experiment](../../dreggference/crates/dreggference-wire/examples/evm_asset_note.rs)
omits the first eight zero bytes of the canonical 32-byte asset, keeping
the other four leading zeros so later fields retain their offsets modulo
eight. The preimage is DRGEA6K (7), padded asset (24), amount (16),
owner (32), application tag (32), salt (24). This preserves both fields
that the [opaque lock design](../../docs/foundations/shielded-computation.md)
combines, at exactly the same permutation count. Arbitrary 32-byte asset
identifiers still need a different encoding.

| Quantity | Current | Proposed EVM-only |
| --- | ---: | ---: |
| Note bytes | 143 | 135 |
| Total Keccak-256 input bytes across 32 path nodes and five notes | 5,035 | 4,995 |
| Full / short permutations | 42 / 6 | 37 / 6 |
| Padded permutation count | 64 | 64 |
| JSP2 live words | 6,176 | 5,591 |
| Mask slots | 578 | 578 |

The Rust example checks the current node hash against a manual preimage,
the asset restriction, field preservation and the current JSP2 size. New
trace and mask counts are estimates using the existing
[shape model](../../dreggference/scripts/note_frontier.py). Each removed
full permutation saves 117 words with unchanged ordinary wires. The six
short hashes are unchanged. There is no frontier storage saving.

With the existing idea of authenticating occupied subtree roots publicly,
private depth 10 fits 25 full and six short ports. The model gives 3,949
live words and 560 mask slots. With 64 public roots this covers up to
2^26 occupied leaves before switching to a deeper route. At depth 11 both
the 32-port and 4,096-word thresholds are exceeded. Even at depth 10,
3,949 + 5 × 560 words across 29 rows need 233 columns before adding 72
pads. The proposed 256-column fit still needs another change.

Run from the repository root

```sh
cargo run --offline --locked --profile test -j2 -p dreggference-wire --example evm_asset_note
cd dreggference/scripts
python3 -c 'import note_frontier as n; print([n.shape(h,1) for h in (10,11,16)])'
```

No deployed format changes here. A new version requires an address range
constraint on all effective assets including hidden inputs, matching Lean
deposit and spend encodings, updated wallet codecs and a versioned verifier.
Keep the old spending route for existing commitments. Measure proof bytes
and whole-transaction gas only after synthesis.
