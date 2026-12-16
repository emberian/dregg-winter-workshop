# Joining the two SDW1 openings

[First fold](wrap-fiber.md) · [Selector](../../dsig-v2/crates/dsig-sheetpan/src/gadgets/wrap_fiber/selector.rs) · [Joint proof test](../../dsig-v2/crates/dsig-sheetpan/src/gadgets/wrap_fiber.rs)

For each raw query draw `q`, write `p = raw[q] & ((1 << 19) - 1)`.
The base fold reduces 128 symbols to one. The extension fold consumes
the 16-symbol fiber at position `p >> 4`. The shared constraint is

    base_output[q] = extension_symbols[q][p & 15].

The index on the right is the **draw number** followed by the low
four address bits. The witness expands merged openings into draw
order, so repeated queries and several draws in the same extension
fiber use the same fixed circuit shape.

## How the selector works

`WrapSelector::emit` appends to the words region, link ranges and
unified BinExtShout argument. The first Q reads of its algebra arena
have addresses `16*q + (p & 15)`. The counter starts at zero and
increments by a constrained binary carry. The shifted indicator word
must equal that address, and BinExtShout checks its base-four digits
and value. The value comes from slot 7 of each extension codeword
lane, linked directly to the first fold's output.

The aligned incoming twiddle is obtained from the first fold's
`twiddle(6,p)` by XORing out the four low basis vectors selected by
`p`. This retains the coset shift once. The result is linked to word
4 of the second fold's twiddle slot and enters its Frobenius recurrence.
The next four alpha and beta ports feed that fold. The words region
also exposes `p >> 4` as `SW_W_POS1` for leaf hashing and codeword lookup.

At 116 draws, selection adds 16 structured word rows, three link
ranges (156 word equalities) and 116 dynamic lookup reads. It adds
no BinExt rows or lanes. The two regions use 3,250 and 814 lanes.
The combined fixture uses 18 query rows, 10 first-leaf rows, 16
equality ranges (10,086 words) and 8 XOR ranges (12,992 words).
Its lookup has 14 arena bits and 7 query bits. The selector accepts
a larger arena and a suffix of other queries in a shared verifier.

## Replay and scope

Run the ordinary `wrap_fiber_matches_native_openings` test for merged
draws and a small composed proof. For a two-key receiver export, run

```sh
DSIG_THREADS=2 DWW_WRAP_FIBERS="$receiver/fold.fibers" \
  "$sheettests" gadgets::wrap_fiber --include-ignored --nocapture --test-threads=1
```

The recorded test checks the selected values against Slab's rebuilt
fibers and the final fold against the full native codeword. It pins the
raw draws, eleven challenge pairs, first leaf digests, high coefficient
and queried low codeword values. These are external ports of this
component proof. The intermediate selected values remain private.

The receiver replay used a 25-variable table with 1,507 public words.
The joint proof verified with a 10,360-byte unified proof and a
185,200-byte Slab opening, excluding the separate Keccak proof.

The negative test changes one pair in the extension fiber by
`(z,1+z)`, where `z` is that pair's affine fold factor. Its fold is
unchanged, as are all public words. The candidate satisfies the rest
of the unified constraints with the lookup removed. The lookup rejects
it at draw zero. A fresh candidate with a 188,368-byte Slab opening
failed joint verification. The two tests together took 2.47 seconds
and reached 3,144,056,832 bytes peak resident size on the local run
with two threads. This includes both positive and negative proofs.

A recursive SDW1 verifier still needs to derive the transcript ports,
authenticate the extension leaves and both Merkle paths and canopies,
and bind the final polynomial and codeword ports to the rest of the
PCS verifier. This component proof alone cannot extend an SDW1 receipt.
