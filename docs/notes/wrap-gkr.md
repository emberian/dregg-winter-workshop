# Keccak reduction for the two-view wrap

15 December 2026 · [Wrap design](wrap-shapes.md) · [PackedKeccak](../../dsig-v2/crates/dsig-sheetpan/src/keccak_gkr/packed.rs)

The binary join has 32,768 checked permutations, grouped into 2,048
packs of 16. Each of the twelve layers now has eleven pack rounds, one
more than SSP1. Position rounds stay at eleven. The final input reduction
still has fifteen rounds, covering the position and the place in a pack.
The last pack coordinate selects a view.

## What fits

One 23-variable segment holds the entire reduction. The circuit reuses
the [layer program](../../dsig-v2/crates/dsig-sheetpan/src/keccak_gkr.rs)
and [sumcheck gadgets](../../dsig-v2/crates/dsig-sheetpan/src/gadgets.rs).
The first layer pass supplies the initial claims for the chains and
the second fills the resulting end checks. No native verdict enters
the witness.

| Lanes of 512 slots | Contents |
|---|---|
| 0–11 | Transposed Keccak wiring and end checks |
| 12–15 | All twelve pack chains, first nine position chains |
| 16 | Top claim after the iota shift, with place weights |
| 17–28 | Product, projection, generator, round constants and next claims |
| 29 | Input reduction factor |
| 30 | Last three position chains and input reduction |
| 31 | Boundary messages and arithmetic |

The chain regions reinterpret each large lane as 64 lanes of eight
slots. This uses space occupied by the EvalVm in SSP1. A wrap must
reserve the segment exclusively. The compiled regions have 373, 452
and 11 row templates with 14, 14 and 15 outer variables respectively.
There are 73 link ranges. The rows pin the enable bit to one and
constrain all 84 next-round constant bits. The first layer's end weight
covers exactly the 1,600 live positions through three aligned intervals
of lengths 1,024, 512 and 64.

## Interface to the rest of the verifier

1. Include `PackedKeccak::regions` and `links` in the static verifier.
   Call `record` with the segment's words just after absorbing Slab run
   index zero. Continue immediately with the shared SelfShout proof.
   As in SSP1, if a product challenge lands in a proper subfield, synthesis
   fails. The circuit checks the first draw using both generator inverses.
2. Bind the 305 proof-message spans and 329 extension challenges through
   the common transcript and squeeze constraints. The recorder captures
   those locations. The standalone arithmetic proof leaves these bindings
   to its caller.
3. Read `boundary_slots` in output, input order. Each entry gives a
   26-coordinate point and value as segment-relative slot numbers.
   Multiply by eight for word offsets. Remove the final view coordinate,
   append the output bit (one for output, zero for input), lift through
   the original Keccak segment and finally append the view coordinate.
   The binary mixer and joint inner equation must consume these same
   29-coordinate claims.

## Evidence

`check_recording` is a diagnostic for a recorder and native transcript
at the same run boundary. It checks the three regions, links, exact proof
payload in the absorb slots, squeezed values at their destinations, both
boundary points and values, and the first challenge after the reduction.

An isolated probe ran this differential on the 480,112-byte SDG2 payment
pair and a 616,920-byte SDW1 pair. Separate Slab decisions for the Keccak
rows and links verified in both cases. The unified proofs were 4,104 bytes
each, with standalone openings of 188,200 and 188,368 bytes respectively.
These figures cover a separate 23-variable commitment. They do not price
the eventual full wrap. On both pairs, flipping one bit of the eleventh
pack message in layer 0, 8, 9 or 11 failed native verification and failed
the circuit rows after resynthesizing all dependent values.

The checked-in regression generates its own 32,768-state proof and
also tests the enable bit, round constant, view selector and both
boundary values. Run it on a build host with

```sh
DSIG_THREADS=2 cargo test -j2 -p dsig-sheetpan packed_keccak_matches_native_and_constrains_the_view_round
```
