# Optional local settlement replay

These files preserve a research experiment separately from the workshop
build. The patch adds the prefix market module and example and exposes one
existing multiplication helper within the Rust crate. Its base is
`e63e9f3e1dda87e1d399958523d48705a47d6c83` of
[the Dregg Winter Workshop](https://github.com/emberian/dregg-winter-workshop).
Use a separate clean checkout with that revision and the workspace's locked
dependencies, Rust 1.99.1, Unix sockets and enough memory for three proving
processes. Obtain the checkout from the authors if it is not publicly available.
The portable Lean and Python suite needs no such checkout.

Run the following from this extracted archive, substituting the checkout
location. Applying the patch edits only that checkout. It requires the
unmodified base version of the two existing module files.

```sh
patch="$PWD/artifacts/protocol/prefix-market.patch"
cd /path/to/clean/workshop
git apply --check "$patch"
git apply "$patch"
DSIG_THREADS=1 RAYON_NUM_THREADS=1 cargo run --locked --profile test -j 2 -p dsig-dark-coord --example prefix_market
```

The harness draws new private selectors, constructs all three test wallets
and passes each proving process its two replicated components. The roles
communicate over local sockets. The harness verifies the receipt after the
roles exit, compares wallet totals against its direct computation and checks
that changed or repeated submissions fail. Two previous outputs are here.
Sizes vary with proof openings. The runs used the same optimized test build
on an Apple M2 Max with 96 GiB of memory. The second run invoked the compiled binary
again. No network security, custody or external ledger is provided.

`PermissionCircuit.lean` checks the finite parallel elimination rule,
conservation of each asset at settlement and the three-wallet reference
balances against a semantic model. It does not import generated
constraints, prove the Rust lowering or audit the proof system. A supporting
cycle can settle because each action permits simultaneous execution and
is prefunded. A requirement for prior delivery would need a different rule.
