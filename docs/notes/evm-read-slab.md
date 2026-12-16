# From two EVM reads to one slab

[`Slab.lean`](../../dreggference/research/evm-read/Slab.lean) lowers a recognized membership and timestamp pair to a single comparison against a committed timestamp. The receiver computes the storage address and checks the opening. Every accepted mapping therefore shares the same circuit. The mapping base, runtime and block must come from the receiver's own checks.

With `Dreggference.Evm.Lift`, `Dsig.Compiler.FutamuraSlabEmit` and `Dsig.Compiler.SlabCircuitCodec` built, run from the workshop root

```sh
cd dreggference/lean
out=$(mktemp -d)
lake env lean -j2 --run ../research/evm-read/Slab.lean \
  ../evm/artifacts/DreggFiVault.bin "$out/read.slbc"
shasum -a 256 "$out/read.slbc"
```

The 24,193-byte vault runtime gives base 100 and a 73,704-byte SLBC file with 341 words and 334 AND rows. The file's SHA-256 is `e2da018ed7f6745c3cb701705b71957b9324dbc3727e0bfb9e646f6730bd7183`. These are circuit costs. No proof size or verification time follows from them.

## What the receiver checks

1. Specialize the authenticated runtime with the two expected selectors. Check the full 256-bit value at `keccakPair key base` against the zero extension of the 64-bit timestamp. Truncating `2^64 + 7` to seven would incorrectly pass at time seven with age zero.
2. Bind that timestamp to the salted `MEMBRANE_V1` TurboSHAKE12 commitment. The public words are `[max 1 (now − age), now]` using saturating subtraction, then seven commitment words and the required output one. The receiver chooses the bounds. At time zero the interval is empty.
3. Require the verifier's circuit to match the emitted bytes. `read_iff` proves the Lean decoder recovers the well-formed circuit and relates satisfiability to the two recovered expressions. For an authenticated timestamp, the relation holds exactly when the original freshness policy holds or a different, in-range timestamp opens that same digest.

The proof stops at satisfiability. It does not establish that every accepted lift matches Jaune from call entry, check an Ethereum trie inside the slab, or establish soundness of the Rust proof verifier. The commitment differs from the Keccak receipt produced by `capture.py`. A caller must bind this digest independently. The unqualified relation in `accepts_iff` only establishes existence of a committed timestamp in range.
