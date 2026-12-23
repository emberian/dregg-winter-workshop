# Private Agave bank capture and recovery

[bank-capture](../src/bin/bank-capture.rs) starts a fresh Agave 4.5.0
test validator, generates an ephemeral signer, and submits signed legacy
transactions on loopback. It uses the workshop order decoder. The test runs a prefunded marker, an aborted fill, a successful
fill, a later one-lamport credit, and two expiry markers in one transaction.
It waits for finalized marker data and a following certificate carrier.
The verifier still needs a receiver-selected voter, network and funded
order policy. A capture directory is a producer's output, never a trust root.

## Build and run on a private Linux host

From the workshop root, use an isolated build tree. Put the Agave 4.5.0
validator and ledger tools on PATH, and RocksDB's `ldb` there or in LDB. Reserve 28792 and 28793 for RPC,
28794 for the faucet, 29199 for gossip and 29200–29300 for dynamic ports. The preloaded
shim restricts the validator's wildcard listeners to loopback as well.

```sh
export SWARM_MEM_MAX=8G CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2
swarm-build cargo build --locked -j2 --manifest-path consensus/Cargo.toml \
  --bin bank-capture --bin bank-export --bin bank-replay
swarm-build cargo build --locked -j2 --manifest-path consensus/agave/Cargo.toml --bin frozen-cert
export FROZEN_CERT="$PWD/consensus/agave/target/debug/frozen-cert"
bin="$PWD/consensus/target/debug"
work=$(mktemp -d)
gcc -shared -fPIC consensus/agave/loopback.c -ldl -o "$work/loopback.so"
cp "$SOLANA_SQUARED_SBF_SO" "$work/program.so"
cd "$work"
swarm-build "$bin/bank-capture" fresh --open-code --fixture
swarm-build "$bin/bank-export" fresh program.so opened
swarm-build "$bin/bank-replay" test
```

The program is `solana_squared_sbf.so`, built with `cargo-build-sbf --arch
v3`. The validator starts with an open, empty vault of it. Each capture
directory must be new. Keep it private because it contains the validator's
disposable key files. The `--fixture` switch generates **unfunded** origin
terms solely to exercise the actual Solana program. The resulting
`origin.json` records that distinction. `bank-replay test` separately
checks retained funded fixtures and the historical lookup controls.

With `--open-code`, the credits include Program and ProgramData, exposing
the loader and actual ELF under the same bank. For the mutually exclusive
upgrade control, place a different valid SBF image in `replacement.so`
(the recorded run used dreggference_fill_adapter.so). Then run

```sh
swarm-build "$bin/bank-capture" switched --upgrade --fixture
swarm-build "$bin/bank-export" switched program.so diagnostic --upgrade replacement.so
```

The update uses a disposable upgrade authority. Re-crediting the old
marker after replacement still reveals identical bytes, but the deployment
check refuses the changed implementation. No accepted policy is issued
from that diagnostic. On hbox both commands exercised real signed changes.
The code-opening run observed fill 5, credit 10, grouped expiries 11 and
their code credit 12. The separate upgrade run changed the loader image
at 12 and credited the marker at 13. Slots can vary on a fresh run.

## Interactive origin protocol

Omitting `--fixture` requests terms from an independent funding controller.
Each message is one flushed JSON line. Integers are JSON numbers and bytes
are hexadecimal strings. For each name in order, fill, expire and second:

1. Capture sends `op=prepare`, name, scope, pin (invoice hash), amount,
   expiry, program, genesis and payer. Reply with 376-byte terms and
   20-byte payee, zero for expiries.
2. Capture checks terms, invoice, bus, amount, expiry and scope before
   sending `op=marker`, name, marker PDA, intent and pin (the escrow hash
   of program, genesis and marker). The controller must check these, fund
   the order and reply with the confirmed escrow pin.
3. After all three orders the validator stops. Capture sends `op=captured`
   with slots and funding mode. The child must also exit successfully.
   The final record, terms and policy for each branch are in policy.json.

The interactive flag only means the process received controller replies.
The receiver must independently bind its funded terms and pinned deployment
before paying. [bank.rs](../src/bank.rs) supports ordered multi-reads from
one deployment opening and earlier credits recovered from a later certified
SlotHashes postimage. A missing historical bank requires more evidence.

## The funded run of 16 December

A controller once funded each order on a local Osaka Anvil before the
capture filled it, through an adapter contract that has been retired with
the program those captures are of. It paid the solver 10¹⁵ test wei once
and refunded 10¹⁵ to each of two makers. Its captures are the Run10
fixtures that `bank-replay test` and `cargo test delta::` still check. A
request of theirs names the `tier` its pool was derived from, where a new
one names its `vault` (`delta::vault_of`).
