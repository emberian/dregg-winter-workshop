# Private Agave bank capture and recovery

[bank-capture](../src/bin/bank-capture.rs) starts a fresh Agave 4.5.0
test validator, generates an ephemeral signer, and submits signed legacy
transactions on loopback. It uses the workshop order decoder and deposit
commitment. The test runs a prefunded marker, an aborted fill, a successful
fill, a later one-lamport credit, and two expiry markers in one transaction.
It waits for finalized marker data and a following certificate carrier.
The verifier still needs a receiver-selected voter, network and funded
order policy. A capture directory is a producer's output, never a trust root.

## Build and run on a private Linux host

From the workshop root, use an isolated build tree. Put the Agave 4.5.0
validator and ledger tools on PATH. Reserve 28792 and 28793 for RPC,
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
cp "$DSIG_SOLANA_SBF_SO" "$work/program.so"
cd "$work"
swarm-build "$bin/bank-capture" fresh --open-code --fixture
swarm-build "$bin/bank-export" fresh program.so opened
swarm-build "$bin/bank-replay" test
```

Use the row-verifier SBPF v3 binary as DSIG_SOLANA_SBF_SO. Each capture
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

1. Capture sends `op=prepare`, name, scope, pin (invoice hash), leaf, amount,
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

## Funded local run

The [controller](../src/bin/bank-join.rs) starts a local Osaka Anvil
over IPC and a fresh Agave validator. While the validator is waiting for
terms, the controller [enrolls](../src/bank/local.rs) its genesis, sole
live node and BLS rank, stake and shred version over trusted loopback
RPC. The controller supplies the program address and SHA-256 of the
approved ELF. It holds this policy **before the first escrow is funded**
and checks the export against it. The same host runs both processes.
The RPC enrollment is a test control, not a certificate of registration
or of succession across a key change.

Use a private Linux checkout with the Agave tools above, RocksDB
`ldb` (or absolute LDB), Anvil with Osaka support and solc 0.8.30.
DREGGFERENCE can point at a separate trusted build with the same sources
and Lean-generated vault and bridge bytecode in `evm/artifacts/`.
To generate those artifacts locally use the [contract build](../../dreggference/evm/README.md#replaying-the-checks).
The [adapter](../src/bin/bank_join/evm.rs) compiles ReverseOrigin with
Cancun, via IR and 10,000 optimization runs. Use a disk-backed TMPDIR.
Set DSIG_SOLANA_SBF_SO and FROZEN_CERT as above. For the proof run
set BANK_XOF to the absolute path of the approved release build of
[bank-xof](../../panzk/research/bank/Cargo.toml).

```sh
scripts/check-consensus-wave join joined
```

Each mode has its own validator, orders and receipt files. Keep the output
private. A successful run has `receiver.json`, `export/anchor.json` and
three result files under each mode's directory. The controller checks the
funded terms, genesis, program, derived marker, parties, outcome, bank time
and exact 197-byte input before publication. It checks balances and
liabilities after settlement. The local publisher is trusted by the EVM.

* **join** reopens the executable and ProgramData alongside the marker
  in the same authenticated bank. The loader policy requires deployment
  at genesis and a specific authority encoding. A credit can preserve a
  marker across a real upgrade, so the marker alone cannot suffice.
* **joined** relies on the stopped-ledger exporter for code continuity.
  It checks the native bank transition and additionally calls PanZK's
  Qrom128 joined prover and receiver on the normalized witness. It compares
  both the raw record and its domain-separated root. The second expiry
  reuses the same proof only after bank and witness equality. Verification
  still needs the certificate, footer, supplied account images and receiver
  policy. The proof covers the XOF computation. It does not prove stake
  selection, authorized code history or complete execution.

The 16 December hbox gate ran each mode with a fresh source tree containing
no consensus Python. Each paid the solver 10¹⁵ test wei once and refunded
10¹⁵ to each of two makers. The 63 refusals per run included presenting
one valid expiry against the other funded order. Two proofs covered three
requests, 549,688 bytes at slot 10 and 548,056 at slot 11. A second
bank-xof build verified all three projections against the retained policies.
The gate log is `dww-meter.lgd5yVbd/final-source/combo3.log` under hbox's
private lanes. A wrong proof and a mismatched policy separately caused
nonzero exits in the earlier joined2 run, both by PanZK assertion.
