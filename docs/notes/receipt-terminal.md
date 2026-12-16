# One receiver checkpoint for two proof formats

The [cold decision driver](../../dreggference/scripts/receipt_terminal.py)
accepts either SDG1 or SDG2 for the same approved four-account history.
Its only effect is recording a verified frontier in a local SQLite file.
This gives the terminal verifier a concrete consumer and a test of what
should identify a duplicate across compatible proof systems.

The receiver chooses the proof protocol and trusted native binary. It
reconstructs the 160-byte approval and seven intermediate outputs from
the public test requests in [the graph policy](receipt-policy.md). It
checks the complete 848-byte graph statement against a receiver constant.
The [native example](../../panzk/crates/panzk-zkvm/examples/recursive_dag.rs)
registers the relations from its compiled book and runs graph verification
in a fresh working directory containing only the approval and proof.
The receiver requires successful exit, the exact decision format and the
final line confirming that all graph controls passed. It logs the SHA-256
of the supplied executable for reproducibility. The receiver must trust
the binary path and its contents throughout execution. The binary is trusted to implement this graph and key policy.
The receiver uses the same byte snapshot for verification and manifest
calculation. It verifies duplicates again before touching the database.

| Four-seal test | Proof bytes | Native graph check | Fresh verifier process including controls | Local action |
|---|---:|---:|---:|---|
| SDG2 | 590,304 | 58.49 ms | 137.72 ms | Insert |
| SDG1 | 770,624 | 60.20 ms | 135.89 ms | Already recorded |
| SDG2 replay | 590,304 | — | 130.72 ms | Already recorded |

These are individual local measurements. Native graph times came from
separate invocations. The process measurements include registration,
verification and the example's own rejection controls. The registered
statement digest begins with `4a69b3ff`, while the delivery manifests
begin with `971ad835` and `d236c385`. Keying consumption by the manifest
would have produced two checkpoints. The database instead uses the full
statement as a unique key. Two fresh processes racing on a new file
verified both proofs and wrote one row with the same winning manifest.
An explicit SDG1 request with SDG2 bytes and a wrong-origin branch were
refused before the native call. A 589,776-byte SDG2 containing a changed
child passed the statement check and failed native verification at
`InnerFinal` both before and after the valid receipt was recorded.

A follow-up to Kimi's review checked empty, truncated and extended
inputs and a successful process with no decision output. All four
stopped before creating a database. The binary used for the repeat
race had SHA-256
`48da8806fd416842551eed1a75ca2540b3a86071b5881dcb20c29ac8d41e7809`.

The checkpoint only covers this receiver's fixed graph. Another copy of
the database, a rollback, or an external action after commit is outside
the local uniqueness guarantee. These histories have no Portal scope,
reserve or withdrawal destination. The EVM [delivery](receipt-parts.md)
contract checks chunks. A Portal decision still needs an approved effect
relation, on-chain verification, and live checks on the same state as
the effect. The driver always reports `evmAuthorized: false`.

## Replay

Use the same trusted four-seal binary for both proof formats. Existing
`scripts/check-recursive-dag` output directories supply `receiver/fold`
and, with `--negative`, `receiver/wrong-child` and `receiver/wrong-origin`.
The receiver constructs its own approval. Set `NATIVE` to the binary and
`PLAIN` and `PACKED` to the corresponding artifact directories.

```sh
work=$(mktemp -d)
decide_history() {
  uv run --offline --no-project dreggference/scripts/receipt_terminal.py \
    --verifier "$NATIVE" --db "$work/checkpoints.sqlite" --profile "$1" --proof "$2"
}
decide_history SDG2 "$PACKED/receiver/fold"
decide_history SDG1 "$PLAIN/receiver/fold"
decide_history SDG2 "$PACKED/receiver/fold"
if decide_history SDG2 "$PACKED/receiver/wrong-child"; then exit 1; fi
```
