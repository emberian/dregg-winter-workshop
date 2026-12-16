# One browser invoice through a real local validator

The [controller](../../dreggference/scripts/agave_wallet.py) starts a
fresh private Alpenglow validator and a loopback Osaka vault. The
[SDK driver](../../dreggference/crates/dreggference-sdk/tests/support/agave_wallet.rs)
chooses temporary test signers. Chrome uses the existing virtual CTAP2
authenticator and holds the withdrawal and onward transfer keys.
A fresh page on the same authenticator can find the note again from the
Agave deposit record after losing its prior browser state.

The same 169-byte invoice pins an actual funded EVM order and a 13.7M
lamport JSP2 fill. The controller waits for the local finalized marker,
checks all 197 record bytes against the SDK reader and matches the
leaf and capsule against the published deposit. The local EVM adapter
pays the solver. Chrome constructs a new Everyday80 withdrawal proof
from the account history. The driver uploads it to that same validator,
submits verification turns, settles the quoted 2.7M exit fee and checks a
net 11M to the browser's address. The wallet signs a separate 1M transfer.
The controller checks both final balances, pool backing and the unchanged
order marker. A second wallet scan reports the spent note unavailable.

**Boundary.** This is direct trusted loopback RPC, with the validator's
finalized commitment for the fill marker and confirmed transactions for
the subsequent spend. The EVM trusts the local publisher. The
[separate certified-bank experiment](frozen-bank.md) uses the same
record convention but a different order, software revision and bank.
This browser run does not verify its certificate, footer or lattice
difference. It exercises neither physical passkey loss nor device sync.
The invoice and native deposit are public at fill.

## Reproduce

On Linux use a private worktree with the web dependencies, row WASM,
Chrome and Playwright, the Lean vault artifacts, Forge, Anvil, cached
solc 0.8.30, gcc, Python 3.10+ and Alpenglow-capable
`solana-test-validator` on PATH. The recorded build used Agave
4.5.0-rc.1. Reserve ports 18892, 19892, 21492 and 21000–21100 on
loopback. The runner builds the existing loopback-only bind shim in
its temporary directory. The validator ledger lives only for the run.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2
export TOKIO_WORKER_THREADS=2 CARGO_BUILD_JOBS=2
export DSIG_SOLANA_SBF_SO=/absolute/path/to/dsig_solana_sbf.so  # row-verifier, SBF v3
export ROW_STAGE_TEST_BINARY=$(cargo test --offline --locked -j2 -p dreggference-sdk \
  --test row_stage --no-run --message-format=json-render-diagnostics |
  python3 -c 'import json,sys
xs=(json.loads(s) for s in sys.stdin)
exe,=(x["executable"] for x in xs if x.get("executable") and x["target"]["name"]=="row_stage")
print(exe)')
python3 -B dreggference/scripts/agave_wallet.py
```

## Cost and the first unsuccessful attempt

A 1.5B-lamport stage line inherited from LiteSVM failed during Agave
stage initialization after the ETH payout had already succeeded. A
fresh order with 2.5B available completed. The final run sizes the
line with `getMinimumBalanceForRentExemption` for the actual proof,
caps it at 2.5B, checks that the full line returned after withdrawal,
then submits a signed sponsor recall and checks that the reserve is gone.

| Earlier, subsidized control | Result |
|---|---:|
| Solver payment on Osaka | 1,000,000,000,000,000 wei |
| Negative EVM controls | 20 |
| Proof / stage | 77,696 / 222,229 bytes |
| Exact rent / writer bond | 1,547,604,720 / 25,000 lamports |
| Signed legacy transactions | 138 |
| Signed bytes / largest | 113,702 / 1,149 |
| Total CU / peak | 34,549,266 / 1,315,665 |
| Validator fees | 690,000 lamports |

This control split each SDK upload into writes of at most 900 bytes
for the 1,232-byte legacy packet limit. It includes one fill, one
capital provision, 104 writer packets, 30 verification and settlement
turns, one recall and one recipient transfer. The 4 KiB v1 LiteSVM
measurements use different packet and rent assumptions.

The inherited 2M-lamport quote underpays two roles. The writer received
120,000 and paid 520,000 in fees. The closer received 1,840,000 and
finished 203,120 below its initial funding after fees and two persistent
nullifier markers. Both were separately prefunded in the experiment.
The refreshed SDK driver refuses this old price under the observed
marker rent and the legacy fee budget before funding an order.

## Legacy quote and full packet packing

The Agave browser profile approves 13,700,000 gross, 2,700,000 in
service fees, 200 capital and 2,000 upload basis points before
issuing the invoice. It independently refuses a one-lamport price change
or an edited split. The old LiteSVM profile still passes independently.
The SDK checks the price against one successful provision and recall,
the maximum proof length at 983 bytes per write, at most 36 verification
turns and the current rent of two 8-byte markers. The writer rechunks
the entire statement and proof once, avoiding fragmentation where v1
pages used to end. A full write takes exactly 1,232 signed bytes.

| Role | Receipt in lamports | Cost in lamports | Checked delta |
|---|---:|---:|---:|
| Sponsor | 54,000 | 10,000 | +44,000 |
| Writer | 540,000 | 405,000 | +135,000 |
| Closer | 2,106,000 | 2,043,120 | +62,880 |

The final run used 115 signed transactions, 108,167 bytes, 34,520,307
CU total, 1,315,665 peak and 575,000 lamports in fees. Its 77,888-byte
proof used 81 writer packets and 30 verification turns. The 222,421-byte
stage held 1,548,941,040 lamports of rent plus a 25,000 bond. The
recipient gained 11,000,000, sent 1,000,000 onward and retained 9,995,000
after that transaction. The solver received the same amount of test ETH.

The controller measures service balances after the initial deposit.
The sponsor also acts as solver. It provides the 10M working float to
each service key, which is counted as initial capital. Those balances
remain under the temporary service keys. The role table excludes the
solver’s deposit, creation rent, exchange rate risk, ETH fees, capital
carrying cost, priority bids, failures and retries. It establishes
positive service margins in this one successful local run only.
