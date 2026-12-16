# How much cash must survive a withdrawal handoff?

The [original Agave withdrawal](solana-agave-wallet.md) started the
writer and closer with 10 million lamports each. Its margins were
positive. A replacement still had to fund two marker accounts before
it could collect its fee. We measured that requirement and made it
part of [SDK planning](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs).

## Signed local outcomes

The controller funded fresh 13,700,000-lamport orders on a private
Agave 4.5.0 bank and local Osaka Anvil. It killed the writer process
after confirmation and before the corresponding acknowledgment. The
replacement generated a new key in a new process. It received only the
public route, recipient, lease and quote parameters. It read the proof
stage and account history from the bank. No writer key, proof file,
upload progress log or wallet secret went to it.

| Cut | Starting service cash, lamports | Result |
|---|---:|---|
| After init and two writes | Keeper 895,880 | Swept expired stage and returned reserve. Browser recovered the unspent note. |
| Last write missing | Keeper 895,880 | Same result, with no pool debit, even after 80 confirmed writer packets. |
| After all 81 writer packets | Writer 1,320,880 and closer 2,043,120 | 30 closer packets. Recipient got 11,000,000 and sent 1,000,000 onward. |
| Full upload, then first closer lost after 15 turns | First closer 965,880 and replacement 1,968,120 | Remaining 15 turns completed. First closer retained its 890,880 floor and received no close fee. |

Counts vary with the proof size. The handoff run with 80 writer
packets needed 1,315,880 for the writer. In both complete cases the
pool debit was 13,700,000 and the subsequent wallet scan refused a
second spend. In both incomplete cases the recipient used its virtual
authenticator to reconstruct another proof. The failed stage itself
cannot be finished without its writer. Reissuing and funding a whole
new stage is a separate obligation. The expired stage paid the keeper
15,000 from the writer's 25,000 bond and returned the other 10,000 with
rent to the sponsor. The keeper paid two 5,000 fees.

The harness simulated the actual signed packet one lamport short,
confirmed a one-lamport top-up and submitted the identical bytes.
The final write and the keeper's sweep failed the payer rent check
at 895,879. The final spend at 1,898,119 failed with insufficient
transfer funds at instruction 2. It needs the fee plus two 946,560
marker rents before reimbursement. These are simulation refusals.
Only successful retries were broadcast to the private validator.
The harness checks the error and unchanged payer balance separately.

## Calculation

For a fixed path, start from zero required at the end. Work backwards
through each transaction. With fee f, payer floor r, maximum debit d
before receipts, incoming credit c and remaining requirement R, require

    f + max(r, d + max(0, max(r,R) − c))

[ExitLiquidity.lean](ExitLiquidity.lean) proves necessity and sufficiency
in this model, one-lamport sharpness and the following closed forms.

* Writer with n signatures including initialization needs r + n·f +
  bond. After initialization the bond is already locked.
* Closer with n signatures needs max(r, 2·marker rent) + n·f for a
  full spend paying at least r to that closer. Earlier cranks pay zero.
* A keeper doing both sweep and permissionless recall needs r + f +
  max(0, f − sweep reward), assuming it confirms the sweep first.
* Splitting a fixed sequence of cranks between two distinct funded
  signers adds exactly one floor, regardless of the cut. The sponsor
  pays an additional funding transaction in this harness.

The Lean proof models natural-number cash flows. It does not verify
the Rust code, the bank's rent rules, liveness or message delivery.
The Rust arithmetic rejects overflow and the tests exercise all 29
nontrivial splits of the measured 30-turn path. The existing
`RowExitQuote::covers` answers a different question about price.

Before invoice issuance, the harness computes a conservative service
cap using 100 writer packets, 36 closer packets, RPC rent for the
largest allowed stage, sponsor fees and distinct payer floors.
One closer needs 1,680,797,440 lamports of aggregate service capacity
under that budget. A second closer raises it to 1,681,693,320.
The former minus one was refused before origin funding. The specific
positive test uses the actual proof length and the observed 30-turn
schedule and checks that count at completion. A different schedule
must be remeasured or funded against the upper bound.

The cap excludes the order itself, the sponsor's earlier deposit,
origin-chain gas and unrelated commitments. It compares a local
budget, without locking capital across simultaneous jobs. It covers
success or an incomplete upload swept after expiry. An expiry after
verification has already started may require another keeper. Assume
bounded fees, no losing on-chain attempts, two new marker accounts,
unchanged rent and timely confirmed inclusion. One sponsor funds the
test signers and the one-lamport probes. The original controller and
bank are available. A credit to an abandoned key is not a demonstration
that its operator can return and spend it. The EVM publisher uses
loopback RPC, as in the original wallet flow.

## Run

Use the [wallet prerequisites](solana-agave-wallet.md#reproduce) on a
private Linux host. Build the SDK test binary and SBF with two jobs.
Use Agave 4.5.0, browser row WASM, Playwright with Chromium, and the
local EVM artifacts. Run the following serially from the root, with
ROW_STAGE_TEST_BINARY and DSIG_SOLANA_SBF_SO set as in the wallet run.

```sh
export SWARM_MEM_MAX=10G CARGO_BUILD_JOBS=2 DSIG_THREADS=2
export RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2 TOKIO_WORKER_THREADS=2
swarm-build lean +leanprover/lean4:v4.37.0-rc2 -j2 docs/notes/ExitLiquidity.lean
swarm-build "$ROW_STAGE_TEST_BINARY" --exact agave_wallet::recovery::plans
for mode in partial last full handoff; do
  AGAVE_RECOVERY=$mode swarm-build python3 -B dreggference/scripts/agave_wallet.py
done
```

Set AGAVE_SERVICE_CAP to exercise the pre-funding limit. Omit
AGAVE_RECOVERY to retain the original single-process path. The
[signer harness](../../dreggference/crates/dreggference-sdk/tests/support/recovery.rs)
and [process controller](../../dreggference/scripts/agave_recovery.py)
are test code. Both independent reviews prompted explicit rent versus
transfer failure checks and a clear separation between the measured
turn count and pre-funding bound. A later read of the final SBF
instruction confirmed the markers are funded before the first credit.
