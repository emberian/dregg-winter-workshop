# Which Dreggference outputs can another process use?

15 December 2026 · local workshop · [participant entry points](dreggference-journeys.md)

Run [check-dreggference-wiring](../../scripts/check-dreggference-wiring) from a trusted checkout. It needs Python 3.10+ and, for the optional smoke tests, Node and a Unix host. It does not build, start a daemon, unlock a wallet, send a transaction or invoke a model.

```sh
scripts/check-dreggference-wiring
scripts/check-dreggference-wiring --smoke
scripts/check-dreggference-wiring --before-exit "$job" --authority "$authority" --due 8
```

**Source checks** flag missing handoff markers, stale market example targets and invalid paid or standby pin combinations in the README. A matching string cannot prove runtime dispatch. **Smoke tests** pass an actual Python buyer export generated with a mock child through the separate Node receipt reader and reject a changed purchase reference and a substituted private result. They also run the existing buyer, archive and receipt test suites. **Before exit** checks a real local Everyday80 D12 funding and claim pair without opening private worker or buyer state.

| Producer | Output for the next process | Remaining authority or action |
|---|---|---|
| [private_purchase](../../dreggference/crates/dreggference-sdk/examples/private_purchase.rs) with `DREGG_EXIT_PIN` | Only `ledger.bin` and `claim.bin` to [earned_exit](../../dreggference/crates/dreggference-sdk/examples/earned_exit.rs) | Independent 72-byte authority, fixture payee custody, a single host ordering spends. Keep opening, outbox, sketches and keys private. |
| `earned_exit --withdraw` | `settled.bin`, `spend.bin`, `withdrawn.bin` and a terminal pin on stdout | Keep the 32-byte terminal pin as `end.bin` beside the original authority. [Check recorded effects](market-launch.md#one-worker-actually-took-eight-out). |
| [paid-inference prepare-collection or prepare-refund](paid-inference-cli.md#prepare-a-claim-after-disconnect) | Saved SettlementPackage to [payword-settlement verify](solana-payword-rpc.md) | Live settlement requires additional authority. A local D12 claim file uses another format. |
| [Packed DPW1](inference-protocol-paths.md) with `--tab-voucher-out` | DVCH0001 hex text to `claim-tab --voucher` | The flag consumes hex contents. Keep the value private. This is a DRGTAB01 escrow. |
| service_network DREGG_RESULT | Buyer checks the token sequence hash and purchase ID, then publishes a separate private result | No continuation state or proof is embedded. The bill reader must reject a result file. |
| [service_network](market-launch.md) via buy-verified-service.py | Bill to the JS reader or local market.html, separate order reference for comparison | Keep token IDs separate. A matching accounting bill supplies no proof or payment right. |
| Synthetic service_network audit | DRGAUD01 archive to replicate-service-archive.py | Supply a digest independently and audit proof contents separately. |
| [funded_inference](funded-inference.md) | Child proof response to the live controller | Replacing a worker leaves the controller and host in charge. |
| [Flappy browser](../../dreggference/flappy-dreggon/app.js) | FDRP0002 to the daemon bounty route | A local acknowledgement records a nullifier. It does not deliver a spendable reward. |
| [Flappy headless exporter](../../dreggference/flappy-dreggon/scripts/funded-run.mjs) | Proof plus public `flapsHex` to the local sponsor | The privacy-preserving browser export omits that tape. Sponsor policy binds the intended wallet. |

For deeper checks, [check-funded-inference.py](../../scripts/check-funded-inference.py) drives the browser-controlled buyer, [check-service-recovery.py](../../scripts/check-service-recovery.py) reconciles a synthetic worker replacement and [check-earned-exit.py](../../scripts/check-earned-exit.py) checks the recorded withdrawal. Each needs its own built example or saved files. The wiring smoke tests run none of those purchases.

## Check an encrypted delivery before withdrawal

Use the [funded continuation procedure](compute-log.md) in a fresh private directory. Set `DREGG_EXIT_PIN` to a new file called `pin.bin` inside a separate authority directory **before** launch. The ordinary full run settles in the parent. It cannot retrospectively export the same unspent right. The resident mode rejects exit export. A timeout or complete withholding produces no collectible worker frame.

The preflight checks funding digest and tree history, channel, D12 key, statement and delivery commitments, public input encoding, framing and the expected amount in the independent pin. It constructs the projected claim append solely to reuse the [accounting parser](../../scripts/check-earned-exit.py). No settled state is observed at this point. The amount comes from the authority. Only the actual receiver can verify the proof and open the worker output. A single party supplying both the history and its pin can substitute both.

On persvati the retained encrypted purchase ending in 434980 passed with eight expected units and 264834 proof bytes. An incomplete pin, wrong channel, truncated claim and changed memo failed in memory. The Python/Node suites passed 23 checks. One optional real archive test was skipped without DREGG_TEST_ARCHIVE and DREGG_TEST_SHA256. This run did not repeat the proving work or withdraw a second time.
