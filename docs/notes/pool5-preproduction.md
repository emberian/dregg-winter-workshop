# Pool5 local preproduction rehearsals

**Retired, 2026-12-22.** `dreggfi-devnetd` and `dreggference-p3` were removed, and with them the wallet and
exit modes; `market` remains. The rest is the record of 16 December (revision `818992368` has all three).

**Follow-up.** [Signed browser payments](pool5-sbf-paid.md) supersede the
wallet confirmation boundary below. The current wallet command requires
both SBF programs. The optional Agave runner also checks finalization on
one private validator. The figures below remain the earlier baseline.

16 December 2026 · synthetic funds · no public release

Each mode in [check-pool5-preproduction](../../scripts/check-pool5-preproduction)
runs a different acceptance test. The three modes do not form a cross-chain
payment. They can be run independently. The most important distinction
is who decides the transition and what happens after the process stops.

| Mode | Decision exercised | Remaining boundary |
|---|---|---|
| wallet | Rust daemon verifies a real Chrome payment and one paired association proof, persists its mirror and reconstructs it | Local test substitutes confirmation. No Solana execution or finality. |
| market | Rust market and SDK verify a paid worker collection, retain the proceeds and allow a separate signed redemption | Private ordering host and existing funded job. No new inference run, public payout or independent ordering. |
| exit | Lean-generated EVM checks a native Rust proof and pays a real test balance on local Osaka Anvil | Experimental proof profile, static graph and test-only credential adapter. No general privacy result. |

## Browser, paired proof and relay

Build both [private browser modules](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/wasm/PAIR.md)
and put them in an absolute `DREGGFI_WASM_OUT` directory. Set
`DREGG_PAIR_DAEMON_TEST` to an absolute path to the prebuilt
`dreggfi-devnetd` test executable with feature `pool5-pair-lab`.
If omitted, the driver uses the equivalent scoped offline Cargo test.
Run `scripts/check-pool5-preproduction wallet` with local Chrome,
Playwright and the installed web dependencies.

The browser needs the explicit Vite lab build, same-origin loopback,
a compatible D12 relay advertising DRGJSP01, depth-six association
witnesses and a checked per-send option. The daemon separately needs its
build feature and operator choice. The test enables that choice on its
isolated state. The ordinary page and the ordinary daemon retain the two
Qrom128 proofs. The experimental pair uses Qrom148 Uniform. Equivalence
of the security and privacy reductions remains unproved.

The browser first attempts the paired route with a changed capability.
It sends nothing. On fresh approval, the sender posts a **single
466,987-byte binary request** to the intercepted local route. The
28-byte header precedes 1,573 metadata bytes, a 268,498-byte Flat
JoinSplit, a 192,616-byte association proof and 4,272 encrypted memo
bytes. No MVH1 proofs, salts or wallet witnesses are sent. A standard
return payment still works. Sources include the
[wallet](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts),
[wire format](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/joinsplit-wire.ts) and
[Chrome driver](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/pool5-wallet-check.mjs).

The driver delivers those exact public bytes, the original fixture leaf,
three independently computed roots and a predicted post-state root to
[the daemon test](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/joinsplit_pair.rs).
It runs the linked Rust test binary. The test reconstructs the deposit
tree, parses both delivery envelopes, checks the proofs against its
own state, rechecks policy under the settlement lock, applies a simulated
confirmation, and reopens the persisted mirror. The test requires both
burns, the ordered memo pair, the expected root, refusal of a changed
operator choice and refusal of a second use. Chrome only credits the
fixture after that succeeds. The recipient reopens and sends half back.

This exercises the full daemon's admission and mirror functions, not its
live HTTP listener or a validator. The fixture still controls the browser
response, funding, frame placement and synthetic confirmations. The
[earlier differential](pool5-browser-wire.md) used a Python launcher
to extract Rust items and supplied both proof constructions. That test is
separate. The paired-only mode runs the compiled daemon and produces just
one construction. Relay bytes are not gas or SBF packet savings.

## Retain, restart, redeem

Use `scripts/check-pool5-preproduction market` on the private build
host with the variables in [retained service payments](pool5-retain-host.md).
`MARKET_NODE_TEST` selects the built Rust test binary. The command
requires the existing private paid-run directory and the corresponding
market-node executable. It does not copy credentials into the report.

The worker stops after saving its intent. The restarted operator submits
it. The host stops after committing and before returning its reply.
Recovery checks the original result after unrelated ledger growth. The
reserved withdrawal takes a separate signature, releases the ticket
and debits three units once. A further deposit advances the current
head. Replaying both decisions still returns the original pins. A cold
buyer recovers the same bill without moving the head. The ordinary
withdrawal reader refuses the retained receipt.

The SDK tracks exit capacity in its checkpoint. The policy admits three
additional leaves and two burns per retained operator ticket. A buyer's
refund still needs its own exit capacity. No general onward-payment
ticket release path or encrypted-signer end-to-end test is claimed.
The pre-existing Python compute observer was extended separately.
It is not the Rust host, does not authorize this test and is not run by
this command. These are application ledger decisions, not evidence that
a Lair, Anchorcall or Powercall executed this purchase.

## Ethereum withdrawal

Use the [funded exit prerequisites](pool5-exit-funded.md#reproduce-locally).
Set `ATOMIC_PLAN` to an absolute nonce-zero local S03 plan and
`DREGGFI_WASM_OUT` to the matching S03 wallet module directory. Set
`P3_DEPS` to the warm native P3 release dependencies. Run
`scripts/check-pool5-preproduction exit`.

In the [combined rehearsal](pool5-preproduction.json), an ordinary exit
cost 11,095,801 gas and the specialized exit cost 8,475,915 gas for the
same 739 test wei, saving 2,619,886 gas. A fresh dummy salt gave
8,467,709 gas. Fresh randomized packets account for differences from
the earlier funded comparison.

The [Rust builder](https://github.com/emberian/dregg-winter-workshop/blob/00589ff27/dreggference/scripts/exit_private_plan.rs) and
[Lean linker](../../dreggference/lean/Dreggference/Evm/ExitP.lean)
read the same pinned public graph. Rust issues the proof and exports the
opening data. The browser Wasm supplies the ordinary statement and
recovers balances. Node drives the test. Anvil executes the emitted
verifier, including the payment callback and vault writes. The dedicated
selector reveals the one-note exit. The new issuer does not have the
ordinary S03 disclosure screen. Do not use the fixture key adapter for
real credentials.

The profile originated in a Python layout experiment and the original
S03 deployment plan was prepared with existing Python tooling. Both
are frozen inputs to this rehearsal. Rebuilding those original inputs
from scratch is a different claim. The exit run itself uses neither a
Python circuit generator nor a Python transaction driver.

## Build scope

The full Rust relay and market test binaries were linked on the
workshop's private Linux host with rustc 1.99.1 and a private snapshot
of warm dependency artifacts. The market replay used the fault-injection
test configuration. Three ordinary daemon tests also passed without the
new feature. This is not a clean rebuild of all workspaces. A previous
offline Cargo attempt on the Mac lacked backon 1.7.0. No public Wasm
file, chain deployment or live wallet was changed.
