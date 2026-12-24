# Pool5 after the first payment

**Follow-up.** [Pool5 as a spendable balance](pool5-next.md) extends this
rehearsal to four passkeys, up to three payees, automatic send selection,
scan-first receiving codes and incremental history. The figures below
record the earlier run.

**Keep the note rules and the general JoinSplit. Specialize expensive
operations and give the wallet real choices.** The existing S03 statement
already has two input positions, three outputs, one asset and a public
withdrawal. Previously the ETH wallet always supplied a dummy second
input and withdrew the entire real input. Both choices were in the
wallet, not the proof system.

## A browser can pay again

The [Chrome rehearsal](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/scripts/ethereum-wallet-check.mjs)
used three virtual WebAuthn authenticators, distinct local gas accounts,
the combined browser Wasm, and a fresh deployment of the Lean-generated
S03 verifier and ETH vault on Osaka Anvil. One unit below is 0.0001 test
ETH. The same 13 code and deployment checks run before spending.

1. Alice deposits 10, sends 6 to Bob with standard encrypted delivery and
   receives 4 in change. Another deposit gives her 1 more unit.
2. From the same chain snapshot Alice withdraws 4 and 1 separately,
   then in a separate branch withdraws 5 in one proof. Both branches
   restore the same two funded leaves before the continuing history.
   The wallet checks the exact destination balance net of the gas fee.
3. In the continuing history Alice privately sends the combined 5 to Bob.
   He now has two delivered notes worth 6 and 5. He combines them to pay
   Carol 9. All 11 units remain in custody. No intermediate withdrawal,
   new deposit, counterparty approval or joint proving session is needed.
4. Carol withdraws 3 and recovers 6 of encrypted change after publication.
   Carol then withdraws 6 and Bob withdraws his 2. All three wallets
   reopen with zero spendable balance, and the vault's ETH balance and
   liability are zero.

The driver navigates away and clears origin storage between recoveries,
retaining only each virtual device's resident passkey. It exercises a
lost provider response, confirmation after reload, wrong chain, changed
account, altered verifier code, wrong pool code, malformed proof or memo
and replay. Each spend is re-run at its actual pre-state before the
mutation controls. The [measurements](pool5-wallet.json) distinguish
alternative branches from the continuing history.

| Matched withdrawal branches | Gas |
|---|---:|
| Two single withdrawals | 22,132,326 |
| One two-note withdrawal | 11,067,310 |
| Saved | 11,065,016 |

The separate continuing history used 67,750,253 gas including two deposits,
three sends, three payouts and four root publications. Bob's onward
payment and publication together used 11,324,298 gas.
Carol's partial withdrawal and publication together used 11,358,306.
Setup, simulated chain changes and counterfactual branches are excluded.
A partial withdrawal is a disclosure choice. A later exit of the
remainder requires another proof.

The [spend builder](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/src/evm-wallet-spend.ts)
freezes the selected leaves and checks both owners, commitments, native
asset, positive amounts, positions and common scope, root, chain, vault
and block. The [UI](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/src/ethereum-wallet.tsx)
requires explicit selection and reviews the contributing indices,
payout, delivery mode and change. It re-finds the reviewed notes in
a fresh scan before proving. A second leaf may carry an identical
commitment if it is separately funded. The same index cannot be used
twice. There is no automatic consolidation policy.

A full payout still uses canonical empty output slots and the compact
cash-out event. A partial payout uses the ordinary delivery path, a
6,386-byte memo and three committed outputs. The proof binds the
actual destination and withdrawal. The residual can be spent after
publication. The full payout amount may be a distinctive sum, and
partial withdrawals can still be correlated by amount and timing.

## Privacy by observer

* **Someone with the receiving descriptor.** Standard DRGDISC2 envelopes
  carry a 16-bit routing hint derived from the public directory identifier
  and the fresh KEM ciphertext. Freshness stops byte equality across
  payments but a known descriptor still permits candidate matching.
  [Custody](../../panzk/crates/panzk-passkey/src/prf_custody.rs)
  documents this tradeoff. Randomizing the output order alone cannot
  remove that signal.
* **The receiving wallet.** The new pool-specific code begins with
  `dreggfi5-scan:` followed by the scope and the usual descriptor.
  It signals that this reader can try every slot. A different pool
  fails review. Keep the code private and confirm the owner fingerprint.
  The code contains the same public identity, not a new one-time key.
  Older clients cannot discover scan-mode notes. The new client reads
  both formats. For partial withdrawals choose the change format during
  review. Scan mode is preselected for that change.
* **A chain observer.** The sender shuffles the three output notes
  together with their delivery keys for ordinary transfers and partial
  payouts. It leaves RFQ1's negotiated payout slot alone. The scan
  marker is public and distinguishes this cohort. The gas account,
  pool, root, proof bytes and timing, both nullifiers and published
  commitments remain visible. Deposits expose amount, owner and salt.
  Withdrawals expose the payout and gas account. A recipient paying
  to publish the root can signal interest in the preceding transfer.
* **An RPC provider.** The reader still downloads the public history.
  It never requests a path or nullifier by private note identity. This
  does not hide IP, timing or public account queries. A trusted complete
  history remains necessary, especially for spent-marker completeness.
* **A proof observer.** S03's local disclosure checks and the
  [conditional privacy analysis](p3-salted-simulation.md) have limits.
  There is no general proof of zero knowledge, recipient anonymity,
  KEM key privacy or public indistinguishability of all spend shapes.

## What changed on the wire

[The EVM-only codec](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-scan-memo.ts)
preserves DRGUMEM1 length and framing. Before proving it checks the
three hints against the three actual encryption keys, changes every
inner magic to DRGSCAN1 and clears the two hint bytes in every slot.
The proof and log bind those exact transmitted bytes. No contract,
program key, encryption secret, MAC construction or nullifier changed.
The scan marker signals a wallet convention. The router only enforces
the outer memo binding. It cannot guarantee decryptability.

The receiver reconstructs a candidate DRGDISC2 envelope in a private
copy, using its own directory identifier at each slot. It uses the
ordinary KEM decapsulation and MAC checks, then checks ownership,
scope and the exact published output commitment. Local copies never
replace the public bytes during proof or event verification. The
[unit harness](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-scan-check.mjs)
tests real custody, all three slots, invalid markers, different owners,
wrong scope, altered encrypted data and mixed or duplicate inputs.

The wallet caches up to 8,192 hashes of negative trial decryptions
in memory per open session. Only the scope and wire bytes enter each
hash. Reopening, locking or disposing drops that cache. It retains no
positive notes, balances, paths or spent results. Every rescan still
checks the public log and current spends, including after reorgs.
The timing control uses 64 foreign memos under single-threaded Wasm
in Node, excluding network, leaf reconstruction and proof costs.
Median time over three warm passes was 0.73 ms with standard hints
versus 34.97 ms for local candidate reconstruction and trial decryption.
The wallet-level pass including cache-key hashing took 50.54 ms cold,
16.30 ms on repeat and 49.42 ms after locking and reopening. No timings
here bound mobile performance. Cold work is still linear in history.

## Separate the network decisions

1. **Ethereum.** Encourage onward payment and conscious input selection.
   Test a specialized one-note proof against exactly the existing
   owner, asset, commitment, index and scoped nullifier before sharing
   a vault with it. [Exit2](p3-exit.md) uses different note semantics.
   Its 7.81M receipt cannot be applied to these balances. The
   [Hankel checks](smallwood-hankel.md) concern part of a different
   argument. Price full openings, masking, routing and delivery together.
2. **Solana.** The native invoice experiment
   already demonstrated a fresh-wallet onward payment, independent
   exits and sponsorship. Its signal about real output count differs
   from fixed-envelope delivery. Measure signed bytes, peak CU,
   permanent account creation and recoverable rent separately. The
   Ethereum scan code is not a Solana address. A distinct route would
   need both senders and readers, and a recovery test on actual SBF.
3. **Native network.** Let Lair policy approve the exact effects and
   disclosure class through Anchorcalls and Powercalls. A shared
   proof should bind each authorized effect to the authenticated
   prefix, preserve public recovery material and leave an independent
   exit. The [recursive cycle](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle.rs)
   shows pinned history advancement. It has no automatic proof of private payment validity
   or hiding. Prioritize [common path updates](pool5-path-refresh.md)
   plus authenticated delivery and burn histories. Proof aggregation
   alone does not solve recovery or scan cost.

## Reproduce

Prepare both [combined S03 modules](p3-native-browser.md) in a private
directory and export DREGGFI_WASM_OUT. Use the local Chrome, Playwright,
Lean and Foundry toolchains. The wallet script can also take a matching
nonce-zero local plan and Wasm directory as positional arguments.

```sh
cd dreggference/web
export DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
node_modules/.bin/tsc --noEmit
node scripts/evm-select-check.mjs
node scripts/evm-scan-check.mjs "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
node scripts/evm-spent-check.mjs
node scripts/evm-discovery-check.mjs
node scripts/evm-deposit-check.mjs
node scripts/ethereum-wallet-check.mjs
```

No public release, external wallet or network submission is part of
these checks. Use only synthetic notes and credentials.
