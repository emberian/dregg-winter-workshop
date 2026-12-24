# Which Pool5 actions can the wallet actually request?

15 December 2026. These are local binary exports observed with
`WebAssembly.Module.exports` before the current rebuild. The first 16 hexadecimal
digits of each SHA-256 identify the inspected build.

| Binary | SHA-256 prefix | Pool5 entry points |
| --- | --- | --- |
| `target/wasm32-unknown-unknown/release/panzk_passkey_wasm.wasm` | `39b8050c289c5986` | Raw Pool5 C ABI |
| `dreggference/web/public/dreggfi_vault.wasm` | `61482a608350413e` | Raw Pool5 C ABI and browser adapters |
| `dreggference/web/public/dreggfi_vault_mt.wasm` | `ee4a1adc050c80a2` | Same named Pool5 operations as the single-threaded browser build |

The [raw ABI](../../panzk/crates/panzk-passkey-wasm/src/lib.rs) exports
`pool5_vault_open`, `pool5_vault_clear`, `pool5_vk_digest`,
`pool5_seal_discovery_memo`, `pool5_scan_discovery_memos`,
`pool5_prove_spend` and `pool5_verify_spend`. The optional
[bindgen facade](../../panzk/crates/panzk-passkey-wasm/src/pool5.rs)
is a distinct API. The [browser adapters](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/wasm/src/lib.rs)
also export `dw_prove_joinsplit`, `dw_scan_joinsplit_memos`,
`dw_seal_joinsplit_memo`, `dw_prove_coreceipt`, `dw_prove_poi` and
`dw_export_viewing_key`. A program exporting a method says nothing about
whether a particular deployment can accept its result.

## Before spending

* Check the exact deployed verifier and registered key digest. Flat JoinSplit
  D2 and D12 inflate to 1,328,536 and 2,820,976 WPRG bytes. The
  [payload encoder](../../dsig-v2/crates/dsig-solana-wire/src/prover.rs)
  adds eight bytes when the auxiliary table is empty. Only D12 exceeds the
  [2,790,000-byte SBF single-hash limit](../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs).
  The wallet's ordinary prover uses the flat digest. The native
  [SBF prover](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs)
  uses the segmented digest for this D12 key. Keep the prover and the
  pool's registered transcript together. A local self-check alone does
  not establish SBF acceptance.
* For a PayWord channel under the registered D2 or D12 profile use
  `Pool5PayWordChannelTerms::open_registered` before generating the chain
  and `Pool5SpendRequest::fund_registered_payword_channel` before proving
  the deposit. These limit the lease to 16 ticks and reserve its full price.
  Longer off-chain schedules need their own exit.
* A generic 8-to-1 consolidation witness can describe a depth-12 tree.
  Only D2 has an embedded consolidation proving key. Do not offer D12
  consolidation from that helper.

## Repeat the local export check

```sh
node - target/wasm32-unknown-unknown/release/panzk_passkey_wasm.wasm \
  dreggference/web/public/dreggfi_vault{,_mt}.wasm <<'JS'
const fs = require('node:fs'), crypto = require('node:crypto');
for (const file of process.argv.slice(2)) {
  const bytes = fs.readFileSync(file);
  const names = WebAssembly.Module.exports(new WebAssembly.Module(bytes))
    .map(e => e.name).filter(n => /^(pool5_|dw_)/.test(n));
  console.log(file, crypto.createHash('sha256').update(bytes).digest('hex'), names);
}
JS
```
