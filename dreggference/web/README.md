# DreggFi Devnet web wallet

A self-contained Vite + strict TypeScript frontend for hardware-passkey custody, DRGPOOL5 note discovery, CoReceipt atomic swaps, gasless 2×2 JoinSplit sends with linked association proofs, and PayWord inference ticks.

## Run

```sh
npm install
npm run dev
```

Open `http://127.0.0.1:5173`. The daemon defaults to `http://127.0.0.1:47920`; override it without rebuilding:

```text
http://127.0.0.1:5173/?api=https://your-devnet-daemon.example
```

Only HTTP(S) URLs without embedded credentials are accepted. The daemon must allow cross-origin browser requests. See [API.md](./API.md) for the browser's JSON contract.

## Production build

```sh
npm run build
npm run preview
```

`npm run build` runs `tsc --noEmit` before Vite. Deploy `dist/` with a MIME type of `application/wasm` for `.wasm` files and preserve the Content Security Policy in `index.html`.

Serve every response with `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp` (the Vite dev and preview servers already do). Those two headers make the page cross-origin isolated, which is what lets the wallet prove on several threads; without them it proves on one.

## Browser vault

The committed `public/dreggfi_vault.wasm` and `public/dreggfi_vault_mt.wasm` are the actual protocol implementation, not a JavaScript substitute. To rebuild both from the adjacent protocol sources (stable Rust, no nightly):

```sh
rustup target add wasm32-unknown-unknown wasm32-wasip1-threads
npm run build:wasm
npm run build
```

- `dreggfi_vault.wasm` (`wasm32-unknown-unknown`, `+simd128`) runs in the page on one thread, in any browser.
- `dreggfi_vault_mt.wasm` (`wasm32-wasip1-threads`, `+simd128` on top of the target's atomics, bulk memory and mutable globals) is loaded when the page is cross-origin isolated. A module worker owns it and its shared memory, and starts `2 × threads + 2` thread workers before the first call, with `threads = min(navigator.hardwareConcurrency, 8)`. The provers' parallel stages run there: the `Pool5JoinSplit` encoding, Merkle and fold stages, the persistent worker pool, and the two PoI statements side by side. `src/wasi-threads.ts` supplies the few WASI calls the Rust standard library makes, plus `thread-spawn`. If the threaded vault fails to start, the page falls back to the single-threaded one. The status pill shows which vault is running (`MT · 8 threads` or `ST · SIMD128`).
- `#lab` → **Browser Prover** times both vaults on the same proofs in this browser (dummy-input witnesses, so no daemon is needed).

The thin adapter in `wasm/` only packs linear-memory fields. It calls `WasmPool5Vault` for custody, memo scanning, spend and JoinSplit proving, and scoped viewing-key export. The PoI adapter compiles the exact association-proof source module and uses its Lean-emitted circuits with independent WebCrypto entropy and Qrom128. It locally verifies each proof before returning bytes.

## Custody and privacy

- Real unlock uses WebAuthn `navigator.credentials.create` and `navigator.credentials.get` with `prf.eval.first`.
- Only the public credential ID is stored in `localStorage`. PRF output, spend keys, and viewing keys are not persisted.
- The PRF buffer is zeroed after opening the WASM vault. Locking clears both vault and PayWord session state.
- The explicitly labeled **Devnet Demo Passkey Fallback** is available only when `navigator.webdriver` is true. It is a random test identity, not hardware custody.
- Recipient descriptors are validated in WASM before notes are sealed to them.
- The relay receives public statements, proofs, and encrypted memos—not bus salts or dummy-input indicators.
- The audit dialog downloads read-only `vk_audit` JSON restricted by scope, epochs, and direction. It cannot spend or derive nullifiers.
- Balances are sums of authenticated, unspent standard notes found by the local DRGDISC2 scanner. Typed intent and channel notes are not counted as ordinary balances.

## Verification claims

The UI never creates transaction signatures or verification verdicts. Explorer links are constructed only from syntactically valid signatures returned by the daemon. A PoI badge requires `poi_verified: true`; an inference success badge requires an explicit verified receipt.

Proof duration is measured with `performance.now()` and displayed as observed. The `<75 ms` association-proof figure is a target, not a hard-coded measurement. Browser runtime and hardware determine whether it is met.

All spending operations fail closed when assets, pool scope/root, note paths, association witnesses, or relay parameters are missing.
