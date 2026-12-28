# A timed token vault in a child ledger

**Settlement limit.** This walkthrough proves the guest executions and runs the closing verifier. The three unwrapped proofs do not fit the standard closing child, so this run cannot settle on L1. For two signed deposits using a separate client proof and a wrapper, see [Bound programs](bound-programs.md#prove-two-signed-vault-deposits).

The [vault](../../rvlift/guests/src/timelock.rs) stores positions for many callers under one account commitment. A caller deposits SOL, a token, or both and chooses the first slot at which it can withdraw. More deposits can extend the lock. A partial withdrawal leaves the remaining position locked to the same caller. A full withdrawal frees its slot.

From a built workshop checkout, run `scripts/check-rvcfg-kv` on a build host. It compiles the [guest](../../rvlift/guests/src/bin/ssq_kv_vault.rs), registers the ELF, confirms that `--rvcfg-port-leg` and `--rvcfg-leg` refuse the KV guest, emits `--rvcfg-kv-leg` books for two token IDs, and runs the [Rust example and refusal tests](../../panzk/crates/panzk-ledger/src/solana_squared/step/kv/tests.rs). The example executes and proves a two-pair atomic transaction on token 77 (a deposit into one vault and a withdrawal from another sharing one registered room and bound account key) alongside a token 88 withdrawal in the same batch, and discharges all three `Shown::Bound` claims on `ClosingBook` lane 18 via `closing_book().run`. Each vault keeps its own sparse tree.

The three unwrapped claims took 11,556,680 arena words and 150,979 activations of region 7. The standard closing room allows 3,145,728 words and 4,608 activations. A successful `closing_book().run` checks the claims without enforcing that limit. It does not produce a closing proof.

The [wrapped example](../../panzk/crates/panzk-zkvm/examples/ssq_cpi_smoke/kv.rs) uses two deposits, each with a separate hiding predicate. On the worker build with 75 superblocks, the two proofs encoded to 8,115,834 and 8,116,126 bytes. Both passed node verification with 3,762 of 3,840 tree lanes. Recursive closing verified the expected post-transaction root with no outstanding claims. This uses the batch API. Check the room and wire sizes again for each new ELF, opening and predicate.

## Write a guest

The SDK is [kv_sdk.rs](../../rvlift/guests/src/kv_sdk.rs). Implement the same function for native planning and RV execution. This example increments a per-caller access counter without moving funds.

```rust
use rvguests::kv_sdk::{ContractCtx, Error, KvStore, Map};

fn count(ctx: &ContractCtx, db: &mut KvStore<'_>) -> Result<(), Error> {
    if ctx.lamports != 0 || ctx.amount != 0 { return Err(Error::Refused); }
    let id = u32::try_from(ctx.argument).map_err(|_| Error::Layout)?;
    let counts = Map::<u32, u64>::new();
    let old = counts.get(db, id)?.unwrap_or(0);
    counts.insert(db, id, old.checked_add(1).ok_or(Error::Value)?)
}

fn run() -> usize { rvguests::kv_contract::<1>(count) }
rvguests::entry!(run);
```

Use the guest entry attributes from the vault binary. A registration fixes the number of opened slots (1–8). The call names them in strictly increasing order. Read and write an opened slot as often as needed. An unopened slot is an error. Use disjoint slot ranges when implementing `Key` for different maps. A `Value` occupies four little-endian words. All zeroes mean absent, so use `remove` to clear a position. Occupied slots authenticate a full caller address. If two callers choose the same slot, the second must choose a vacant one.

The vault packs its position ID in the low 32 bits of `argument` and an absolute unlock slot in the high 32 bits. Withdrawals set the high half to zero. The example cannot create locks beyond slot 4,294,967,295. Gains are signed from the vault's point of view.

## Register and call

1. Build the ELF and derive `cfg.key` and `cfg.mosvk` with `rv-cfg-key`. Emit the state book with `panzk-verifier-emit --rvcfg-kv-leg cfg.key cfg.mosvk 1 77 vault.semstate`. The numeric arguments are the number of slots and the token ID. Use zero for SOL alone. Guests using `rvguests::kv_contract` embed the `SSQKV-CALLER-v01` ABI marker so `--rvcfg-port-leg` and `--rvcfg-leg` refuse accidental unauthenticated registration.
2. Load that book with [step::span::recursive::mosaic::kv::Program](../../panzk/crates/panzk-ledger/src/solana_squared/step/kv/proof.rs). Choose a fixed `SemTileCounts` room large enough for all supported branches. Record a representative proof in that room, write its `files()`, and run `panzk-verifier-emit --descriptor DIR`. Pin the descriptor from this local registration. Use `Registration::vk()` for the account key and `Store::default().root()` for a fresh account's commitment. Keep the tree available off chain.
3. Make a [Bundle](../../panzk/crates/panzk-ledger/src/solana_squared/step/kv.rs) from fresh salt and one to three intents. Every pair has two distinct accounts, a caller and its contract, with no repeated accounts across pairs. Under the current step book, all pairs in a single transaction share one non-native token ID beside SOL. Use separate bundles in the same batch for different token IDs. Each caller signs its own `signing_request` once, at the indicated nonce. The signed transaction commits to all the pairs, their order, amounts, assets, arguments and touched slots.
4. For each intent call `prepare` on the corresponding snapshot, then `Guest::record` in a fresh private directory. This runs `rv-cfg-wit --steps` and retains the trace. Call `Registration::leg` with the account's pinned key and fresh proof randomness. Supply the caller signatures and proofs to `Bundle::append` in intent order.
5. Prove the batch and pass its claims to `closing_book().run` with `Shown::Bound`. This is where the example stops. Keep the `Witness::after()` snapshots provisional until a closing proof verifies against the expected registry, instance, ledger roots and an empty remaining claim list. A refused batch leaves the old snapshots usable.

Each row adds 32 sibling digests and one intermediate root to the private arena. The guest's instruction and memory trace is separate and can be much larger. The [entry](../../panzk/lean/PanZk/Zkvm/SolanaSquaredKvLeg.lean) verifies both paths at the same index with the same siblings. The guest only reads and writes rows. The public statement has four terms, the two roots and 17 outputs regardless of the total number of positions. The proof is transparent to the batch maker. Keep witness directories private.

## Several assets and full keys

The [contract SDK](../../rvlift/guests/src/sdk/mod.rs) is for a contract that needs 64-bit namespaces with four-word keys, or that moves several assets in one transaction. [ssq_lending_swap](../../rvlift/guests/src/bin/ssq_lending_swap.rs) is a lending market with a constant-product pool written over it. Its rules are in [lending_swap.rs](../../rvlift/guests/src/sdk/lending_swap.rs).

`StorageCell<T>`, `StorageMap<K, V>` and `CallerCell<V>` read and write opened rows. The path of a row is the first word of a 256-bit hash of its namespace and key, in a tree of depth 64. A stored zero differs from an absent row. If two keys share a path, the second one cannot be stored.

`Context::mode` says which transaction binds the call. `Bundle` is the caller and contract pair described above. `Portfolio` is a signed [rights transaction](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SignedRights.lean). `portfolio_deltas` then lists what the contract gains or pays of each asset, and the call argument is the number of that transaction.

Emit the book with `panzk-verifier-emit --rvcfg-portfolio-kv-leg cfg.key cfg.mosvk SLOTS DELTAS ASSET DEST`, with 1 to 8 of each of slots and deltas. The guest embeds the marker `SSQKV-PORTFOL-01`, and the other registrations refuse it. `--rvcfg-wrap DEST` emits the book that verifies one such proof and states the same roots and outputs.

### Prove and close a lending borrow

The [lending test](../../panzk/crates/panzk-ledger/tests/rv_lending_wrap.rs) runs the real guest on a store with 100,000 positions. A borrow, swap, oracle update and liquidation size one shared room of 4,435 guest steps and 7,621,968 arena words. The test proves the **borrow** of 1,200 B against 1,000 A. It registers three slots, four deltas and asset zero. `RvCfgWrapper::new` checks entry 0 and publishes the same roots and all 17 outputs at entry 9.

Run this on a builder with the generated ledger artifacts, from the repository root.

```sh
(cd rvlift/lean && lake build rv-cfg-key rv-cfg-wit)
(cd panzk/lean && lake build panzk-verifier-emit)
cargo test --locked -p panzk-ledger --test rv_lending_wrap -- --ignored --exact lending_swap_through_closing --nocapture
```

Set `SSQ_LENDING_DIR` to a new private directory to keep the ELF, traces, statements, proofs and descriptor inputs. The two `--descriptor` directories are `pkv_inner` and `pkv_wrap`. The test pins both descriptor digests. Use its fixed keys and seeds only in tests.

On burst-3 the guest verifier descriptor took 2.835 seconds to emit. The 16 irregular entry copies remain explicit. Each of 8,192 lanes has six products with four words apiece (two operands and both result words). The test expands the 24 strided copies, checks all 196,624 pairs against the original layout and checks all 37 fixed words against the statement.

| Check on burst-3 | Used | Limit |
|---|---:|---:|
| Wrapped node call, bytes | 8,238,112 | 8,323,080 |
| Wrapped proof, tree lanes | 3,330 | 3,840 |
| Closing arena, words | 2,719,548 | 3,145,728 |
| Closing region 6, activations | 203,878 | 229,376 |
| Closing region 7, word checks | 3,159 | 5,120 |

The direct proof exceeded the node wire limit. The wrapped call passed the node receiver. The local and transmitted calls produced the same closing statement. Lane 18 checked the bound contract leg and lane 19 covered the six remaining claims. The closing proof left zero claims. The test verified the resulting `Opening1::EVERYDAY` root proof locally. It sends no transaction to Solana and changes no vault.

[SolanaSquaredPortfolioKvLegSound](../../panzk/lean/PanZk/Zkvm/SolanaSquaredPortfolioKvLegSound.lean) states what an accepted run of the book means. `portfolioKvBook_updates_store` gives the new store and leaves every other path unchanged. `portfolioKvBook_composes_with_rightsBook` says that the deltas the contract saw are those of the signed transaction, and that every asset sums to zero in it. The refinement of the RV64 steps to the guest's machine is not part of these theorems.
