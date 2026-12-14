# Devnet daemon JSON contract

Binary digests, roots, note commitments, and public keys are hexadecimal unless a field explicitly ends in `_bytes` or `_frame`. Variable-length proof bytes, descriptors, and encrypted envelopes use standard base64. Amounts and slots are decimal strings wherever they can exceed JavaScript's safe integer range.

The daemon must remain on Solana Devnet, enable CORS for the app origin, and return JSON errors as `{ "error": "human-readable reason" }`.

## `GET /v1/status`

```json
{
  "network": "solana-devnet",
  "rpc_url": "https://api.devnet.solana.com",
  "dreggfi_program_id": "base58",
  "dsig_verifier_program_id": "base58",
  "pool5_pda": "base58",
  "spine_vault_pda": "base58",
  "assets": {
    "wsol": { "mint": "base58", "asset_id": "64 hex digits", "decimals": 9 },
    "usdc": { "mint": "base58", "asset_id": "64 hex digits", "decimals": 6 },
    "dregg": { "mint": "base58", "asset_id": "64 hex digits", "decimals": 9 }
  },
  "current_pool_root": "64 hex digits",
  "pool_scope": "64 hex digits",
  "pool_depth": 12,
  "leaf_count": 0,
  "spine_tip_height": 0,
  "spine_tree": { "pool_root": "64 hex digits", "leaf_count": 0 },
  "current_slot": "0",
  "clean_assoc_root": "64 hex digits",
  "bad_gap_root": "64 hex digits",
  "relayer_pubkey": "base58",
  "relayer_owner_root": "64 hex digits",
  "recent_txs": []
}
```

`asset_id` may be omitted when `mint` encodes the same 32 bytes. `current_slot` may be omitted when `rpc_url` supports `getSlot`. `recent_txs` entries use `tx_signature` and an optional `kind`.

## `GET /v1/sync?after=0&limit=512`

Returns bounded public pool state pages (`limit` clamped to `1..=2048`, plus `page_after`, `page_limit`, `next_cursor`, `has_more`) and discovery envelopes needed by a newly restored wallet:

```json
{
  "pool_root": "64 hex digits",
  "pool_scope": "64 hex digits",
  "pool_depth": 12,
  "leaf_count": 0,
  "spine_tip_height": 0,
  "clean_assoc_root": "64 hex digits",
  "bad_gap_root": "64 hex digits",
  "poi_depth": 6,
  "drgdisc2_memos": ["base64 envelope"],
  "paths": {
    "0": [{ "position": 0, "siblings": ["64 hex digits", "64 hex digits", "64 hex digits"] }]
  },
  "spent_nullifiers": ["64 hex digits"],
  "association_witnesses": [],
  "spine_tree": {
    "pool_root": "64 hex digits",
    "leaf_count": 0,
    "clean_assoc_root": "64 hex digits",
    "bad_gap_root": "64 hex digits",
    "paths": {},
    "association_witnesses": [],
    "drgdisc2_memos": ["base64 envelope"]
  }
}
```

The top-level `pool_root`, `leaf_count`, `paths`, `association_witnesses`, and `drgdisc2_memos` describe the `DRGPOOL5` tree and match the on-chain `Pool5State` leaf for leaf. Outputs of `layerless_spine` settlements never enter `DRGPOOL5`; they live in a separate spine tree whose indices start at 0, served under `spine_tree`. A note discovered from a `spine_tree.drgdisc2_memos` envelope is opened with `spine_tree.paths` and proven against `spine_tree.pool_root`, and its Proof-of-Innocence uses `spine_tree.clean_assoc_root` / `spine_tree.bad_gap_root` and `spine_tree.association_witnesses`.

A path may alternatively be one packed base64 value (`97 × depth` bytes). Each association witness contains:

```json
{
  "deposit_leaf_idx": "0",
  "note_cm": "64 hex digits",
  "assoc_leaf_idx": "0",
  "clean_path": [],
  "bad_gap_lo": "0",
  "bad_gap_hi": "18446744073709551615",
  "gap_slot_idx": "0",
  "gap_path": []
}
```

Paths must be arrays of the same 4-ary step objects used by `paths`. Both clean and gap paths are required for `Both` mode.

## `POST /v1/devnet/faucet`

Rate-limited Devnet-only faucet route (5 drips / 60s per recipient). Request:

```json
{ "ownerRoot5": "64 hex digits", "asset": "usdc", "amount": "25000000" }
```

Response:

```json
{
  "tx_signature": "base58 signature",
  "leaf_index": "0",
  "pool_root": "64 hex digits"
}
```

The app constructs `https://explorer.solana.com/tx/<signature>?cluster=devnet` locally.

## `POST /v1/intent/swap`

The request contains public owner/receive handles, human-readable asset keys, canonical `terms_bytes`, the fill secret needed by the solver, the self-verified `coreceipt_proof`, and routing policy:

```json
{
  "ownerRoot5": "64 hex digits",
  "receive_descriptor": "base64 1728-byte descriptor",
  "sell_asset": "wsol",
  "buy_asset": "usdc",
  "terms": {
    "sell_mint": "base58",
    "buy_mint": "base58",
    "total_sell": "1",
    "start_min_buy": "2",
    "end_min_buy": "1",
    "auction_start_slot": "100",
    "auction_end_slot": "200",
    "expiry_slot": "1400",
    "min_lot": "1",
    "receive_precommit": "64 hex digits",
    "owner_root": "64 hex digits",
    "nonce": "64 hex digits"
  },
  "terms_bytes": "base64 280 bytes",
  "fill_secret": "64 hex digits",
  "coreceipt_proof": {
    "depth": 12,
    "security_tier": "Standard128",
    "vk_digest": "64 hex digits",
    "statements_root": "64 hex digits",
    "batch_count": 1,
    "statement": {},
    "proof_bytes": "base64",
    "proof_encoding": "base64"
  },
  "allow_dark_cow_netting": true,
  "settlement_mode": "atomic_flash_swap"
}
```

The daemon checks internal netting first when enabled, then executes the atomic `FlashBegin → Swap → FlashSettle` route. Response fields are `tx_signature`, `sold_amount`, `buy_delivered`, `buy_proceeds_cm`, and `drgdisc2_memo`. Atomic flash-swap proceeds are inserted by `FlashSettle` into `DRGPOOL5`. Dark CoW netting settles inside the daemon with no on-chain insert, so netted proceeds (`proceeds_leaf_index`, `peer_proceeds_leaf_index`, `output_tree: "layerless_spine"`) and their memos live in the `spine_tree` section of `/v1/sync`.

## `POST /v1/relay/joinsplit`

```json
{
  "joinsplit": {
    "depth": 12,
    "security_tier": "Standard128",
    "vk_digest": "64 hex digits",
    "statements_root": "64 hex digits",
    "batch_count": 1,
    "statement": {
      "pool_root": "64 hex digits",
      "pool_scope": "64 hex digits",
      "nf0": "64 hex digits",
      "nf1": "64 hex digits",
      "cm_out0": "64 hex digits",
      "cm_out1": "64 hex digits",
      "pub_asset": "64 hex digits",
      "public_withdraw_amount": "0",
      "relayer_fee": "100",
      "relayer_recipient_binding": "64 hex digits",
      "poi_link_commit0": "64 hex digits",
      "poi_link_commit1": "64 hex digits"
    },
    "proof_bytes": "base64",
    "proof_encoding": "base64"
  },
  "memo_hash": "64 hex digits",
  "drgdisc2_memos": ["base64 output-0 envelope", "base64 output-1 envelope"],
  "association_proofs": [],
  "poi_mode": "Both",
  "settlement_mode": "layerless_spine",
  "relayer_fee": "100",
  "public_withdraw_amount": "0",
  "expected_leaf_index": "0"
}
```

Each association proof has `depth`, `profile: "Qrom128"`, `statement`, `proof_bytes`, `proof_encoding: "base64"`, and `locally_verified: true`. Its statement includes `pool_scope`, `bus_schema`, `poi_link_commit`, `clean_assoc_root`, `bad_gap_root`, and `mode`.

The daemon must verify both proofs and their two JoinSplit bus links, the memo hash, relayer binding, roots, nullifiers, and tier. It must reject the request if `expected_leaf_index` is no longer the next insertion index of the tree the outputs land in; otherwise output memo leaf metadata would be ambiguous under concurrent deposits. `settlement_mode` is `layerless_spine` or `direct_l1`. `direct_l1` outputs land in `DRGPOOL5` (`expected_leaf_index` = `leaf_count`); `layerless_spine` outputs land in the spine tree (`expected_leaf_index` = `spine_tree.leaf_count`). `layerless_spine` may spend inputs proven against either a `DRGPOOL5` root or a spine root; `direct_l1` only against a `DRGPOOL5` root.

Response:

```json
{
  "tx_signature": "base58 signature",
  "poi_verified": true,
  "settlement_mode": "layerless_spine",
  "output_tree": "layerless_spine",
  "out0_leaf_index": "0",
  "out1_leaf_index": "1",
  "output_tree_root": "64 hex digits"
}
```

`output_tree` is `pool5_l1` for `direct_l1`.

## `POST /v1/payword/open` & `POST /v1/payword/inference`

Channels must first be anchored to a real deposited pool leaf via `POST /v1/payword/open` (`tab_id`, `allowance_id`, `pay_root`, `chain_id`, `ownerRoot5`, `funding_leaf_index`, `funding_note_cm`, `max_ticks`, `unit_price`), then ticked via `POST /v1/payword/inference`:

```json
{
  "tick_frame": "base64 108-byte DTIK0001 frame",
  "tick": 1,
  "tab_id": "64 hex digits",
  "allowance_id": "64 hex digits",
  "pay_root": "64 hex digits",
  "chain_id": "64 hex digits",
  "max_ticks": 1024,
  "unit_price": "1",
  "ownerRoot5": "64 hex digits",
  "receive_precommit": "64 hex digits",
  "model": "Devnet-Toy-Ternary-64x64",
  "prompt": "text",
  "prove": "stapled"
}
```

The daemon verifies strict monotonic tick progression against the persisted funded channel and performs the requested toy-ternary inference with verifiable sumcheck round polynomials. Return `token_output`, optional `tx_signature`, and an explicit `receipt_verified` boolean plus the `receipt` object. The UI displays a verified badge only for `receipt_verified: true` (or `receipt.verified: true`).

## `POST /v1/admin/sanction`

Authenticated operator sanctions route (`Authorization: Bearer <admin_token>`) that inserts `deposit_leaf_idx` into `BadDepositGapTree` and persists across restarts.

## `POST /v1/fiat/escrow` & `GET /v1/receipt/<pickup_token>`

- `POST /v1/fiat/escrow` registers a maker's shielded fiat/Web2 HTTPS `CoReceipt` escrow pinned to a `(t, N)` post-quantum `pqtlsn` notary committee (`ML-DSA-87`, `ML-DSA-44`, `JortsEv80`). Neither the escrow note nor the USDC proceeds of its `pqtlsn` settlement are inserted into `DRGPOOL5`; both live in the spine tree (`escrow_tree` / `output_tree` are `"layerless_spine"`, and the proceeds memo is served under `spine_tree.drgdisc2_memos`).
- `GET /v1/receipt/<pickup_token>` retrieves deferred large onion responses that exceed the hard `2048 B` `AffineSurbEnvelope` cell width.

## `POST /v1/onion/submit`

Submits a gasless `Pool5JoinSplit`, `ShieldedCoReceipt` swap, `PqTlsnFiatCoReceipt`, or `WibeClaim` request through a 3-hop `dregg-onion` (`ML-KEM-768 + Decaf448`) Sphinx/HORNET envelope carrying a single-use `180 B` `AffineSurbEnvelope` return ticket (`reply_payload_len <= 2048`, `0` IP-to-nullifier correlation) with bounded multi-tick sliding replay protection:

```json
{
  "mode": "compact_forward_3hop",
  "packet_wire_b64": "base64 CompactForwardPacket wire bytes"
}
```

When `mode` is `"worker_sealed"` (exit-hop relay delivery), also supply `"tick_id"` and `"cohort_id"`. The inner `DRGON1` plaintext selects route `1` (`/v1/relay/joinsplit`) or route `2` (`/v1/intent/swap`). The settled JSON receipt is padded to the fixed reply cell width, sealed into the `180 B` `AffineSurbEnvelope`, and returned as an `AffineBackwardPacket`:

```json
{
  "ok": true,
  "mode": "compact_forward_3hop",
  "surb_mode": "SingleMac180B",
  "surb_bytes": 180,
  "reply_packet_wire_b64": "base64 AffineBackwardPacket wire bytes",
  "ip_correlation": "zero"
}
```
