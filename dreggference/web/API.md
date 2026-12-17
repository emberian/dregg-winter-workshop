# Devnet daemon JSON contract

Binary digests, roots, note commitments, and public keys are hexadecimal unless a field explicitly ends in `_bytes` or `_frame`. Variable-length proof bytes, descriptors, and encrypted envelopes use standard base64. Amounts and slots are decimal strings wherever they can exceed JavaScript's safe integer range.

The daemon must remain on Solana Devnet, enable CORS for the app origin, and return JSON errors as `{ "error": "human-readable reason" }`.

## `GET /v1/status`

```json
{
  "network": "solana-devnet",
  "min_security_tier": "Everyday80",
  "rpc_url": "https://api.devnet.solana.com",
  "dreggfi_program_id": "base58",
  "dsig_verifier_program_id": "base58",
  "pool5_pda": "base58",
  "pool_id": "64 hex digits",
  "direct_joinsplit_vk_digest": "64 hex digits",
  "spine_joinsplit_vk_digest": "64 hex digits",
  "coreceipt_funding_vk_digest": "64 hex digits",
  "atomic_swap_available": true,
  "atomic_swap_change": "DRGJSM03",
  "assets": {
    "wsol": { "mint": "base58", "asset_id": "64 hex digits", "decimals": 9 },
    "usdc": { "mint": "base58", "asset_id": "64 hex digits", "decimals": 6 },
    "dregg": { "mint": "base58", "asset_id": "64 hex digits", "decimals": 9 }
  },
  "current_pool_root": "64 hex digits",
  "pool_scope": "64 hex digits",
  "pool_depth": 12,
  "leaf_count": 0,
  "spine_tree": { "pool_root": "64 hex digits", "leaf_count": 0 },
  "current_slot": "0",
  "clean_assoc_root": "64 hex digits",
  "bad_gap_root": "64 hex digits",
  "relayer_pubkey": "base58",
  "relayer_owner_root": "64 hex digits",
  "recent_txs": [],
  "pqtlsn_seats": {
    "seat_pins": ["64 hex digits"],
    "seat_pins_digest": "64 hex digits"
  },
  "fiat_escrows": { "total": 0, "pending": 0 },
  "cross_layer_spent_l1_nullifiers": 0
}
```

`pqtlsn_seats` is the daemon's pinned notary seats: the SHA3-256 of each seat's ML-DSA-87 key, in seat order (from `config.json`'s `pqtlsn_seat_pins_hex`, or three devnet seats whose ML-DSA-87 seeds are `0600` keyfiles `pqtlsn_notary_seat_{i}.key` in the state directory), and their digest, which a statement's `seat_keys` must equal. `cross_layer_spent_l1_nullifiers` counts `DRGPOOL5` note nullifiers spent by settlements that never reach `DRGPOOL5`.

The browser derives the canonical pool address from `pool_id` and the pinned
Devnet program. It checks the scope using Devnet genesis and compares the
announced verification keys with its own Wasm circuits. A missing, null or
mismatched digest disables that route. Direct JoinSplit uses the segmented
Solana digest for oversized keys. Spine uses the flat host digest. Atomic
swaps also require `atomic_swap_available: true` and `atomic_swap_change: "DRGJSM03"`.
The browser checks these fields again after proving. The relay checks the
on-chain registrations. These status fields are its report.

`min_security_tier` is the relay floor for both Pool5 sends and swap funding.
The demo prefers `Everyday80` and supports explicit `Standard128`. Missing
floor metadata defaults to Standard128 in the browser. Both requests include
the actual tier returned by the prover. PoI has a separate Qrom128 pin.

`asset_id` may be omitted when `mint` encodes the same 32 bytes. Browser swaps require a fresh `current_slot` from the relay before and after proving. If the slot is missing, moves backwards or exceeds the expiry, the wallet stops without following `rpc_url`. `recent_txs` entries use `tx_signature` and an optional `kind`.

## `GET /v1/sync?after=0&limit=512`

Returns bounded public pool state pages (`limit` clamped to `1..=2048`, plus `page_after`, `page_limit`, `next_cursor`, `has_more`) and discovery envelopes needed by a newly restored wallet:

```json
{
  "pool_root": "64 hex digits",
  "pool_scope": "64 hex digits",
  "pool_depth": 12,
  "leaf_count": 0,
  "clean_assoc_root": "64 hex digits",
  "bad_gap_root": "64 hex digits",
  "poi_depth": 6,
  "drgdisc3_pairs": [],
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
    "drgdisc3_pairs": [],
    "drgdisc2_memos": ["base64 envelope"]
  }
}
```

The top-level `pool_root`, `leaf_count`, `paths`, `association_witnesses`, and `drgdisc2_memos` describe the `DRGPOOL5` tree and match the on-chain `Pool5State` leaf for leaf. Outputs of `layerless_spine` settlements never enter `DRGPOOL5`; they live in a separate spine tree whose indices start at 0, served under `spine_tree`. A note discovered from a `spine_tree.drgdisc2_memos` envelope is opened with `spine_tree.paths` and proven against `spine_tree.pool_root`, and its Proof-of-Innocence uses `spine_tree.clean_assoc_root` / `spine_tree.bad_gap_root` and `spine_tree.association_witnesses`.

The relay serves ordered JoinSplit output pairs under
`drgdisc3_pairs` in each tree. The entry belongs to the page containing
its first leaf. The page includes both paths even if the second leaf falls
on the next page. For example, a pair appended at positions 7 and 8 has
the following form.

```json
{
  "first_leaf_index": "7",
  "cm_out0": "64 hex digits",
  "cm_out1": "64 hex digits",
  "memo_hash": "64 hex digits",
  "tx_signature": "transaction signature",
  "memos": ["base64 output-0 frame", "base64 output-1 frame"]
}
```

Use the two actual paths against that tree's root. Check the ordered pair
hash, tree and slot, then check the opened payload against the scope,
both commitments and the note commitment in its slot. Derive each
nullifier at the actual index, here 7 or 8. Read all pages of a single
snapshot before reporting balances. Restart the scan if the snapshot
changes.

The same format carries encrypted swap change. The relay marks these
pairs with `"atomic_swap": true` so the wallet can omit them from its
list of recovered sends. The wallet applies the same checks to every pair.
Here the pair’s `cm_out0` and `cm_out1` correspond to funding outputs
`cm_out1` and `cm_out2`. The funding order itself precedes the pair.

An inclusion path establishes membership relative to the supplied root.
Authenticating the root and the append transaction independently requires
a trusted source of settlement state. The devnet wallet relies on the
daemon's view. A spine record is local to that ordering domain.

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
{
  "ownerRoot5": "64 hex digits",
  "receive_descriptor": "base64 1728-byte public descriptor",
  "pool_scope": "64 hex digits",
  "asset": "usdc",
  "amount": "25000000",
  "note_salt": "48 hex digits"
}
```

Response:

```json
{
  "tx_signature": "base58 signature",
  "leaf_index": "0",
  "pool_scope": "64 hex digits",
  "note_cm": "64 hex digits",
  "drgdisc2_memo": "base64 envelope",
  "pool_root": "64 hex digits"
}
```

The relay requires a descriptor matching `ownerRoot5` to encrypt the delivery.
The wallet draws `note_salt` (24 random bytes). The relay deposits exactly
`standard(mint, amount, ownerRoot5, note_salt)`, so the wallet knows the
opening before the reply and checks `note_cm` against its own commitment.
Opcode 97 publishes the full preimage on chain in either case.
The deposit itself is public. The browser checks the returned scope, scans
the public feed, and checks the matching note and inclusion path against the
relay snapshot. The app constructs `https://explorer.solana.com/tx/<signature>?cluster=devnet` locally.

## `POST /v1/intent/swap`

The browser funds a new order with a fixed minimum and fills it in the
same Devnet transaction. Anyone can read the order terms, including the
owner root, receive handle, mints, limits and expiry, along with the fill
amounts. Repeated use of the same owner root links those orders. The relay
also receives the descriptor, fill secret and order salt, and constructs
the proceeds note. The wallet encrypts the change and fee notes locally.

```json
{
  "receive_descriptor": "base64 1728-byte descriptor",
  "sell_asset": "wsol",
  "buy_asset": "usdc",
  "terms_bytes": "base64 280 bytes",
  "fill_secret": "64 hex digits",
  "order_salt": "48 hex digits",
  "memo_hash": "64 hex digits",
  "drgdisc3_memos": ["base64 change frame", "base64 fee frame"],
  "coreceipt_proof": {
    "depth": 12,
    "security_tier": "Everyday80",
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
      "cm_out2": "64 hex digits",
      "pub_asset": "64 zeroes",
      "pub_out": "0",
      "binding": "64 hex digits"
    },
    "proof_bytes": "base64",
    "proof_encoding": "base64"
  },
  "settlement_mode": "atomic_flash_swap"
}
```

Use the canonical [CoReceipt terms](../crates/dreggference-wire/src/coreceipt_flash.rs)
and a fresh 24-byte order salt. The last 32 bytes of the terms are
`keccak256("DRGPOOL5/SWAP-DESCRIPTOR/v1" || order_salt || receive_descriptor)`,
using decoded bytes. This binds the proceeds encryption key as well as
the owner root. The browser omits duplicate JSON terms and owner fields.

Seal the change and zero-value fee note to the maker in two ordered
Pool5 L1 frames, including for an exact spend. Use the [JoinSplit memo
hash](../crates/dreggference-wire/src/pool5_joinsplit.rs) over both decoded
frames as the final argument to `pool5_spend_binding` for opcode 98.
The other arguments are program, pool ID, relayer, zero token account
and zero decimals. The funding spend pays nothing publicly; a public
withdrawal is a direct JoinSplit (below). The relay can check
the framing and binding. Only the wallet checks that the encrypted notes
open its intended funding commitments.

The wallet saves only the order commitment before submitting. It checks
the returned `order_id` against `cm_out0`, then looks for the proceeds and
both encrypted outputs in the relay snapshot before clearing that reference.
A lost reply leaves the order pending review. There is no plaintext retry.
The current browser route is `Spend → FlashBegin → Swap → FlashSettle`. Response fields are `tx_signature`, `sold_amount`, `buy_delivered`, `buy_proceeds_cm`, and `drgdisc2_memo`. Atomic flash-swap proceeds are inserted by `FlashSettle` into `DRGPOOL5`. The relay keeps no order book and holds no maker's fill secret: `settlement_mode` must be `atomic_flash_swap`. Two wallets trading with each other prove both legs themselves under RFQ (opcode 115).

## `POST /v1/relay/joinsplit`

A [v3 frame](../crates/dreggference-wire/src/pool5_discovery.rs) is
`DRGJSM03 || tree:u8 || slot:u8 || DRGDISC2 envelope`. Tree 0 is
`pool5_l1` for `direct_l1`. Tree 1 is `layerless_spine` for
`layerless_spine`. Slots are 0 and 1 in that order. Each frame is 2,136
bytes, including a 2,126-byte envelope. Use the two complete decoded
frames in `pool5_joinsplit_memo_hash` and in the JoinSplit proof.
A later append
on the output tree may change placement without requiring a new memo.
Input membership, current association roots, scope and unspent nullifiers
are still required.

```json
{
  "joinsplit": {
    "depth": 12,
    "security_tier": "Everyday80",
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
  "output_tree": "pool5_l1",
  "drgdisc3_memos": ["base64 output-0 frame", "base64 output-1 frame"],
  "association_proofs": [],
  "poi_mode": "Both",
  "settlement_mode": "direct_l1",
  "recipient": "64 hex digits",
  "input_tree": "pool5_l1",
  "relayer_fee": "100",
  "public_withdraw_amount": "0"
}
```

A JoinSplit of `DRGPOOL5` notes settles only as `direct_l1` (opcode 103),
which is the default `settlement_mode`: set `output_tree` to `pool5_l1`. Set `target_chain_scope` to the pool scope.
Bind the public `recipient` to the relayer public key even for a zero
withdrawal and include it in hexadecimal. The private recipient is the
owner of the first output. Use the direct key and transcript to generate
the proof. The relay requires both association checks.

A public withdrawal is the same direct request with a nonzero
`public_withdraw_amount` (in the statement and at the top level) and
`recipient` set to the Solana wallet that receives it. Opcode 103 pays
that amount from the pool's asset vault to the token account the
recipient owns, and the fee to the relayer's; the proof binds recipient,
relayer, both amounts and the memo hash, so a different payout account
fails the receipt check on chain. The relay creates either token account
if it is missing. The browser seals both outputs to itself (a zero note
and the change) and reads the payout back from a public Devnet RPC.
`layerless_spine` refuses a nonzero `public_withdraw_amount` with HTTP
400: the relay ledger has no payout. The settled transaction is listed in
`recent_txs` as `withdraw_direct_l1`.

Before a `direct_l1` settlement, a swap funding spend, a swap's proceeds and a
faucet deposit, the relay publishes the encrypted frames on chain (opcodes
122 and 123): the program checks them against `memo_hash` and logs
`["DRGMEMO1", memo_hash, count || (len || frame)*]` in the pool's history.
Every append logs `["DRGLEAF1", leaf_index_le4, commitment]` and every spent
marker `["DRGNULL1", nullifier]`. A relay on an empty ledger rebuilds its
whole ledger from these logs before it serves, and the wallet can find its
notes from them with no relay.

The WIBE `sweep_and_graduate` action uses this same ordered pair and
memo hash in the claim body, an SBF-form proof, the bound `recipient`
and `output_tree` set to `pool5_l1`: it settles with opcode 103 like a
`direct_l1` send. Its recipient directory and escrow checks also apply.

Each association proof has `depth`, `profile: "Qrom128"`, `statement`, `proof_bytes`, `proof_encoding: "base64"`, and `locally_verified: true`. Its statement includes `pool_scope`, `bus_schema`, `poi_link_commit`, `clean_assoc_root`, `bad_gap_root`, and `mode`.

The daemon must verify both proofs and their two JoinSplit bus links, the memo hash, relayer binding, roots, nullifiers, and tier. The sender specifies the destination tree and binds the two ordered outputs. The relay assigns the real positions after inclusion. `settlement_mode` selects the destination. `direct_l1` appends to `pool5_l1` on chain; `layerless_spine` appends to the relay ledger's `layerless_spine` tree with no transaction (the response has `tx_signature: null` and `settled_on_chain: false`). `layerless_spine` spends only spine-tree notes and refuses `DRGPOOL5` inputs with HTTP 400; `direct_l1` spends only `DRGPOOL5` notes. The optional `input_tree` (`pool5_l1` or `layerless_spine`) declares which; it must hold `pool_root`, and it is required when both trees share `pool_root` (two empty trees).

Nullifiers are exclusive across layers. `DRGPOOL5` records the nullifiers of every `direct_l1` spend as on-chain markers. The relay ledger records spine-tree spends, and the `DRGPOOL5` nullifiers that a fiat escrow funding spent there (cross-layer spends, refused on every route with `409`); `DRGPOOL5` cannot see those, so they exist only in `ledger.json`. The relay sends no `ZkSpineVault` instruction.

Response:

```json
{
  "tx_signature": "base58 signature",
  "poi_verified": true,
  "settlement_mode": "layerless_spine",
  "output_tree": "layerless_spine",
  "out0_leaf_index": "0",
  "out1_leaf_index": "1",
  "output_tree_root": "64 hex digits",
  "public_withdraw_amount": "0"
}
```

`output_tree` is `pool5_l1` for `direct_l1`.

Save the request's `memo_hash` before sending. If confirmation succeeds
but the relay cannot verify placement (HTTP 502) or commit its mirror
(HTTP 500), the error includes `tx_signature`, `tx_status: "confirmed"`
and `mirror_status: "reconciliation_required"`. It omits output positions
and the root. Confirmation here is the relay's report at Solana's
confirmed commitment. The spine tip can still be challenged.

A confirmation timeout with a known signature returns HTTP 502 with
`tx_signature` and `tx_status: "unknown"`. Even a lost response can
correspond to a transaction that lands. Check the signature independently
when available and look for the memo hash in a fresh sync before retrying.
A missing pair alone cannot rule out a spend. The wallet keeps the
reference and shows the signature when supplied. Cipherclerk callers can
read the error payload in `ApiError.details`.

## Share one selected receiving address with a delegated agent

In **Send**, pin the recipient after checking its fingerprint with the intended person. Select that saved recipient. The local alias belongs to this wallet session and does not establish a global identity. Locking or reloading clears the pins.

The page can pass just one method to an agent that needs to prepare a draft. Keep the agent in a separate execution context and forward only this action and its approved result. Code running directly in the wallet page already has access to the DOM and the broader page API. A JavaScript object alone cannot isolate it.

```ts
// Wallet host. Expose only this method across the agent boundary.
const bridge = window.cipherclerk;
if (!bridge?.capabilities().routes.includes("selected_contact")) throw new Error("Selection unavailable");
const recipientRead = Object.freeze({
  requestSelectedContact: bridge.requestSelectedContact,
});
```

`requestSelectedContact()` takes no arguments. Each call asks the human before it releases a public receiving descriptor. The user sees the name, owner root and current pool scope. Approval allows the caller to retain that address. The method does not submit anything, authorize a payment or emit a contact event.

On approval the caller receives an immutable object with four string fields.

| Field | Meaning |
| --- | --- |
| `format` | `drg-pool5-descriptor-v1` |
| `rawBase64` | The validated 1,728-byte public receiving descriptor |
| `ownerRoot5` | The receiving owner's 32-byte root, in hex |
| `poolScope` | The selected pool's 32-byte scope, in hex. Match it to the intended deployment before preparing a draft. |

The method exposes neither an alias lookup nor a contact list. Manual entry, a changed descriptor, a missing scope, a locked wallet, a stale selection and simultaneous approval requests are refused. A denied request leaves the selection local. On refusal let the user review the destination before asking again. A prior approval never applies to a new lookup.

`capabilities().routes` includes `selected_contact` when the wallet provides selection support, independent of whether any contact is pinned. Test the bridge with `node scripts/bridge-check.mjs`. Add `--vault` to exercise the local Wasm vault and session contact book using public test identities.

## Cipherclerk and WIBE recovery

The browser installs [`window.cipherclerk`](src/cipherclerk.ts). Its route names describe the client surface. They do not guarantee that the configured daemon is reachable or that a request can settle. The bridge forwards wallet-built artifacts and exposes no signing keys.

| Method | HTTP contract |
| --- | --- |
| `wibe.cohort()` | Read the `wibe_cohort` metadata on `GET /v1/status`. Expect `format: "DRGWIBE1"`. The response contains the public key digest and length, not the full key. |
| `wibe.deposit(request)` | `POST /v1/wibe/deposit` with the condition, asset and amount. Preserve the returned escrow ID when the deposit uses WIBE. |
| `wibe.claim(request)` | `POST /v1/wibe/claim`. Use `action: "extract_blinded_shares"`, the escrow ID, condition, witness and seat requests. The response includes blinded shares and a path to the escrow. Extraction leaves settlement outstanding. |
| `wibe.sweepAndGraduate(request)` | The same claim endpoint with `action: "sweep_and_graduate"`. The bridge sets this action and refuses a conflicting one. Include the escrow ID, recipient directory entry, `out0_note_preimage_b64` and JoinSplit artifacts. The daemon checks the escrow nullifier, recipient, amount, asset and tier. Verify the response and rescan the Spine outputs. |
| `inferenceStatus()` | Read `GET /v1/inference/status`. No channel payment is issued. |
| `pickupReceipt(token)` | Explicit direct retrieval of a deferred onion reply from the configured daemon. Pass only the 64 lowercase hex characters in `pickup_token`. |

A direct pickup reveals the token to the daemon and can link the connection to the original operation. Use it only if this disclosure is acceptable. Keep the token private. The [daemon](../crates/dreggference-node/src/bin/dreggfi-devnetd.rs) holds at most 256 deferred receipts in memory. A missing token gives no evidence about settlement. On success inspect the inner `http_status` and `body` even when pickup itself returned HTTP 200.

Run `node scripts/bridge-check.mjs` from this directory to check browser dispatch against an in-process transport without sending requests.

## `GET /v1/inference/status`

This read-only view exposes the native client's latest Ternary Bonsai 2B report. Set `DREGG_INFERENCE_STATUS` to the absolute path of the local client’s atomic status file only if the daemon’s readers may see session progress. Leave it unset on shared gateways. The daemon never needs wallet keys, tick preimages, prompts or proof bytes for this view.

The response contains `model`, `model_commitment`, `ready`, `phase`, `verified_ticks`, `max_ticks` and `updated_unix_s`. Missing, oversized, stale (>60 s), future-dated or mismatched reports return `{"ready":false,"phase":"unavailable"}`. The public demo gateway adds checked_unix_s and includes gguf_sha256 only when the model file matches. A model check can succeed without any session report. The browser refreshes every 15 seconds while visible. A report alone cannot authorize payment or establish on-chain settlement.

The old registration and tick submission endpoints have been removed. Existing records are preserved for historical accounting only. A deposit reference alone cannot establish a funded lease.

## `POST /v1/admin/sanction`

Authenticated operator sanctions route (`Authorization: Bearer <admin_token>`) that inserts `deposit_leaf_idx` into `BadDepositGapTree` and persists across restarts.

## `POST /v1/fiat/escrow` & `GET /v1/receipt/<pickup_token>`

- `POST /v1/fiat/escrow` locks a maker's funded shielded fiat/Web2 HTTPS `CoReceipt` escrow. The body carries `asset`, `terms_bytes`, `fill_secret`, `escrow_salt`, `expected_server_id`, `request_prefix` (the bank call's request line prefix, e.g. `GET /v1/transfers/`), `expected_status`, `expected_reference`, `expected_recipient_iban_hash`, `expected_currency`, `min_amount_cents`, `min_timestamp`, `max_timestamp`, and `funding_joinsplit`: a `/v1/relay/joinsplit` body (mandatory `Qrom128` PoI, no discovery frames or predicted placement, zero memo hash) whose `cm_out0` is the escrow note `terms.initial_note(fill_secret, escrow_salt)`, with `public_withdraw_amount = 0`, `relayer_fee = 0` and no `recipient`. The escrow is backed by the notes that JoinSplit spends. A request carrying `seat_pins` is refused: settlement is a `pqtlsn` receipt of the payer's bank confirmation (onion route `3`, body `{escrow_id, receipt_b64, recipient_descriptor_b64}`), checked only under the daemon's pinned seats (`/v1/status` `pqtlsn_seats`); the response's JSON `status`, `reference`, `recipient_iban_hash`, `currency` and `amount_cents` must meet the escrow's terms. The response is read from the receipt's disclosed `SATS_0`, which the witnessed-call proof will replace. Neither the escrow note, its change, nor the USDC proceeds of its `pqtlsn` settlement are inserted into `DRGPOOL5`; all live in the spine tree (`escrow_tree` / `output_tree` are `"layerless_spine"`, and the proceeds memo is served under `spine_tree.drgdisc2_memos`). Escrows persist in `ledger.json` across restarts.
- `GET /v1/receipt/<pickup_token>` retrieves deferred large onion responses that exceed the hard `2048 B` `AffineSurbEnvelope` cell width.

## `POST /v1/onion/submit`

Submits a gasless `Pool5JoinSplit`, `ShieldedCoReceipt` swap, `PqtlsnFiatCoReceipt`, or `WibeClaim` request through a 3-hop `dregg-onion` (`ML-KEM-768 + Decaf448`) Sphinx/HORNET envelope carrying a single-use `180 B` `AffineSurbEnvelope` return ticket (`reply_payload_len <= 2048`, `0` IP-to-nullifier correlation) with bounded multi-tick sliding replay protection:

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

## Protocol lab

The lab's tools are tabs of the sections they are about: Wallet ›
Experiments (`#lab/exchange`, `#lab/vault`, `#lab/requests`, `#lab/bounty`),
Names › Sealed messages (`#lab/ble`), Grants › Blind frames (`#lab/lair`),
Inference › Under the hood (`#lab/roles/<role>`, `#lab/zkml`) and Proofs ›
Prove something (`#lab/zolean`, `#lab/prover`). The lab lists only the tools
of the section it opens under. The naming directory is the Names page
(`#names`) and the operatorless agent the Agent page (`#agent`); `#lab/naming`
and `#lab/poa` redirect there, and `#lab` and Ctrl+Shift+L open Proofs.
Opening a lab tool does not send a request; the Names, Grants and Agent pages
read their lab state when they open. Switching between tools keeps inputs
and results in the current page. Reloading clears those inputs and results.
Changes on the daemon remain in place.

| View | Execution and state |
| --- | --- |
| `#names`, `#lab/ble`, `#lab/lair`, `#agent`, `#lab/zolean` | The daemon runs the lab operations below. Directory, Lair and agent state are shared on that process, separate from its ledger. Use test data. The daemon sees names, scope secrets and plaintext messages. |
| `#lab/roles/market`, `#lab/roles/projection`, `#lab/roles/tab` | Each [role trace](../docs/OFFCHAIN.md) runs independently on public sample inputs without a wallet or funds. `#lab/roles` opens operator selection. |
| `#lab/prover` | The browser benchmarks WebAssembly proofs on synthetic or dummy inputs. No daemon or wallet is needed. |
| `#lab/vault` | The browser reads Ethereum logs and vault state through the selected wallet provider. The leaf index stays in the browser. |
| `#lab/zkml` | The selected endpoint supplies the latest inference report through `GET /v1/inference/status`. |
| `#lab/requests`, `#lab/bounty` | Live POST requests for WIBE, RABE, onion submission and bounty proof verification can change daemon state. The Flappy bounty route records a claim locally. Payment requires an independent sponsor. |

The [public gateway](../crates/dreggference-lease/src/bin/gateway.rs) sends the catalog and the three role
traces to the standalone lab. Other lab routes run on the Devnet relay.
The catalog describes the standalone process, so a successful catalog read
does not establish relay availability.

To run the lab without Devnet RPC, start
`cargo run -p dreggference-node --example protocol_lab_serve -- 127.0.0.1:47921`
and open a lab address such as `?api=http://127.0.0.1:47921#lab/roles/market`. This server handles only
`/v1/lab/*`. Inference reports and live requests need separate services.
With Playwright, Chrome and the web server running, use
`node scripts/roles-check.mjs 'http://127.0.0.1:5173/?api=http://127.0.0.1:47921'`
to check the three traces.

### `/v1/lab/*` request contract

`GET /v1/lab/catalog` lists the routes and the concurrent job limit.
Each process accepts up to two lab jobs at a time and returns `429` when
busy. POST bodies are JSON objects up to 64 KiB. An empty body means `{}`.
Dispatched operations include `route` and `total_ms` in the response.
Unknown actions, modes, tactics or traps return `400`. A protocol refusal
normally returns `200` with `accepted: false` and `refusal`.

All three role traces accept an integer `seed` from 0 through 65535 and
return `title`, `profile`, ordered `steps` with `role`, `action` and
`detail`, `metrics` with `label` and `value`, and a `scope` description.

| Route | Body | Runs |
| --- | --- | --- |
| `POST /v1/lab/market/run` | `{seed}` | Verify signed offers against a local model manifest and simulated bonds. Redraw after the selected operator starts unbonding. |
| `POST /v1/lab/projection/run` | `{seed}` | Run an encrypted pattern match on a small insecure test ring, including a signed incorrect answer that fails the arithmetic check. |
| `POST /v1/lab/tab/run` | `{seed,ticks}` | Release 1–8 ticks, collect a cumulative voucher in the grace period and refund the unused balance in memory. |
| `POST /v1/lab/naming/register` | `{mode: "scoped_secret" \| "scoped_public" \| "web_attested" \| "global_handle", name, domain?, scope_secret_hex?, owner_root_hex?, pqtlsn_receipt_b64?, seat_pins_hex?, pk_prf_hex?, owner_cap_commit_hex?, include_artifacts?}` or `{reset: true}` | Registration into a lab-owned `ObliviousDirectory` (depth 8, 32 registrations, then `409`). `global_handle` runs the zero-reveal prove → verify → apply path; the scoped modes are authenticated insertions without a proof (`proof_bytes: 0`). `web_attested` is `422` unless the body carries `pqtlsn_receipt_b64` (a `pqtlsn` receipt of `GET /.well-known/dregg.json` on the domain, whose JSON states `owner_auth_root`), `seat_pins_hex` and the `pk_prf_hex` / `owner_cap_commit_hex` whose owner root the page states. |
| `POST /v1/lab/naming/pir-query` | `{mode, name, domain?, scope_secret_hex?, owner_root_hex?, tamper?}` | `EpochPirMirror` snapshot of the lab directory (cached per root) and an `EpochPirClient` lookup: `result` `hit` \| `gap_miss` \| `rejected`, `gap_lo_hex`, `gap_hi_hex`, `non_existence_verified`, `record`, `sk_reads`, `pir_ms`, `compile_ms`. |
| `POST /v1/lab/ble/demo` | `{message? (≤256 B), corrupt_roommate?, include_artifacts?, tier?: "everyday80" \| "standard128"}` | `DRGBLE1` depth-12, 3-choice Cuckoo: register alice and a roommate, encrypt, `Phi71LnpLiteZk` decryptability proof, verify, decrypt, roommate isolation. The message itself is sealed under the 32-byte `k_note` with AES-128-GCM by the route. |
| `POST /v1/lab/lair/step` | `{action: "umem_turn" \| "soonvar_pipeline" \| "lvar_narrow" \| "reactive_stream" \| "ratchet" \| "reset", ...}` | `PrefixRadixUmem` turns with blind frames (50 B per blind sibling) and `diff_since`; `Soonvar` `call_on_soon` chains; LVar interval narrowing ending in `Unsatisfiable` (`disjoint: true`); a standing `ReactiveTrigger` with replay refusal; `MetaOp::RatchetOptimize` trials (`trial: "valid_optimization" \| "goodhart_lobotomy" \| "zero_drop_spam"`). |
| `POST /v1/lab/poa/step` | `{action: "reset" \| "status" \| "post_mail" \| "spam_1000_mails" \| "seal_and_step_beacon" \| "self_scheduled_wakeup" \| "roll_epoch", amount?, attack?: "floor_breach" \| "epoch_overspend" \| "reroll_beacon" \| "mail_pump"}` | A Public Operatorless Agent (`CommonsMindState`): every step goes through `apply_keeper_step`; `state` reports `vault_free`, `floor_reserve`, `mail_gas_escrow`, `epoch`, `epoch_spent`, `max_epoch_spend`, `episode_seq`, `tree_root_hex`. |
| `POST /v1/lab/zolean/prove` | `{tactic: "u64_lrat_forall" \| "farkas_lia" \| "pac_grobner_z" \| "union_find_cc" \| "swar_custom_inductive", trap?, include_artifacts?, profile?: "standard128" \| "everyday80"}` | Builds the certificate, proves on the SemVm, verifies: `accepted`, `refusal`, `refusal_stage`, `semvm_activations`, `region_histogram`, `proof_bytes`, `prove_ms`, `verify_ms`. Traps per tactic are listed in `traps_available`. |

### Inspecting a Lab result

The browser requests `include_artifacts: true` for the three proof-producing
operations below. In these Lab responses `proof_bytes` is a numeric count.
Decode each `_b64` field with standard Base64. **Download object JSON**
exports a `dregg.image/1` file with linked public values, Base64 bytes and
SHA-256 digests. The browser benchmark exports the final sample in each
mode this way. Its **Measurement JSON** contains just the run statistics.
A zero or null proof size
means the operation produced no proof. Older servers may report only a size.

| Operation | Public bytes in the response |
| --- | --- |
| Global handle registration | `proof_b64` contains the MVH1 proof. `public_io_le_b64` contains the 33 public little-endian 64-bit words. |
| DRGBLE1 | `proof_b64` is the complete escrow receipt for three paths. `ciphertext_b64` and `anchor_hex` carry the ciphertext and its 96-byte anchor. |
| Reflective kernel | `proof_b64` is the SemVM candidate for `public_statement`. For a custom inductive, decode `cert_b64` and take the `proof_bytes` bytes at `proof_offset` inside that certificate. Check `accepted` before relying on a daemon verdict. |

Each role trace also returns its synthetic public objects. Follow
`adverts` to the signed offers, `projections[].receipt_b64` to each signed
answer and `tab.claim_instruction_hex` to the cumulative claim. The browser
can check the Ed25519 signatures on both projection receipts, including
the one whose arithmetic failed, and reconcile the claim with the payouts
and refund. EpochPIR misses include the eight `gap_merkle_path_hex` siblings
needed to recompute the supplied gap root.

Only use test data. The Lab daemon sees the submitted names, scope secrets
and messages. The page omits scope secrets, recovered note keys and decrypted
messages from copied reports and the shared object browser. API clients should
treat the full wire response as private.

Run `node scripts/lab-image-check.mjs http://127.0.0.1:47921` in `web/` with
a disposable instance of `protocol_lab_serve`, Playwright, Chrome and built
vault modules. This starts Vite, registers two test names, writes a Lair
prefix, posts one lab message and advances the lab agent. It also exercises
the browser checks, image export and local PoI prover.
