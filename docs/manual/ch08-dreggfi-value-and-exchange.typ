#import "_style.typ": *
#import "_diagrams.typ": *

= Private Value and Exchange: `DRGPOOL5`, Zero-Wait PoI, Flash `CoReceipt`s, Dark CoW, and Tabs

With the capability kernel (Chapters 2–5) and semantic proving fabric (Chapters 6–7) established, we turn to DreggOS's deployed financial protocol suite. All private value instruments share one uniform `135 B` shielded note format (`DRGPOOL5`), compose losslessly with `Cell` state via `DRGLINK/BUS/v1`, prove innocence without withdrawal delays, and support zero-capital atomic swaps, frequent batch auctions, and streaming micropayments.

== Single-Block `DRGPOOL5` Notes and `Cell` Conservation

Every cryptographic hash block added inside a zero-knowledge circuit multiplies prover constraints. `DRGPOOL5` packs an entire multi-asset, variable-amount, typed shielded note into *exactly one* `135 B` `Keccak-p[1600, 12]` (`TurboSHAKE256`, domain `0x1F`) rate block (@fig-pool5-note):
$ "cm" &= "TS256"_("0x1F")("DRGPN5\x01" || "asset"_32 || "amt"_8 || "owner"_32 || "appTag"_32 || "salt"_24)_[0..32], \
  "nf" &= "TS256"_("0x1F")("DRGNF5\x01" || "sk"_32 || "cm"_32 || "idx"_8 || "poolScope"_32)_[0..32]. $

Each field serves a distinct protocol invariant:
- *`asset_id` (`32 B`):* Identifies the asset by its upgrade-invariant issuing `BushelId` (`AssetId == BushelId`, Chapter 3).
- *`owner_root` (`32 B`):* Commits to the single-block two-branch `Cipherclerk` ownership root (`"DRGOWN/v1" || pk_prf || guardian_policy_root`), enabling pure-hash daily spends (`0` elliptic curves) via Branch 0 and `(t, N)` vendor-diverse `DRGCRED2` guardian recovery (`<= 64` guardians) via Branch 1.
- *`app_tag` (`32 B`):* Dispatches instrument type—all-zero for standard bearer notes, `"DRGCOREC/v1"` for rolling partial-fill `ShieldedCoReceipt` orders, and `"DRGPAYW/v1"` for shielded PayWord streaming channels. Standard spend and consolidation circuits strictly reject non-zero `app_tag` notes.
- *`poolScope` (`32 B`):* Computed as `keccak256` over (`"DRGPOOL5/SCOPE/v1"`, `program_id`, `cluster_genesis`, `pool_id`), binding every `111 B` nullifier permanently to one deployment so cross-cluster replay is impossible.

Notes append into a depth-12 4-ary `TurboSHAKE256` Merkle tree (`4^12 = 16,777,216` notes, `10,096 B` zero-copy account state retaining `208` recent roots and `64` checkpoint roots). Value moves losslessly between `DRGPOOL5` notes and stateful `Cell` `DeltaVec` ledgers across `Pool5CellValuePort` (`schemaPool5CellPortV1 = "P5CELL\x00\x01"`), guarded by an injective `AssetBridge` ensuring exact per-asset conservation $sum "notes"_"in" + "cellDelta" = sum "notes"_"out"$ and zero multi-turn inflation.

#figure(
  bitfield-ruler((
    (7, [`tag`], [], rgb("#eaf0f6")),
    (32, [`asset_id`], [`BushelId`], rgb("#eef4fa")),
    (8, [`amt`], [], rgb("#f3f7ee")),
    (32, [`owner_root`], [`2-branch PRF`], rgb("#fdf8f2")),
    (32, [`app_tag`], [`0 / CoRec / PW`], rgb("#f6f2fa")),
    (24, [`salt`], [`192b blind`], rgb("#f1f5f9")),
  ), unit-name: "B", total-width-cm: 15.8),
  caption: [Exact `135 B` `DRGPOOL5` note preimage (`Pool5Note.preimageBytes_eq_135`): `7 B` domain tag `"DRGPN5\x01"`, `32 B` `asset_id`, `8 B` little-endian `amt`, `32 B` `owner_root`, `32 B` `app_tag`, and `24 B` `salt` fit inside a single `TurboSHAKE256` (`Keccak-p[1600, 12]`) rate block.],
) <fig-pool5-note>

== Gasless `JoinSplit`, `8->1` Consolidation, and Zero-Wait `Qrom128` PoI

Everyday shielded transfers execute through two single-source Lean-compiled circuits:
- *`2×2` `Pool5JoinSplit`:* Proves 2-in / 2-out conservation at depth 12 (`12,992` words, `42` public I/O words) with in-circuit distinctness `nf_0 != nf_1`, zero-value random-nullifier dummy inputs, in-circuit `relayer_fee`, and a `94 B` `relayer_recipient_binding` (`"DRGJS5/BIND/v1"`) so gasless relayers cannot hijack fees or destinations.
- *`8->1` `Pool5Consolidate`:* Compacts up to eight dust notes of the same asset into one fresh note (`48` public words), enforcing pairwise distinctness `nf_i != nf_j` across every active input slot and rejecting typed notes (`app_tag != 0`).

#rationale("Zero-Wait Association-Set Proof-of-Innocence")[
  Naive compliance schemes either force users to wait hours or days before withdrawing (creating UX friction and timing correlation) or reveal which historical deposit funded a spend (destroying privacy). DreggOS attaches a zero-wait Proof-of-Innocence directly to each non-dummy input via `DRGLINK/BUS/v1`: the user proves simultaneously that their input belongs to a curated clean set *and* is excluded from a published bad-deposit gap set, without ever disclosing the deposit's leaf index.
]

Concretely, each non-dummy `Pool5JoinSplit` input exports a `134 B` salted `DRGLINK/BUS/v1` commitment (`POOL5_POI_BUS_SCHEMA_V1 = 0x504F493500000001`) welding `(note_cm, deposit_leaf_idx, pool_scope, is_dummy)` to `pool5AssociationProofCircuit` (`9,297` words at depth 12). That circuit proves two predicates jointly:
1. *`CleanInclusion`:* Membership of `note_cm` inside a 4-ary clean association-set tree (`"DRGPOI/CLN/v1"`).
2. *`BadGapExclusion`:* Sorted-gap non-membership (`lo < cm < hi`) inside a bad-deposit gap tree (`"DRGPOI/GAP/v1"`).

Running the association proof on `MicroVoleithProver` (Half-Tree `TurboSHAKE128` GGM + `GF(2^320)` `QuickSilver` with $2^(-319)$ per-gate soundness) at `Qrom128` ($tau = 32$, depth $8$, $n_Delta = 256$, $w_"grind" = 10 => 265$ RBR bits, $q_"QROM" >= 128.6$b) completes in `1.88 ms` natively (`1.17 ms` `Fast128`) and `610.1 ms` warm for two `Qrom128` PoI proofs inside browser WASM with `+simd128` (`2.16x` speedup).

#spec-card(
  "DRGPOOL5 Transfers, Consolidation, and Zero-Wait PoI",
  tag: "DRGPN5\\x01 · POOL5_POI_BUS_SCHEMA_V1",
  purpose: [Provide single-block multi-asset private notes, gasless `2×2` transfers, `8->1` dust consolidation, lossless `Cell` bridging, and zero-wait `Qrom128` association-set compliance.],
  inputs: [Input notes + `TurboSHAKE256` Merkle paths, `sk_spend` (or `(t, N)` guardian witness), `relayer_fee`, clean-set and bad-gap roots, and salted `DRGLINK/BUS/v1` port.],
  outputs: [Distinct `111 B`-preimage nullifiers, output note commitments, `Cell` `DeltaVec` port `P5CELL\x00\x01`, and welded `MicroVoleith` PoI proof.],
  law: [(1) `Pool5Note.preimageBytes_eq_135`; (2) `pool5_cell_port_delta_conservation` & `pool5_cell_port_seq_zero_inflation`; (3) pairwise `nf_i != nf_j` in-circuit across `2×2` and `8->1` slots.],
  refusals: [Cross-asset aliasing across `AssetBridge`, `+1` change inflation, spending typed `app_tag != 0` notes through standard circuits, duplicate active nullifiers, or missing/failed `CleanInclusion ∧ BadGapExclusion`.],
  proof: [PanZk/Bushel/Pool5CellBridge.lean · Dsig/Crypto/MicroVoleithAndFoldSound.lean · dreggference-wire/src/pool5.rs],
)

#tooth-box(
  "Cross-Asset Laundering and Duplicate-Nullifier Consolidation Rejected",
  [`tooth_pool5_cell_cross_asset_laundering_rejected` proves that `AssetBridge` injectivity forbids converting value between two distinct asset IDs across `Pool5CellValuePort`. Complementary refuters reject `+1` output inflation, non-zero `appTag` standard spends, unmapped shadow mints, and duplicate active nullifiers in `Pool5Consolidate`.],
  src: "PanZk/Bushel/Pool5CellBridge.lean · dreggference-wire/src/pool5.rs",
)

== Zero-Capital Atomic Flash `CoReceipt`s and `GR(2^128, 5)` Dark CoW Auctions

Conventional private exchanges force solvers either to front massive private inventory or to break atomicity across multiple blocks. DreggOS enables *zero-capital atomic partial fills* through rolling `ShieldedCoReceipt` notes (`app_tag = "DRGCOREC/v1"`), whose preimage commits to the order terms (`sell_mint`, `buy_mint`, `total_sell`, `start_min_buy`, `end_min_buy`, `auction_slots`, `expiry_slot`, `min_lot`, `receive_precommit`, `owner_root`, `predicate_vk_digest`, `linked_context_digest`, and `nonce`).

A solver with zero upfront capital fills any lot `0 < sold <= rem_sell` inside a single Solana or EVM transaction (@fig-flash-coreceipt-cow):
1. *`FLASH_BEGIN_CORECEIPT_FILL` (Solana opcode `99`):* Verifies the `PQVERF02` fill ZKP (plus an optional `< 1,000 CU` `PQMMRA02` inclusion proof linking an external `.zolean` theorem or `pqtlsn` oracle/fiat fact sharing `C_bus`), burns the note's nullifier, creates an ephemeral `FlashFillLock` (`DRGFLSH1`), verifies a matching settle instruction appears later in the same transaction, and flash-disburses `sold` of `sell_mint` from the pool vault.
2. *Dark CoW Clearing or External DEX CPI:* Before hitting public AMMs, `InterchainCoWNetter` nets opposing shielded orders inside a secret-shared uniform-price Frequent Batch Auction; any residual flow executes against on-chain DEX or AMM pools to convert `sell_mint -> buy_mint`.
3. *`FLASH_SETTLE_CORECEIPT_FILL` (Solana opcode `100`):* Asserts `buy_delivered >= min_buy_required`, pulls `buy_delivered` into the buy vault, mints `BuyProceedsNote(buy_delivered, receive_precommit)`—passing *100% of positive price improvement directly to the maker*—mints `RemainderCoReceiptNote(rem_sell - sold)` if partial, and closes `DRGFLSH1` leaving `0 B` of permanent rent.

#figure(
  sequence-ladder(
    (
      ("Maker Lair", "Shielded Order", rgb("#eef4fa")),
      ("Dark CoW Netter", "GR(2^128,5) FBA", rgb("#f6f2fa")),
      ("Zero-Cap Solver", "0 Upfront Inventory", rgb("#fdf8f2")),
      ("Portal / DEX", "Solana / EVM Vault", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, "1. Mint CoReceipt note (DRGCOREC/v1)", "Secret-shared limit/Dutch order + min_buy curve"),
      ("msg", 1, 2, "2. Batch clearing + @farkas_cert", "GR(2^128,5) Hensel Shamir; surplus -> makers"),
      ("msg", 2, 3, "3. FLASH_BEGIN_CORECEIPT_FILL (ix 99)", "Verify ZKP + PQMMRA02; open DRGFLSH1; disburse sold"),
      ("note", 3, "Same atomic tx:\nDEX / CoW CPI swap"),
      ("msg", 2, 3, "4. FLASH_SETTLE_CORECEIPT_FILL (ix 100)", "Check buy_delivered >= min_buy; close DRGFLSH1 (0 B rent)"),
      ("msg", 3, 0, "5. Mint BuyProceedsNote + RemainderNote", "100% of price improvement credited to Maker"),
    ),
    col-spacing: 3.9,
    row-step: 0.94,
  ),
  caption: [Zero-capital atomic rolling partial-fill `CoReceipt` flash sandwich combined with `GR(2^128, 5)` Dark CoW clearing. Solvers borrow `sell_mint` mid-transaction, settle `buy_mint` before transaction exit, and pass 100% of surplus to the maker with `0 B` permanent lock rent.],
) <fig-flash-coreceipt-cow>

=== Galois-Ring Threshold-RLWE Dark CoW Clearing (`GR(2^128, 5)`)

Clearing secret-shared batch orders over native 128-bit integer arithmetic runs into an algebraic obstacle: even differences have no multiplicative inverse modulo $2^(128)$ (`even_diff_no_inverse_mod_pow2`), breaking standard Lagrange interpolation over $ZZ_(2^(128))$. DreggOS lifts threshold-RLWE Shamir reconstruction into the Galois ring $"GR"(2^(128), 5) = ZZ_(2^(128))[Y] slash (Y^5 + Y^2 + 1)$ using 7-step Hensel lifting, where all 31 non-zero evaluation points have invertible pairwise differences (`gr128_all_31_points_pairwise_diffs_invertible`, `shamir_gr128_reconstruct_exact`). Boolean-gated monotone demand curves block order-book spoofing (`monotone_step_curve_no_spoof`), per-order complementary slackness prevents surplus theft (`per_order_complementary_slackness_prevents_surplus_theft`), and sqrt-free integer Fenchel duality (`@farkas_cert`, `farkas_cert_global_gap_sound`) certifies global batch optimality across multi-pool and limit-order networks without floating-point square roots.

#spec-card(
  "Atomic Flash CoReceipt & GR(2^128, 5) Dark CoW Clearing",
  tag: "DRGCOREC/v1 · DRGFLSH1 · ix 99 / 100 · GR(2^128, 5)",
  purpose: [Enable rolling partial-fill shielded swaps with zero upfront solver capital, 100% maker price improvement, and confidential frequent batch clearing.],
  inputs: [`CoReceipt` note + fill ZKP (`PQVERF02`) + optional `< 1,000 CU` `PQMMRA02` `.zolean`/`pqtlsn` inclusion proof; encrypted batch demand shares over `GR(2^128, 5)`.],
  outputs: [`BuyProceedsNote(buy_delivered)`, optional `RemainderCoReceiptNote(rem_sell - sold)`, closed `DRGFLSH1` (`0 B` rent), and `@farkas_cert` clearing optimality proof.],
  law: [(1) Atomic sandwich: every `FLASH_BEGIN` requires a matching `FLASH_SETTLE` in the same transaction; (2) 100% of surplus (`buy_delivered >= min_buy_required`) accrues to the maker; (3) exact `GR(2^128, 5)` Shamir reconstruction and integer Fenchel global optimality.],
  refusals: [Missing settle instruction, under-delivered `buy_delivered < min_buy_required`, expired slot, lot `< min_lot`, non-monotone spoofed demand curve, or violated complementary slackness.],
  proof: [Dsig/Crypto/GaloisRingRlweFba.lean · Dreggference/Evm/DreggFiVault.lean · dreggference-program/src/coreceipt_flash.rs],
)

== Streaming PayWord Micropayment Tabs (`DTIK0001` / `DRGPAYW/v1`)

High-frequency metered services—per-token AI inference, onion relay bandwidth, or Xanadu transclusion—require sub-microsecond per-tick payments (`245 ns/tick`) that never touch consensus until closeout. DreggOS embeds PayWord hash chains cleanly inside both `DRGTAB01` escrow accounts and `DRGPOOL5` notes:

- *Channel setup:* A `98 B` `chan_domain` (`"DRGPWDOM/1"`) binds (`max_ticks`, `unit_price`, `expiry_slot`, `payee_owner_root`, `payer_refund_owner_root`). The payer iterates `Keccak-p[1600, 12]` `max_ticks` times from a secret `pay_seed` (`72 B` step `"DRGPW12\x01"`) to obtain $"pay_root" = H_("ts12")^("max_ticks")("pay_seed")$ and embeds the channel commitment inside a single `DRGPOOL5` note (`app_tag = "DRGPAYW/v1"`).
- *Off-chain streaming:* Each tick $k = 1, 2, ...$ reveals the single preimage `"tick"_k = H^(max_ticks - k)("pay_seed")`, verified by the payee in one hash check.
- *Settlement & refund anti-front-running:* On Solana `DRGTAB01`, incremental claims verify `104 B` `sol_keccak256` steps at `~137 CU/tick`. Inside `DRGPOOL5` (`SETTLE_OR_REFUND_POOL5_PAYWORD`, opcode `102`), a single 26-public-word ZKP proves $H^k("tick"_k) = "pay_root"$ and outputs both `PayeeProceedsNote(k * unit_price)` and `PayerRefundNote(deposit - paid)` in one nullifier burn. Crucially, because the payer knows *every* preimage in the hash chain, `settle_mode = 0` (`k > 0`) requires `auth_sk` opening `payee_owner_root`, stopping the payer from front-running settlement with a smaller $k$; conversely, `settle_mode = 1` (`k = 0`) unlocks full payer refund strictly when `current_slot >= expiry_slot`.

#spec-card(
  "Streaming PayWord Micropayment Tabs",
  tag: "DTIK0001 / DRGPAYW/v1 · Solana ix 102",
  purpose: [Meter high-frequency two-party payments off-chain at `245 ns/tick` and settle into dual shielded proceeds and refund notes in one nullifier burn.],
  inputs: [`DRGPOOL5` channel note (`app_tag = "DRGPAYW/v1"`), revealed `"tick"_k`, `settle_mode ∈ {0: PayeeClaim, 1: PayerRefund}`, and payee `auth_sk` (mode 0) or `current_slot >= expiry_slot` (mode 1).],
  outputs: [`PayeeProceedsNote(k * unit_price)` and `PayerRefundNote(deposit - k * unit_price)` minted atomically with 1 note burned.],
  law: [(1) Exact hash-chain conservation `paid + refund == deposit`; (2) `settle_mode = 0` authenticated strictly by `payee_owner_root` (zero payer front-running); (3) `settle_mode = 1` gated strictly by `current_slot >= expiry_slot`.],
  refusals: [Invalid hash preimage, `k > max_ticks`, payer attempting `settle_mode = 0` without payee `auth_sk`, or `settle_mode = 1` refund prior to `expiry_slot` (`PayWordRefundBeforeExpiry`).],
  proof: [dreggference-wire/src/pool5_payword.rs · dreggference-sdk/tests/pool5_payword102_and_relayer_litesvm.rs],
)
