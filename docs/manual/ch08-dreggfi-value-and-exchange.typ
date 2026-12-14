#import "_style.typ": *
#import "_diagrams.typ": *

#let dm(s) = text(font: "DejaVu Sans Mono", size: 6.5pt, s)

// Byte ruler with hand-set display widths, for frames whose small fields would vanish at true scale.
#let fixed-ruler(fields) = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let x = 0.0
  let h = 1.15
  content((0, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[0])
  for f in fields {
    let (w, lbl, sub, col, endu) = f
    rect((x, 0), (x + w, h), fill: col, stroke: 0.6pt + luma(60))
    content((x + w / 2, h * 0.63), text(size: 7.7pt, weight: "bold")[#lbl])
    content((x + w / 2, h * 0.24), text(size: 6.9pt, fill: luma(65))[#sub])
    x = x + w
    line((x, h), (x, h + 0.1), stroke: 0.45pt + luma(90))
    content((x, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[#endu])
  }
})

#show figure.caption: set par(justify: false)

= Shielded value and exchange <ch-dreggfi>

With the capability kernel (Chapters 2–5) and the semantic proving fabric (Chapters 6–7) in place, this chapter builds DreggOS's value layer. Every private instrument in it rests on one shielded note format, `DRGPOOL5`. A plain bearer balance, a rolling partial-fill order, and a streaming payment channel are all the same `135 B` preimage with a different `app_tag`. On top of that note sit the spending circuits, a nullifier discipline that spans two settlement layers, a compliance proof that does not make anyone wait, an atomic swap that needs no solver inventory, a sealed-bid batch auction computed on secret shares, and a family of hash-chain micropayment channels.

The sections follow one rule. Each mechanism starts from the design an engineer would try first, shows the specific attack or cost that breaks it, and then explains which piece of the construction closes that gap.

== A note that fits in one hash block

The simplest private ledger is an account table with encrypted balances. It fails at the first transfer: the verifier must learn *which* account was debited in order to update it, and the transaction graph leaks even when amounts do not. Zcash-style notes avoid that by turning every coin into a commitment in an append-only Merkle tree and every spend into a zero-knowledge proof of "I know an unspent leaf, and here is its nullifier". The cost then moves into the circuit. Each hash permutation evaluated inside the proof is thousands of constraint rows, and Sapling-era notes paid for several hash blocks plus elliptic-curve operations per note.

`DRGPOOL5` is designed so that the commitment and the nullifier are *one permutation each*. The hash is `TurboSHAKE256` (`Keccak-p[1600, 12]`, domain byte `0x1F`), whose rate is `136 B`. With one byte reserved for the domain-and-padding byte, the largest single-block preimage is `135 B`, and the note uses exactly that (@fig-pool5-note):
$ "cm" &= "TS256"_("0x1F")("DRGPN5\x01" || "asset"_32 || "amt"_8 || "owner"_32 || "appTag"_32 || "salt"_24)_[0..32], \
  "nf" &= "TS256"_("0x1F")("DRGNF5\x01" || "sk"_32 || "cm"_32 || "idx"_8 || "poolScope"_32)_[0..32]. $
The nullifier preimage is `111 B`, also one block. A compile-time assertion in the wire crate pins the `135`, so a field added later cannot quietly push the note into a second block.

#figure(
  kind: image,
  supplement: [Figure],
  bitfield-ruler((
    (7, [`tag`], [], rgb("#eaf0f6")),
    (32, [`asset_id`], [`BushelId`], rgb("#eef4fa")),
    (8, [`amt`], [], rgb("#f3f7ee")),
    (32, [`owner_root`], [`2-branch`], rgb("#fdf8f2")),
    (32, [`app_tag`], [`0 / CoRec / PW`], rgb("#f6f2fa")),
    (24, [`salt`], [`blind`], rgb("#f1f5f9")),
  ), unit-name: "B", total-width-cm: 15.8),
  caption: [Byte layout of the `135 B` `DRGPOOL5` commitment preimage (`Pool5Note.preimageBytes_eq_135`). Seven fields fill one `TurboSHAKE256` rate block exactly; the `136`th byte is the domain/padding byte.],
) <fig-pool5-note>

Each field closes a specific gap. The `asset_id` is the issuing `BushelId` (`AssetId == BushelId`, Chapter 3), so an asset's identity survives class upgrades and needs no separate registry. The `owner_root` is the two-branch ownership root from Chapter 2:
$ "pk_prf" &= "TS256"("DRGPOOL5/PK/v1" || "sk_spend"), \
  "owner_root" &= "TS256"("DRGOWN/v1" || "pk_prf" || "guardian_policy_root"). $
Branch 0 is the everyday passkey-PRF path with zero elliptic-curve work; Branch 1 is $(t, N)$ guardian recovery. The `app_tag` selects the instrument. It is all zeros for a bearer note; for a rolling `CoReceipt` order it is the Keccak digest of the order terms under `"DRGCOREC/v1"`; for a PayWord channel it is a `TurboSHAKE256` digest of the channel anchor and domain under `"DRGPAYW/v1"`. The standard spend and consolidation circuits refuse any note with a non-zero `app_tag`, so a typed instrument cannot be spent as cash and escape its own settlement rules. The `24 B` salt hides the other fields from anyone who sees only `cm`.

The nullifier mixes in `poolScope`, defined as plain `keccak256("DRGPOOL5/SCOPE/v1" || program_id || cluster_genesis || pool_id)`. Without it, a note deposited on devnet and replayed against a mainnet pool with the same program would produce the same nullifier in both places, and a spend on one would be unlinkable to—but not blocked by—the other. Binding the scope makes every nullifier meaningful in exactly one deployment.

Commitments append into a 4-ary `TurboSHAKE256` tree of depth 12 ($4^(12) = 16 thin 777 thin 216$ leaves). The on-chain account is `10,096 B`, holding the frontier, a ring of `208` recent roots, and `64` checkpoint roots taken every `64` leaves. The root history exists because a wallet proves against the root it last saw; if only the latest root were accepted, every deposit landing between proof generation and submission would invalidate the proof.

#example-box("Building Alice's 250-unit note byte by byte")[
  Alice receives `250` units of the asset issued by `Bushel #7`. Her wallet sets `asset_id` to the 32-byte `BushelId` of `Bushel #7`, writes `amt` as the little-endian bytes `fa 00 00 00 00 00 00 00`, and copies her `owner_root` (the `73 B` preimage `"DRGOWN/v1" || pk_prf || guardian_policy_root` hashed to 32 bytes). Since this is a bearer note, `app_tag` is 32 zero bytes. A fresh 24-byte salt finishes the preimage at $7 + 32 + 8 + 32 + 32 + 24 = 135$ bytes, and one permutation yields `cm`.

  The note lands at leaf index `idx = 0x0001_0a3c`. When Alice spends it, she computes $"nf" = "TS256"("DRGNF5\x01" || "sk_spend" || "cm" || "le8"("idx") || "poolScope")$, which is $7 + 32 + 32 + 8 + 32 = 111$ bytes, again one permutation. An observer sees `nf` in the spend transaction but cannot recompute it without `sk_spend`, and cannot link it to `cm` without the leaf index and the key.
]

== Spending: join-split, consolidation, and relayers

A spend circuit with one input and one output reveals that a whole note moved, and its amount is pinned by the input. A circuit with exactly two inputs and two outputs hides that structure: payment plus change, merging two notes, or a single-note spend with a zero-value dummy input all look alike. `Pool5JoinSplit` is that `2×2` circuit. At depth 12 it is `12,992` trace words (the formula is $4 thin 712 + 690 d$) with `42` public words: the pool root, `poolScope`, `nf0`, `nf1`, the two output commitments, the public asset, a public withdrawal amount, a relayer fee, a relayer binding, and one Proof-of-Innocence link commitment per input.

A dummy input carries zero value and skips Merkle verification, yet it still derives a fresh random nullifier. If dummies published a constant or empty nullifier, every one-note spend would be marked as such on chain. The circuit also asserts `nf0 != nf1`. Without that check, a user could present the same real note in both input slots, the circuit would add its value twice, and conservation would mint a second copy.

#counterexample-box(
  "Spending one note through both input slots",
  [Suppose the join-split circuit checked each input's Merkle path and nullifier derivation independently but did not compare them. A note worth `100` placed in both slots yields `200` of input value; outputs of `150 + 50` balance; the contract inserts both nullifiers, which are equal, so the second insert is a no-op on a set-based store. The in-circuit `nf0 != nf1` assertion makes the duplicated witness unsatisfiable before the contract is even consulted.],
  src: "dreggference-wire/src/pool5_joinsplit.rs",
)

Most users want someone else to pay the transaction fee, so spends travel through *relayers*. The naive relayer protocol puts the fee and the recipient in the transaction's clear-text arguments, where the relayer can rewrite them. `Pool5JoinSplit` instead commits to the route inside the proof. The wallet computes
$ "route" = "TS256"("DRGJS5/ROUTE/v1" || "recipient" || "relayer" || "target_chain_scope"), $
a `111 B` preimage, and then the `94 B` binding
$ "binding" = "TS256"("DRGJS5/BIND/v1" || "route" || "le8"("relayer_fee") || "le8"("public_withdraw_amount") || "memo_hash"). $
The on-chain program recomputes the binding from the actual accounts passed to the instruction. A relayer that redirects the withdrawal to itself, inflates its fee, or replays the proof on another chain changes the recomputed binding, and the proof's public input no longer matches.

Dust accumulates. `Pool5Consolidate` merges up to eight same-asset bearer notes into one fresh note, publishing `48` public words (pool root, scope, eight nullifiers, the output commitment, and a binding). The duplicate-slot attack above now has 28 pairs to exploit, so the circuit checks pairwise inequality across every *active* slot (`assertPairwiseActiveNeq`, $binom(8, 2) = 28$ pairs at `12` words each); inactive slots are excluded so that a three-note consolidation does not fail on five identical empty slots.

Value also moves between notes and stateful `Cell` ledgers. `Pool5CellValuePort` (schema `"P5CELL\x00\x01"`) carries a `48 B` `DRGLINK/BUS/v1` commitment from a join-split into a `Cell` turn, and enforces per-asset conservation $sum "notes"_"in" + "cellDelta" = sum "notes"_"out"$ in 128-bit signed arithmetic. The port resolves assets through `AssetBridge` (`Pool5AssetRegistry` in Rust), a bijection between 64-bit `BushelId`s and 32-byte note asset identifiers derived as `TS256("DRGPOOL5/BASSET/v1" || poolScope || le8(bushel_asset))`. If the map were merely a function, two `BushelId`s could alias one note asset, and a deposit of a cheap asset could be withdrawn as an expensive one.

#spec-card(
  "DRGPOOL5 notes, join-split, and consolidation",
  tag: "DRGPN5\\x01 · DRGNF5\\x01 · DRGJS5/BIND/v1",
  purpose: [Single-block multi-asset shielded notes; `2×2` transfers with relayer-safe fees; `8->1` dust consolidation; lossless `Cell` bridging.],
  inputs: [Input notes with depth-12 4-ary paths (or dummies), `sk_spend` or a guardian witness, relayer route, fee, and withdrawal amount.],
  outputs: [Nullifiers `nf0, nf1` (or `nf0..nf7`), output commitments, `94 B` relayer binding, two PoI link commitments, optional `P5CELL` port.],
  law: [`135 B` and `111 B` single-block preimages; `nf0 != nf1` and 28-pair active distinctness; per-asset conservation across `Pool5CellValuePort`; `AssetBridge` injective in both directions.],
  refusals: [Non-zero `app_tag` in standard circuits, duplicate active nullifier, unknown root, rewritten relayer route, aliased asset mapping, `+1` change inflation.],
  proof: [PanZk/Bushel/Pool5CellBridge.lean · dreggference-wire/src/{pool5,pool5_joinsplit}.rs · panzk-zkvm/src/pool5_cell_port.rs],
)

== Two trees and one nullifier set

DreggOS settles shielded value in two places. The `Pool5State` program on Solana is the L1 home: it holds the 4-ary note tree and stores each spent nullifier as a program-derived account, `pool5_nullifier_pda(program_id, pool_id, nf)`. The *Layerless Spine* is the high-throughput home: settlement objects batch into a `SpineBlock` of `64` lanes (the last is a seal lane), committed into a depth-32 nullifier tree and confirmed on chain by an `ASSERT_SPINE_TIP` transaction. Dark CoW fills, fiat escrows, and most join-splits settle on the spine.

The settlement daemon mirrors both trees. `LeafTree::Pool5L1` tracks the on-chain `Pool5State`, and `SpineLeafMirror` holds every note created off `DRGPOOL5`, with its own leaf indices, root history, and clean association set. A join-split may take inputs from either tree. Its route is either `LayerlessSpine`, which accepts both, or `DirectL1` (opcode `103`), which accepts only L1 inputs because the L1 program knows only its own roots.

The obvious way to run two settlement layers is to give each its own nullifier set. That design has a double spend in it. Alice proves a join-split against an L1 root and settles it on the spine: the spine records `nf`, and the L1 program, which never saw the transaction, still considers the note unspent. Alice then submits a second proof spending the same note directly on L1, and the L1 program accepts it. The reverse order works too. A note spent on L1 looks unspent to a spine that only checks its own set.

The fix is to make every check consult the union of both sets, and to make the one set the daemon cannot see directly—the on-chain PDAs—an explicit probe. @fig-dual-tree traces the path.

#figure(
  kind: image,
  supplement: [Figure],
  diagram(
    spacing: (24pt, 24pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f1f5f9"), inset: 5.5pt, corner-radius: 4pt, width: 112pt)[
      #set par(justify: false, leading: 0.42em)
      *Join-split request*\
      #text(size: 7.0pt)[#dm("pool_root, nf0, nf1")\ route and PoI proofs]
    ],
    node((1, 0), fill: rgb("#eef4fa"), inset: 5.5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Pick input tree*\
      #text(size: 7.0pt)[which root history holds\ #dm("pool_root")? #dm("Pool5L1") or\ #dm("SpineLeafMirror")]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 5.5pt, corner-radius: 4pt, width: 124pt)[
      #set par(justify: false, leading: 0.42em)
      *Unspent checks*\
      #text(size: 7.0pt)[(a) #dm("nf0 != nf1")\ (b) not cross-layer spent\ (c) not in #dm("spent_nullifiers")]
    ],
    node((2, 1), fill: rgb("#f6f2fa"), inset: 5.5pt, corner-radius: 4pt, width: 124pt)[
      #set par(justify: false, leading: 0.42em)
      *(d) On-chain probe*\
      #text(size: 7.0pt)[#dm("pool5_nullifier_pda") exists?\ yes $->$ 409; RPC error $->$ 502]
    ],
    node((1, 1), fill: rgb("#f3faf4"), inset: 5.5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Record nullifiers*\
      #text(size: 7.0pt)[L1 inputs on spine: mark\ cross-layer spent; otherwise\ mark spent]
    ],
    node((0, 1), fill: rgb("#f3f7ee"), inset: 5.5pt, corner-radius: 4pt, width: 112pt)[
      #set par(justify: false, leading: 0.42em)
      *Two #dm("SpineBlock") lanes*\
      #text(size: 7.0pt)[lane 0: #dm("nf0"), post-state\ lane 1: #dm("nf1"), tagged digest]
    ],
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), "->"),
    edge((2, 0), (2, 1), "->", label-side: left, label: text(size: 6.8pt)[L1 in,\ spine out]),
    edge((2, 1), (1, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[absent]),
    edge((1, 1), (0, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[settle]),
  ),
  caption: [Cross-layer nullifier discipline in the settlement daemon. A note proved against an L1 root but settled on the Layerless Spine is checked against both nullifier sets and against the on-chain `Pool5State` PDA before its two nullifiers are written into a `SpineBlock`.],
) <fig-dual-tree>

Concretely, `verify_joinsplit_request` first checks tree depth, the minimum security tier, the exact expected leaf index of the output tree, and `poolScope`. `joinsplit_input_tree` then picks the tree whose root history contains `pool_root`; if a root appears in both histories, the caller must declare which one it means rather than letting the daemon guess. `check_inputs_unspent` runs the four checks in @fig-dual-tree. The probe in check (d) fails closed. If the Solana RPC endpoint errors or times out, the request is refused with a 502 instead of being treated as "no account found", because an attacker who can make the RPC flaky must not thereby gain a double spend.

On settlement, a join-split occupies two `SpineObject` lanes. Lane 0 carries the verifying-key digest, `nf0`, and $"post_state" = "keccak"("DRGPOOL5/SPINE-JS/v1" || "cm_out0" || "cm_out1" || "memo_hash")$. Lane 1 carries `nf1` and a second digest tagged `"DRGPOOL5/SPINE-JS-NF1/v1"` over `post_state`, `nf0`, and `nf1`, so the two lanes cannot be separated and replayed into different blocks. The spine vault's own nullifier tree refuses any nullifier it has already seen.

#pseudocode("Cross-layer unspent check and recording (dreggfi settlement daemon)")[
  fn check\_inputs\_unspent(req, tree, route):\
  #h(1.2em);require req.nf0 != req.nf1\
  #h(1.2em);for nf in [req.nf0, req.nf1]:\
  #h(2.4em);if nf in ledger.cross\_layer\_spent\_l1\_nullifiers: return 409\
  #h(2.4em);if nf in ledger.spent\_nullifiers: return 409\
  #h(2.4em);if tree == Pool5L1 and route != DirectL1 and probing\_enabled:\
  #h(3.6em);match rpc.get\_account(pool5\_nullifier\_pda(program\_id, pool\_id, nf)):\
  #h(4.8em);Ok(Some(\_)) => return 409   \/\/ already spent on L1\
  #h(4.8em);Err(\_)      => return 502   \/\/ fail closed\
  #h(4.8em);Ok(None)     => continue\
\
  fn apply\_joinsplit\_outputs(req, tree, route):\
  #h(1.2em);if tree == Pool5L1 and route == LayerlessSpine:\
  #h(2.4em);mark\_cross\_layer\_l1\_spent(req.nf0, req.nf1)  \/\/ L1 must refuse later\
  #h(1.2em);else: mark\_nullifier\_spent(req.nf0, req.nf1)\
  #h(1.2em);append cm\_out0, cm\_out1 to SpineLeafMirror
]

Persistence follows the same discipline. The ledger stores `cross_layer_spent_l1_nullifiers` and, once an `ASSERT_SPINE_TIP` confirms on chain, the confirmed spine nullifiers (`spine_nft_nullifiers_hex`), which are replayed at startup. Startup also checks that every cross-layer nullifier appears in the general spent set and refuses to boot on a "corrupt ledger" if not. A daemon that lost half its state would otherwise come back up willing to accept exactly the spends it had already settled.

#counterexample-box(
  "Spend on the spine, then spend again on L1",
  [Two independent nullifier sets accept the same note twice: once through the spine, which records `nf` only in its own set, and once directly on `Pool5State`, which never saw the spine spend. The daemon closes the first order by recording spine-settled L1 nullifiers in `cross_layer_spent_l1_nullifiers` and refusing later `DirectL1` spends of them, and closes the reverse order by probing `pool5_nullifier_pda` before settling an L1-rooted note on the spine.],
  src: "dreggference-node/src/bin/dreggfi-devnetd.rs",
)

== Proof of innocence without a waiting room

Shielded pools attract a familiar compliance demand: show that your funds did not come from a sanctioned deposit. Two naive answers are both bad. A *withdrawal delay* (hold every deposit for days so that bad ones can be flagged first) costs every honest user time and turns the deposit-to-withdrawal interval into a timing fingerprint. *Revealing the source deposit* to a screening service satisfies the check but destroys the privacy the pool exists to provide.

DreggOS uses an association-set proof. A curator publishes two trees: a *clean* association set of deposits it vouches for, with leaves $"TS256"("DRGPOI/CLN/v1" || "idx" || "cm")$, and a *bad-gap* tree over the sorted indices of flagged deposits, with one leaf $"TS256"("DRGPOI/GAP/v1" || "lo" || "hi")$ per gap between consecutive bad indices. A user proves both `CleanInclusion` (their deposit is in the clean set) and `BadGapExclusion` (their deposit index lies between the endpoints of some gap, never on one). The settlement daemon requires mode `Both`, one proof per input, at the `Qrom128` profile.

The proof must talk about the *same* deposit the join-split spends without revealing it. Each non-dummy join-split input therefore exports a `134 B` salted bus commitment
$ "TS256"("DRGLINK/BUS/v1" || "schema"_8 || "note_cm"_32 || "deposit_leaf_idx"_8 || "poolScope"_32 || "dummy"_8 || "salt"_32), $
with `schema = POOL5_POI_BUS_SCHEMA_V1 = 0x504F_4935_0000_0001` (`"POI5"` then `1`). The association circuit recomputes the same commitment from its own witness, so the two proofs are welded across `DRGLINK/BUS/v1` (Chapter 6) while the verifier sees only the `poi_link_commit` words.

#example-box("A gap-exclusion witness for deposit 23")[
  The circuit compares the shifted index $"idx" + 1$, so that a sentinel `lo = 0` can bound a gap that starts below deposit 0. Suppose the flagged deposits are indices `16` and `39`. Their shifted values `17` and `40`, together with sentinels `0` and $2^(64) - 1$, give gap leaves `(0, 17)`, `(17, 40)`, and `(40, 2^64 - 1)`.

  Alice's deposit is at index `23`. She opens the gap leaf `(17, 40)` against the published gap root and the circuit checks $17 < 24 < 40$. She separately opens the clean leaf for `(23, cm)` against the clean root. Neither opening reveals `23` to the verifier. A user whose deposit was index `16` would need a gap with $"lo" < 17 < "hi"$, and no gap in the tree satisfies that, since `17` is itself an endpoint.
]

The association circuit (`pool5AssociationProofCircuit`) is `9,297` words at depth 12 (formula $1 thin 017 + 690 d$) with `18` public words. It runs on the `MicroVoleith` prover (Half-Tree `TurboSHAKE128` GGM tree with `GF(2^320)` QuickSilver checks; #link(<appB-qrom-vole>)[Appendix B.4]) at the `Qrom128` profile: $tau = 32$, depth 8, $n_Delta = 256$, a grinding weight of 10, `265` round-by-round bits, 384-bit digests, and a QROM bound of at least `128.6` bits. The design map records `1.88 ms` per `Qrom128` proof natively and `610 ms` warm for the two PoI proofs of one join-split in browser WebAssembly with `+simd128` (a `2.16x` speedup over scalar WASM). Since the proof is generated at spend time, it adds no waiting period.

== Zero-capital flash fills

A maker wants to sell `sell_mint` for `buy_mint` privately. A solver who sees a profitable route through an AMM would happily fill the order, but the naive protocol asks the solver to deliver `buy_mint` first and receive `sell_mint` afterward, which requires holding inventory of every asset it might route. Splitting settlement across two transactions removes the inventory requirement but creates a free option: the solver takes the maker's tokens in transaction one and decides whether to complete transaction two after watching the market.

`CoReceipt` notes resolve this with an atomic sandwich inside one transaction. The note's `280 B` terms record `sell_mint`, `buy_mint`, `total_sell`, a Dutch-auction floor that decays from `start_min_buy` to `end_min_buy` between `auction_start_slot` and `auction_end_slot`, an `expiry_slot`, a `min_lot`, the maker's `receive_precommit` and `owner_root`, an optional `predicate_vk_digest` and `linked_context_digest`, and a nonce. The floor for a fill of `sold` units at slot `now` is
$ "floor"("now") = "start" - floor(("start" - "end") dot ("now" - t_0) / (t_1 - t_0)), quad "min_buy" = ceil("sold" dot "floor"("now") / "total_sell"), $
clamped to `start` before $t_0$ and to `end` after $t_1$, and undefined after `expiry_slot`. A fill must take everything remaining or at least `min_lot`, so a griefer cannot shred an order into dust.

`FLASH_BEGIN_CORECEIPT_FILL` (opcode `99`) verifies the fill proof, burns the note's nullifier, creates a `304 B` `FlashFillLock` account (discriminator `"DRGFLSH1"`, address derived from `pool_id` and the nullifier), and pays `sold` units of `sell_mint` out of the pool vault to the solver. Before paying, it reads Solana's instructions sysvar and scans the *later* instructions of the same transaction for this program's opcode `100` naming the same solver as signer and the same writable pool and lock accounts. If none exists, BEGIN fails with `MissingAtomicSettleInstruction`. Between the two, the solver can route through any DEX or AMM. `FLASH_SETTLE_CORECEIPT_FILL` (opcode `100`) then requires `buy_delivered >= min_buy_required`, mints a `BuyProceedsNote` for the full `buy_delivered` to the maker's `receive_precommit` (so all price improvement goes to the maker), mints a `RemainderCoReceiptNote` for `rem_sell - sold` if the fill was partial, and closes the lock. The lock exists only within one transaction, so it leaves no permanent rent behind.

#example-box("A Dutch-floor partial fill at slot 1,060")[
  Maria posts a `CoReceipt` selling `total_sell = 10,000` units of asset S. Her floor decays from `start_min_buy = 5,000` to `end_min_buy = 4,000` units of asset B between slots `1,000` and `1,100`, expiring at slot `1,200`, with `min_lot = 1,000`.

  At slot `1,060` a solver fills `sold = 2,500`. The full-order floor is $5 thin 000 - floor((1 thin 000 dot 60) / 100) = 4 thin 400$, so $"min_buy" = ceil((2 thin 500 dot 4 thin 400) / (10 thin 000)) = 1 thin 100$. The solver's transaction borrows `2,500` S from the vault in instruction 99, swaps it through an AMM for `1,163` B, and settles in instruction 100. Maria receives a `BuyProceedsNote` for all `1,163` B (`63` above her floor) and a `RemainderCoReceiptNote` for `7,500` S that carries the same terms. Had the AMM returned only `1,090` B, instruction 100 would fail and the whole transaction, including the borrow, would revert.
]

#figure(
  kind: image,
  supplement: [Figure],
  sequence-ladder(
    (
      ("Maker Lair", "CoReceipt note", rgb("#eef4fa")),
      ("Dark CoW", "batch netter", rgb("#f6f2fa")),
      ("Solver", "no inventory", rgb("#fdf8f2")),
      ("Pool5 / DEX", "Solana vault", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, "1. CoReceipt (DRGCOREC/v1)", "terms + Dutch min_buy curve"),
      ("msg", 1, 2, "2. Netted batch + residual", "uniform price, surplus to makers"),
      ("msg", 2, 3, "3. FLASH_BEGIN (ix 99)", "verify proof; burn nf; open DRGFLSH1"),
      ("note", 3, "same tx: AMM swap"),
      ("msg", 2, 3, "4. FLASH_SETTLE (ix 100)", "buy_delivered >= min_buy; close lock"),
      ("msg", 3, 0, "5. BuyProceeds + Remainder", "all price improvement to maker"),
    ),
    col-spacing: 3.9,
    row-step: 0.94,
  ),
  caption: [Atomic flash fill of a rolling `CoReceipt`. Opcode 99 refuses to run unless a matching opcode 100 appears later in the same transaction, so the solver's borrow of `sell_mint` and its delivery of `buy_mint` succeed or revert together.],
) <fig-flash-coreceipt-cow>

=== Funded fiat escrow

The same note shape backs fiat on-ramps. A seller locks shielded tokens into a `CoReceipt` that releases when a committee of `pqtlsn` notaries attests, over post-quantum TLS, that a bank transfer with the expected status, recipient IBAN hash, minimum amount, and timestamp window really happened. The settlement daemon's `/v1/fiat/escrow` endpoint registers such escrows. It refuses any caller-supplied committee outright: if the seller could name the notaries, they could name themselves. The committee is the daemon's pinned $(2, 3)$ `PqTlsnCommittee`.

The endpoint also requires a `funding_joinsplit`. Its first output must equal the escrow's initial `CoReceipt` commitment, recomputed from the terms, fill secret, and escrow salt, and the funding must be fully shielded (no public withdrawal, no fee, no recipient). The join-split goes through the full verification path of the previous sections on the `LayerlessSpine` route, including the mandatory `Qrom128` Proof-of-Innocence. An escrow therefore cannot be funded from a flagged deposit, and cannot be funded by a note that has already been spent on either layer. Registration records both outputs in `SpineLeafMirror` and stores the committee digest; notary attestations are verified later, when the buyer claims through the `PqTlsnFiatCoReceipt` route.

== Dark CoW batch auctions over $"GR"(2^(128), 5)$

A continuous public order book leaks every order the moment it is posted, and the ordering of transactions within a block becomes something searchers pay to control. A *frequent batch auction* collects orders for a short window and clears them all at one uniform price, which removes the value of being first. A batch auction with public orders still leaks intent. DreggOS keeps orders encrypted under threshold RLWE and computes the clearing on ciphertexts, decrypting only aggregates. Matched opposite orders ("coincidences of wants", hence *CoW*) net against each other, and only the residual touches an AMM.

The arithmetic must be exact integer arithmetic, because these are token amounts. Native 128-bit machine words suggest working in $ZZ_(2^(128))$, which also makes RLWE cheap. Threshold decryption, however, needs Shamir reconstruction, and Lagrange coefficients divide by differences of evaluation points. In $ZZ_(2^(128))$ the even numbers have no inverses: with points `1` and `3`, the difference `2` is not invertible (`even_diff_no_inverse_mod_pow2`), so reconstruction fails for any committee larger than two.

The fix is to take evaluation points from the Galois ring $"GR"(2^(128), 5) = ZZ_(2^(128))[Y] slash (Y^5 + Y^2 + 1)$ (#link(<appC-galois-rings>)[Appendix C.6]). An element of this ring is a unit exactly when its reduction modulo 2 is non-zero in $"GF"(32) = FF_2[Y] slash (Y^5 + Y^2 + 1)$. Choosing 31 points whose reductions are the 31 distinct non-zero elements of $"GF"(32)$ makes every pairwise difference reduce to a non-zero element, hence a unit (`gr128_all_31_points_pairwise_diffs_invertible`), and Shamir reconstruction becomes exact for committees of up to 31 parties (`shamir_gr128_reconstruct_exact`). Inverses are computed by Hensel lifting: start from an inverse modulo 2 and apply $u <- u(2 - a u)$, which doubles the number of correct bits each step, so seven steps take $2^1$ to $2^(128)$.

#example-box([Hensel lifting the inverse of 3 to modulus $2^8$])[
  Start with $u_0 = 1$, since $3 dot 1 equiv 1 mod 2$. One step gives $u_1 = 1 dot (2 - 3) = -1 equiv 3 mod 4$, and indeed $3 dot 3 = 9 equiv 1 mod 4$. The next gives $u_2 = 3 dot (2 - 9) = -21 equiv 11 mod 16$, and $3 dot 11 = 33 equiv 1 mod 16$. The third gives $u_3 = 11 dot (2 - 33) = -341 equiv 171 mod 256$, and $3 dot 171 = 513 = 2 dot 256 + 1$. Three steps reach $2^8$; four more reach $2^(128)$. In the Galois ring the same iteration runs with $a$ and $u$ as degree-4 polynomials in $Y$.
]

=== Bit-gated step curves and certified clearing

Each order is submitted as a step curve over $M$ price buckets: $v_(i,k) = b_(i,k) dot "amt"_i$ with bits $b_(i,k) in {0, 1}$. A naive encoding lets the curve take any shape, and a non-monotone curve ("sell at price 3, not at 4, sell again at 5") lets a trader push the aggregate curve around to move the clearing price without real willingness to trade. The circuit requires $b_k and not b_(k+1) = 0$ for a sell curve, so once an order is willing to sell at some price it stays willing at every higher price, along with $"amt" <= "bal" <= B_"max"$ and $M dot B_"max" < 2^(48)$. Under those constraints the aggregate is monotone and cannot wrap around (`monotone_step_curve_no_spoof`, mirrored for buy curves by `monotone_buy_curve_no_spoof`). The $2^(48)$ bound matches the plaintext space left by the RLWE scaling factor $Delta = 2^(80)$ inside $ZZ_(2^(128))$.

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let ox = 0.4
    let oy = 0.6
    let sx = 1.6
    let sy = 0.028
    // axes
    line((ox, oy), (ox + 6 * sx + 0.5, oy), stroke: 0.7pt + luma(40), mark: (end: ">", fill: luma(40)))
    line((ox, oy), (ox, oy + 4.9), stroke: 0.7pt + luma(40), mark: (end: ">", fill: luma(40)))
    content((ox + 6 * sx + 0.3, oy - 0.42), text(size: 7.2pt)[bucket $k$])
    content((ox + 0.1, oy + 5.15), anchor: "west", text(size: 7.2pt)[aggregate quantity])
    for k in range(0, 6) {
      let x = ox + (k + 0.5) * sx
      line((x, oy - 0.08), (x, oy + 0.08), stroke: 0.5pt + luma(60))
      content((x, oy - 0.32), text(size: 7pt)[#k])
    }
    let dem = (150, 130, 100, 60, 40, 20)
    let sup = (10, 30, 70, 110, 130, 150)
    for (curve, col) in ((dem, rgb("#1f4e78")), (sup, rgb("#7a4b1e"))) {
      for k in range(0, 6) {
        let x0 = ox + k * sx
        let x1 = x0 + sx
        line((x0, oy + curve.at(k) * sy), (x1, oy + curve.at(k) * sy), stroke: 1.2pt + col)
        if k < 5 {
          line((x1, oy + curve.at(k) * sy), (x1, oy + curve.at(k + 1) * sy), stroke: 1.2pt + col)
        }
      }
    }
    let xc = ox + 3 * sx
    line((xc, oy), (xc, oy + 4.55), stroke: (paint: rgb("#2f6b3c"), thickness: 0.8pt, dash: "dashed"))
    content((xc, oy + 4.75), text(size: 7.2pt, fill: rgb("#2f6b3c"))[clearing price $nu_1$])
    content((ox + 0.15, oy + 150 * sy + 0.25), anchor: "west", text(size: 7.0pt, fill: rgb("#1f4e78"))[buy aggregate])
    content((ox + 0.15, oy + 10 * sy + 0.25), anchor: "west", text(size: 7.0pt, fill: rgb("#7a4b1e"))[sell aggregate])
    // annotation panel outside the plot
    rect((10.6, 1.2), (15.6, 4.6), radius: 0.1, fill: rgb("#fdf9f3"), stroke: 0.55pt + rgb("#7a4b1e"))
    content((13.1, 2.9), box(width: 4.7cm, {
      set par(justify: false, leading: 0.5em)
      set text(size: 7.0pt)
      [*One sell order*, #dm("amt = 40"):\
       #dm("bits 0 0 1 1 1 1") accepted,\
       contributes #dm("0 0 40 40 40 40").\
       \
       #dm("bits 0 1 0 1 1 1") refused:\
       $b_1 and not b_2 = 1$ violates\
       the monotone gate.]
    }))
  }),
  caption: [Bit-gated step curves in a Dark CoW batch. Each order contributes $b_(i,k) dot "amt"_i$ per bucket; monotone bits make both aggregates monotone, so they cross in one bucket that sets the uniform clearing price $nu_1$.],
) <fig-step-curves>

Two further certificates bind the solver. The first is per-order complementary slackness: at the uniform price $nu_1$, every in-the-money order fills completely and every out-of-the-money order fills zero. Without it, a solver could short-fill a winning order at the clearing price and keep the difference; with it, the users' total surplus equals the order book's conjugate value and no alternative fill gives any bucket more (`per_order_complementary_slackness_prevents_surplus_theft`).

The second is global optimality across the order book and $P$ constant-product AMM pools. The exact dual of a constant-product pool at prices $(nu_1, nu_2)$ contains the irrational term $2 sqrt(nu_1 nu_2 R_1 R_2)$, and a floating-point square root inside a proof is both non-deterministic across platforms and unsound. The solver instead supplies, per pool, an integer $s$ with $n_"fee" s^2 <= d_"fee" nu_1 nu_2 R_1 R_2$, a check in integers only that forces $s$ to be at most the true root, so $n nu_2 R_2 + d nu_1 R_1 - 2 n s$ is an upper bound on the exact dual term (`farkas_sqrt_floor_upper_bounds_exact_root`). Adding the order book's conjugate $sum_k (p_k - nu_1)^+ "buyCap"_k + sum_k (nu_1 - p_k)^+ "sellCap"_k$ gives a scaled dual upper bound. Weak duality then says that no feasible allocation beats it, and if the bound exceeds the solver's achieved utility $U^*$ by at most $epsilon$, no competing allocation beats $U^*$ by more than $epsilon$ (`farkas_cert_global_gap_sound`).

#spec-card(
  "Flash CoReceipt fills and GR(2¹²⁸, 5) Dark CoW clearing",
  tag: "DRGCOREC/v1 · DRGFLSH1 · ix 99 / 100",
  purpose: [Rolling partial-fill shielded swaps with no solver inventory; confidential uniform-price batch clearing with certified optimality.],
  inputs: [`CoReceipt` note and fill proof; `sold`, slot, route; encrypted bit-gated step curves; solver duals $(nu_1, nu_2)$ and per-pool $s$.],
  outputs: [`BuyProceedsNote(buy_delivered)`, optional `RemainderCoReceiptNote(rem_sell - sold)`, closed `DRGFLSH1`; clearing price and duality-gap certificate.],
  law: [Opcode 99 requires a later opcode 100 in the same transaction; `buy_delivered >= ceil(sold * floor / total_sell)`; exact $"GR"(2^(128), 5)$ Shamir for $t <= 31$; monotone aggregates; complementary slackness; integer duality gap $<= epsilon$.],
  refusals: [Missing settle, under-delivery, `sold < min_lot` (unless filling the remainder), slot past expiry, non-monotone bits, slackness violation, `s` failing the integer square bound.],
  proof: [Dsig/Crypto/GaloisRingRlweFba.lean · dreggference-wire/src/coreceipt_flash.rs · dreggference-program/src/coreceipt_flash.rs],
)

== Micropayments: one tick format, three settlement homes

Metered services—per-token inference, relay bandwidth, transclusion royalties—charge in units far smaller than any sensible transaction fee. A transaction per payment is out of the question. A signature per tick is also too heavy here: an `ML-DSA-44` signature is `2,420 B`, and a stream of thousands of ticks per minute would spend more bandwidth on authentication than on service. PayWord hash chains replace each signature with a hash preimage. The payer picks a secret seed $x_0$, iterates $x_(i+1) = H(x_i)$ up to $x_n$, and commits to the anchor $x_n$. Tick $k$ reveals $x_(n-k)$; the payee checks one hash, $H(x_(n-k)) = x_(n-k+1)$, against the previous tick, and at closeout only the latest preimage needs to go on chain.

All three DreggOS settlement homes speak the same `108 B` off-chain tick frame, `DTIK0001` (@fig-dtik-frame). The frame names the tab and allowance it pays against, so a preimage for one channel can never be mistaken for a tick on another, and carries the tick counter so a payee can check a skipped-ahead tick with $k - k'$ hashes.

#figure(
  kind: image,
  supplement: [Figure],
  fixed-ruler((
    (2.2, [`magic`], [DTIK0001 · 8 B], rgb("#eaf0f6"), 8),
    (4.3, [`tab_id`], [32 B], rgb("#eef4fa"), 40),
    (4.3, [`allowance_id`], [32 B], rgb("#fdf8f2"), 72),
    (1.4, [`tick`], [u32 LE], rgb("#f3f7ee"), 76),
    (3.6, [`preimage`], [$x_(n-k)$ (32 B)], rgb("#f6f2fa"), 108),
  )),
  caption: [The `108 B` `DTIK0001` tick frame shared by `DRGTAB01` tabs, `UserVault` channels, and shielded `DRGPOOL5` PayWord notes.],
) <fig-dtik-frame>

The step function differs by home, because each picks the hash that is cheap where it is verified. On Solana, the tab and vault programs use $H(x) = "Keccak256"("DTABPW01" || "tab_id" || "chain_id" || x)$, a `104 B` preimage that costs `137 CU` per step through the `sol_keccak256` syscall (`85 + 52`). Inside a zero-knowledge circuit, the shielded home uses the `Keccak-p[1600, 12]` permutation that the proof system already accelerates: $"TS256"("DRGPW12\x01" || "chan_domain" || x)$, `72 B`. In both cases the chain is domain-separated by channel, so a payer cannot reuse one hash chain across two payees.

=== Shielded PayWord notes

A shielded channel is a `DRGPOOL5` note whose type tag commits to the chain anchor and the channel terms,
$ "app_tag" = "TS256"("DRGPAYW/v1" || "pay_root" || "chan_domain"), $
where the channel domain hashes a `98 B` preimage,
$ "chan_domain" = "TS256"(& "DRGPWDOM/1" || "max_ticks" || "unit_price" || "expiry_slot" \
  & || "payee_owner_root" || "payer_refund_owner_root"). $
`SETTLE_OR_REFUND_POOL5_PAYWORD` (opcode `102`) burns the channel note with one 26-public-word proof and mints two notes at once: `PayeeProceedsNote(k * unit_price)` and `PayerRefundNote(deposit - k * unit_price)`.

The naive settlement circuit accepts any valid preimage from anyone. Since the payer generated the chain, the payer knows *every* preimage, including $x_(n-1)$. After consuming `10,000` ticks, the payer could race the payee to settlement with $k = 1$ and refund themselves almost everything. The circuit therefore splits settlement into two modes. Mode `0` (tick claim, $k > 0$) must be authenticated by `payee_owner_root`, so only the payee can choose which $k$ to settle. Mode `1` (refund, $k = 0$) is authenticated by `payer_refund_owner_root` and is valid only once the current slot reaches `expiry_slot`. Conservation `paid + refund == deposit` holds in both.

=== Public tabs and the operator bond

`DRGTAB01` is the public home: a `TabEscrow` opened against one worker (an inference operator, say) who has posted an `OperatorBond` and registered a model. At closeout the escrowed total splits three ways. The creator royalty is `total * royalty_bps / 10,000`, capped at `2,500` bps. The treasury fee is `(total - royalty) * treasury_bps / 10,000`, with a default of `1,500` bps, and is waived when the tab is paid in `$DREGG`. The worker receives the remainder. If the tab is paid in `$DREGG` and the worker's bond is active, not unbonding, and has its `auto_compound` flag set, the entire worker payout goes into the bond vault instead of the worker's wallet. The split percentages do not change; compounding only changes where the worker's share lands, and it raises the collateral backing that worker's future tabs.

#example-box("Closing a 1,000,000-unit inference tab")[
  A tab closes with `total = 1,000,000` units and `royalty_bps = 500`. In a stablecoin, the royalty is `50,000`, the treasury fee is $(950 thin 000 dot 1 thin 500) / (10 thin 000) = 142 thin 500$, and the worker receives `807,500`.

  The same tab paid in `$DREGG` has the same `50,000` royalty and no treasury fee, so the worker's share is `950,000`. With `auto_compound` set on an active bond, all `950,000` are credited to the bond vault, and the operator's bond grows by that amount without a separate deposit transaction.
]

=== Vaults and lazily opened channels

A user who pays many services would need one `TabEscrow` per worker, each locking its own deposit. `UserVault` instead holds one balance (a `192 B` vault account) that funds many payees, each through its own `PayChannel` (a `200 B` account) opened lazily on first use and settled by a Merkle-indexed PayWord segment. Channel identifiers only increase, so a closed channel cannot be reopened and replayed. A channel closes when the payee presents a release preimage, when it reaches its tick cap, or when the owner requests closure and `4,320` slots of grace pass, giving the payee time to settle the last ticks it holds.

#spec-card(
  "PayWord micropayments across three homes",
  tag: "DTIK0001 · DRGPAYW/v1 · DRGTAB01 · ix 102",
  purpose: [Meter high-frequency payments off chain with one hash per tick, settling into shielded notes, public bonded tabs, or a multi-payee vault.],
  inputs: [`108 B` `DTIK0001` frames; channel note and `chan_domain` (shielded), or `TabEscrow` + `OperatorBond` (public), or `UserVault` + `PayChannel`.],
  outputs: [`PayeeProceedsNote` + `PayerRefundNote` in one burn; or royalty / treasury / worker split with optional bond compounding; or per-channel segment settlement.],
  law: [`paid + refund == deposit`; mode `0` authenticated by `payee_owner_root` only; mode `1` only at `slot >= expiry_slot`; `royalty_bps <= 2,500`; treasury fee waived for `$DREGG`; monotone channel ids.],
  refusals: [Bad preimage, `k > max_ticks`, payer-signed tick claim, early refund (`PayWordRefundBeforeExpiry`), reopened channel id, close before grace expiry.],
  proof: [dreggference-wire/src/{pool5_payword,tab_escrow,pay_channel}.rs · identity/dregg-tab · dreggference-program/src/pq_tab.rs],
)
