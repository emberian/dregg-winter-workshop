#import "style.typ": *

#let closed = box(fill: c-ok, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[CLOSED])
#let invariant = box(fill: c-dsig, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[INVARIANT])
#let watch = box(fill: c-warn, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[VERIFY])
#let row(st, title, body) = grid(columns: (72pt, 1fr), column-gutter: 8pt,
  st,
  stack(spacing: 3pt, text(size: 13.5pt, weight: "bold", title), text(size: 12.2pt, body)))
#let card(x, y, w, h, title, col, rows) = place(top + left, dx: x, dy: y, box(width: w, height: h, stroke: 1.4pt + col, radius: 6pt, inset: 11pt, fill: white,
  stack(spacing: 9pt,
    text(size: 18pt, weight: "bold", fill: col, title),
    v(1pt),
    ..rows)))

#let p13 = [
  #header(13, "Engineering ledger: closures and invariants", "A calm read of the 2026-12-08 review after the fixes: what is now closed in the tree, which limits are deliberate design boundaries, and what must remain under acceptance verification.")

  #card(0pt, 92pt, 748pt, 395pt, "Verified closures", c-ok, (
    row(closed, "PayChannel serving rail", [`paychannel.rs` serves `POST /v1/channel/register` and `/v1/channel/voucher`, carries vouchers on `DRGBIN` op 13, persists the highest voucher in an atomic private `.channels` journal, and a 10 s watcher settles inside the 4,320-slot close grace.]),
    row(closed, "Receipt-job upload race", [`STEP_MLDSA_RECEIPT_JOB` is owner-signed while `WRITING`; public cranking begins only after the job is `RUNNING`.]),
    row(closed, "Court clock and unbond horizon", [Challenger and worker turns are both 4,320 slots. Tab opening refuses an unbonding worker and extends withdrawal through the tab/receipt dispute span.]),
    row(closed, "Rent and key lifecycle", [`OP_CLOSE_VK` (12) and `OP_CLOSE_MMR` (13) reclaim verifier/MMR rent; MMR seeds pin their VK digest. `ROTATE_OPERATOR_NODE_ID` rotates the Ed448 node identity under proof of possession.]),
    row(closed, "Atomic qsag pool deposit", [`SPEND_ATOMIC_1TX_POOL` and `DEPOSIT_ANON_POOL_LEAF` bind each other through the forward `Instructions` sysvar in both directions: neither half can execute alone.]),
    row(closed, "Worker discovery authentication", [`DRGWADV1` adverts are conjunctively signed by strict Ed448 identity and operator-pinned ML-DSA-44, then checked against live bond/identity/model accounts before use.]),
  ))

  #card(764pt, 92pt, 748pt, 395pt, "Spine-vault hardening", c-ok, (
    row(closed, "Allowed proof keys", [`DRGSPV02` rules pin `admitted_lane_vk_root`, a depth-8 Merkle root of admitted object-lane verifying keys; permissionless VK registration no longer makes a self-made key meaningful to the vault.]),
    row(closed, "Chained state and append-only outbox", [Every tip chains `prev_agent_state_root` → `agent_state_root`; lanes chain the agent state, the seal ends on the declared outbox state, and outbox count/root growth is monotone within the rail's capacity.]),
    row(closed, "Value-at-risk bonds", [The wire rule is `tip_bond(payouts_total) = max(base_bond, payouts_total)`, with base asserter bond ≥ 0.1 SOL and challenger response bond ≥ 0.01 SOL.]),
    row(closed, "Lean outbox rail", [`OUTBOX_SPINE_SLBC` embeds `prefix_spine_d4.slbc`; `CLAIM_ZK_SPINE_OUTBOX` accepts the prefix-spine rail through `dsig-solana-sbf` SLBC v2 with the payout statement bound to vault, recipient, amount, nonce, program, and root.]),
    row(closed, "Current wire discriminators", [The hardened layout is `DRGSPV02` / `DRGSPT03` with spine opcodes 80…90, including `RESPOND_SPINE_OUTBOX_APPEND` (90). Account sizes are fixed by the wire type rather than chosen by deployments.]),
  ))

  #card(0pt, 505pt, 748pt, 390pt, "Deliberate design invariants", c-dsig, (
    row(invariant, "Security tiers are explicit, not implicit", [`Everyday80` is the serving default; `Standard128` / `Standard128Compact` / `Standard128Deep` are separate parameter sets. A proof, sketch, CRS epoch, or lattice estimate is valid only under its declared tier and domain.]),
    row(invariant, "CRS epochs rotate the public A", [Epoch 0 with zero genesis is the legacy shared CRS. Any nonzero `--crs-epoch` requires a nonzero cluster genesis; clients reject foreign genesis/epoch metadata. Rotation changes precomputation cost but is not itself a soundness proof.]),
    row(invariant, "Optimistic spine tips require DA", [The vault validates roots and fault games, not hidden lane bytes. Challengers need timely access to the lane receipts/openings they dispute; data availability is therefore an operating requirement of the optimistic rail.]),
    row(invariant, "On-chain verifier word ceiling", [`MAX_WORD_VARS` = 13. Large sheetpan steps do not become small by wishful encoding; only circuits emitted within the SBF verifier's budget are on-chain rails.]),
    row(invariant, "Sketch integrity is operational", [`DRGSKT04` uses BLAKE3 integrity rather than authentication. Deployment must keep sketch files on a trusted path or re-derive them from weights; a bad `b*` retires its entry.]),
  ))

  #card(764pt, 505pt, 748pt, 390pt, "Acceptance surface", c-warn, (
    row(watch, "Full-system LiteSVM acceptance", [`dreggference-node/tests/full_system_litesvm_acceptance.rs` runs compiled SBF programs against an in-process `LiteSvmRpc` bridge and multiple worker roles. This is the system-level gate for payment, identity, court, and settlement regressions.]),
    row(watch, "Narrow tests for moving lanes", [Shared-tree lanes are still landing spine-vault, C127, Lean, and discovery changes. The meaningful gate is the narrow test that exercises the changed instruction or circuit, plus exact counts/bytes for generated artifacts—not a broad unfiltered suite.]),
    row(watch, "Accept before decrypt", [Every serving backend must keep the ordering: verify receipt and public/Freivalds sketch before touching secrets, decrypt only after enough verified shards, pay only verified work, and quarantine malformed or fraudulent replies.]),
    row(watch, "Documentation is not the control plane", [This atlas is a map. The authoritative facts are the executable wire types, SBF processors, Lean descriptors, and acceptance tests named in the page footers.]),
  ))

  #footer("dreggference-node paychannel.rs, worker_discovery.rs, tests/full_system_litesvm_acceptance.rs; dreggference-program processor.rs, spine_vault.rs; dreggference-wire spine_vault.rs, spine_outbox.rs; dsig-solana-wire wire.rs; qsag treasury.rs; hfhss-wire col_dispute.rs; veil/CommonsMind.lean.")
]
