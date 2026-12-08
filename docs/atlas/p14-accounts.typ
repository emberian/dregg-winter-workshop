#import "style.typ": *

#let acct(name, disc, seeds, size, mk, rm, c: c-dreg, never: false) = box(width: 100%, stroke: (left: 4pt + c, rest: 0.8pt + faint), radius: 3pt, inset: (x: 8pt, y: 7pt), fill: white,
  stack(spacing: 5pt,
    [#text(size: 14.5pt, weight: "bold", name) #h(1fr) #text(size: 12pt, fill: muted, font: "Menlo", disc) #if size != "" [#text(size: 12pt, fill: muted)[· #size]]],
    text(size: 12.5pt, font: "Menlo", fill: c.darken(20%), seeds),
    text(size: 13pt)[#text(fill: c-ok, weight: "bold")[+] #mk #h(10pt) #text(fill: if rm == "never" { muted } else { c-bad }, weight: "bold")[−] #text(fill: if rm == "never" { muted } else { ink }, rm)]))

#let group(title, c, ..cards) = stack(spacing: 7pt, text(size: 14pt, weight: "bold", fill: c, upper(title)), ..cards.pos())

#let panel(title, sub, c, body, dash: none) = box(width: 100%, stroke: (paint: c, thickness: 1.8pt, dash: dash), radius: 5pt, inset: 10pt, fill: tint(c, a: 95%),
  stack(spacing: 8pt, [#text(size: 18pt, weight: "bold", fill: c, title) #h(6pt) #text(size: 12.5pt, fill: muted, sub)], body))

#let p14 = [
  #header(14, "On-chain account map", [Every PDA and account type, with seeds, size, the instruction that creates it (+) and the one that closes it (−). Lifecycles are complete: every rent-bearing account now has a close.], part: "IV · Accountability")
  #grid(columns: (1090pt, 1fr), column-gutter: 14pt,
    panel("dreggference-program", "zero-alloc Pinocchio, 0 B heap", c-dreg, grid(columns: (1fr, 1fr, 1fr), column-gutter: 10pt, row-gutter: 10pt,
      stack(spacing: 10pt,
        group("config + registry", c-dreg,
          acct("ProtocolConfig", "DRGCONF5", "[\"config\"]", "174 B", [`INIT_CONFIG` (0)], "never"),
          acct("ModelRecord", "DRGMODL2", "[\"model\", model_id u64]", "206 B", [`REGISTER_MODEL` (1)], "never")),
        group("bond + identity", c-id,
          acct("OperatorBond", "DRGOPBD4", "[\"operator\", operator]", "168 B", [`BOND_OPERATOR` (2)], [`CLOSE_OPERATOR` (10): nothing bonded, owed, disputed or locked], c: c-id),
          acct("Operator vault (Token-2022)", "", "[\"operator_vault\", operator]", "", [`BOND_OPERATOR` (2)], [(10), with the bond], c: c-id),
          acct("OperatorNodeIdentity", "DRGNDID1", "[\"nodeid\", operator]", "428 B", [`REGISTER_OPERATOR_NODE_ID` (22); keys rotate via `ROTATE_OPERATOR_NODE_ID` (21)], [(10), or a rejected proof of possession (25)], c: c-id)),
      ),
      stack(spacing: 10pt,
        group("slashing", c-bad,
          acct("ML-DSA job", "DRGMLJB1/F1", "[\"mldsajob\", digest, owner]", "", [(30) / (34)], [`CLOSE` (33), or consumed by a slash], c: c-bad),
          acct("Ed448Job", "DRGEDJB1", "[\"ed448job\", digest, owner]", "", [(21) / (22) / (23)], [`FINALIZE_ED448` (25)], c: c-bad),
          acct("BondDisputeRecord", "DRGBDC01", "[\"bondcase\", dispute58_pda]", "185 B", [`OPEN_BOND_DISPUTE` (14)], [`SETTLE` (15) / `RELEASE` (16)], c: c-bad),
          acct("Scan evidence", "DRGSCN01", "no seeds: client-allocated", "", [`INIT_SCAN_EVIDENCE` (45)], [(48) or the slash (47)], c: c-bad),
          acct("Opslash marker", "DRGOPSL1", "[\"opslash\", worker, digest]", "16 B", [(15) / (25) / (47)], "never", c: c-bad),
          acct("slash burn sink", "", "[\"slash_burn\"]", "", [not created by the program], "never", c: c-bad)),
      ),
      stack(spacing: 10pt,
        group("payment", c-warn,
          acct("TabEscrow", "DRGTAB01", "[\"pqtab\", payer, nonce32]", "416 B", [`OPEN_PQ_TAB` (26) / (19)], [`FINALIZE_TAB_EXPIRY` (29)], c: c-warn),
          acct("Tab token vault", "", "[\"pqtab_vault\", tab]", "", [(26)], [(29) CloseAccount], c: c-warn),
          acct("UserVault", "DRGUVLT1", "[\"uvault\", owner, nonce]", "192 B", [`OPEN_VAULT` (64)], [`CLOSE_VAULT` (67)], c: c-warn),
          acct("PayChannel", "DRGPCHN1", "[\"pchan\", vault, channel_id]", "200 B", [(68)], [(69) release or cap / (71)], c: c-warn)),
        group("anonymous pool", c-pz,
          acct("AnonPoolState", "DRGPOOL4", "[\"anonpool\", pool_id]", "", [`INIT_ANON_POOL` (17)], "never", c: c-pz),
          acct("PoolNullifierRecord", "DRGPNUL1", "[\"poolnull\", pool_id, nullifier]", "152 B", [`OPEN_ANON_POOL_TAB` (19)], "never", c: c-pz)),
      ),
    )),
    stack(spacing: 12pt,
      panel("dreggference-col-dispute", "Dispute58 court", c-chain,
        stack(spacing: 6pt,
          acct("Case (standalone)", "DRGD5801", "[\"dispute58\", worker, sha(open_body)]", "1,248 B", [`OPEN_DISPUTE` (0)], [`CLOSE_DISPUTE` (9)], c: c-chain),
          acct("Case (from a program)", "DRGD5801", "[\"dispute58\", source_program, worker, receipt_digest, challenger]", "1,248 B", [`OPEN_FROM_PROGRAM` (10), CPI from op 14], [(9); a slash leaves a 16 B tombstone], c: c-chain))),
      panel("dsig-solana-sbf", "on-chain ZK verifier", c-dsig,
        stack(spacing: 6pt,
          acct("Verifying key", "", "[\"pq-wprg-vk\", writer, salt]", "≤ 1 MiB", [`INIT_VK` (0) → `FREEZE_VK` (2)], [`CLOSE_VK` (12), writer only], c: c-dsig),
          acct("Proof stage", "", "[\"pq-zk-stage\", writer, salt]", "≤ 640 KiB", [`INIT_STAGE` (3)], [`FINALIZE_EPHEMERAL_CLOSE` (7) / `CLOSE_STAGE` (8)], c: c-dsig),
          acct("MMR accumulator", "PQMMRA02", "[\"pq-zk-mmr\", authority, namespace, pinned_vk_digest]", "1,680 B", [`INIT_MMR` (9)], [`CLOSE_MMR` (13), authority only], c: c-dsig))),
      panel("qsag-solana-sbf", "PQ treasury", c-qs,
        stack(spacing: 6pt,
          acct("Treasury vault", "PQVAULT2", "[\"pq-treasury\", payer, genesis]", "", [`INIT_PQ_TREASURY` (0)], "never", c: c-qs),
          acct("Std128 stage", "", "[\"pq-stage\", vault, writer]", "", [`OPEN_PQ_STAGE` (2)], [(4) settle / (5) abort], c: c-qs))),
    ),
  )
  #v(8pt)
  #panel("dreggference-program · spine vault", "ops 80-90: the optimistic respond-or-slash bridge for sheetpan receipt chains (page 11)", c-misc, grid(columns: (1fr, 1fr, 1fr, 1fr), column-gutter: 10pt,
    acct("ZkSpineVault", "DRGSPV02 · 682 B", "[\"zk_spine_vault\", spine_id, bushel, instance, digest]", "", [(80)], "never", c: c-misc),
    acct("SpineTip", "DRGSPT04 · 422 B", "[\"spine_tip\", vault, seq]", "", [(81)], [finalize (87) / slash (86)], c: c-misc),
    acct("SpineChallenge", "DRGSPC01 · 99 B", "[\"spine_challenge\", tip, fault]", "", [(82)], [`CLOSE_SPINE_CHALLENGE` (89)], c: c-misc),
    acct("SpinePayout", "DRGSPN01 · 121 B", "[\"spine_payout_nf\", vault, nonce]", "", [(88)], "never", c: c-misc)))
  #v(8pt)
  #text(size: 14pt)[*Cross-program edges.* op 14 → court `OPEN_FROM_PROGRAM` (CPI); the court never calls back, op 15/16 read its status byte. Op 19 and the spine vault → verifier op 7 (CPI) and read the 80 B `PQVERF02` return data. Op 18 and qsag use the forward `Instructions` sysvar in both directions: the spend must immediately precede the exact deposit, and the deposit must immediately follow that spend. PDA creation uses `CreateAccountAllowPrefund`, so prefunded rent is topped up rather than overcharged. Authority-only parameter updates are `UPDATE_CONFIG` (7) and `UPDATE_MODEL_RECORD` (8); `DISPUTE_UNDECODABLE_SCALE` (9) is permissionless and stops new tabs on a model whose committed weight block does not decode.]
  #footer("dreggference-wire protocol.rs, receipt.rs, ed448_slash.rs, pq_receipt.rs, tab_escrow.rs, pay_channel.rs, anon_pool.rs, spine_vault.rs, scan_slash.rs; dreggference-col-dispute lib.rs; dsig-solana-wire wire.rs; qsag-solana-sbf wire.rs, treasury.rs. VK rent reclaim is OP_CLOSE_VK (12); MMR rent reclaim is OP_CLOSE_MMR (13); MMR seeds include the nonzero pinned VK digest. CLOSE_OPERATOR and the DRGSPT04 layout are in the tree; their LiteSVM runs belong to the batch integrator.")
]
