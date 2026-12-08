#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let step(pos, nm, title, body, c, w: 260pt, dash: none) = box-node(P(..pos),
  align(left, stack(spacing: 4pt, text(size: 14.5pt, weight: "bold", fill: c.darken(10%), title), text(size: 12.5pt, body))),
  c, name: nm, w: w, shape: fletcher.shapes.rect, inset: 8pt, th: 1.8pt, dash: dash, fill: white)
#let lane(y, h, title, c) = place(top + left, dx: 0pt, dy: y, box(width: 1512pt, height: h, fill: tint(c, a: 94%), radius: 4pt,
  inset: 8pt, text(size: 13pt, weight: "bold", fill: c, title)))
#let pill(s) = box(fill: white, stroke: 1pt + c-dsig, radius: 8pt, inset: (x: 5pt, y: 2.5pt), text(size: 10.5pt, font: "Menlo", s))

#let p10 = [
  #header(10, "Anonymous pool and the on-chain ZK verifier", [`AnonPool` + `qsag`: a deposit becomes a leaf; a spend proof is uploaded, cranked across many transactions, and consumed once to open an unlinkable tab.], part: "III · Economy and transport")
  #block(width: 100%, height: 830pt, {
    lane(0pt, 170pt, "DEPOSITOR · qsag treasury", c-qs)
    lane(180pt, 150pt, "OFF-CHAIN (client)", c-misc)
    lane(340pt, 280pt, "dsig-solana-sbf  (verifier program)", c-dsig)
    lane(630pt, 200pt, "dreggference-program", c-dreg)
    place(top + left, dx: 0pt, dy: 0pt, diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 12.5pt, edge-corner-radius: 6pt,
      node(P(0, 0), [], stroke: none),
      step((300, 95), <dep>, [`DEPOSIT_ANON_POOL_LEAF` (18)], [exactly the pool denomination. Mode 0: depositor signs a System transfer. Mode 1: the instruction before it must be qsag `SPEND_ATOMIC_1TX_POOL` (6); qsag reciprocally requires this exact deposit next, both checked through the `Instructions` sysvar], c-qs, w: 420pt),
      step((850, 95), <tree>, [Pool tree], [4-ary, depth `POOL_QUAD_DEPTH` = 10 → 4¹⁰ = 1,048,576 leaves (`ANON_POOL_DEPTH` = 20 binary is legacy, refused at init)], c-pz, w: 400pt),
      step((300, 260), <note>, [Note], [secret + nullifier kept by the user; Merkle path from the node's `/v1/pool/merkle-proof`], c-misc, w: 420pt),
      step((850, 260), <prove>, [Spend proof], [host prover in `dsig-solana-wire` (`std`): a Lean WPRG / SLBC circuit pinned by `spend_vk_digest` in the pool's `PoolSpendGate`], c-misc, w: 400pt),
      step((1330, 260), <limits>, [Circuit budget], [`MAX_WORD_VARS` = `MAX_ROW_VARS` = 13: ≤ 8,192 words (batch axis included). GF(2⁶⁴) ⊂ GF(2¹⁹²), `sol_keccak256`, 24 PoW bits. ≥ 81.29 bits QROM, ≥ 109.99 classical.], c-misc, w: 330pt, dash: "dashed"),
      step((200, 420), <up>, [Upload], [`INIT_STAGE` (3) `["pq-zk-stage", writer, salt]`, `WRITE_STAGE` (4) in chunks ≤ 920 B (proof ≤ 655,360 B → ≤ 713 writes), `FREEZE_STAGE` (5)], c-dsig, w: 340pt),
      step((1330, 420), <fail>, [No rejection state], [a failing check reverts the transaction; the stage stays `FROZEN` / `VERIFYING` until its writer closes it (8). The chain never records "invalid".], c-misc, w: 330pt, dash: "dashed"),
      step((200, 560), <stage>, [Stage phases], [`WRITING` 0 → `FROZEN` 1 → `VERIFYING` 2 → `VERIFIED` 3], c-dsig, w: 340pt),
      step((300, 740), <open>, [`OPEN_ANON_POOL_TAB` (19)], [12 accounts; any relayer may submit, terms are fixed by the proof. CPI the verifier's `FINALIZE_EPHEMERAL_CLOSE` (7): closes the stage to the fee payer, returns an 80 B `PQVERF02` receipt; `check_spend_receipt` validates it], c-dreg, w: 440pt),
      step((850, 740), <null>, [`PoolNullifierRecord`], [`["poolnull", pool_id, nullifier]`, 152 B: the note is spent once], c-pz, w: 330pt),
      step((1290, 740), <tab>, [`DRGTAB01` tab, Open], [`["pqtab", refund_owner, nonce]`; payword\_id = SHA-256("DRGTAB/POOLID/v1" ‖ pool ‖ nullifier). Serves like any tab (page 8).], c-warn, w: 380pt),
      edge(<dep>, <tree>, "-|>", label: text(size: 12pt)[leaf], label-side: left),
      edge(<dep>, <note>, "-|>"),
      edge(<note>, <prove>, "-|>", label: text(size: 12pt)[witness], label-side: left),
      edge(<prove>, P(850, 330), P(300, 330), P(300, 380), "-|>", label: text(size: 12pt)[proof bytes], label-side: left, label-pos: 0.3),
      edge(<up>, P(398, 430), "-|>"),
      edge(<up>, <stage>, "-|>"),
      edge(<stage>, P(200, 650), P(150, 650), P(150, 740), <open>, "-|>", label: text(size: 12pt)[`VERIFIED`], label-side: left, label-pos: 0.12),
      edge(<open>, <null>, "-|>"), edge(<null>, <tab>, "-|>"),
      edge(<tree>, <prove>, "-|>", stroke: (paint: muted, dash: "dotted"), label: text(size: 12pt)[root], label-side: left),
    ))
    // crank chain
    place(top + left, dx: 400pt, dy: 380pt, box(width: 720pt, stroke: 1.5pt + c-dsig, radius: 5pt, inset: 10pt, fill: white)[
      #text(size: 14.5pt, weight: "bold", fill: c-dsig)[`VERIFY_CRANK` (6)] #text(size: 12.5pt)[— no signer; anyone cranks; ≤ 1.4 M CU per transaction]
      #v(4pt)
      #{
        let ph = ("OUTER", "SHOUT_T", "SHOUT_GKR", "PUB_AND_INNER", "WPRG_WEIGHTS", "INNER_FINAL", "RING_SWITCH", "BF_SUMCHECK", "BF_WFINAL", "TREE0_LEAVES", "TREE0_MERKLE", "INNER_TREES", "FINAL_CHECK", "DONE")
        ph.map(pill).join(text(size: 11pt, fill: c-dsig)[ → ])
      }
      #v(3pt)
      #text(size: 11.5pt, fill: muted)[extra steps for circuits with a scratch tail: `OUTER_EQ`, `OUTER_CONST`, `INNER_EQ`, `WEIGHT_FOLD`; for SLBC circuits: `SLIR_CONST`, `SLIR_WEIGHTS`]
    ])
  })
  #footer("dreggference-program processor.rs:1215-1480, pq_tab.rs:612-900; dreggference-wire anon_pool.rs, pool_spend.rs:33, tab_escrow.rs:172; dsig-solana-wire wire.rs:8-38, wprg.rs:12-15, slab.rs:35-66, pcs.rs:5-32; dsig-solana-sbf program.rs (CreateAccountAllowPrefund, OP_CLOSE_VK/OP_CLOSE_MMR); qsag-solana-sbf treasury.rs (reciprocal next-instruction check).")
]
