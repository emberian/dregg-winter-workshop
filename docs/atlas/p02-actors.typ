#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let actor(pos, nm, title, c, sees, trusted, w: 330pt, dash: none, extra: none) = box-node(P(..pos),
  align(left, stack(spacing: 6pt,
    text(size: 18pt, weight: "bold", fill: c.darken(10%), title),
    grid(columns: (52pt, 1fr), row-gutter: 5pt, column-gutter: 6pt,
      text(size: 11pt, weight: "bold", fill: muted)[SEES], text(size: 12.5pt, sees),
      text(size: 11pt, weight: "bold", fill: muted)[TRUSTED], text(size: 12.5pt, trusted)),
    ..if extra != none { (extra,) } else { () })),
  c, name: nm, w: w, dash: dash, shape: fletcher.shapes.rect, inset: 10pt, fill: white, th: 2pt)

#let tier(name, body) = box(fill: tint(c-dreg, a: 90%), inset: 5pt, radius: 3pt, width: 100%,
  text(size: 11.5pt)[*#name* #body])

#let lbl(s) = text(size: 11.5pt, s)

#let p02 = [
  #header(2, "Actors and trust", "Who sees what, and what each party is trusted for. Solid: the serving path. Dashed: exists in code, not on the dreggference serving path.")
  #diagram(spacing: 0pt, edge-stroke: 1.4pt, mark-scale: 70%, label-size: 11.5pt, edge-corner-radius: 6pt,
    actor((190, 330), <cl>, "Client (payer)", c-dreg,
      [own prompt + plaintext, secret s, public W or a dsketch, A₁/A₂, b\*],
      [to pay ticks; to keep its dsketch secret],
      w: 360pt,
      extra: stack(spacing: 4pt,
        tier("Laptop", [mmaps weights, builds its own sketch]),
        tier("Mobile", [dsketch only, 0 B weights; optional edge head, T = 8]),
        tier("Browser", [CLI tier: dsketch only. The shipped web page runs the `wasm_zc_*` zero-custodian path, not StreamReinsPIRe]))),
    actor((800, 330), <wk>, "Worker (operator)", c-dreg,
      [RLWE ciphertexts `B_in`, one Galois key per row, public W; never s],
      [availability only. Correctness rests on the client's sketch and on the bond],
      w: 340pt,
      extra: text(size: 11.5pt, fill: muted)[`dreggference-node` + C++ GPU worker (DPW1). Signs receipts with Ed448 + ML-DSA-44. Column-shard workers: k + r of them see what one worker sees; no extra non-collusion assumption.]),
    actor((1360, 330), <ch>, "Challenger", c-bad,
      [a worker-signed receipt, the client's QAUTH, public W],
      [nothing: anyone but the worker. Posts 10,000,000 lamports (court) or 50,000,000 (Ed448 fraud)],
      w: 330pt,
      extra: text(size: 11.5pt, fill: muted)[The finder's 10 % of a court or scan slash goes to the tab payer, not the challenger.]),
    actor((800, 735), <sol>, "Solana programs", c-chain,
      [all account state: bonds, tabs, cases, stages],
      [escrow, PayWord claims (≤ 4,096 ticks per claim), court verdicts, verifier receipts],
      w: 340pt,
      extra: text(size: 11.5pt, fill: muted)[`dreggference-program`, `dreggference-col-dispute`, `dsig-solana-sbf`, `qsag-solana-sbf`]),
    actor((1360, 735), <reg>, "Model registrar / config authority", c-kg,
      [model manifest, `w_mat_root`],
      [registering models; the authority can replace operational config with `UPDATE_CONFIG` (7)],
      w: 330pt,
      extra: text(size: 11.5pt, fill: muted)[Distrusted on admissibility: anyone may run `DISPUTE_WINNING_TILE` (op 6) to clear a model's admissible flag.]),
    actor((190, 755), <cu>, "Custodians (3)", c-hf,
      [each: 2 pair keys + hints U = S·W; the released plaintext],
      [at most 1 of 3 corrupt; security with abort],
      w: 360pt, dash: "dashed",
      extra: text(size: 11.5pt, fill: muted)[Threshold-decryption and malicious-3PC paths only (`dark_custodiand`, `*_3proc` binaries). StreamReinsPIRe has zero custodians.]),
    actor((520, 95), <rel>, "Onion relays", c-net,
      [constant-rate, fixed-size cells],
      [nothing: any m of k + m disjoint 3-relay circuits may drop or corrupt],
      w: 330pt),
    actor((1250, 95), <no>, "zkTLS notaries", c-pz,
      [TLS handshake transcript; one Shamir share each of the handshake secret],
      [fewer than t of n corrupt; release a share only after t signatures],
      w: 420pt, dash: "dashed",
      extra: text(size: 11.5pt, fill: muted)[`panzk-zktls` only. A trusted dealer stands in for the shared ECDHE, which is not implemented.]),

    edge(<cl>, <wk>, "-|>", shift: 10pt, label: lbl[KSK rows × 118,784 B · query · 108 B ticks], label-side: left),
    edge(<wk>, <cl>, "-|>", shift: 10pt, label: lbl[b\* + 4,028 B signed receipt], label-side: left),
    edge(<cl>, <rel>, "<|-|>", stroke: (paint: c-net, dash: "dashed"), label: lbl[optional transport], label-side: left),
    edge(<rel>, <wk>, "<|-|>", stroke: (paint: c-net, dash: "dashed")),
    edge(<cl>, <sol>, "-|>", label: lbl[`OPEN_PQ_TAB`: funds max\_ticks × price], label-side: right, label-pos: 0.6),
    edge(<wk>, <sol>, "-|>", shift: -14pt, label: lbl[`CLAIM_PQ_TAB_TICKS`], label-side: right),
    edge(<sol>, <wk>, "-|>", shift: -14pt, stroke: c-bad, label: text(fill: c-bad, size: 11.5pt)[slash 50 % of bond], label-side: right),
    edge(<ch>, <sol>, "-|>", stroke: c-bad, label: lbl[disputes, scan / Ed448 evidence], label-side: left),
    edge(<reg>, <sol>, "-|>", label: lbl[`REGISTER_MODEL`], label-side: left),
    edge(<cl>, <cu>, "<|-|>", stroke: (paint: c-hf, dash: "dashed"), label: lbl[decryption shares], label-side: left),
  )
  #place(bottom + right, dy: -4pt, legend(
    (line-sw(ink), [serving path]), (line-sw(muted, dash: "dashed"), [not on the dreggference serving path]), (line-sw(c-bad), [slashing flow]),
  ))
  #footer("dreggference/docs/SECURITY_MODEL.md, CHANNELS.md; node inference.rs ClientTier; colshard.rs:29-32; onion_transport.rs:1-13; panzk-zktls threshold_notary.rs; dreggference-wire protocol.rs, receipt.rs, ed448_slash.rs. No notary actor exists in dreggference itself.")
]
