#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let st(pos, nm, body, c, w: 200pt, dash: none, fill: auto) = box-node(P(..pos), align(center, body), c, name: nm, w: w,
  shape: fletcher.shapes.rect, r: 12pt, inset: 10pt, th: 2pt, dash: dash, fill: fill)
#let L(body, c: ink) = text(size: 13pt, fill: c, body)
#let start(pos, nm) = node(pos, [], name: nm, shape: circle, radius: 7pt, fill: ink, stroke: none)
#let kv(..xs) = {
  set text(size: 13pt)
  grid(columns: (auto, auto), column-gutter: 10pt, row-gutter: 6pt, ..xs.pos())
}

#let p08 = [
  #header(8, "Payment: one payer, two rails", [A `PqTab` escrow paid in arrears by PayWord ticks, or a `PayChannel` prepaid by Merkle vouchers: the worker bills both through one `PayerAccount`.], part: "III · Economy and transport")
  #place(top + left, dx: 0pt, dy: 92pt, box(width: 745pt, height: 820pt, stroke: 1pt + faint, radius: 6pt, inset: 12pt, fill: white)[
    #text(size: 19pt, weight: "bold", fill: c-dreg)[`PqTab`: the `DRGTAB01` escrow] #h(6pt) #live #h(6pt) #text(size: 13pt, fill: muted)[PDA `["pqtab", payer, nonce32]`, 416 B]
    #v(6pt)
    #diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 13pt,
      start(P(40, 200), <s0>),
      start(P(40, 330), <s1>),
      st((300, 200), <open>, [*Open*\ #text(size: 12pt)[status 0]], c-dreg),
      st((300, 410), <exp>, [*Expiring*\ #text(size: 12pt)[status 1]], c-warn),
      st((300, 590), <cl>, [*Closed*\ #text(size: 12pt)[account deleted]], muted, fill: faint),
      edge(<s0>, <open>, "-|>", label: L[`OPEN_PQ_TAB` (26)\ payer signs, funds], label-side: left, label-pos: 0.45),
      edge(<s1>, <open>, "-|>", label: L[`OPEN_ANON_POOL_TAB` (19)\ pool note + ZK receipt], label-side: right, label-pos: 0.3),
      edge(<open>, P(470, 185), P(470, 215), <open>, "-|>", label: L[`CLAIM_PQ_TAB_TICKS` (27)\ anyone; Δ ≤ 4,096 ticks], label-side: left, label-pos: 0.5),
      edge(<open>, <exp>, "-|>", label: L[`INITIATE_TAB_EXPIRY` (28)\ anyone, slot > expiry + claim\_grace], label-side: left),
      edge(<exp>, P(470, 395), P(470, 425), <exp>, "-|>", label: L[claims still accepted], label-side: left, label-pos: 0.5),
      edge(<exp>, <cl>, "-|>", label: L[`FINALIZE_TAB_EXPIRY` (29)\ anyone, ≥ 150 slots later;\ refund unclaimed + rent to payer], label-side: left),
    )
    #place(top + left, dx: 0pt, dy: 618pt, box(width: 720pt, stroke: 1.2pt + c-id, radius: 4pt, inset: 10pt, fill: tint(c-id, a: 92%))[
      #text(weight: "bold", fill: c-id)[Off-chain PayWord ticks] #text(size: 13pt)[(`identity/crates/dregg-tab`)]
      #v(4pt)
      #text(size: 13pt)[
        seed #sym.arrow.r H #sym.arrow.r H #sym.arrow.r … #sym.arrow.r pay\_root = H^max(seed), with H(x) = Keccak-256("DTABPW01" ‖ tab\_id ‖ chain\_id ‖ x).
        Tick k reveals H^(max − k)(seed) in a 108 B `DTIK0001` frame. A claim checks H^Δ(preimage) = last preimage with `sol_keccak256`; payout Δ · unit\_price, split royalty / treasury (0 % on \$DREGG) / worker.
        #v(3pt)
        *The client side is typed.* A tick leaves only by consuming a `VerifiedPayment`: a non-`Clone` `VerifiedReceipt` (worker key, ML-DSA-44 pin, model, rows, `y_root`, QAUTH, slot) plus the `SketchVerifiedOutput` of the same response. One verified response pays at most once. #landed #h(3pt) #text(fill: muted)[routing every backend through it:] #flight]
    ])
  ])
  #place(top + left, dx: 770pt, dy: 92pt, box(width: 742pt, height: 820pt, stroke: (paint: c-id, thickness: 1.6pt), radius: 6pt, inset: 12pt, fill: white)[
    #text(size: 19pt, weight: "bold", fill: c-id)[UserVault + `PayChannel`] #h(6pt) #landed #h(6pt) #text(size: 13pt, fill: muted)[`DVCH0002` vouchers on the serving path]
    #v(6pt)
    #diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 13pt,
      start(P(40, 110), <v0>),
      st((260, 110), <vault>, [*UserVault*\ #text(size: 12pt)[free · reserved · open\_channels]], c-id, w: 230pt),
      st((260, 300), <ch>, [*PayChannel open*\ #text(size: 12pt)[reserves cap\_ticks × price]], c-id, w: 230pt),
      st((260, 455), <req>, [*Close requested*\ #text(size: 12pt)[then `CLOSE_PAY_CHANNEL`]], c-warn, w: 230pt),
      st((560, 455), <cc>, [*Channel closed*], muted, fill: faint, w: 150pt),
      st((560, 110), <vc>, [*Vault closed*], muted, fill: faint, w: 150pt),
      edge(<v0>, <vault>, "-|>", label: L[`OPEN_VAULT`\ (64)], label-side: right),
      edge(<vault>, P(220, 45), P(300, 45), <vault>, "-|>", label: L[`TOP_UP_VAULT` (65) anyone · `WITHDRAW_VAULT_FREE` (66) owner], label-side: left),
      edge(<vault>, <vc>, "-|>", label: L[`CLOSE_VAULT` (67)\ 0 channels,\ 0 reserved], label-side: right),
      edge(<vault>, <ch>, "-|>", label: L[`OPEN_PAY_CHANNEL` (68)\ owner; id > last\_channel\_id], label-side: right),
      edge(<ch>, P(100, 285), P(100, 315), <ch>, "-|>", label: L[`SETTLE` (69)\ anyone: Merkle step], label-side: right, label-pos: 0.62, label-fill: white),
      edge(<ch>, <req>, "-|>", label: L[`REQUEST_CHANNEL_CLOSE` (70)\ owner], label-side: right),
      edge(<ch>, <cc>, "-|>", label: L[`SETTLE` with release (payee signs)\ or tick = cap], label-side: left, label-pos: 0.55),
      edge(<req>, <cc>, "-|>", label: L[(71)], label-side: left, label-pos: 0.5),
    )
    #place(top + left, dx: 0pt, dy: 548pt, box(width: 716pt, stroke: 1.5pt + c-dreg, radius: 4pt, inset: 10pt, fill: tint(c-dreg, a: 95%))[
      #text(size: 15pt, weight: "bold", fill: c-dreg)[One billing path: `PayerAccount`] #h(5pt) #landed
      #v(2pt)
      #kv(kw: 100pt, size: 12.5pt, gap: 2pt,
        key("one rule set"), [`PayerKey::{Tab, Channel}`: `charge_tab`, `admit_session` and the query-key binding apply the same sequence, in-flight, QAUTH and coverage rules to either payer. A query names a channel by its PDA in the 32-byte `tab` field.],
        key("refusals"), [`402` when the bill would exceed what was paid (channels are prepaid, no credit) · `410` once a close request is seen · `401` until the owner binds a query key.],
        key("canonical"), [every registration re-derives the escrow PDA from its bytes and checks the bump: a squatted or foreign-program address is refused, also on journal replay.],
        key("close watcher"), [every 10 s the worker scans its channels and lands `SETTLE_PAY_CHANNEL` once the owner starts the close clock or the backlog reaches 1,000,000 lamports: far inside the 4,320-slot grace.],
        key("payout"), [SPL / USDC payout accounts are created with `CreateIdempotent`, so a retried settle never fails on an existing account.])
    ])
  ])
  #footer("dreggference-wire tab_escrow.rs (MAX_CLAIM_STEP_TICKS, MIN_CLAIM_GRACE_SLOTS = 150), pay_channel.rs (ix 64-71); dreggference-program pq_tab.rs, pay_channel.rs; identity/crates/dregg-tab lib.rs, vault.rs; node paychannel.rs, http_node.rs (PayerAccount, PayerKey, check_escrow_address, channel routes, opcode 13), verified_receipt.rs, chain.rs, tests/full_system_litesvm_acceptance.rs (pay_channel_vouchers_pay_for_inference_and_the_watcher_settles_on_close).")
]
