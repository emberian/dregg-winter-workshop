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

#let p04 = [
  #header(4, "Payment state machines", "Left: the DRGTAB01 tab, the only payment path the worker serves. Right: UserVault + PayChannel, on-chain and in the SDK, used only by operator CLI commands.")
  #place(top + left, dx: 0pt, dy: 92pt, box(width: 745pt, height: 820pt, stroke: 1pt + faint, radius: 6pt, inset: 12pt, fill: white)[
    #text(size: 19pt, weight: "bold", fill: c-dreg)[`DRGTAB01` tab escrow] #h(8pt) #text(size: 13pt, fill: muted)[PDA `["pqtab", payer, nonce32]`, 416 B]
    #v(6pt)
    #diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 13pt,
      start(P(40, 110), <s0>),
      start(P(40, 300), <s1>),
      st((300, 200), <open>, [*Open*\ #text(size: 12pt)[status 0]], c-dreg),
      st((300, 410), <exp>, [*Expiring*\ #text(size: 12pt)[status 1]], c-warn),
      st((300, 590), <cl>, [*Closed*\ #text(size: 12pt)[account deleted]], muted, fill: faint),
      edge(<s0>, <open>, "-|>", label: L[`OPEN_PQ_TAB` (26)\ payer signs, funds], label-side: left, label-pos: 0.6),
      edge(<s1>, <open>, "-|>", label: L[`OPEN_ANON_POOL_TAB` (19)\ pool note + ZK receipt], label-side: right, label-pos: 0.35),
      edge(<open>, P(470, 185), P(470, 215), <open>, "-|>", label: L[`CLAIM_PQ_TAB_TICKS` (27)\ anyone; Δ ≤ 4,096 ticks], label-side: left, label-pos: 0.5),
      edge(<open>, <exp>, "-|>", label: L[`INITIATE_TAB_EXPIRY` (28)\ anyone, slot > expiry + claim\_grace], label-side: left),
      edge(<exp>, P(470, 395), P(470, 425), <exp>, "-|>", label: L[claims still accepted], label-side: left, label-pos: 0.5),
      edge(<exp>, <cl>, "-|>", label: L[`FINALIZE_TAB_EXPIRY` (29)\ anyone, ≥ 150 slots later;\ refund unclaimed + rent to payer], label-side: left),
    )
    #place(top + left, dx: 0pt, dy: 640pt, box(width: 720pt, stroke: 1.2pt + c-id, radius: 4pt, inset: 10pt, fill: tint(c-id, a: 92%))[
      #text(weight: "bold", fill: c-id)[Off-chain PayWord ticks] #text(size: 13pt)[(`identity/crates/dregg-tab`)]
      #v(4pt)
      #text(size: 13pt)[
        seed #sym.arrow.r H #sym.arrow.r H #sym.arrow.r … #sym.arrow.r pay\_root = H^max(seed), with H(x) = Keccak-256("DTABPW01" ‖ tab\_id ‖ chain\_id ‖ x).
        Tick k reveals H^(max − k)(seed) in a 108 B `DTIK0001` frame. A claim checks H^Δ(preimage) = last preimage with `sol_keccak256`; payout Δ · unit\_price, split royalty / treasury (0 % on \$DREGG) / worker.]
    ])
  ])
  #place(top + left, dx: 770pt, dy: 92pt, box(width: 742pt, height: 820pt, stroke: (paint: muted, thickness: 1.4pt, dash: "dashed"), radius: 6pt, inset: 12pt, fill: white)[
    #text(size: 19pt, weight: "bold", fill: c-id)[UserVault + PayChannel] #h(8pt) #text(size: 13pt, fill: c-bad, weight: "bold")[not wired into the serving path]
    #v(6pt)
    #diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 13pt,
      start(P(40, 110), <v0>),
      st((260, 110), <vault>, [*UserVault*\ #text(size: 12pt)[free · reserved · open\_channels]], c-id, w: 230pt),
      st((260, 330), <ch>, [*PayChannel open*\ #text(size: 12pt)[reserves cap\_ticks × price]], c-id, w: 230pt),
      st((260, 520), <req>, [*Close requested*\ #text(size: 12pt)[then `CLOSE_PAY_CHANNEL`]], c-warn, w: 230pt),
      st((560, 520), <cc>, [*Channel closed*], muted, fill: faint, w: 150pt),
      st((560, 110), <vc>, [*Vault closed*], muted, fill: faint, w: 150pt),
      edge(<v0>, <vault>, "-|>", label: L[`OPEN_VAULT`\ (64)], label-side: right),
      edge(<vault>, P(220, 45), P(300, 45), <vault>, "-|>", label: L[`TOP_UP_VAULT` (65) anyone · `WITHDRAW_VAULT_FREE` (66) owner], label-side: left),
      edge(<vault>, <vc>, "-|>", label: L[`CLOSE_VAULT` (67)\ 0 channels,\ 0 reserved], label-side: right),
      edge(<vault>, <ch>, "-|>", label: L[`OPEN_PAY_CHANNEL` (68)\ owner; id > last\_channel\_id], label-side: right),
      edge(<ch>, P(100, 315), P(100, 345), <ch>, "-|>", label: L[`SETTLE_PAY_CHANNEL` (69)\ anyone: Merkle\ PayWord step], label-side: right),
      edge(<ch>, <req>, "-|>", label: L[`REQUEST_CHANNEL_CLOSE` (70)\ owner], label-side: right),
      edge(<ch>, <cc>, "-|>", label: L[`SETTLE` with release (payee signs)\ or tick = cap], label-side: left, label-pos: 0.55),
      edge(<req>, <cc>, "-|>", label: L[(71)], label-side: left, label-pos: 0.5),
    )
    #place(top + left, dx: 0pt, dy: 610pt, box(width: 716pt, stroke: 1.5pt + c-warn, radius: 4pt, inset: 10pt, fill: white)[
      #kv(
        text(weight: "bold")[`CHANNEL_CLOSE_GRACE_SLOTS`], [*4,320* slots in the working tree; *150* at HEAD and in `CHANNELS.md:176`],
        text(weight: "bold")[release secret], [`release_commit = Keccak("DRGPCREL" ‖ vault ‖ channel ‖ release)`: not bound to a tick],
        text(weight: "bold")[`MAX_SPLIT_BPS`], [2,500 to the channel's split recipient; SOL shares that would leave a recipient below rent fold into the payee (working tree)],
        text(weight: "bold")[who uses it], [`dreggference-node` CLI `open-vault` / `open-channel` / `settle-channel`, the SDK and its tests. `http_node.rs` never touches it; no watcher settles before the grace runs out.],
      )
    ])
  ])
  #footer("dreggference-wire tab_escrow.rs (MAX_CLAIM_STEP_TICKS, MIN_CLAIM_GRACE_SLOTS = 150), pay_channel.rs (ix 64-71); dreggference-program pq_tab.rs, pay_channel.rs; identity/crates/dregg-tab lib.rs (MAX_ALLOWANCE_TICKS = 2^20), vault.rs; node channel.rs:2.")
]
