#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let card(pos, nm, title, body, c, w: 300pt, dash: none, fill: white) = box-node(P(..pos),
  align(left, stack(spacing: 5pt, text(size: 15pt, weight: "bold", fill: c.darken(10%), title), text(size: 12.5pt, body))),
  c, name: nm, w: w, shape: fletcher.shapes.rect, inset: 9pt, th: 1.8pt, dash: dash, fill: fill)
#let colhead(x, s) = node(P(x, 0), text(size: 13pt, weight: "bold", fill: muted, upper(s)), stroke: none)

#let p12 = [
  #header(12, "Every path to a slash", [The real `step_optimistic_slash`: evidence, the gate it must pass, the instruction path, and the one routine they end in. A slash is forfeiture, not restitution.], part: "IV · Accountability")
  #diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 12.5pt, edge-corner-radius: 6pt,
    colhead(150, "evidence"), colhead(520, "gate"), colhead(930, "path"), colhead(1360, "outcome"),
    card((150, 105), <e1>, "Signed StreamReceipt",
      [worker's Ed448 + ML-DSA-44 receipt, the client's QAUTH (Ed25519 precompile), manifest path; within 14,400 slots of issue (min 1,500)], c-dreg),
    card((150, 300), <e2>, [Scan evidence `DRGSCN01`],
      [query row, PTQ1 column, y-cell path + opening; written in ≤ 1,000 B chunks; ≥ 2 slots old before use], c-dreg),
    card((150, 470), <e3>, "Ed448 equivocation",
      [two `FraudStatement`s for one slot with different payload digests; kinds `Equivocation`, `OffCodewordShare`, `ForgedKingRoot`, `CorruptStreamColumn` (a worker's per-receipt commitment)], c-id),
    card((150, 610), <e4>, "Ed448 computational fault",
      [one statement + a `DRGCFLT1` witness ≤ 600 B: droplet strips (`CorruptDropletStrip`), SCRAPE parity (`OffCodewordShare`, `ForgedKingRoot`). No `CorruptStreamColumn` witness: a wrong column goes through (b) or (c).], c-id),
    card((150, 760), <e5>, "Unanswered spine tip",
      [a `ZkSpineVault` tip with a challenged fault left unanswered at its deadline (page 11)], c-misc),

    card((520, 250), <g1>, "ML-DSA-44 receipt job",
      [ops 30-34, PDA `["mldsajob", digest, owner]`. pk ‖ sig = 3,732 B in ≥ 4 writes of ≤ 1,000 B, then `STEP` (K = 4 rows). Ends `ACCEPTED` or `REJECTED`; consumed by the path.
       #v(3pt) The first `STEP` is owner-signed while `WRITING`; once `RUNNING`, anyone may crank. Tabs also refuse a worker with any unbond pending and pin withdrawal through the tab/receipt dispute window.], c-warn, w: 330pt),
    card((520, 545), <g2>, "ML-DSA-44 statement job",
      [op 34 (`OPEN_MLDSA_FRAUD_STMT_JOB`): one `ACCEPTED` job per `FraudStatement`; identity must be verified with a pinned key], c-warn, w: 330pt),

    card((930, 105), <b>, [Bond dispute #h(4pt) #text(fill: muted)[(b)]],
      [`OPEN_BOND_DISPUTE` (14): challenger bond 10,000,000 lamports; third parties pay ×(1 + active) once ≥ 4 are open, capped at 16×, while the receipt's own client always pays the base; `active_disputes` += 1; withdraw locked to deadline (+30,390 slots). CPI `OPEN_FROM_PROGRAM` into the court.], c-dreg, w: 360pt),
    card((930, 285), <court>, [Dispute58 court #h(4pt) #text(fill: muted, size: 12pt)[(page 13)]],
      [`SETTLE_BOND_SLASH` (15) if the case reads `SlashWorker`; `RELEASE_BOND_DISPUTE` (16) on exoneration or deadline. Verdict is read from the court account, never called back.], c-chain, w: 360pt),
    card((930, 440), <c>, [Instant scan slash #h(4pt) #text(fill: muted)[(c)]],
      [`INSTANT_SCAN_COLUMN_SLASH` (47): re-runs the column, checks the receipt and consumes the ML-DSA job, all in one transaction. No court; `active_disputes` untouched.], c-dreg, w: 360pt),
    card((930, 610), <d>, [Ed448 fraud slash #h(4pt) #text(fill: muted)[(d)]],
      [`OPEN` (23) escrows 50,000,000 lamports → `STEP` (24, 56 units, anyone) → `FINALIZE` (25, anyone). Rejected: challenger bond to `["slash_burn"]`. No slot deadline.], c-id, w: 360pt),
    card((930, 765), <sp>, "Spine tip slash",
      [`SLASH_UNANSWERED_SPINE_TIP` (86): the tip's bond is `max(base, payouts_total)`; 10 % to the challenger, 90 % into the vault. Not an operator-bond slash.], c-misc, w: 360pt),

    card((1360, 330), <sl>, [`slash_operator_bond`],
      [*50 %* of bonded + unbonding stake (`DEFAULT_SLASH_BPS` = 5,000) in \$DREGG.
       #v(3pt) finder *10 %* (`SLASH_FINDER_BPS` = 1,000), treasury *90 %*; no finder: treasury 100 %.
       #v(3pt) marker PDA `["opslash", worker, digest]`: each receipt slashed once.
       #v(3pt) operator deactivated below `min_operator_bond`.], c-bad, w: 300pt, fill: tint(c-bad, a: 93%)),
    card((1360, 590), <fin>, "Who is the finder",
      [court and scan slashes: the *tab payer* (`TabPayerProof`); with no proof, treasury 100 % only after half the window. Ed448: the *challenger*.], muted, w: 300pt),

    edge(<e1>, <g1>, "-|>"), edge(<e2>, <c>, "-|>", bend: -8deg),
    edge(<e3>, <g2>, "-|>"), edge(<e4>, <g2>, "-|>"),
    edge(<g1>, <b>, "-|>"),
    edge(<g1>, <c>, "-|>"),
    edge(<g2>, <d>, "-|>"),
    edge(<b>, <court>, "-|>", label: text(size: 12pt)[CPI], label-side: left),
    edge(<e5>, <sp>, "-|>"),
    edge(<court>, <sl>, "-|>", stroke: c-bad), edge(<c>, <sl>, "-|>", stroke: c-bad), edge(<d>, <sl>, "-|>", stroke: c-bad),
  )
  #footer("dreggference-program processor.rs:1008 (slash_operator_bond_indexed), bond_dispute.rs, scan_slash.rs, ed448_slash.rs, pq_receipt.rs, spine_vault.rs:497; dreggference-wire protocol.rs:54-114, receipt.rs, scan_slash.rs, ed448_slash.rs, pq_receipt.rs.")
]
