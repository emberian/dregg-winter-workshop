#import "style.typ": *
#import "p01-system.typ": showmap, P

#let pn(x, y, l) = node(P(x, y), pin(l), stroke: none, inset: 0pt)
#let pins = (
  pn(395, 22, "a"), pn(425, 22, "b"), pn(455, 22, "c"), pn(485, 22, "d"), pn(515, 22, "e"), pn(545, 22, "f"), pn(575, 22, "g"), pn(605, 22, "h"),
  pn(560, 252, "i"), pn(590, 252, "j"), pn(860, 845, "k"), pn(1100, 264, "l"),
)
#let st-open = box(fill: c-bad, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[OPEN])
#let st-wt = box(fill: c-warn, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[FIXED IN WORKING TREE])
#let st-part = box(fill: c-warn.darken(10%), inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[PARTLY])
#let f(l, st, body) = grid(columns: (22pt, 1fr), column-gutter: 6pt, pin(l), text(size: 13pt)[#st #body])

#let p13 = [
  #header(13, "Known weak points: review findings, 2026-12-08", "The system map with each finding pinned where it bites. Status checked against HEAD (ad2f3a64) and the uncommitted working tree on 2026-12-08.")
  #place(top + left, dx: 0pt, dy: 84pt, scale(74%, origin: top + left, reflow: false, showmap(pins: pins)))
  #place(top + left, dx: 1132pt, dy: 84pt, box(width: 380pt, stroke: 1.5pt + c-bad, radius: 5pt, inset: 10pt, fill: white, stack(spacing: 9pt,
    f("a", st-wt, [ML-DSA receipt job: anyone could `STEP` mid-upload, rejecting the challenger's job. Now owner-only while `WRITING`. Per-challenger and re-openable, so griefing rather than a permanent block.]),
    f("b", st-part, [Zero ML-DSA pin: register now refuses it (decode + tab open; not at HEAD). The client still checks the pin only when `expected_mldsa44_pk_hash` is set; it defaults to `None`.]),
    f("c", st-wt, [Receipts near the end of unbonding: tab opens now refuse an unbonding worker and lock its withdrawal through the tab's last claim slot plus the receipt dispute span, covering scan, Ed448 and bond-dispute slashes. Tab horizon capped at `~7 d`.]),
    f("d", st-wt, [Court turns: challenger 150 vs worker 4,320 slots at HEAD; both 4,320 in the working tree. Docs still say 150.]),
    f("e", st-part, [PayChannel grace: 150 at HEAD, 4,320 now. No watcher settles channels, and the serving path never uses PayChannel.]),
    f("f", st-part, [`release_commit` hashes vault, channel and release, no tick. The working tree requires the payee's signature to spend it.]),
  )))
  #place(top + left, dx: 0pt, dy: 745pt, box(width: 1512pt, stroke: 1.5pt + c-bad, radius: 5pt, inset: 10pt, fill: white, grid(columns: (1fr, 1fr, 1fr), column-gutter: 16pt, row-gutter: 10pt,
    f("g", st-part, [Split recipient in SOL: now refused if it is the vault or channel; sub-rent shares fold into the payee. Uncreditable (e.g. executable) recipients: not determined.]),
    f("h", st-part, [Operator Ed448, PQ root and ML-DSA pin never rotate. Config (`UPDATE_CONFIG`, 7) and model royalty (8) became mutable in the working tree.]),
    f("i", st-open, [One public A (seed `dreggference/stream-reinspire/v1`) for every session; only s, e are fresh. Lattice precomputation amortizes across all users.]),
    f("j", st-open, [The thin client's sketch is whatever built its `DRGSKT04` file (BLAKE3 integrity, not authentication). One bad b\* retires the entry; re-arming needs the weights.]),
    f("k", st-open, [On-chain verifier: `MAX_WORD_VARS` = 13 (≤ 8,192 words, batch included). A failing proof reverts; there is no rejected state to record.]),
    f("l", st-open, [`agent_continuation::UmemBoundary.heap` is a running digest of writes, "not itself a proved Twist write". RAM inside one turn is Twist-proved.]),
  )))
  #footer("per-finding evidence: dreggference-program pq_receipt.rs:118-135, pq_tab.rs:121-165, processor.rs:907-967, pay_channel.rs:362-475; dreggference-wire ed448_slash.rs:352, pay_channel.rs:46; hfhss-wire col_dispute.rs:558-563; node dpw_packed_gpu.rs:419,1094-1108, http_node.rs:145, dsketch.rs; dsig-solana-wire wprg.rs:12-15; panzk-zkvm agent_continuation.rs:123-165.")
]
