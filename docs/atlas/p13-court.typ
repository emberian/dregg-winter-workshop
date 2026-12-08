#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let ch-c = rgb("#8a4fb0")
#let wk-c = c-dreg
#let state(pos, nm, n, name, turn, to) = {
  let c = if turn == "challenger" { ch-c } else { wk-c }
  box-node(P(..pos), align(left, stack(spacing: 4pt,
    [#text(size: 12pt, fill: muted)[#n] #h(3pt) #text(size: 15pt, weight: "bold", raw(name))],
    text(size: 12pt)[#text(fill: c, weight: "bold", turn) turn · timeout #sym.arrow.r #text(weight: "bold", fill: if to == "Slash" { c-bad } else { c-ok }, to)])),
    c, name: nm, w: 300pt, shape: fletcher.shapes.rect, r: 10pt, inset: 9pt, th: 2pt)
}
#let op(s) = text(size: 12.5pt, s)

#let p13 = [
  #header(13, "The Dispute58 court", [Two-level bisection of one 58-bit StreamReinsPIRe cell: the `optimistic_extracts` carrier for inference receipts. Whose turn it is, and what each timeout decides.], part: "IV · Accountability")
  #place(top + left, dx: 0pt, dy: 95pt, diagram(spacing: 0pt, edge-stroke: 1.6pt, mark-scale: 75%, label-size: 12.5pt, label-sep: 9pt, edge-corner-radius: 6pt,
    node(P(170, 0), text(size: 15pt, weight: "bold", fill: ch-c)[CHALLENGER TURNS], stroke: none),
    node(P(620, 0), text(size: 15pt, weight: "bold", fill: wk-c)[WORKER TURNS], stroke: none),
    box-node(P(170, 60), align(center)[*Case opened*\ #text(size: 12pt)[`OPEN_FROM_PROGRAM` (10) via bond dispute, or `OPEN_DISPUTE` (0)]], muted, name: <open>, w: 300pt, shape: fletcher.shapes.rect),
    state((170, 150), <s1>, 1, "WaitingBStar", "challenger", "Exonerate"),
    state((620, 230), <s2>, 2, "WaitingWorkerY", "worker", "Slash"),
    state((170, 310), <s3>, 3, "WaitingSelectCase", "challenger", "Exonerate"),
    state((620, 390), <s4>, 4, "WaitingWorkerCoarse", "worker", "Slash"),
    state((170, 470), <s5>, 5, "WaitingPickChunk", "challenger", "Exonerate"),
    state((620, 550), <s6>, 6, "WaitingWorkerFine", "worker", "Slash"),
    state((170, 630), <s7>, 7, "FinePosted", "challenger", "Exonerate"),
    box-node(P(400, 730), align(center)[*SlashWorker*], c-bad, name: <slash>, w: 200pt, shape: fletcher.shapes.rect, fill: tint(c-bad, a: 85%)),
    box-node(P(80, 730), align(center)[*ExonerateWorker*], c-ok, name: <ex>, w: 200pt, shape: fletcher.shapes.rect, fill: tint(c-ok, a: 85%)),

    edge(<open>, <s1>, "-|>"),
    edge(<open>, P(620, 60), <s2>, "-|>", label: op[opened with a b\* opening], label-fill: paper, label-side: left, label-pos: 0.3),
    edge(<s1>, <s2>, "-|>", label: op[`OPEN_BSTAR` (11)], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s2>, <s3>, "-|>", label: op[`WORKER_OPEN_Y` (1)], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s3>, <s4>, "-|>", label: op[`SELECT_CASE` (2): B (matmul) or A (packing)], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s4>, <s5>, "-|>", label: op[`WORKER_POST_COARSE` (3): ≤ 64 sums], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s5>, <s6>, "-|>", label: op[`CHALLENGER_PICK_CHUNK` (4)], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s6>, <s7>, "-|>", label: op[`WORKER_POST_FINE` (5): 32 steps × 16], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s7>, <slash>, "-|>", stroke: c-bad, label: op[`RESOLVE_CASE_B/A_STEP` (6/7):\ step fault], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: left),
    edge(<s7>, <ex>, "-|>", stroke: c-ok, label: op[step matches honest], label-fill: paper, label-pos: 0.5, label-anchor: "center", label-side: right),
    edge(<s4>, P(880, 390), P(880, 730), P(502, 730), "-|>", stroke: (paint: c-bad, dash: "dashed"), label: op[`BoundaryFault`: last coarse sum ≠ target], label-fill: paper, label-side: left, label-pos: 0.8),
    edge(<s6>, P(840, 550), P(840, 705), P(460, 705), P(460, 712), "-|>", stroke: (paint: c-bad, dash: "dashed"), label: op[`ContinuityFault`: last fine sum ≠ next coarse sum], label-fill: paper, label-side: right, label-pos: 0.75),
  ))
  #place(top + left, dx: 1010pt, dy: 95pt, box(width: 500pt, stroke: 1.2pt + faint, radius: 5pt, inset: 12pt, fill: white)[
    #text(size: 17pt, weight: "bold")[Turn timeouts] #h(5pt) #live
    #v(4pt)
    #set text(size: 14pt)
    #grid(columns: (1fr, auto), row-gutter: 8pt, column-gutter: 14pt,
      [], text(weight: "bold", fill: muted)[current],
      [worker (`WORKER_ROUND_TIMEOUT_SLOTS`)], [4,320],
      [challenger (`ROUND_TIMEOUT_SLOTS`)], [4,320],
      [`MAX_CASE_SLOTS` (3 worker + 4 challenger turns)], [30,240],
      [`COURT_WINDOW_SLOTS` (+150 cushion)], [30,390],
      [`MIN_UNBOND_SLOTS` (14,400 + window + 6,000)], [50,790],
    )
    #v(6pt)
    #text(size: 12.5pt, fill: muted)[The turns are symmetric: 4,320 slots ≈ 29 min at 400 ms per slot. Anyone may call `CLAIM_TIMEOUT` (8).]
  ])
  #place(top + left, dx: 1010pt, dy: 330pt, box(width: 500pt, stroke: 1.2pt + faint, radius: 5pt, inset: 12pt, fill: white)[
    #text(size: 17pt, weight: "bold")[What is bisected]
    #v(4pt)
    #set text(size: 14pt)
    One cell of Y = `B_in`·W mod `Q_STREAM` = 2⁵⁸ − 9·2²⁸ + 1 (hence "58").\
    Coarse: ≤ 64 cumulative chunk sums (`MAX_COARSE_CHUNKS`).\
    Fine: 32 step sums of 16 scalars (`FINE_STEPS`, `SUB_CHUNK`).\
    ≤ 32,768 scalars per case. Case B: the matmul; Case A: the packing (b\* − Y). A batch receipt with one shared Galois-key row is adjudicable in Case A: the one-row root is a leaf hash, a deeper root a node hash, so the shapes cannot be confused.
  ])
  #place(top + left, dx: 1010pt, dy: 580pt, box(width: 500pt, stroke: 1.2pt + faint, radius: 5pt, inset: 12pt, fill: white)[
    #text(size: 17pt, weight: "bold")[Closing a case] #text(size: 13pt, fill: muted)[`CLOSE_DISPUTE` (9)]
    #v(4pt)
    #set text(size: 14pt)
    Needs a final verdict and, for a program-opened case, the bond-dispute record already settled or released.\
    #text(fill: c-bad, weight: "bold")[Slash]: case lamports to the challenger; a 16 B `DRGD58CL` tombstone stays.\
    #text(fill: c-ok, weight: "bold")[Exonerate]: the challenger bond (with escalation) goes to the worker; account closed.\
    Case PDA 1,248 B, bond 10,000,000 lamports.
  ])
  #footer("hfhss/crates/hfhss-wire/src/col_dispute.rs:538-631 (constants, Dispute58Status), :2062 apply_claim_timeout, :1518 init_dispute_state; dreggference-col-dispute/src/lib.rs; dreggference-wire protocol.rs:85-99.")
]
