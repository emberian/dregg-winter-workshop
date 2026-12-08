#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let nb(pos, nm, body, c, w: 150pt, dash: none, fill: white, th: 1.6pt) = box-node(P(..pos), align(center, text(size: 13pt, body)), c,
  name: nm, w: w, shape: fletcher.shapes.rect, inset: 7pt, dash: dash, fill: fill, th: th)
#let L(s) = text(size: 12pt, s)
#let panel(x, w, title, sub, body) = place(top + left, dx: x, dy: 92pt, box(width: w, height: 830pt, stroke: 1pt + faint, radius: 6pt, inset: 12pt, fill: white,
  stack(spacing: 6pt, text(size: 19pt, weight: "bold", title), text(size: 13pt, fill: muted, sub), v(4pt), body)))
#let note(body, c: faint) = box(width: 100%, stroke: 1.2pt + c, radius: 4pt, inset: 8pt, text(size: 12.5pt, body))

#let p09 = [
  #header(9, "Work distribution", "Three ways the client spreads or retries one projection: column shards with parity, a failover pool that never reuses a session, and an 8-token speculative conveyor.")
  #panel(0pt, 500pt, "Column sharding", [`stream_reinspire/colshard.rs`, client in `stream_failover/colshard.rs`],
    stack(spacing: 10pt,
      diagram(spacing: 0pt, edge-stroke: 1.5pt, mark-scale: 70%, label-size: 12pt,
        nb((230, 0), <c>, [*Client*: same query + KSK to all n = k + r workers], c-dreg, w: 380pt),
        nb((40, 110), <d1>, [W₁], c-dreg, w: 60pt), nb((120, 110), <d2>, [W₂], c-dreg, w: 60pt), nb((200, 110), <dk>, [W#text(size: 10pt)[k]], c-dreg, w: 60pt),
        nb((300, 110), <p1>, [W#text(size: 10pt)[k+1]], c-hf, w: 70pt), nb((400, 110), <pr>, [W#text(size: 10pt)[k+r]], c-hf, w: 70pt),
        nb((230, 220), <v>, [*verify each reply* against that shard's sketch (`verify_colshard_reply`)], c-ok, w: 400pt),
        nb((110, 330), <e>, [failed or slow shard = erasure; suspended, then `judge` recomputes from public W], c-bad, w: 220pt, dash: "dashed"),
        nb((350, 330), <dec>, [*k verified* → Cauchy decode over F\_q (`decrypt_colshard`) → decrypt], c-ok, w: 220pt),
        ..(<d1>, <d2>, <dk>, <p1>, <pr>).map(n => edge(<c>, n, "-|>", stroke: 1pt)),
        ..(<d1>, <d2>, <dk>, <p1>, <pr>).map(n => edge(n, <v>, "-|>", stroke: 1pt)),
        edge(<v>, <e>, "-|>", stroke: c-bad), edge(<v>, <dec>, "-|>", stroke: c-ok),
      ),
      note[Systematic (k + r, k) MDS code with an integer Cauchy parity matrix over F\_q, q = `Q_STREAM`: parity workers hold the real matrices W\_k+j, so the client needs no parity math until decode. Tolerates r faults. *Verify, then decode.*],
      note[`COLSHARD_MAX_SHARDS` = 16 · `COLSHARD_LIMB_RADIX` = 128 · `COLSHARD_MAX_LIMBS` = 4 · `COLSHARD_MAX_COEFF` = 2²⁰. No production default (k, r): tests use (2, 2), (2, 1), (3, 1).],
      note[Colluding shards see what one worker sees: no new non-collusion assumption (`colshard.rs:29-32`).],
    ))
  #panel(512pt, 500pt, "Failover pool", [`GrieflessStreamWorkerPool`, `stream_failover.rs`],
    stack(spacing: 10pt,
      diagram(spacing: 0pt, edge-stroke: 1.5pt, mark-scale: 70%, label-size: 12pt,
        nb((240, 0), <s>, [*fresh `StreamSession`* per attempt: new s, e, new KSK upload], c-dreg, w: 380pt),
        nb((240, 100), <w>, [worker i (optionally the next one in parallel after `hedge_after`)], c-dreg, w: 380pt),
        nb((290, 200), <ok>, [receipt binds QAUTH and sketch passes → decrypt], c-ok, w: 350pt),
        nb((290, 265), <to>, [deadline or transport → *suspect*, readmitted after cooldown], c-warn, w: 350pt),
        nb((290, 330), <bad>, [bad receipt or malformed reply → *quarantine*], c-bad, w: 350pt),
        nb((290, 395), <j>, [sketch rejects b\* → `judge` recomputes the cell from public W], c-bad, w: 350pt),
        nb((215, 500), <q>, [cell differs → quarantine + `SlashEvidence` to the `PendingSlashOutbox`], c-bad, w: 230pt, fill: tint(c-bad, a: 93%)),
        nb((410, 500), <u>, [incomplete → `Unjudged`], muted, w: 120pt),
        edge(<s>, <w>, "-|>"),
        edge(<w>, P(25, 100), P(25, 200), P(113, 200), "-|>", stroke: c-ok),
        edge(P(25, 200), P(25, 265), P(113, 265), "-|>", stroke: c-warn),
        edge(P(25, 265), P(25, 330), P(113, 330), "-|>", stroke: c-bad),
        edge(P(25, 330), P(25, 395), P(113, 395), "-|>", stroke: c-bad),
        edge(<j>, <q>, "-|>", stroke: c-bad), edge(<j>, <u>, "-|>"),
        edge(<to>, P(478, 265), P(478, 0), <s>, "-|>", stroke: (paint: c-warn, dash: "dashed"), label: L[next\ worker], label-side: right, label-pos: 0.5),
      ),
      note[A session shown to a worker that then failed is zeroized; it is never reused. `prepare` stages a warm spare session at each live worker.],
      note[A retired sketch entry is replaced from `SketchStock`; when the stock runs out the call errors rather than reuse a sketch.],
    ))
  #panel(1024pt, 488pt, "Speculative conveyor", [`mtp_conveyor.rs`, `MAX_SPECULATIVE_TOKENS` = 8],
    stack(spacing: 10pt,
      diagram(spacing: 0pt, edge-stroke: 1.5pt, mark-scale: 70%, label-size: 12pt,
        ..range(8).map(i => nb((25 + i * 56, 0), label("t" + str(i)), if i == 0 [*a*] else [d#text(size: 10pt, str(i))], if i == 0 { c-ok } else { c-pz }, w: 46pt)),
        nb((220, 110), <q>, [*one* `PackedStreamBatchQuery`, R = T = 8 rows per matrix: one KSK, one sketch check, then ticks], c-dreg, w: 420pt),
        nb((220, 230), <v>, [verify drafts: `Greedy` or lossless `RejectionSampling`], c-ok, w: 420pt),
        nb((90, 340), <acc>, [accept prefix k\_acc], c-ok, w: 160pt),
        nb((340, 340), <rb>, [roll back k\_acc..T: GDN state, conv1d, KV, RoPE], c-bad, w: 220pt),
        ..range(8).map(i => edge(label("t" + str(i)), <q>, "-|>", stroke: 0.9pt)),
        edge(<q>, <v>, "-|>"), edge(<v>, <acc>, "-|>", stroke: c-ok), edge(<v>, <rb>, "-|>", stroke: c-bad),
      ),
      note[a = the verified anchor token; d1 … d7 = drafts from the 27B model's `blk.64` MTP head or a pluggable draft head.],
      note[The batch costs one Galois-key upload and one pre-decrypt check for 8 tokens, so ticks for all 8 are released together, after the check.],
    ))
  #footer("hfhss/crates/dark-pouw/src/stream_reinspire/colshard.rs:10-54,103,467,544; dreggference-node stream_failover.rs:10-31,290-371, stream_failover/colshard.rs:1-15, mtp_conveyor.rs:1-70.")
]
