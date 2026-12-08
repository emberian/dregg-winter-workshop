#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let nb(pos, nm, body, c, w: 150pt, dash: none, fill: white, th: 1.6pt) = box-node(P(..pos), align(center, text(size: 13pt, body)), c,
  name: nm, w: w, shape: fletcher.shapes.rect, inset: 7pt, dash: dash, fill: fill, th: th)
#let L(s) = text(size: 12pt, s)
#let note(body, c: faint) = box(width: 100%, stroke: 1.2pt + c, radius: 4pt, inset: 8pt, text(size: 12.5pt, body))
#let card(x, y, w, h, title, sub, col, body) = place(top + left, dx: x, dy: y, box(width: w, height: h, stroke: 1.4pt + col, radius: 6pt, inset: 11pt, fill: white,
  stack(spacing: 7pt,
    text(size: 18pt, weight: "bold", fill: col, title),
    text(size: 12.5pt, fill: muted, sub),
    v(2pt),
    body)))

#let flow(items, cols: 4) = grid(columns: cols, column-gutter: 8pt, row-gutter: 7pt,
  ..items.map(it => box(width: 100%, stroke: 1.2pt + it.at(1), radius: 4pt, inset: 7pt, fill: tint(it.at(1)), align(center, text(size: 12.2pt, it.at(0))))))

#let p09 = [
  #header(9, "Work distribution and discovery", "How clients find bonded workers, then spread or retry one projection: DRGWADV1 discovery, column shards with parity, a failover pool that never reuses a session, and an 8-token speculative conveyor.")

  #card(0pt, 92pt, 748pt, 390pt, "Worker discovery", [`dreggference-node/src/worker_discovery.rs`, `GET /v1/worker/advert`], c-dreg,
    stack(spacing: 9pt,
      flow((
        ([`DRGWADV1` advert], c-dreg),
        ([Ed448 strict identity], c-id),
        ([+ ML-DSA-44 operator pin], c-dsig),
        ([`SignedWorkerAdvert`], c-ok),
      )),
      note[[*The advert binds* cluster genesis, program/model/manifest, endpoint, hosted layer range/bitmap, optional column-shard assignment, price, capacity, load, and chain slot. The Ed448 context is `DRGWADV1`; the ML-DSA context is `dreggference/worker-advert-v1`. Both signatures must verify.]],
      note[[*`WorkerClusterDirectory` acceptance*] requires the signed evidence to match live `OperatorNodeIdentity`, `OperatorBond`, and `ModelRecord` accounts. Forged signatures, inactive/unbonding operators, low bonds, stale slots (`DEFAULT_MAX_ADVERT_AGE_SLOTS` = 150), future slots (> 10), and overlong endpoints (> 256 B) are refused.],
      note[[*Anti-Sybil rostering.* Deterministic weighted primary selection rotates across healthy workers instead of hot-spotting the first. `assemble_col_shard_roster` requires distinct operators; one operator controlling multiple shards is rejected as `SingleOperatorSybilRoster`. The directory is a verified discovery input to the client, not a substitute for receipt acceptance.]],
    ))

  #card(764pt, 92pt, 748pt, 390pt, "Column sharding", [`stream_reinspire/colshard.rs`, client in `stream_failover/colshard.rs`], c-hf,
    stack(spacing: 9pt,
      flow((
        ([same query + KSK], c-dreg),
        ([data shards W₁…Wₖ], c-dreg),
        ([parity Wₖ₊₁…Wₖ₊ᵣ], c-hf),
        ([verify, then decode], c-ok),
      )),
      note[Systematic (k + r, k) MDS code with an integer Cauchy parity matrix over F_q, q = `Q_STREAM`. Every shard receipt binds QAUTH, `b*`, query root and KSK root; its sketch is checked *before* that shard's secrets are read. `k` verified shards decode once; only verified shards are paid.],
      note[`COLSHARD_MAX_SHARDS` = 16 · `COLSHARD_LIMB_RADIX` = 128 · `COLSHARD_MAX_LIMBS` = 4 · `COLSHARD_MAX_COEFF` = 2²⁰. No production default (k, r): tests use (2, 2), (2, 1), (3, 1).],
      note[A failed or slow shard is an erasure; suspects receive doubling cooldowns and repeated strikes quarantine them. `judge` recomputes the disputed cell from public W and convicts only on a differing cell. Colluding shards see what one worker sees: no new non-collusion assumption.],
    ))

  #card(0pt, 500pt, 748pt, 392pt, "Failover pool", [`GrieflessStreamWorkerPool`, `stream_failover.rs`], c-dreg,
    stack(spacing: 9pt,
      flow((
        ([fresh session], c-dreg),
        ([new s, e, KSK], c-dsig),
        ([one attempt], c-warn),
        ([never reused], c-ok),
      )),
      note[Each attempt uses a fresh `StreamSession`. A session shown to a worker that then failed is zeroized; it is never reused. `prepare` stages a warm spare at each live worker.],
      note[Receipt acceptance is strict before decryption: worker signature, client QAUTH, channel, sequence, fee, roots, and slot window. Deadline or transport failure suspends then readmits after cooldown; a bad receipt or malformed reply quarantines the worker.],
      note[A sketch rejection goes to the same public-W judge. A differing cell exports slash evidence to `PendingSlashOutbox`; an incomplete answer is `Unjudged`. Retired sketch entries are replaced from `SketchStock`; when the stock is empty the call errors rather than reuse a sketch.],
    ))

  #card(764pt, 500pt, 748pt, 392pt, "Speculative conveyor", [`mtp_conveyor.rs`, `MAX_SPECULATIVE_TOKENS` = 8], c-pz,
    stack(spacing: 9pt,
      flow((
        ([anchor a], c-ok),
        ([drafts d₁…d₇], c-pz),
        ([one packed query], c-dreg),
        ([rollback to k_acc], c-warn),
      ), cols: 4),
      note[Eight rows per matrix ride in one `PackedStreamBatchQuery`: one Galois-key upload, one pre-decrypt sketch check, then the ticks for all eight rows are released together.],
      note[Drafts come from the 27B model's `blk.64` MTP head or a pluggable draft head. Verification is greedy or lossless rejection sampling; accepted prefixes advance, while the GDN state, conv1d, KV and RoPE roll back to `k_acc`.],
      note[The row count is padded into buckets on the serving paths that enable it (`PowerOfTwo` by default, `Fixed` where the caller chooses), reducing the speculative-acceptance side channel without changing token semantics.],
    ))

  #footer("hfhss/crates/dark-pouw/src/stream_reinspire/colshard.rs; dreggference-node stream_failover.rs, stream_failover/colshard.rs, worker_discovery.rs, mtp_conveyor.rs, row_bucket.rs.")
]
