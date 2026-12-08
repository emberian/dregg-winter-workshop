#import "style.typ": *

#let flow(items) = grid(columns: items.len(), column-gutter: 7pt,
  ..items.map(it => box(width: 100%, stroke: 1.2pt + it.at(1), radius: 4pt, inset: 7pt, fill: tint(it.at(1)), align(center, text(size: 13.2pt, it.at(0))))))
#let hole(n, was, now) = (
  box(width: 17pt, height: 17pt, radius: 9pt, fill: c-dreg, align(center + horizon, text(fill: white, size: 10.5pt, weight: "bold", str(n)))),
  text(size: 14.8pt)[*#was.* #now])
#let hop(name, sees, c) = box(width: 100%, height: 68pt, stroke: 1.3pt + c, radius: 4pt, inset: 6pt, fill: tint(c, a: 92%),
  align(center, stack(spacing: 5pt, text(size: 13pt, weight: "bold", fill: c.darken(15%), name), text(size: 12pt, sees))))
#let arr = align(center + horizon, text(size: 14pt, fill: muted, sym.arrow.r))

#let p09 = [
  #header(9, "Discovery, distribution and privacy transport", [How a client finds a bonded worker without trusting a directory, spreads or retries one projection without reusing a session, and hides who is talking to whom.], part: "III · Economy and transport")
  #grid(columns: (1fr, 1fr, 1fr), column-gutter: 12pt,
    panel([Find a worker · `WorkerClusterDirectory`], c-dreg, tag: landed, ht: 800pt,
      stack(spacing: 13pt,
        flow((([`DRGWADV1` advert], c-dreg), ([Ed448 identity], c-id), ([ML-DSA-44 pin], c-dsig))),
        text(size: 15pt)[An advert binds cluster genesis, program, model and manifest, endpoint, hosted layers, an optional column-shard assignment, price, capacity, load and slot. Both signatures must verify, and the evidence must match the live `OperatorNodeIdentity`, `OperatorBond` and `ModelRecord` accounts. Adverts older than 150 slots, more than 10 slots in the future, or with an endpoint over 256 B are refused.],
        text(size: 12.5pt, weight: "bold", fill: muted, tracking: 0.4pt)[FIVE SYBIL ANSWERS],
        grid(columns: (19pt, 1fr), column-gutter: 7pt, row-gutter: 13pt,
          ..hole(1, "Eviction by URL", [entries are keyed by `(operator, normalized endpoint)`; only a strictly fresher advert from the same operator replaces one; 64 endpoints per operator.]),
          ..hole(2, "Shard squatting", [the roster is a bipartite matching of shards to *distinct* operators (Kuhn's algorithm, higher bond first); a caught holder is excluded and the roster reassembled.]),
          ..hole(3, "Phantom layers", [a claim past the chain's `num_layers` is refused; `require_layers` checks before staging; selection draws only workers that claim the layers.]),
          ..hole(4, "Zero-price endpoints", [selection draws an *operator* in proportion to its bond, then that operator's best endpoint. Sixty-four free endpoints buy no extra share.]),
          ..hole(5, "Stale bond", [`select_primary_live` re-reads identity, bond and model for the drawn operator and redraws after evicting it; a failed chain read evicts too.])),
        note(size: 14pt)[The directory is a verified input to the client, never a substitute for receipt acceptance. Wiring it into the client's worker lists (`cli_total`, `stream_failover`) is #flight. Five regression tests, one per hole, are written and await the integrator.])),
    panel("Spread and retry", c-hf, tag: live, ht: 800pt,
      stack(spacing: 13pt,
        text(size: 15.5pt, weight: "bold", fill: c-hf)[Column shards · `ColShardPool`],
        flow((([one query], c-dreg), ([k data shards], c-dreg), ([r parity], c-hf), ([verify, decode], c-ok))),
        text(size: 15pt)[A systematic (k + r, k) MDS code with an integer Cauchy parity matrix over F#sub[q]. Every shard receipt binds QAUTH, `b*`, the query root and the key root, and its sketch is checked *before* that shard's secrets are read. `k` verified shards decode once; only verified shards are paid. Colluding shards see what one worker sees: no new non-collusion assumption. At most 16 shards; no production default (k, r).],
        line(length: 100%, stroke: 0.8pt + faint),
        text(size: 15.5pt, weight: "bold", fill: c-hf)[Failover · `GrieflessStreamWorkerPool`],
        flow((([fresh session], c-dreg), ([new s, e, key], c-dsig), ([one attempt], c-warn), ([never reused], c-ok))),
        text(size: 15pt)[A session shown to a worker that then failed is zeroized. A deadline or transport failure suspends the worker and readmits it after a cooldown; a bad receipt or malformed reply quarantines it. A sketch rejection goes to a public-W judge: a differing cell exports slash evidence to `PendingSlashOutbox`, an incomplete answer is `Unjudged`. When the sketch stock is empty the call errors rather than reuse a sketch.],
        line(length: 100%, stroke: 0.8pt + faint),
        text(size: 15.5pt, weight: "bold", fill: c-hf)[Speculative conveyor · 8 tokens],
        text(size: 15pt)[One anchor and seven drafts ride in one `PackedStreamBatchQuery`: one Galois-key upload, one pre-decrypt sketch check, ticks released together. Accepted prefixes advance; the recurrent state rolls back to `k_acc`. Row counts are padded into buckets (`PowerOfTwo` by default) to dull the acceptance side channel.])),
    panel("Hide who talks to whom", c-net, tag: landed, ht: 800pt,
      stack(spacing: 12pt,
        text(size: 15.5pt, weight: "bold", fill: c-net)[`DRGBLND1`: a paid, padded two-hop blind stream],
        grid(columns: (1fr, 12pt, 1fr, 12pt, 1fr, 12pt, 1fr), column-gutter: 2pt,
          hop("client", [knows all], c-dreg), arr, hop("ingress", [client IP, egress], c-net), arr, hop("egress", [ingress, worker], c-net), arr, hop("worker", [egress only], c-dreg)),
        text(size: 14.8pt)[One fixed-size hello encapsulates a hybrid ML-KEM-768 + Decaf448 key to each relay. Every frame is padded to one size and costs 28 B; headers are masked; keys ratchet. The ingress forwards only while a `relay_pay` meter admits the bytes. A point-to-point tunnel, not a mix: it does not hide timing and volume from an observer of both sides of a relay.],
        line(length: 100%, stroke: 0.8pt + faint),
        text(size: 15.5pt, weight: "bold", fill: c-net)[HORNET conveyor · `DRGHOR03` + `DRGCONV01`],
        text(size: 14.8pt)[Three stateless hops, constant-rate fixed-size cells, for when a network-level observer is in scope. Forward header 3,648 B (three 1,216 B slots, per-tick ML-KEM-768 re-sealing, a cookie MAC gating KEM work). Replies return on single-use SURBs authenticated per hop by masked POLYVAL tags; the SURB envelope is 3,892 B. The `Stream` cell is *42 KiB* (43,008 B): a 58-bit K = 5,120 query plus its SURB is 41,028 B and fits in both the session and the sealed-box mode.],
        line(length: 100%, stroke: 0.8pt + faint),
        text(size: 15.5pt, weight: "bold", fill: c-net)[PIR dead drop · `DRGSLOT1`],
        text(size: 14.8pt)[Two replicas of an immutable-epoch board. A replicated post pins each entry to a content-derived write-once slot and needs identical receipts from both replicas; pickup is PIR (two-server DPF or XOR over frozen epochs, or single-server 58-bit RLWE with a hint of about 29 KiB), so a replica does not learn which slot was read.],
        note(size: 14pt)[Tier-2 acceptance drives paid inference client → ingress → egress → worker over `DRGBLND1` and claims on chain; written, awaiting the integrator. No production client speaks `DRGBIN` over the tunnel yet.])))
  #footer("dreggference-node worker_discovery.rs, stream_failover.rs, stream_failover/colshard.rs, mtp_conveyor.rs, row_bucket.rs, tests/full_system/blind_onion.rs; dark-pouw stream_reinspire/colshard.rs; onion/crates/dregg-onion blind_stream.rs, hornet.rs, conveyor.rs, relay_pay.rs; dragons-breath-condenser dead_drop_net.rs.")
]
