#import "style.typ": *

// Sequence-diagram primitives on an absolute canvas.
#let X = (c: 230pt, w: 820pt, s: 1300pt)
#let Y0 = 30pt
#let arrow-h(x1, x2, y, c, dash: none) = {
  place(top + left, line(start: (x1, y), end: (x2, y), stroke: (paint: c, thickness: 1.8pt, dash: dash)))
  let d = if x2 > x1 { -1 } else { 1 }
  place(top + left, polygon(fill: c, stroke: none, (x2, y), (x2 + d * 11pt, y - 5pt), (x2 + d * 11pt, y + 5pt)))
}
#let msg(y, a, b, body, size: none, c: ink, dash: none) = {
  let (x1, x2) = (X.at(a), X.at(b))
  arrow-h(x1, x2, y, c, dash: dash)
  let lo = calc.min(x1, x2)
  place(top + left, dx: lo + 12pt, dy: y - 22pt, box(width: calc.abs(x2 - x1) - 24pt, text(size: 13.5pt, fill: c, body)))
  if size != none { place(top + left, dx: lo + 12pt, dy: y + 5pt, box(width: calc.abs(x2 - x1) - 24pt, text(size: 12.5pt, fill: muted, size))) }
}
#let act(y, at, body, c: c-dreg, w: 330pt, h: auto) = place(top + left, dx: X.at(at) - w / 2, dy: y,
  box(width: w, height: h, fill: tint(c, a: 90%), stroke: 1.2pt + c, radius: 4pt, inset: 7pt, text(size: 12.5pt, body)))
#let num(y, n) = place(top + left, dx: 0pt, dy: y - 10pt, circle(radius: 10pt, fill: ink, align(center + horizon, text(fill: white, size: 11pt, weight: "bold", str(n)))))

#let p03 = [
  #header(3, "One confidential projection, end to end", "StreamReinsPIRe direct path (zero custodians), Everyday80 profile: n = 2,048, q = Q_STREAM (58-bit prime), ell = 8. Sizes from the code's formulas; example matrix K × n_cols = 5,120 × 17,408.")
  #block(width: 100%, height: 820pt, {
    // lifelines
    for (k, name, c) in (("c", "Client", c-dreg), ("w", "Worker  (dreggference-node)", c-dreg), ("s", "Solana  (dreggference-program)", c-chain)) {
      let x = X.at(k)
      place(top + left, dx: x - 150pt, dy: 0pt, box(width: 300pt, fill: c, radius: 4pt, inset: 8pt, align(center, text(fill: white, weight: "bold", size: 16pt, name))))
      place(top + left, dx: x, dy: Y0 + 14pt, line(length: 770pt, angle: 90deg, stroke: (paint: c.lighten(50%), thickness: 1.5pt, dash: "dashed")))
    }
    num(78pt, 1)
    msg(78pt, "c", "s", [`OPEN_PQ_TAB` (op 26): escrow max\_ticks × unit\_price, max\_ticks ≤ 2²⁰, pay\_root = H^max(seed)], size: [creates the 416 B `DRGTAB01` TabEscrow PDA])
    num(132pt, 2)
    msg(132pt, "c", "w", [`GET /stream/params` (OP 1)])
    msg(162pt, "w", "c", [`StreamParamsWire`: n, q, z, ell, cluster genesis, CRS epoch, weight + mask digests, A₁, A₂], size: [A₁, A₂ = 2 × response\_row\_bytes; client re-derives at the same epoch or checks against its dsketch])
    act(205pt, "c", [*3  Fresh session*: s ← CBD(8), e ← CBD(512). A is expanded from `derive_epoch_stream_crs(base, cluster_genesis, crs_epoch)`: epoch 0 with zero genesis is the legacy shared CRS; any other epoch is cluster-bound], w: 400pt)
    num(290pt, 4)
    msg(290pt, "c", "w", text(fill: c-warn)[`OP_PAY_TAB_TICK` (12): *prepaid* tick], size: [108 B `DTIK0001` → 16 B ack], c: c-warn)
    num(345pt, 5)
    msg(345pt, "c", "w", [`OP_STAGE_KSK` (2): one Galois key per row], size: [rows × 118,784 B  (= ell · n · 58 / 8)])
    num(400pt, 6)
    msg(400pt, "c", "w", [`OP_QUERY_COMPACT` (3): `B_in` rows], size: [16 B + rows · K · 58 / 8  =  37,136 B for one row at K = 5,120])
    act(430pt, "w", [*7  Scan*: Y = `B_in` · W mod q (plain GEMM).  *Pack*: τ₅ Horner chain of n / 2 = 1,024 steps with the one Galois key → b\* = Y + H′ · `ksk_b`], w: 440pt)
    num(525pt, 8)
    msg(525pt, "w", "c", [b\* rows + `SignedStreamReceipt`  (Y itself is never sent)], size: [4,028 B receipt (232 + 64 + ML-DSA-44 1,312 + 2,420) + 8 B + rows · n\_cols · 58 / 8 (133,632 B/row) + 32 B y\_root])
    act(568pt, "c", [*9  Check before decrypt*: receipt binds the client's QAUTH; then the sketch: τ = 2 private probes ⟨ρ, b\*⟩ = ⟨u, `B_in`⟩ + ⟨c, `ksk_b`⟩. Miss ≤ 2⁻¹¹⁶; reads no secret. *One failure retires the sketch entry.*], w: 420pt, c: c-ok)
    act(670pt, "c", [*10  Decrypt* with s], w: 420pt, c: c-ok)
    num(725pt, 11)
    msg(725pt, "c", "w", [remaining ticks, after the checks], size: [108 B each])
    num(778pt, 12)
    msg(778pt, "w", "s", [`CLAIM_PQ_TAB_TICKS` (op 27): H^Δ(preimage) = last, Δ ≤ 4,096], size: [claim sweeper: every 60 s; claims at ≥ 250,000 lamports backlog or 1,500 slots before the last claim slot])
    // side note on the contradiction
    place(top + left, dx: 1080pt, dy: 205pt, box(width: 420pt, stroke: 1.5pt + c-warn, radius: 4pt, inset: 9pt, fill: white, text(size: 13pt)[
      #text(fill: c-warn, weight: "bold")[Code vs prose (step 4).] `SECURITY_MODEL.md` says a tick is revealed only after the check passes. `main.rs` prepays the answer's ticks before staging ("zero-credit workers require the answer's ticks"), and `SessionProof::Tick` hands a tick over at staging time. The GPU path (DPW1 `QUERY_PACKED_MULTI`) pays the *previous* barrier instead.]))
    place(top + left, dx: 1080pt, dy: 400pt, box(width: 420pt, stroke: 1.2pt + faint, radius: 4pt, inset: 9pt, fill: white, text(size: 13pt)[
      *Sizes the comments get wrong.* `binwire.rs` says the KSK is 58 / 116 KiB; the formula gives 116 / 232 KiB. `stream_failover.rs` says a 296 B receipt; the constant is 4,028 B with the ML-DSA attestation.]))
  })
  #footer("hfhss/crates/dark-pouw/src/stream_reinspire.rs (StreamParams:753-776, STREAM_SKETCH_TAU, expand_a_block); dreggference-node binwire.rs, http_node.rs (STREAM_CRS, cluster_genesis, crs_epoch), main.rs direct path, stream_dispute.rs:86; identity/crates/dregg-tab TAB_TICK_WIRE_BYTES.")
]
