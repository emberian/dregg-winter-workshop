#import "style.typ": *
#let P(x, y) = (x * 1pt, -y * 1pt)

#let k(pos, nm, name, role, c, w: 170pt, dash: none, tag: none) = box-node(P(..pos),
  align(center, stack(spacing: 3pt, text(size: 13.5pt, weight: "bold", font: "Menlo", name), text(size: 11.5pt, fill: muted, role),
    ..if tag != none { (tag,) } else { () })),
  c, name: nm, w: w, shape: fletcher.shapes.rect, inset: 7pt, th: 1.7pt, dash: dash, fill: white)
#let off = box(fill: muted, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[OFF-CHAIN ONLY])
#let on = box(fill: c-ok, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[ON-CHAIN])
#let opt = box(fill: c-warn, inset: (x: 4pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, weight: "bold")[OPTIMISTIC BRIDGE])
#let layer(y, s) = node(P(30, y), text(size: 12pt, weight: "bold", fill: muted, s), stroke: none)

#let p15 = [
  #header(15, "The proof stack, zero knowledge, and zkTLS", [Law \#1: a circuit is written once, in Lean, and every prover and verifier consumes that one descriptor. Arrows: Cargo dependencies.], part: "V · Proof and assurance")
  #place(top + left, dx: 0pt, dy: 84pt, diagram(spacing: 0pt, edge-stroke: 1.2pt, mark-scale: 65%, label-size: 12pt, edge-corner-radius: 6pt,
    layer(60, "APPS"), layer(190, "RECEIPTS"), layer(320, "ARGUMENTS"), layer(440, "COMMIT"), layer(550, "FIELDS"),
    k((210, 60), <xo>, "panzk-xorand", "GF(2) AND rows on slab", c-pz, tag: off),
    k((400, 60), <vo>, "panzk-voleith", "VOLE-in-the-head", c-pz, tag: off),
    k((600, 60), <zv>, "panzk-zkvm", "semantic zkVM; Twist + PrefixRadixUmem", c-pz, w: 200pt, tag: off),
    k((810, 60), <zt>, "panzk-zktls", "TLS 1.3 record proofs", c-pz, tag: off),
    k((1000, 60), <pk>, "panzk-passkey", "ZK WebAuthn", c-pz, tag: off),
    k((300, 190), <zs>, "dsig-zkstripe", "call-tree receipts, Libra + hiding WHIR", c-dsig, w: 220pt, tag: off),
    k((560, 190), <cp>, "dsig-compress", "Akita / LaBRADOR outer wrap", c-dsig, w: 210pt),
    k((830, 190), <sp>, "dsig-sheetpan", "receipt-chain IVC, 64 receipts / step", c-dsig, w: 230pt, tag: opt),
    k((300, 320), <pi>, "dsig-piop", "Law #1: Lean descriptors → PIOP", c-dsig, w: 220pt),
    k((560, 320), <tw>, "dsig-twist", "read/write memory over GF(2)", c-dsig, w: 210pt),
    k((830, 320), <sl>, "dsig-slab", "one bit table, one opening", c-dsig, w: 230pt, tag: off),
    k((210, 440), <wh>, "dsig-whir", "WHIR PCS over Fp61", c-dsig),
    k((400, 440), <lp>, "dsig-lattice-pcs", "Ring71 + LaBRADOR", c-dsig),
    k((590, 440), <rs>, "dsig-ring-switch", "Fp61 ↔ GF(2⁶⁴)", c-dsig),
    k((780, 440), <kg>, "dsig-keccak-gkr", "Keccak-p GKR", c-dsig),
    k((970, 440), <bp>, "BinPcs", "in dsig-binfield; ZK Ligero", c-dsig),
    k((400, 550), <fd>, "dsig-field", "Fp61 = 2⁶¹ − 2⁵⁴ + 1, Ext5, Keccak", c-dsig, w: 260pt),
    k((780, 550), <bf>, "dsig-binfield", "GF(2⁶⁴), BinExt = GF(2³²⁰)", c-dsig, w: 260pt),

    // Solana column
    box-node(P(1330, 165), align(left, stack(spacing: 8pt,
      text(size: 15pt, weight: "bold", fill: c-dsig)[`dsig-solana-wire` / `-sbf`],
      text(size: 12pt)[SolanaKeccakSlab over GF(2⁶⁴) ⊂ GF(2¹⁹²) with `sol_keccak256`, 24 PoW bits, word\_vars 8–13: ≥ 81.29 q / 109.99 c. A separate proof system from `dsig-slab` (different field and hash) that shares the Lean `WPRG` / `SLBC` circuit formats; SLBC v2 adds sublinear carry automata.],
      text(size: 12pt)[*HVZK.* The host prover masks the inner sumcheck (`InnerMask`) and opens BaseFold exactly-HVZK, closing the transcript leak the audit found (S-1) #landed. Keys that use `ShoutRead` are not reported HVZK until that sub-protocol is masked too (S-5) #flight.],
      on)), c-dsig, name: <sol>, w: 330pt, shape: fletcher.shapes.rect, inset: 10pt, th: 2.2pt, fill: tint(c-dsig, a: 92%)),
    box-node(P(1330, 405), align(left, stack(spacing: 8pt,
      text(size: 15pt, weight: "bold", fill: c-dreg)[`dreggference-program`],
      text(size: 12pt)[anonymous pool spends (op 19) and spine-vault object answers consume the verifier's 80 B `PQVERF02` receipt by CPI: the `immediateZk` grade.],
      text(size: 12pt)[sheetpan tips are *asserted* and answered fault by fault (page 11): the `optimisticWindow` grade. The outbox rail is the Lean `prefix_spine_d4.slbc`, embedded as `OUTBOX_SPINE_SLBC`.])),
      c-dreg, name: <dp>, w: 330pt, shape: fletcher.shapes.rect, inset: 10pt, th: 2pt),
    box-node(P(1330, 595), align(left, stack(spacing: 8pt,
      text(size: 15pt, weight: "bold", fill: c-misc)[Lean: the single source],
      text(size: 12pt)[`PrefixSpineSlabEmit` emits the prefix-spine circuit whose soundness `RefinementContract` composes with the PIOP extractor; `VatProofs` proves it well-formed. The same descriptor is what Rust proves and SBF verifies.],
      text(size: 12pt)[Welding `tab_step` and the sheetpan recursive verifier to Lean descriptors is #flight: today that verifier circuit is still built in Rust.])),
      c-misc, name: <lean>, w: 330pt, shape: fletcher.shapes.rect, inset: 10pt, th: 1.6pt),

    ..(
      (<vo>, <xo>), (<zv>, <sp>), (<zv>, <tw>), (<zv>, <cp>), (<zv>, <vo>), (<zv>, <zt>), (<zt>, <sl>), (<pk>, <sl>),
      (<zs>, <pi>), (<cp>, <sl>), (<cp>, <lp>), (<sp>, <sl>), (<sp>, <cp>),
      (<pi>, <wh>), (<pi>, <lp>), (<sl>, <tw>), (<sl>, <rs>), (<sl>, <kg>), (<sl>, <bp>),
      (<wh>, <fd>), (<lp>, <fd>), (<tw>, <bf>), (<kg>, <bf>), (<rs>, <bf>), (<bp>, <bf>), (<bf>, <fd>),
    ).map(((a, b)) => edge(a, b, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt))),
    edge(<xo>, P(480, 290), <sl>, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt)),
    edge(<sl>, <pi>, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt), bend: 28deg),
    edge(<rs>, <wh>, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt), bend: -28deg),
    edge(<sol>, <dp>, "-|>", stroke: 2pt + c-ok, label: text(size: 12pt)[`PQVERF02` via CPI], label-side: left),
    edge(<sp>, P(1050, 190), P(1050, 405), <dp>, "-|>", stroke: (paint: c-warn, thickness: 2pt, dash: "dashed"), label: text(size: 12pt)[tips asserted], label-side: left, label-pos: 0.75, label-fill: paper),
    edge(<lean>, <dp>, "-|>", stroke: (paint: c-misc, dash: "dashed")),
  ))
  #place(bottom + left, dy: -24pt, grid(columns: (751pt, 751pt), column-gutter: 10pt, align: top,
    box(width: 100%, height: 138pt, stroke: 1.4pt + c-pz, radius: 4pt, inset: 9pt, fill: white, text(size: 12.8pt)[
      #text(size: 14.5pt, weight: "bold", fill: c-pz)[zkTLS: nobody holds the key while the wire is open] #h(3pt) #landed
      #v(2pt)
      The notary committee *is* the TLS client. Seats commit to key shares with Schnorr proofs, compute the ECDHE x-coordinate on additive shares, and run the RFC 8446 key schedule inside a Boolean MPC: no dealer. The server's application key exists nowhere until `t` notaries have signed the ciphertexts. `CertPinPolicy` demands a full WebPKI chain or an SPKI pin. *Target* #flight: the handshake group is P-256 today, classical and recordable; the client must speak `X25519MLKEM768`, the one PQ group servers accept (41 of 45 probed), with 2PC ML-KEM-768 decapsulation.]),
    box(width: 100%, height: 138pt, stroke: 1.4pt + c-dsig, radius: 4pt, inset: 9pt, fill: white, text(size: 12.8pt)[
      #text(size: 14.5pt, weight: "bold", fill: c-dsig)[Catena: veiled pages and carried weights] #h(3pt) #landed
      #v(2pt)
      A veiled page's leaf commits a carried commitment of its words; a step opens it once and hands on a fresh one, so a step shows no word of a veiled page (`veiled_region`, the masked `Optic` adjoint with `Lookup` edges lowered to one-hot selectors). Learning weights persist across episodes the same way. The argument is honest-verifier and not mechanized. *Boundaries:* `SheetpanStepProof` proves the receipt chain, not the object proofs it names; its 22 word variables exceed the on-chain 13.])))
  #footer("dsig-v2 and panzk */Cargo.toml and //! headers; dsig-solana-wire prover.rs, slab.rs, pcs.rs, wprg.rs; panzk-zktls distributed_handshake.rs, threshold_notary.rs, key_schedule.rs (CertPinPolicy), mpc_circuit.rs; dsig-hypergraph veiled_region.rs, chained_training.rs; panzk-zkvm catena_umem.rs; PanZk/Bushel/PrefixSpineSlabEmit.lean; GLM_AUDIT S-1..S-5.")
]
