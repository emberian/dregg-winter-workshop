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

#let p11 = [
  #header(11, "The proof stack: dsig-v2 and panzk", "From fields up to applications, and which proofs actually reach Solana. Arrows: Cargo dependencies (uses).")
  #place(top + left, dx: 0pt, dy: 88pt, diagram(spacing: 0pt, edge-stroke: 1.2pt, mark-scale: 65%, label-size: 12pt, edge-corner-radius: 6pt,
    layer(90, "APPS"), layer(270, "RECEIPTS"), layer(440, "ARGUMENTS"), layer(600, "COMMIT"), layer(760, "FIELDS"),
    k((210, 90), <xo>, "panzk-xorand", "GF(2) AND rows on slab", c-pz, tag: off),
    k((400, 90), <vo>, "panzk-voleith", "VOLE-in-the-head", c-pz, tag: off),
    k((600, 90), <zv>, "panzk-zkvm", "semantic zkVM; Twist + PrefixRadixUmem", c-pz, w: 200pt, tag: off),
    k((810, 90), <zt>, "panzk-zktls", "TLS 1.3 record proofs", c-pz, tag: off),
    k((1000, 90), <pk>, "panzk-passkey", "ZK WebAuthn", c-pz, tag: off),
    k((300, 270), <zs>, "dsig-zkstripe", "call-tree receipts, Libra + hiding WHIR", c-dsig, w: 220pt, tag: off),
    k((560, 270), <cp>, "dsig-compress", "Akita / LaBRADOR outer wrap", c-dsig, w: 210pt),
    k((830, 270), <sp>, "dsig-sheetpan", "receipt-chain IVC, 64 receipts / step", c-dsig, w: 230pt, tag: opt),
    k((300, 440), <pi>, "dsig-piop", "Law #1: Lean descriptors → PIOP", c-dsig, w: 220pt),
    k((560, 440), <tw>, "dsig-twist", "read/write memory over GF(2)", c-dsig, w: 210pt),
    k((830, 440), <sl>, "dsig-slab", "one bit table, one opening", c-dsig, w: 230pt, tag: off),
    k((210, 600), <wh>, "dsig-whir", "WHIR PCS over Fp61", c-dsig),
    k((400, 600), <lp>, "dsig-lattice-pcs", "Ring71 + LaBRADOR", c-dsig),
    k((590, 600), <rs>, "dsig-ring-switch", "Fp61 ↔ GF(2⁶⁴)", c-dsig),
    k((780, 600), <kg>, "dsig-keccak-gkr", "Keccak-p GKR", c-dsig),
    k((970, 600), <bp>, "BinPcs", "in dsig-binfield; ZK Ligero", c-dsig),
    k((400, 760), <fd>, "dsig-field", "Fp61 = 2⁶¹ − 2⁵⁴ + 1, Ext5, Keccak", c-dsig, w: 260pt),
    k((780, 760), <bf>, "dsig-binfield", "GF(2⁶⁴), BinExt = GF(2³²⁰)", c-dsig, w: 260pt),

    // Solana column
    box-node(P(1330, 330), align(left, stack(spacing: 4pt,
      text(size: 15pt, weight: "bold", fill: c-dsig)[`dsig-solana-wire` / `-sbf`],
      text(size: 12pt)[a *separate* proof system: SolanaKeccakSlab over GF(2⁶⁴) ⊂ GF(2¹⁹²) with `sol_keccak256`, q = 190, 24 PoW bits; word\_vars 8-13. Accepts Lean WPRG and SLBC v1/v2 verifying keys.],
      text(size: 12pt)[depends only on `dsig-field`; ships its own host prover. Shares the Lean WPRG / SLBC circuit formats, not the proof format.],
      on)), c-dsig, name: <sol>, w: 330pt, shape: fletcher.shapes.rect, inset: 10pt, th: 2.2pt, fill: tint(c-dsig, a: 92%)),
    box-node(P(1330, 560), align(left, stack(spacing: 4pt,
      text(size: 15pt, weight: "bold", fill: c-dreg)[`dreggference-program`],
      text(size: 12pt)[anonymous pool spends (op 19) and spine-vault answers consume the verifier's 80 B receipt by CPI.],
      text(size: 12pt)[spine vault: sheetpan tips are *asserted*; a challenged fault is answered with a small SBF-verified proof, else the asserter is slashed.])),
      c-dreg, name: <dp>, w: 330pt, shape: fletcher.shapes.rect, inset: 10pt, th: 2pt),
    box-node(P(1330, 760), align(left, stack(spacing: 4pt,
      text(size: 15pt, weight: "bold", fill: c-misc)[Lean],
      text(size: 12pt)[circuits are authored in Lean and emitted as dCBOR descriptors. `UmemPcm` gives PrefixRadixUmem its Iris-style frame logic; `PrefixSpineSlabEmit` emits the depth-4 outbox `SLBC`. Veil 2.0 `CommonsMind` model-checks the joint adversarial protocol (331/331 SMT VCs).])),
      c-misc, name: <lean>, w: 330pt, shape: fletcher.shapes.rect, inset: 10pt, th: 1.6pt, dash: "dashed"),

    ..(
      (<vo>, <xo>), (<zv>, <sp>), (<zv>, <tw>), (<zv>, <cp>), (<zv>, <vo>), (<zv>, <zt>), (<zt>, <sl>), (<pk>, <sl>),
      (<zs>, <pi>), (<cp>, <sl>), (<cp>, <lp>), (<sp>, <sl>), (<sp>, <cp>),
      (<pi>, <wh>), (<pi>, <lp>), (<sl>, <tw>), (<sl>, <rs>), (<sl>, <kg>), (<sl>, <bp>),
      (<wh>, <fd>), (<lp>, <fd>), (<tw>, <bf>), (<kg>, <bf>), (<rs>, <bf>), (<bp>, <bf>), (<bf>, <fd>),
    ).map(((a, b)) => edge(a, b, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt))),
    edge(<xo>, P(480, 395), <sl>, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt)),
    edge(<sl>, <pi>, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt), bend: 28deg),
    edge(<rs>, <wh>, "-|>", stroke: (paint: c-dsig.lighten(30%), thickness: 1.1pt), bend: -28deg),
    edge(<sol>, <dp>, "-|>", stroke: 2pt + c-ok, label: text(size: 12pt)[`PQVERF02` via CPI], label-side: left),
    edge(<sp>, P(1050, 270), P(1050, 560), <dp>, "-|>", stroke: (paint: c-warn, thickness: 2pt, dash: "dashed"), label: text(size: 12pt)[tips asserted], label-side: left, label-pos: 0.6),
    edge(<sl>, <sol>, "-", stroke: (paint: c-bad, thickness: 1.6pt, dash: "dotted"), label: text(size: 12pt, fill: c-bad)[no link:\ different field + hash], label-side: right, label-pos: 0.35),
    edge(<lean>, <sol>, "-|>", stroke: (paint: c-misc, dash: "dashed"), bend: -30deg, label: text(size: 12pt)[WPRG / SLBC], label-side: right),
  ))
  #place(bottom + left, dy: -4pt, box(width: 1100pt, stroke: 1pt + faint, radius: 4pt, inset: 8pt, fill: white, text(size: 12.5pt)[
    *Caveats from the code.* `SheetpanStepProof` proves only the receipt chain, not that the object proofs a receipt names verify (`sheetpan/lib.rs:28-33`); its recursive verifier circuit is still built in Rust. `dsig-slab`'s Lean soundness contract does not model `BinPcs`, the transcript or any coprocessor's own error (`slab/lib.rs:35-37`). `SlabProver` is not zero-knowledge; `ZkSlabProver` is. Sheetpan's `STEP_WORD_VARS` = 22 exceeds the on-chain limit of 13. The live on-chain spine rail is therefore the small Lean `prefix_spine_d4.slbc`, embedded as `OUTBOX_SPINE_SLBC`: it proves the append-only `ZkSpineVault` outbox statement through `dsig-solana-sbf` SLBC v2, not a whole sheetpan step.]))
  #footer("dsig-v2 and panzk */Cargo.toml and //! headers; dsig-solana-wire pcs.rs:5-32, wprg.rs; dreggference-program spine_vault.rs:2-14, pq_tab.rs:612; panzk/lean/PanZk/Bushel/{UmemPcm,PrefixSpineSlabEmit}.lean; veil/CommonsMind.lean; panzk-zkvm prefix_umem*.rs; dreggference-sdk spine_vault.rs (OUTBOX_SPINE_SLBC).")
]
