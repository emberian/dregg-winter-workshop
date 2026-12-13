#import "style.typ": *

// Crate entry kinds: "" library, "chain" on-chain program, "arch" archived (workspace.exclude, no member depends on it)
#let crate-line(e) = {
  let (n, r, k) = if e.len() == 3 { e } else { (e.at(0), e.at(1), "") }
  let nm = if k == "chain" { box(fill: c-chain, inset: (x: 3pt, y: 1.5pt), radius: 2pt, text(fill: white, font: "Menlo", size: 11pt, weight: "bold", n)) }
    else if k == "arch" { text(font: "Menlo", size: 11pt, fill: muted, style: "italic", n) }
    else { text(font: "Menlo", size: 11pt, weight: "bold", n) }
  [#nm #text(size: 10.5pt, fill: muted, r)]
}

#let group(pos, gname, title, role, c, crates, cols: 1, w: 300pt, dash: none) = box-node(pos,
  align(left, stack(spacing: 7pt,
    [#text(size: 17pt, weight: "bold", fill: c.darken(15%), title) #h(6pt) #text(size: 12pt, fill: ink, role)],
    grid(columns: cols, column-gutter: 14pt, row-gutter: 5.5pt, ..crates.map(crate-line)))),
  c, name: gname, w: w, dash: dash, shape: fletcher.shapes.rect, inset: 9pt, fill: white, th: 2pt)

#let P(x, y) = (x * 1pt, -y * 1pt)
#let chips(..xs) = text(size: 11pt, xs.pos().map(((n, k, c)) => box(fill: tint(c, a: 82%), inset: (x: 4pt, y: 2pt), radius: 2pt,
  [#sym.arrow.b #text(fill: c.darken(20%), weight: "bold", n) #k])).join(h(5pt)))
#let DS(k) = ("dsig-v2", k, c-dsig)
#let ID(k) = ("identity", k, c-id)

#let group(pos, gname, title, role, c, crates, cols: 1, w: 300pt, dash: none, deps: none) = box-node(P(..pos),
  align(left, stack(spacing: 7pt,
    [#text(size: 17pt, weight: "bold", fill: c.darken(15%), title) #h(6pt) #text(size: 12pt, fill: ink, role)],
    grid(columns: cols, column-gutter: 14pt, row-gutter: 5.5pt, ..crates.map(crate-line)),
    ..if deps != none { (deps,) } else { () })),
  c, name: gname, w: w, dash: dash, shape: fletcher.shapes.rect, inset: 9pt, fill: white, th: 2pt)

#let showmap(pins: ()) = diagram(spacing: 0pt, edge-stroke: 1.3pt, mark-scale: 70%, edge-corner-radius: 8pt,
  // Row 1: applications and the native worker
  group((165, 95), <kg>, "keygate/", "custody broker", c-kg, (
    ("keygate", "daemon + CLI"),
    ("keygate-broker", "admission, tickets, audit"),
    ("keygate-core", "custody primitives"),
    ("keygate-solana-policy", "Solana signing policy"),
  ), w: 300pt, deps: chips(DS(5), ID(4))),
  group((585, 95), <dreg>, "dreggference/", "pay-per-token confidential inference", c-dreg, (
    ("dreggference-program", "bonds, registry, tabs, vaults, slashes, pools", "chain"),
    ("dreggference-col-dispute", "Dispute58 bisection court", "chain"),
    ("dreggference-wire", "no_std formats + state machines"),
    ("dreggference-sdk", "PDAs, instruction builders, payers"),
    ("dreggference-node", "worker HTTP, client, failover, watchers"),
  ), w: 420pt, deps: chips(DS(2), ID(4))),
  group((985, 95), <db>, "dragons-breath/", "M31 tensor droplets", c-net, (
    ("dragons-breath-core", "tensor droplets, no_std"),
    ("dragons-breath-condenser", "TEE triad, dead-drop PIR"),
    ("dragons-breath-wasm", "browser Studio"),
  ), w: 330pt, deps: chips(DS(2), ID(3))),
  group((1350, 95), <cpp>, "dark-pouw/  (C++)", "", c-hf, (
    ("llama-dark-pouw-worker", "GPU worker"),
    ("Metal / Vulkan / GLSL", "scan, pack, LPN"),
  ), w: 260pt, dash: "dashed"),

  // Row 2: confidential compute, transport, ZK apps
  group((460, 325), <hf>, "hfhss/", "confidential compute + PoUW", c-hf, (
    ("hfhss-wire", "no_std wire, verifiers, court SM"),
    ("hfhss-wire-wasm", "browser verifier"),
    ("dark-pouw", "Matrix-FHE, StreamReinsPIRe, PoUW"),
    ("dark-3pc-core", "malicious 3PC core"),
    ("dark-nonlin", "DPF/DCF nonlinear splines"),
    ("dark-ram", "3-custodian oblivious RAM"),
    ("dark-pcg-custody", "OT/PCG correlations"),
    ("bonsai-model", "Ternary Bonsai 2.5 model"),
    ("bonsai-lora", "confidential LoRA tuning"),
    ("share-fountain", "packed shares, MTP conveyor"),
    ("dark-fhe-active", "3-custodian harness", "arch"),
    ("witness-enc", "BN254 witness enc.", "arch"),
  ), cols: 2, w: 520pt, deps: chips(DS(4), ID(4))),
  group((880, 325), <on>, "onion/", "", c-net, (
    ("dregg-onion", "HORNET, blind stream,"),
    ("", "conveyor, stamps"),
  ), w: 210pt, deps: chips(DS(3), ID(2))),
  group((1275, 325), <pz>, "panzk/", "zkVM, zkTLS, passkeys", c-pz, (
    ("panzk-zkvm", "semantic zkVM slice"),
    ("panzk-zktls", "PQ zkTLS receipts"),
    ("panzk-passkey", "ZK WebAuthn"),
    ("panzk-passkey-wasm", "browser passkey"),
    ("panzk-voleith", "VOLE-in-the-head"),
    ("panzk-xorand", "GF(2) XOR-AND"),
    ("panzk-app-glue", "Pancake glue"),
    ("panzk-passkey-vectors", "vectors"),
  ), cols: 2, w: 470pt, deps: chips(DS(27), ID(3))),

  // Row 3
  group((320, 570), <qs>, "qsag/", "PQ threshold hash signatures", c-qs, (
    ("qsag-core", "SLH-DSA + threshold"),
    ("qsag-cred", "threshold creds, VOPRF"),
    ("qsag-agg", "Hem aggregation"),
    ("qsag-quorum", "(t,n) Jorts sigs"),
    ("qsag-fts", "few-time sigs"),
    ("qsag-hd", "key inventories"),
    ("qsag-addr", "PQ address codec"),
    ("qsag-migrate", "legacy-key migration"),
    ("qsag-policy", "tx predicate guard"),
    ("qsag-accel", "accelerator trait"),
    ("qsag-asm", "SIMD kernels"),
    ("qsag-cli", "CLI"),
    ("qsag-solana-sbf", "PQ treasury", "chain"),
  ), cols: 2, w: 480pt, deps: chips(DS(4), ID(3))),
  group((745, 570), <tee>, "tee-verify/", "", c-misc, (
    ("tee-verify-core", "TEE attestation"),
  ), w: 220pt),
  group((1065, 570), <lean>, "veil/ & domain Lean", "", c-misc, (
    ("panzk/lean Bushel", "IdealVatWorld, contract"),
    ("dragons-breath/lean", "DropletSwarm, OnionHybridKem"),
    ("veil/CommonsMind", "Veil model checks"),
  ), w: 290pt, dash: "dashed"),
  group((1380, 570), <ak>, "aikwua/", "", c-misc, (
    ("aikwua-telemetry", "ZK meter telemetry", "arch"),
  ), w: 220pt, dash: "dashed", deps: chips(DS(4))),

  // Row 4: foundations
  group((190, 760), <id>, "identity/", "foundation", c-id, (
    ("dregg-id", "Ed448/X448/ML-KEM identity,"),
    ("", "directory, fraud proofs"),
    ("dregg-tab", "PayWord tick + voucher core"),
  ), w: 330pt, deps: chips(DS(3))),
  group((960, 760), <ds>, "dsig-v2/", "proof spine: fields, PCS, PIOPs, on-chain verifier", c-dsig, (
    ("dsig-field", "Fp61, Ext5, Keccak, sumcheck"),
    ("dsig-binfield", "GF(2^k), bit-table PCS"),
    ("dsig-piop", "Lean descriptor PIOP"),
    ("dsig-whir", "WHIR PCS"),
    ("dsig-lattice-pcs", "Ring71 lattice PCS"),
    ("dsig-ring-switch", "Fp61 <-> GF(2^64)"),
    ("dsig-keccak-gkr", "Keccak GKR"),
    ("dsig-twist", "Twist memory arg."),
    ("dsig-slab", "shared bit-table proofs"),
    ("dsig-compress", "Akita/LaBRADOR wrap"),
    ("dsig-sheetpan", "receipt-chain proofs"),
    ("dsig-calltree", "call-tree receipts"),
    ("dsig-agg", "SLH-DSA, batch sigs"),
    ("dsig-certs", "angelic certificates"),
    ("dsig-realcrypto", "ML-KEM/ML-DSA/... impls"),
    ("dsig-satkat", "descriptor KATs"),
    ("dsig-hypergraph", "lookups, Bonsai provers"),
    ("dsig-dark-coord", "dark coordination"),
    ("dsig-catena", "Catena kernels"),
    ("dsig-circle-p256", "Circle-P256"),
    ("dsig-vulkan", "GPU runtime"),
    ("dsig-solana-wire", "verifier core + prover"),
    ("dsig-solana-sbf", "ZK verifier program", "chain"),
  ), cols: 4, w: 1140pt),

  ..{
    let st(c, n) = (paint: c, thickness: 0.9pt + 0.3pt * calc.min(n, 6))
    let L(n, c) = text(size: 10.5pt, fill: c, weight: "bold", str(n))
    let e(..vs, n: 1, c: ink, bend: 0deg, lp: 0.5) = edge(..vs, "-|>", stroke: st(c, n), bend: bend,
      label: L(n, c), label-pos: lp, label-fill: paper, label-sep: 0pt)
    let up(..vs, c: ink, bend: 0deg) = edge(..vs, "-|>", stroke: (paint: c, thickness: 1.3pt, dash: "dotted"), bend: bend)
    (
      e(<dreg>, <hf>, n: 6, c: c-dreg, bend: -12deg, lp: 0.55),
      e(<dreg>, <on>, n: 1, c: c-dreg, lp: 0.6),
      e(<dreg>, <pz>, n: 2, c: c-dreg, bend: -6deg, lp: 0.75),
      e(<dreg>, P(560, 225), P(130, 225), P(130, 487), n: 3, c: c-dreg, lp: 0.5),
      e(<kg>, P(100, 180), P(100, 487), n: 2, c: c-kg, lp: 0.5),
      e(<kg>, P(165, 205), P(1275, 205), <pz>, n: 1, c: c-kg, lp: 0.85),
      e(<db>, <hf>, n: 2, c: c-net, bend: 10deg, lp: 0.35),
      e(<db>, <on>, n: 1, c: c-net, lp: 0.5),
      e(<db>, P(1020, 225), P(1020, 435), P(745, 435), <tee>, n: 1, c: c-net, lp: 0.35),
      e(<pz>, <tee>, n: 1, c: c-pz, lp: 0.5),
      e(<pz>, P(1150, 455), P(560, 455), P(560, 487), n: 2, c: c-pz, lp: 0.45),
      e(<pz>, P(1100, 415), P(700, 415), P(700, 400), n: 1, c: c-pz, lp: 0.5),
      e(<hf>, <qs>, n: 1, c: c-hf, lp: 0.5),
      e(<on>, P(860, 472), P(520, 472), P(520, 487), n: 1, c: c-net, lp: 0.25),
      // upward edges into dreggference-wire / dragons-breath-core
      up(<kg>, <dreg>, c: c-kg),
      up(<db>, <dreg>, c: c-net),
      up(<hf>, <dreg>, c: c-hf, bend: -12deg),
      up(<pz>, <dreg>, c: c-pz, bend: -6deg),
      up(<hf>, <db>, c: c-hf, bend: 10deg),
      // process boundary to the C++ worker
      edge(<dreg>, P(700, 190), P(1350, 190), <cpp>, "<|-|>", stroke: (paint: c-hf, thickness: 1.6pt, dash: "dashed"),
        label: text(size: 11pt)[DPW1 framing over TCP], label-pos: 0.75, label-fill: paper),
      e(<id>, <ds>, n: 3, c: c-id, lp: 0.5),
    )
  },
  ..pins,
)

#let p18 = [
  #header(18, "Crate map", "Every top-level directory and its crates. Arrows: Cargo path dependencies (dependent → dependency), aggregated per directory; number = crate-level edges.", part: "Appendix")
  #showmap()
  #place(bottom + right, dy: -6pt, legend(
    (box(fill: c-chain, inset: (x: 3pt, y: 1.5pt), radius: 2pt, text(fill: white, size: 10pt, font: "Menlo")[prog]), [Solana program]),
    (text(font: "Menlo", size: 11pt, fill: muted, style: "italic")[crate], [archived: in workspace.exclude, no dependents]),
    (line-sw(c-pz, dash: "dotted", th: 1.4pt), [upward edge into dreggference-wire / dragons-breath-core]),
    (line-sw(c-hf, dash: "dashed"), [process boundary]),
  ))
  #footer("*/crates/*/Cargo.toml (non-dev path deps) and //! headers. dreggference-wire, dark-pouw and panzk-zkvm depend on qsag-cred, and four directories depend back on dreggference-wire: the graph is a mesh around the wire crate, not a stack.")
]
