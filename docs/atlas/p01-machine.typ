#import "style.typ": *

#let vat(name, role, c, lines) = box(width: 100%, height: 140pt, stroke: 1.6pt + c, radius: 6pt, inset: 9pt, fill: tint(c, a: 93%),
  stack(spacing: 6pt,
    text(size: 15.5pt, weight: "bold", fill: c.darken(15%), name),
    text(size: 11.5pt, fill: muted, role),
    text(size: 13.5pt, lines)))
#let down(s) = align(center, box(inset: (y: 5pt), text(size: 12.5pt, fill: muted)[#sym.arrow.b #h(6pt) #s #h(6pt) #sym.arrow.b]))
#let carrier(title, c, pages, hyp, body) = box(width: 100%, height: 206pt, stroke: 1.5pt + c, radius: 5pt, inset: 10pt, fill: white,
  stack(spacing: 7pt,
    [#text(size: 16pt, weight: "bold", fill: c.darken(12%), title) #h(1fr) #text(size: 11.5pt, weight: "bold", fill: muted, pages)],
    text(size: 11.5pt, fill: c.darken(20%), hyp),
    text(size: 13.5pt, body)))

#let p01 = [
  #header(1, "The unified machine", [Dreggference + BushelCore is one system: semipersistent capability actors (_vats_) with no trusted host. A meaning, a contract, and the carriers that discharge it.], part: "I · Meaning")

  #panel([MEANING · `IdealVatWorld`], c-vat, tag: live, sub: [`panzk/lean/PanZk/Bushel/IdealVatWorld.lean` · 70 theorems, 6 teeth, 23 guards, no `sorry`, no axiom · no hash, salt, commitment, ciphertext, proof or signature in any state or rule],
    grid(columns: (330pt, 1fr), column-gutter: 14pt,
      text(size: 13.5pt)[
        A world is an era, a list of vats, a soup of envelopes in transit, and the bonded claims still inside their window.
        #v(3pt)
        A vat's turn is a function of *its own state, the envelope, and its read-only mounts*. Who runs the turn is not an input, so two hosts stepping the same vat get the same result.
        #v(3pt)
        Eleven rules: `turn` `burst` `confluent` `suspend` `resume` `timeout` `post` `finalize` `slash` `bounce` `tick`. Each is the graph of an executable function.],
      grid(columns: (1fr, 1fr, 1fr, 1fr), column-gutter: 9pt,
        vat("CommonsMind", [`hosts = []`: anyone may step], c-pz, [A public mind with no operator. Mail joins a confluent mailbox, mail pays its own gas, a floor reserve is never spent.]),
        vat("PrivateInfer", [a human and an untrusted GPU], c-hf, [Weights and prompts live in `sealed` leaves. It speaks through bonded optimistic claims.]),
        vat("Keygate", [an out-of-process factotum], c-kg, [The key sits in a `sealed (mpcThreshold t cohort)` leaf. A request with no budget slice is refused.]),
        vat("SensorySubVat", [a confined sub-agent], c-id, [Holds a read-only mount of its parent and a carved slice. It can change no other vat.]))))
  #down[realised on untrusted hosts by the representation relation #h(4pt) `RealizesMem C v t  :=  eraseBlinds t = commitView C v`]
  #grid(columns: (1fr, 1fr), column-gutter: 12pt,
    panel([CONTRACT 1 · integrity], c-vat, tag: live, ht: 146pt, sub: [`real_trace_extracts_ideal_or_slashes`, proved as a composition over `IntegrityCarriers`],
      text(size: 14.5pt)[Every accepted real trace is *(a)* a trace of the ideal world, or *(b)* forfeits a bond of at least the value at risk, or *(c)* contains an optimistic message nobody watched. Verdict (c) carries no promise, and it is named: it disappears exactly under `honestWatcherWithin` and `dataAvailable`. Pure-ZK traces need neither.]),
    panel([CONTRACT 2 · confidentiality], c-vat, tag: live, ht: 146pt, sub: [`real_view_noninterference`, algebraic: no probability monad, no polynomial-time claim],
      text(size: 14.5pt)[Two worlds that agree on the adversary's partial view `π_Adv` agree on all public state, and each vat's adversary views share a root and are `ViewIndist` with one carrier hop per unreadable region. The hop is supplied by `HidingCarriers`: `ZkHiding`, `RlweIndCpaD`, `ShamirIndependence`, `OpaqueHiding`.]))
  #down[each typed hypothesis is discharged by a carrier in the tree]
  #grid(columns: (1fr, 1fr, 1fr, 1fr), column-gutter: 10pt,
    carrier("Confidential substrates", c-hf, "pages 5–7", [carries `Locus`: `fhe owner` · `mpc t cohort` · `zk prover`],
      [StreamReinsPIRe (zero custodians), C₁₂₇ single-server Matrix-FHE, malicious 3PC, zero-custodian PoUW. A block a substrate cannot carry on the server becomes a `suspend` / `resume` cut back to the owner. *No substrate dominates* (`tooth_no_substrate_dominates`).]),
    carrier("Proof spine", c-dsig, "pages 10, 15", [carries `zk_extracts` · `CertGrade.immediateZk`],
      [Lean-authored circuits (WPRG, SLBC v2) emitted once and verified off-chain by `dsig-v2` and on-chain by `dsig-solana-sbf`. `zk_prefix_spine_extracts_framed_transition` composes the PIOP extractor with the prefix-spine circuit: one `MemOp` is one framed leaf transition.]),
    carrier("Court, bonds, vault", c-chain, "pages 11–14", [carries `optimistic_extracts` · `optimisticWindow minBond windowSlots`],
      [Dispute58 bisection, instant scan slash, Ed448 fraud slash, and the `ZkSpineVault` respond-or-slash bridge. A slash is *forfeiture*, not restitution: a tenth to the finder, the rest to the treasury, the false effect cancelled before it pays.]),
    carrier("Payment, discovery, transport", c-dreg, "pages 8–9", [carries envelopes, `value`, and linear `SaysSlice` budget],
      [PayWord tabs and Merkle-voucher channels under one `PayerAccount`; non-`Clone` `VerifiedReceipt`; bonded `DRGWADV1` discovery; `DRGBLND1` blind tunnels, HORNET conveyor and PIR dead drops hide who talks to whom.]))
  #v(10pt)
  #note(size: 13.5pt, fill: white)[*How to read the atlas.* Pages 1–4 give the meaning and the contract. Pages 5–7 are the confidential substrates, 8–11 the economy and transport, 12–14 accountability on chain, 15–17 the proof stack, security levels and the assurance gates. Page 18 is the crate map. Every page states what is #live, what is #landed and what is #flight. The page footers name the files that are the authority.]
  #footer("panzk/lean/PanZk/Bushel/{IdealVatWorld,RefinementContract,UmemPcm,CommonsMindModel}.lean; veil/CommonsMind.lean; hfhss/docs/SINGLE_SERVER_FHE.md §4. The four vats are shown to be ordinary vats by construction in IdealVat.Demo; only CommonsMind postMail is linked to an existing model by theorem.")
]
