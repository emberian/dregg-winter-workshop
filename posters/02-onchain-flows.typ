#import "_theme.typ": *

#show: poster-setup.with(title: "dreggference — On-Chain Solana SBF Flows (3 Live Programs, Zero Central Infra)")

#poster-backdrop(glow-left: c-violet, glow-right: c-cyan)

// Helper for crisp swimlane step boxes
#let step-box(x, y, w, h, title, accent: c-cyan, bg: c-card, tag: none, body) = {
  place(top + left, dx: x, dy: y,
    box(
      width: w, height: h,
      radius: 8pt,
      fill: bg,
      stroke: 1pt + accent.transparentize(50%),
      clip: true,
      {
        place(top + left, rect(width: w, height: 2.8pt, fill: accent))
        pad(left: 11pt, right: 11pt, top: 10pt, bottom: 8pt, {
          grid(
            columns: (1fr, auto),
            column-gutter: 6pt,
            align: (left + horizon, right + horizon),
            text(size: 11pt, weight: "bold", fill: c-ink, title),
            if tag != none { badge(tag, accent: accent, size: 7.8pt) } else { [] },
          )
          v(5pt)
          body
        })
      }
    )
  )
}

// Helper for left swimlane rail tag (w = 166pt)
#let lane-rail(y, h, code, title, desc, progs, accent: c-cyan) = {
  place(top + left, dx: 40pt, dy: y,
    box(
      width: 166pt, height: h,
      radius: 9pt,
      fill: accent.transparentize(88%),
      stroke: 1.2pt + accent.transparentize(38%),
      clip: true,
      {
        place(top + left, rect(width: 4pt, height: h, fill: accent))
        pad(left: 13pt, right: 10pt, top: 11pt, bottom: 10pt, {
          badge(code, accent: accent, size: 8.5pt)
          v(6pt)
          text(size: 12pt, weight: "bold", fill: c-ink, title)
          v(5pt)
          text(size: 9.2pt, fill: c-dim, desc)
          v(8pt)
          stack(
            dir: ttb,
            spacing: 4pt,
            ..progs.map(p =>
              box(
                inset: (x: 6pt, y: 2.5pt),
                radius: 4pt,
                fill: c-bg.transparentize(15%),
                stroke: 0.6pt + accent.transparentize(55%),
                text(font: font-mono, size: 7.8pt, fill: accent.lighten(28%), p),
              )
            )
          )
        })
      }
    )
  )
}

// ===========================================================================
// MASTHEAD
// ===========================================================================
#masthead(
  poster-num: "02 / 03",
  accent: c-violet,
  pills: (
    badge("3 LIVE SBF PROGRAMS", accent: c-emerald),
    badge("PINOCCHIO SOLANA SBF", accent: c-violet),
    badge("ZERO HARDWARE TEEs", accent: c-cyan),
    badge("LEAN 4 MECHANIZED", accent: c-amber),
  ),
  title: [On-Chain Solana SBF Flows — Zero Central Infrastructure],
  subtitle: [Three live-deployed Solana SBF flows: Confidential AI + PTJ1 Slashing, MEV-Immune Sealed Dark FBA, and On-Chain PQ Ring71 + OuterLab Primitive.],
  right-box: box(
    width: 470pt, height: 90pt,
    radius: 10pt,
    fill: c-lane,
    stroke: 1pt + c-border-h,
    inset: (x: 13pt, y: 9pt),
    {
      text(font: font-mono, size: 9pt, weight: "bold", fill: c-violet-hi, "COLOR-CODED ARCHITECTURE ROLES")
      v(6pt)
      grid(
        columns: (1fr, 1fr),
        row-gutter: 6pt,
        column-gutter: 8pt,
        stack(dir: ltr, spacing: 6pt, pad(top: 2pt, circle(radius: 3.5pt, fill: c-cyan)), text(size: 9.4pt, fill: c-body, [#strong[Cyan:] Client & Off-Chain Crypto])),
        stack(dir: ltr, spacing: 6pt, pad(top: 2pt, circle(radius: 3.5pt, fill: c-amber)), text(size: 9.4pt, fill: c-body, [#strong[Amber:] \$DREGG Custodians & MPC])),
        stack(dir: ltr, spacing: 6pt, pad(top: 2pt, circle(radius: 3.5pt, fill: c-violet)), text(size: 9.4pt, fill: c-body, [#strong[Violet:] On-Chain Solana SBF])),
        stack(dir: ltr, spacing: 6pt, pad(top: 2pt, circle(radius: 3.5pt, fill: c-emerald)), text(size: 9.4pt, fill: c-body, [#strong[Emerald / Coral:] Invariants / Slash])),
      )
    }
  ),
)

// ===========================================================================
// COLUMN ZONE HEADERS (y: 140..162pt)
// Geometry (100% aligned with lane-bg x:214..1560):
//   Rail: 40..206 (166) | Gap 8 | Lane-bg: 214..1560 (1346)
//   Z1: 222..460 (238) | Arrow 24 | Z2: 484..756 (272) | Arrow 24 | Z3: 780..1128 (348) | Arrow 24 | Z4: 1152..1550 (398)
// ===========================================================================
#let zone-hdr(x, w, label, accent) = {
  place(top + left, dx: x, dy: 140pt,
    box(
      width: w, height: 22pt,
      radius: 5pt,
      fill: accent.transparentize(88%),
      stroke: 0.8pt + accent.transparentize(55%),
      align(center + horizon,
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: accent.lighten(25%), tracking: 0.45pt, label)
      )
    )
  )
}
#zone-hdr(40pt, 166pt, "LIVE SBF LANE", c-dim)
#zone-hdr(222pt, 238pt, "1 · CLIENT / TRADER / PROVER", c-cyan)
#zone-hdr(484pt, 272pt, "2 · OFF-CHAIN CRYPTO & 3 CUSTODIANS", c-amber)
#zone-hdr(780pt, 348pt, "3 · ON-CHAIN SOLANA SBF VERIFICATION", c-violet)
#zone-hdr(1152pt, 398pt, "4 · SETTLEMENT, SLASH & HONEST BOUNDARY", c-emerald)

// ===========================================================================
// SWIMLANE A: CONFIDENTIAL AI + PTJ1 SLASHING (y: 172..392pt, h = 220pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 172pt, w: 1346pt, h: 220pt, accent: c-cyan)
#lane-rail(
  172pt, 220pt,
  "FLOW A · REAL TODAY",
  "Confidential AI & PTJ1 Slashing",
  [Live on Bonsai-27B: optimistic \$DREGG bonds, single-column `PTQ1_0` court & `1,072 B` erasure.],
  ("dreggference-program", "dreggference-col-dispute"),
  accent: c-cyan,
)

// Row A1: Happy Path (y: 182..298pt, h = 116pt)
#step-box(222pt, 182pt, 238pt, 116pt, "Wallet → SubmitPrompt", accent: c-cyan, tag: "PAD 128/256/512 B", {
  text(size: 9.7pt, fill: c-body, [
    #strong[Talisman / Wallet Standard] encrypts prompt (#mono("X25519 + TurboSHAKE256", size: 8.3pt, fill: c-cyan-hi)) with fixed-bucket padding, locking escrow into #mono("PromptJob", size: 8.5pt, fill: c-ink) PDA (rejecting fee/hook/delegate mints).
  ])
})

#step-box(484pt, 182pt, 272pt, 116pt, "0-Trust GPU + 3 Custodians", accent: c-amber, tag: "POST_RESPONSE", {
  text(size: 9.7pt, fill: c-body, [
    Permissionless GPU runs #mono("llama-dark-pouw", size: 8.5pt, fill: c-cyan-hi) (#mono("PTQ1_0", size: 8.5pt, fill: c-cyan-hi) / #mono("M31 LPN", size: 8.5pt, fill: c-cyan-hi)); 3 #mono("$DREGG", size: 8.6pt, fill: c-amber-hi) custodians verify #strong[before decrypt] (#mono("Settled", size: 8.5pt, fill: c-amber-hi) / #mono("Ext2", size: 8.5pt, fill: c-amber-hi)) & post #mono("settled_root", size: 8.5pt, fill: c-ink).
  ])
})

#step-box(780pt, 182pt, 348pt, 116pt, "Optimistic Window & Erasure Court", accent: c-violet, tag: "2–3 TXS · ~32.5k CU", {
  text(size: 9.7pt, fill: c-body, [
    Responder's locked #mono("$DREGG", size: 8.6pt, fill: c-amber-hi) bond underwrites the challenge window. If challenged by the job user, all 3 custodians post a #mono("1,072 B", size: 8.6pt, fill: c-violet-hi) strict #mono("Ed25519SigVerify", size: 8.4pt, fill: c-violet-hi) #mono("ErasureReceipt", size: 8.5pt, fill: c-ink) (#mono("~206k CU", size: 8.4pt, fill: c-ink), strict point & torsion checks).
  ])
})

#step-box(1152pt, 182pt, 398pt, 116pt, "SettleJob Auto-Split & Payout", accent: c-emerald, bg: c-emerald-bg, tag: "70/15/15 · 85/15/0", {
  text(size: 9.7pt, fill: c-body, [
    Exact #mono("u64", size: 8.6pt, fill: c-emerald-hi) escrow conservation: #strong[70%] GPU / #strong[15%] Custodians / #strong[15%] Treasury (or #strong[85/15/0] in #mono("$DREGG", size: 8.6pt, fill: c-amber-hi) with opt-in auto-compound).
  ])
  v(4pt)
  text(size: 9.1pt, fill: c-emerald-hi, [#strong[Real today on 27B ternary models — zero TEEs, zero BN254.]])
})

// Row A2: Objective Dispute / Erasure Slash Branch (y: 308..382pt, h = 74pt)
#step-box(222pt, 308pt, 906pt, 74pt, "Objective On-Chain Fraud Courts (Zero Governance · Permissionless Challenge)", accent: c-coral, bg: c-coral-bg, tag: "PTJ1 · DPWT · ERASURE", {
  grid(
    columns: (1.12fr, 0.96fr, 0.92fr),
    column-gutter: 9pt,
    text(size: 9.2pt, fill: c-body, [#mono("PTJ1", size: 8.5pt, fill: c-coral-hi) #strong[Single-Col Slash (`~133k CU`):] Checks `dot(row, col) mod Q5` against real #mono("4x34816", size: 8.4pt, fill: c-ink) Bonsai Merkle roots (`1,160 B` cache).]),
    text(size: 9.2pt, fill: c-body, [#mono("DPWT", size: 8.5pt, fill: c-coral-hi) #strong[Inadmissible Block (`~295k CU`):] Rejects low-rank shortcut `128x128` tiles (e.g., `H_128`).]),
    text(size: 9.2pt, fill: c-body, [#mono("1,072 B", size: 8.5pt, fill: c-coral-hi) #strong[Erasure Timeout:] Slashes lazy/missing unlearning; #emph[honest 1-of-3 RAM boundary].]),
  )
})

#step-box(1152pt, 308pt, 398pt, 74pt, "50 / 50 Slash + Escrow Refund", accent: c-coral, bg: c-coral-bg, tag: "REFUND_SLASHED_JOB", {
  text(size: 9.4pt, fill: c-body, [
    Slashes #mono("bonded + unbonding", size: 8.4pt, fill: c-ink) \$DREGG → #strong[50%] Challenger / #strong[50%] Treasury, resets #mono("epochs_clean = 0", size: 8.4pt, fill: c-coral-hi), and #mono("op 17", size: 8.4pt, fill: c-ink) refunds job user's escrow.
  ])
})

// Arrows for Flow A
#arrow-h(461pt, 482pt, 240pt, c-cyan)
#arrow-h(757pt, 778pt, 240pt, c-amber)
#arrow-h(1129pt, 1150pt, 240pt, c-emerald)
#arrow-v(954pt, 299pt, 307pt, c-coral, sz: 5.5pt)
#arrow-h(1129pt, 1150pt, 345pt, c-coral)

// ===========================================================================
// SWIMLANE B: MEV-IMMUNE SEALED-BID DARK FBA (y: 406..576pt, h = 170pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 406pt, w: 1346pt, h: 170pt, accent: c-violet)
#lane-rail(
  406pt, 170pt,
  "FLOW B · DARK FBA",
  "MEV-Immune Sealed-Bid FBA",
  [Sealed across 3 custodians before clearing; 1-tx Farkas optimality (`~31k CU`) at settlement.],
  ("dreggference-darkfba", "18 KiB · zero-alloc SBF"),
  accent: c-violet,
)

#step-box(222pt, 416pt, 238pt, 150pt, "Sealed Limit Orders", accent: c-cyan, tag: "OPCODE 0 FREEZE", {
  text(size: 9.8pt, fill: c-body, [
    Traders secret-share limit orders (`tick 0..63`, `qty`, `side`) across 3 #mono("$DREGG", size: 8.6pt, fill: c-amber-hi)-bonded custodians. Prices & sizes remain sealed until #mono("opcode 0", size: 8.5pt, fill: c-ink) freezes #mono("book_root", size: 8.5pt, fill: c-ink) on-chain — #strong[eliminating pre-trade front-running & sandwiching].
  ])
})

#step-box(484pt, 416pt, 272pt, 150pt, "3 Custodians (Ext5 3PC MPC)", accent: c-amber, tag: "304-BIT SPDZ MAC", {
  text(size: 9.8pt, fill: c-body, [
    3 custodians clear #strong[256–2,000] orders off-chain inside active-malicious #mono("B61Ext5", size: 8.6pt, fill: c-amber-hi) (#mono("304", size: 8.6pt, fill: c-amber-hi)-bit SPDZ MAC) MPC with full multi-level partial fills. Any single deviating custodian triggers deterministic abort.
  ])
})

#step-box(780pt, 416pt, 348pt, 150pt, "1-Tx Farkas Optimality (FBA1)", accent: c-violet, tag: "~31k CU · 1,014 B TX", {
  text(size: 9.8pt, fill: c-body, [
    #mono("opcode 2", size: 8.6pt, fill: c-violet-hi) settles #strong[256 orders in 1 single Solana tx] (`31,178 CU`, `1,014 B <= 1,232 B` MTU; `opcode 1` staged up to `2,000` orders in `171,993 CU`). A 1-byte Farkas LP dual #mono("d*", size: 8.8pt, fill: c-violet-hi) certifies #strong[zero duality gap] — rejecting MEV underfills, limit breaches & slot jumps.
  ])
})

#step-box(1152pt, 416pt, 398pt, 150pt, "Anonymized Tape & Honest Boundary", accent: c-emerald, bg: c-lane, tag: "POST-CLEAR TAPE", {
  text(size: 9.7pt, fill: c-body, [
    #strong[0-of-3 trust on optimality:] Once `book_root` freezes, even 3-of-3 colluding custodians cannot settle a suboptimal price or MEV underfill (`DarkFbaFarkas.lean`).
  ])
  v(6pt)
  text(size: 9.4pt, fill: c-coral-hi, [
    #strong[Honest post-clear boundary:] At settlement, the anonymized `3 B` order tape (#strong[zero trader pubkeys]) is published on-chain to verify Farkas in `31k CU`. Permanent hiding of unfilled orders after settlement requires wrapping Farkas in a ZK proof.
  ])
})

#arrow-h(461pt, 482pt, 491pt, c-cyan)
#arrow-h(757pt, 778pt, 491pt, c-amber)
#arrow-h(1129pt, 1150pt, 491pt, c-violet)

// ===========================================================================
// SWIMLANE C: ON-CHAIN PQ RING71 + OUTERLAB VERIFIER PRIMITIVE (y: 590..760pt, h = 170pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 590pt, w: 1346pt, h: 170pt, accent: c-amber)
#lane-rail(
  590pt, 170pt,
  "FLOW C · PQ PRIMITIVE",
  "Ring71 + OuterLab Verifier",
  [Stateful PQ lattice verifier for compact `dsig-v2` proofs (`r1`, `n0 = 16`, `22` txs).],
  ("dreggference-program", "zero BN254 · 100% rent back"),
  accent: c-amber,
)

#step-box(222pt, 600pt, 238pt, 150pt, "Compact dsig-v2 Witness", accent: c-cyan, tag: "R1 · N0 = 16 · 7,776 B", {
  text(size: 9.8pt, fill: c-body, [
    Off-chain #mono("dsig-v2", size: 8.6pt, fill: c-cyan-hi) compiles compact PIOP / custody / receipt relations into a post-quantum #mono("Ring71 + OuterLab", size: 8.6pt, fill: c-cyan-hi) proof (#mono("delta_0 <= 1.0045", size: 8.5pt, fill: c-ink), 144-slot CRT over #mono("Z_{p61}[X]/Phi_71", size: 8.4pt, fill: c-ink), zero trusted setup).
  ])
})

#step-box(484pt, 600pt, 272pt, 150pt, "Chunked ProofBuffer Upload", accent: c-amber, tag: "<= 960 B / CHUNK", {
  text(size: 9.8pt, fill: c-body, [
    #mono("InitProofBuffer", size: 8.5pt, fill: c-ink) + #mono("AppendProofChunk", size: 8.5pt, fill: c-ink) stream the `7,776 B` bundle in `10` MTU-safe txs. Step #0 sets #mono("frozen = 1", size: 8.5pt, fill: c-amber-hi) and pins #mono("buffer_digest", size: 8.5pt, fill: c-amber-hi) inside #mono("VerifyState", size: 8.5pt, fill: c-ink) (`AUDIT-3` anti-TOCTOU).
  ])
})

#step-box(780pt, 600pt, 348pt, 150pt, "Stateful SBF Lattice Stepper", accent: c-violet, tag: "22 TXS · <= 1.0M CU", {
  text(size: 9.8pt, fill: c-body, [
    #mono("VerifyRing71Step", size: 8.6pt, fill: c-violet-hi) runs `22` checkpointed Agave SBF txs (`960k` CU peak, `15.05M` CU total, `256 KiB` heap, zero BN254): `InitLane` → `JlBeta` → `JlCombine` → `FinalInit` → `FinalUnpack` → `FinalCols` (`OuterLabState.lean` proved equivalent to monolithic).
  ])
})

#step-box(1152pt, 600pt, 398pt, 150pt, "Rent Reclaim & Explicit Future Scope", accent: c-amber, bg: c-lane, tag: "NOT 64-LAYER 27B", {
  text(size: 9.7pt, fill: c-body, [
    #mono("CloseProofBuffer", size: 8.5pt, fill: c-emerald-hi) closes both PDAs atomically, reclaiming #strong[100% of temporary rent] (`~0.158 SOL`) and unlocking immediate settlement.
  ])
  v(6pt)
  text(size: 9.4pt, fill: c-coral-hi, [
    #strong[Honest scope:] Currently verified on `r1` (`n0 = 16`) in SBF (`r2` `n0 = 900` needs heap streaming). #strong[Does NOT prove 64 layers of a 27B transformer in one shot] — full 64-layer folding into `OuterLab` is explicit future work.
  ])
})

#arrow-h(461pt, 482pt, 675pt, c-cyan)
#arrow-h(757pt, 778pt, 675pt, c-amber)
#arrow-h(1129pt, 1150pt, 675pt, c-violet)

// ===========================================================================
// BOTTOM STRIP: MEASURED LIVE SBF ENVELOPE + COMPANION REPOS (y: 776..948pt)
// ===========================================================================
#card(
  x: 40pt, y: 776pt, w: 1520pt, h: 172pt,
  title: "Measured Live SBF Envelope (3 Deployed Programs) & Companion Repositories",
  tag: "LOCALNET / DEVNET MEASURED — CONSTRUCTIONS ACTIVELY IMPROVING",
  accent: c-violet,
  bg: c-lane,
  pad-y: 9pt,
  {
    grid(
      columns: (1fr, 1fr, 1fr, 1fr),
      column-gutter: 11pt,
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-cyan.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-cyan-hi, "OPTIMISTIC AI + ERASURE")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~32.5k CU · \~206k Erasure])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [3-tx settle + 1,072 B strict 3x Ed25519 receipt])
      }),
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-coral.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-coral-hi, "PTJ1 & DPWT SLASHING")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~133k PTJ1 · \~295k DPWT])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [Real 4x34,816 Bonsai col court + H_128 block court])
      }),
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-violet.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-violet-hi, "256-ORDER DARK FBA CLEAR")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [1 single tx · 31,178 CU])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [1,014 B <= 1,232 B MTU · staged to 2,000 (172k CU)])
      }),
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-amber.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-amber-hi, "PQ RING71 + OUTERLAB (R1)")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [22 txs · 960k CU peak])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [n0 = 16 primitive · zero BN254 · 100% rent back])
      }),
    )
    v(8pt)
    box(
      width: 100%,
      inset: (x: 11pt, y: 6.5pt),
      radius: 6pt,
      fill: c-bg,
      stroke: 0.8pt + c-border-h,
      text(size: 9.3pt, fill: c-dim, [
        #strong[#text(fill: c-ink)[Companion Repos (Off-Chain / Separate Deployment):]]
        #mono("qsag", size: 8.8pt, fill: c-amber-hi) — PQ threshold treasury custody (`QSAGZKH2` + `BeltLatch` + `Compact1122`, off-chain quorum & MTU packet staging while streaming SBF verifier matures) ·
        #mono("keygate", size: 8.8pt, fill: c-emerald-hi) — process-isolated non-possession credential & Solana signing broker (`DcborTreeAut`, pinned pool allowlists, spend/velocity/drawdown caps, `< 30 ms` PQ guardrails).
      ])
    )
  }
)

#colophon(
  "dreggference · Poster 02/03: On-Chain Solana SBF Flows (3 Live Programs) · Source: posters/02-onchain-flows.typ",
  "Dual-Licensed Apache-2.0 / MIT · Localnet & Devnet Research Preview · Zero Central Infrastructure"
)
