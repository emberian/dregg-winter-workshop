#import "_theme.typ": *

#show: poster-setup.with(title: "dreggference — On-Chain Solana Flows (Zero Central Infra)")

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
        pad(left: 13pt, right: 10pt, top: 10pt, bottom: 9pt, {
          badge(code, accent: accent, size: 8.5pt)
          v(6pt)
          text(size: 11.8pt, weight: "bold", fill: c-ink, title)
          v(4pt)
          text(size: 9.1pt, fill: c-dim, desc)
          v(6pt)
          stack(
            dir: ttb,
            spacing: 3pt,
            ..progs.map(p =>
              box(
                inset: (x: 5pt, y: 2pt),
                radius: 3.5pt,
                fill: c-bg.transparentize(15%),
                stroke: 0.6pt + accent.transparentize(55%),
                text(font: font-mono, size: 7.7pt, fill: accent.lighten(28%), p),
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
    badge("ZERO CENTRAL INFRA", accent: c-emerald),
    badge("PINOCCHIO SOLANA SBF", accent: c-violet),
    badge("ZERO HARDWARE TEEs", accent: c-cyan),
    badge("LEAN 4 MECHANIZED", accent: c-amber),
  ),
  title: [On-Chain Solana Flows — Zero Central Infrastructure],
  subtitle: [Four permissionless Solana SBF capabilities: Confidential AI, Sealed Dark FBA, AI Agent Risk-Polytope Vaults, and Post-Quantum Custody.],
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
        stack(dir: ltr, spacing: 6pt, pad(top: 2pt, circle(radius: 3.5pt, fill: c-amber)), text(size: 9.4pt, fill: c-body, [#strong[Amber:] \$DREGG Custodians & PQ])),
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
#zone-hdr(40pt, 166pt, "CAPABILITY LANE", c-dim)
#zone-hdr(222pt, 238pt, "1 · CLIENT / EDGE / AGENT", c-cyan)
#zone-hdr(484pt, 272pt, "2 · OFF-CHAIN CRYPTO & 3 CUSTODIANS", c-amber)
#zone-hdr(780pt, 348pt, "3 · ON-CHAIN SOLANA SBF VERIFICATION", c-violet)
#zone-hdr(1152pt, 398pt, "4 · SETTLEMENT, SLASH & HONEST BOUNDARY", c-emerald)

// ===========================================================================
// SWIMLANE A: CONFIDENTIAL AI BULLETIN BOARD (y: 170..380pt, h = 210pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 170pt, w: 1346pt, h: 210pt, accent: c-cyan)
#lane-rail(
  170pt, 210pt,
  "FLOW A",
  "Confidential AI Bulletin Board",
  [Optimistic (\~2–3 txs, pennies/req) OR Eager PQ vFHE (`Ring71 + OuterLab`).],
  ("dreggference-program", "dreggference-col-dispute"),
  accent: c-cyan,
)

// Row A1: Happy Path (y: 180..288pt, h = 108pt)
#step-box(222pt, 180pt, 238pt, 108pt, "Wallet → SubmitPrompt", accent: c-cyan, tag: "PAD 128/256/512 B", {
  text(size: 9.6pt, fill: c-body, [
    #strong[Talisman / Wallet Standard] encrypts prompt (#mono("X25519 + TurboSHAKE256", size: 8.3pt, fill: c-cyan-hi)) with fixed-bucket padding, locking escrow into #mono("PromptJob", size: 8.5pt, fill: c-ink) PDA.
  ])
})

#step-box(484pt, 180pt, 272pt, 108pt, "0-Trust GPU + 3 Custodians", accent: c-amber, tag: "POST_RESPONSE", {
  text(size: 9.6pt, fill: c-body, [
    Permissionless GPU mines encrypted matmuls (#mono("Dark-PoUW / M31 LPN", size: 8.5pt, fill: c-cyan-hi)); 3 #mono("$DREGG", size: 8.6pt, fill: c-amber-hi) custodians verify #strong[before decrypt] (#mono("Settled", size: 8.5pt, fill: c-amber-hi) / #mono("Ext2", size: 8.5pt, fill: c-amber-hi) 3PC) & post #mono("settled_root", size: 8.5pt, fill: c-ink).
  ])
})

#step-box(780pt, 180pt, 348pt, 108pt, "Dual Verification Gate (SBF)", accent: c-violet, tag: "2 MODES", {
  grid(
    columns: (1fr, 1fr),
    column-gutter: 7pt,
    box(width: 100%, height: 61pt, inset: (x: 7pt, y: 6pt), radius: 5pt, fill: c-bg, stroke: 0.8pt + c-cyan.transparentize(45%), {
      text(font: font-mono, size: 8.3pt, weight: "bold", fill: c-cyan-hi, "OPTIMISTIC (DEFAULT)")
      v(2.5pt)
      text(size: 8.7pt, fill: c-dim, [Challenge window backed by locked \$DREGG bonds (\~2–3 txs total).])
    }),
    box(width: 100%, height: 61pt, inset: (x: 7pt, y: 6pt), radius: 5pt, fill: c-bg, stroke: 0.8pt + c-violet.transparentize(45%), {
      text(font: font-mono, size: 8.3pt, weight: "bold", fill: c-violet-hi, "EAGER PQ vFHE")
      v(2.5pt)
      text(size: 8.7pt, fill: c-dim, [Chunked `ProofBuffer` + stateful `Ring71 + OuterLab` (100% rent reclaimed).])
    }),
  )
})

#step-box(1152pt, 180pt, 398pt, 108pt, "SettleJob Auto-Split & Payout", accent: c-emerald, bg: c-emerald-bg, tag: "70/15/15 · 85/15/0", {
  text(size: 9.6pt, fill: c-body, [
    Releases escrow atomically (#strong[70%] GPU / #strong[15%] Custodians / #strong[15%] Treasury, or #strong[0%] surcharge in #mono("$DREGG", size: 8.6pt, fill: c-amber-hi) with opt-in custodian auto-compound).
  ])
  v(4pt)
  text(size: 9pt, fill: c-emerald-hi, [#strong[Zero trusted setup, zero BN254, zero TEEs.]])
})

// Row A2: Objective Dispute / Erasure Slash Branch (y: 302..370pt, h = 68pt)
#step-box(222pt, 302pt, 906pt, 68pt, "Objective Challenge & Erasure Branch (Any Challenger / Job User During Window)", accent: c-coral, bg: c-coral-bg, tag: "DISPUTE PATH", {
  grid(
    columns: (1fr, 1fr, 1fr),
    column-gutter: 8pt,
    text(size: 9.1pt, fill: c-body, [#mono("PTJ1", size: 8.5pt, fill: c-coral-hi) #strong[Single-Col Dispute:] Authenticates 1 `PTQ1_0` col & checks `dot(row, col) mod Q5`.]),
    text(size: 9.1pt, fill: c-body, [#mono("DPWT", size: 8.5pt, fill: c-coral-hi) #strong[Inadmissible Block:] Rejects shortcut low-rank `128x128` tiles (e.g., `H_128`).]),
    text(size: 9.1pt, fill: c-body, [#mono("1,072 B", size: 8.5pt, fill: c-coral-hi) #strong[ErasureReceipt:] 3-of-3 Ed25519 unlearning; #emph[honest 1-of-3 RAM boundary].]),
  )
})

#step-box(1152pt, 302pt, 398pt, 68pt, "50 / 50 $DREGG Bond Slash", accent: c-coral, bg: c-coral-bg, tag: "NO GOVERNANCE", {
  text(size: 9.3pt, fill: c-body, [
    Proven fault or erasure timeout slashes #mono("bonded + unbonding", size: 8.4pt, fill: c-ink) \$DREGG → #strong[50%] Challenger / #strong[50%] Treasury; resets #mono("epochs_clean = 0", size: 8.4pt, fill: c-coral-hi).
  ])
})

// Arrows for Flow A
#arrow-h(461pt, 482pt, 234pt, c-cyan)
#arrow-h(757pt, 778pt, 234pt, c-amber)
#arrow-h(1129pt, 1150pt, 234pt, c-emerald)
#arrow-v(954pt, 289pt, 301pt, c-coral, sz: 5.8pt)
#arrow-h(1129pt, 1150pt, 336pt, c-coral)

// ===========================================================================
// SWIMLANE B: SEALED DARK FREQUENT BATCH AUCTIONS (y: 392..524pt, h = 132pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 392pt, w: 1346pt, h: 132pt, accent: c-violet)
#lane-rail(
  392pt, 132pt,
  "FLOW B",
  "Sealed Dark FBA Auctions",
  [Uniform-price batch auctions (`256–2,000` orders) with 1-tx Farkas optimality.],
  ("dreggference-darkfba",),
  accent: c-violet,
)

#step-box(222pt, 402pt, 238pt, 112pt, "Sealed Limit Orders", accent: c-cyan, tag: "OPCODE 0 FREEZE", {
  text(size: 9.5pt, fill: c-body, [
    Traders secret-share limit orders (`tick 0..63`, `qty`, `side`) across 3 custodians. Order prices & sizes stay sealed until `opcode 0` freezes #mono("book_root", size: 8.5pt, fill: c-ink) on-chain.
  ])
})

#step-box(484pt, 402pt, 272pt, 112pt, "3 Custodians (Ext5 3PC)", accent: c-amber, tag: "304-BIT SPDZ MAC", {
  text(size: 9.5pt, fill: c-body, [
    3 #mono("$DREGG", size: 8.5pt, fill: c-amber-hi)-bonded custodians clear #strong[256–2,000] orders in active-malicious #mono("B61Ext5", size: 8.5pt, fill: c-amber-hi) MPC with full multi-level partial fills; any single cheater aborts cleanly.
  ])
})

#step-box(780pt, 402pt, 348pt, 112pt, "1-Tx Farkas Optimality (FBA1)", accent: c-violet, tag: "SINGLE SOLANA TX", {
  text(size: 9.5pt, fill: c-body, [
    #mono("opcode 2", size: 8.5pt, fill: c-violet-hi) settles up to #strong[256 orders in 1 single tx] (`<= 1,232 B` MTU; `opcode 1` staged to `2,000`). A 1-byte Farkas LP dual #mono("d*", size: 8.7pt, fill: c-violet-hi) proves #strong[zero duality gap] (rejecting MEV underfills, balance/limit errors & slot jumps).
  ])
})

#step-box(1152pt, 402pt, 398pt, 112pt, "Uniform Fills & Honest Boundary", accent: c-emerald, bg: c-lane, tag: "POST-CLEAR REVEAL", {
  text(size: 9.4pt, fill: c-body, [
    #strong[0-of-3 trust on optimality:] Once `book_root` freezes, even 3-of-3 colluding custodians cannot settle a suboptimal price or MEV underfill.
  ])
  v(4pt)
  text(size: 9.0pt, fill: c-coral-hi, [
    #strong[Honest boundary:] MEV-immune #emph[before] clearing; anonymized `3 B` book (zero pubkeys) is revealed on-chain at settlement (permanent hiding needs ZK).
  ])
})

#arrow-h(461pt, 482pt, 458pt, c-cyan)
#arrow-h(757pt, 778pt, 458pt, c-amber)
#arrow-h(1129pt, 1150pt, 458pt, c-violet)

// ===========================================================================
// SWIMLANE C: AI AGENT RISK-POLYTOPE VAULTS (y: 536..668pt, h = 132pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 536pt, w: 1346pt, h: 132pt, accent: c-emerald)
#lane-rail(
  536pt, 132pt,
  "FLOW C",
  "AI Agent Risk-Polytope Vaults",
  [Hard on-chain risk envelope even if LLM is 100% prompt-injected.],
  ("dreggference-agent-vault",),
  accent: c-emerald,
)

#step-box(222pt, 546pt, 238pt, 112pt, "Sandboxed LLM Agent", accent: c-coral, tag: "ZERO KEYS / MEMOS", {
  text(size: 9.5pt, fill: c-body, [
    Even under #strong[100% prompt injection], the agent holds #strong[zero signing keys] and cannot emit free-text memos or arbitrary CPIs — only closed typed #mono("dCBOR", size: 8.5pt, fill: c-ink) actions.
  ])
})

#step-box(484pt, 546pt, 272pt, 112pt, "keygate Broker", accent: c-cyan, tag: "DCBORTREEAUT", {
  text(size: 9.5pt, fill: c-body, [
    Non-possession broker validates closed #mono("DcborTreeAut", size: 8.4pt, fill: c-cyan-hi) grammar (`SwapPinned`, `RebalancePolytope`, `EmergencyPause`), computes post-trade state `x'` & Farkas slack witness, and signs tx.
  ])
})

#step-box(780pt, 546pt, 348pt, 112pt, "On-Chain SBF Risk-Polytope Guard", accent: c-violet, tag: "A x' <= b", {
  text(size: 9.5pt, fill: c-body, [
    Enforces owner-only #mono("UpdatePolicy", size: 8.5pt, fill: c-ink), #strong[pinned pool registry], exact `u128` ceil slippage floor, #strong[ratcheted HWM cumulative drawdown], and convex polytope #mono("A x' <= b", size: 8.7pt, fill: c-emerald-hi) + Farkas dual slack.
  ])
})

#step-box(1152pt, 546pt, 398pt, 112pt, "Policy-Guard Invariants & Scope", accent: c-emerald, bg: c-lane, tag: "POLICY-GUARD PDA", {
  text(size: 9.4pt, fill: c-body, [
    Deterministic SBF abort on any unpinned pool, slippage violation, velocity/drawdown breach, or polytope escape.
  ])
  v(4pt)
  text(size: 9.0pt, fill: c-amber-hi, [
    #strong[Honest scope:] Policy-guard PDA over tracked balances in this preview; live SPL/DEX swap CPIs & on-chain Pyth/Switchboard oracle feeds are next-stage wiring.
  ])
})

#arrow-h(461pt, 482pt, 602pt, c-coral)
#arrow-h(757pt, 778pt, 602pt, c-cyan)
#arrow-h(1129pt, 1150pt, 602pt, c-violet)

// ===========================================================================
// SWIMLANE D: POST-QUANTUM THRESHOLD CUSTODY (y: 680..804pt, h = 124pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 680pt, w: 1346pt, h: 124pt, accent: c-amber)
#lane-rail(
  680pt, 124pt,
  "FLOW D",
  "PQ Threshold Custody (qsag)",
  [Reusable PQ multisigs & Ed25519 → PQ treasury migration.],
  ("qsag · Compact1122",),
  accent: c-amber,
)

#step-box(222pt, 690pt, 238pt, 104pt, "Ed25519 → PQ Migration", accent: c-cyan, tag: "QSAGZKH2", {
  text(size: 9.5pt, fill: c-body, [
    Legacy Solana owner proves RFC 8032 seed knowledge via #mono("QSAGZKH2", size: 8.5pt, fill: c-cyan-hi) bound to `(genesis, program, vault)`, migrating authority to a PQ committee.
  ])
})

#step-box(484pt, 690pt, 272pt, 104pt, "BeltLatch + Compact1122", accent: c-amber, tag: "REUSABLE MULTISIG", {
  text(size: 9.5pt, fill: c-body, [
    Combines Shamir threshold #mono("JortsPoseidon2", size: 8.4pt, fill: c-amber-hi) with #mono("BeltLatch", size: 8.5pt, fill: c-amber-hi) one-use leaf burning and #mono("Compact1122", size: 8.5pt, fill: c-amber-hi) dual spend authorization.
  ])
})

#step-box(780pt, 690pt, 348pt, 104pt, "MTU-Safe Packet Staging", accent: c-violet, tag: "<= 1,232 B MTU", {
  text(size: 9.5pt, fill: c-body, [
    Dual PQ spend payloads (\~5.5 KiB total) chunk cleanly into Solana MTU-compliant packets (`6` staged packets) for Builder Treasury & vault-owner signing.
  ])
})

#step-box(1152pt, 690pt, 398pt, 104pt, "Quantum-Safe Custody & Boundary", accent: c-amber, bg: c-lane, tag: "HONEST SBF BOUND", {
  text(size: 9.3pt, fill: c-body, [
    Hardens treasuries & vault owners against CRQC Ed25519 breaks. #text(fill: c-coral-hi)[#strong[Boundary:] Compact1122 prebuilt tables exceed Solana's `256 KiB` heap cap; streaming account-backed SBF verification is actively in progress.]
  ])
})

#arrow-h(461pt, 482pt, 742pt, c-cyan)
#arrow-h(757pt, 778pt, 742pt, c-amber)
#arrow-h(1129pt, 1150pt, 742pt, c-violet)

// ===========================================================================
// BOTTOM STRIP: BALLPARK MODELED PERFORMANCE ENVELOPE (y: 822..948pt)
// ===========================================================================
#card(
  x: 40pt, y: 822pt, w: 1520pt, h: 126pt,
  title: "Ballpark Modeled On-Chain Performance Envelope",
  tag: "MODELED / BALLPARK — CONSTRUCTIONS ACTIVELY IMPROVING",
  accent: c-violet,
  bg: c-lane,
  pad-y: 9pt,
  {
    grid(
      columns: (1fr, 1fr, 1fr, 1fr, 1fr),
      column-gutter: 10pt,
      box(width: 100%, height: 68pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-cyan.transparentize(45%), {
        text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-cyan-hi, "OPTIMISTIC PROMPT SETTLE")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~2–3 txs · tens of k CU])
        v(2pt)
        text(size: 8.8pt, fill: c-dim, [\~pennies/request (ballpark modeled)])
      }),
      box(width: 100%, height: 68pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-violet.transparentize(45%), {
        text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-violet-hi, "256-ORDER DARK FBA CLEAR")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [1 single tx · tens of k CU])
        v(2pt)
        text(size: 8.8pt, fill: c-dim, [<= 1,232 B MTU · staged up to 2,000 orders])
      }),
      box(width: 100%, height: 68pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-coral.transparentize(45%), {
        text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-coral-hi, "SINGLE-COL PTQ1_0 DISPUTE")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~100–250k CU / cell])
        v(2pt)
        text(size: 8.8pt, fill: c-dim, [Exact `dot(row, col) mod Q5` resolution])
      }),
      box(width: 100%, height: 68pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-emerald.transparentize(45%), {
        text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-emerald-hi, "AGENT VAULT POLYTOPE")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [\~15–35k CU / action])
        v(2pt)
        text(size: 8.8pt, fill: c-dim, [`A x' <= b` + Farkas slack + HWM ratchet])
      }),
      box(width: 100%, height: 68pt, inset: (x: 10pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-amber.transparentize(45%), {
        text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-amber-hi, "EAGER PQ vFHE STEPPER")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [<= 1.0M CU / step])
        v(2pt)
        text(size: 8.8pt, fill: c-dim, [`Ring71 + OuterLab` · 100% rent reclaimed])
      }),
    )
  }
)

#colophon(
  "dreggference · Poster 02/03: On-Chain Solana Flows (Zero Central Infra) · Source: posters/02-onchain-flows.typ",
  "Dual-Licensed Apache-2.0 / MIT · Localnet & Devnet Research Preview · Modeled Envelopes Actively Improving"
)
