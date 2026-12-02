#import "_theme.typ": *

#show: poster-setup.with(title: "dreggference — On-Chain Solana SBF Flows (4 Live Programs, Zero Central Infra)")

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
    badge("4 LIVE SBF PROGRAMS", accent: c-emerald),
    badge("PINOCCHIO SOLANA SBF", accent: c-violet),
    badge("ZERO HARDWARE TEEs", accent: c-cyan),
    badge("LEAN 4 MECHANIZED", accent: c-amber),
  ),
  title: [On-Chain Solana SBF Flows — Zero Central Infrastructure],
  subtitle: [Three unified Solana SBF flows on Pinocchio 0.12.0: Zero-Custodian & 3-Custodian AI + PTJ1, Hardened Bonded Dark FBA (`142 B` `op 5/6`), and Succinct `BPS2 + ZCLB` v3.],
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
  [Tested on localnet: optimistic \$DREGG bonds, single-column `PTQ1_0` court & `1,072 B` erasure.],
  ("dreggference-program", "dreggference-col-dispute"),
  accent: c-cyan,
)

// Row A1: Happy Path (y: 182..298pt, h = 116pt)
#step-box(222pt, 182pt, 238pt, 116pt, "Wallet → SubmitPrompt", accent: c-cyan, tag: "XCHACHA20-POLY1305", {
  text(size: 9.7pt, fill: c-body, [
    The owner seals its text in a fresh key, escrows payment in a job PDA and waits for the future slot beacon. Three independent private engines ingest and retire the key.
  ])
})

#step-box(484pt, 182pt, 272pt, 116pt, "0-Trust GPU + 3 Custodians", accent: c-amber, tag: "0 B CUSTODIAN WEIGHTS", {
  text(size: 9.6pt, fill: c-body, [
    Worker runs the single `PTQ1_0` matmul on thin-client masked rows. Each custodian checks `0 B`-weight `TAU = 17` Freivalds probes (`< 2^-133`) & retirement cert before voting.
  ])
})

#step-box(780pt, 182pt, 348pt, 116pt, "Optimistic Window & Erasure Court", accent: c-violet, tag: "INDIVIDUAL OR FULL RECEIPT", {
  text(size: 9.7pt, fill: c-body, [
    All three bonds remain locked during the window. Each member can post its own job-bound signature on the agreed transition. Three constituents or one complete receipt advance the root.
  ])
})

#step-box(1152pt, 182pt, 398pt, 116pt, "SettleJob Auto-Split & Payout", accent: c-emerald, bg: c-emerald-bg, tag: "70/15/15 · 85/15 · 100/0", {
  text(size: 9.7pt, fill: c-body, [
    Exact #mono("u64", size: 8.6pt, fill: c-emerald-hi) conservation: 3-Custodian #strong[70/15/15] (#strong[85/15/0] \$DREGG) OR #strong[Zero-Custodian Direct] (`31.9k CU`, 0 beacon wait, #strong[85/15] SOL / #strong[100% GPU] in #mono("$DREGG", size: 8.6pt, fill: c-amber-hi)).
  ])
  v(4pt)
  text(size: 9.1pt, fill: c-emerald-hi, [#strong[Measured on localnet validator & LiteSVM (`Standard128` d=2560).]])
})

// Row A2: Objective Dispute / Erasure Slash Branch (y: 308..382pt, h = 74pt)
#step-box(222pt, 308pt, 906pt, 74pt, "Objective On-Chain Fraud Courts (Zero Governance · Permissionless Challenge)", accent: c-coral, bg: c-coral-bg, tag: "PTJ1 · DPWT · ERASURE", {
  grid(
    columns: (1.12fr, 0.96fr, 0.92fr),
    column-gutter: 9pt,
    text(size: 9.2pt, fill: c-body, [#mono("PTJ1", size: 8.5pt, fill: c-coral-hi) #strong[Single-Col Slash (`133,576 CU`):] Checks `dot(row, col) mod Q5` against real #mono("4x34816", size: 8.4pt, fill: c-ink) Bonsai Merkle roots (`1,205 B` cache).]),
    text(size: 9.2pt, fill: c-body, [#mono("DPWT", size: 8.5pt, fill: c-coral-hi) #strong[Inadmissible Block (`985,835 CU`):] Deactivates bad low-rank models (`H_128`) & refunds without slashing honest responders.]),
    text(size: 9.2pt, fill: c-body, [#mono("1,072 B", size: 8.5pt, fill: c-coral-hi) #strong[Erasure Timeout:] Only missing signatures incur timeout penalties.]),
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
  "FLOW B · BONDED FBA",
  "Bonded Sealed-Bid Dark FBA",
  [3-of-3 consent + `142 B` bonded `FBA1` (`op 5/6`); 1-tx Farkas (`31.1k CU`, `0 B` heap) & timeout slash.],
  ("dreggference-darkfba", "27 KiB · 142 B op 5/6"),
  accent: c-violet,
)

#step-box(222pt, 416pt, 238pt, 150pt, "Consented Freeze (CPI op 6)", accent: c-cyan, tag: "75,693 CU · 3-OF-3 SIG", {
  text(size: 9.7pt, fill: c-body, [
    #mono("FREEZE_BONDED_FBA_BATCH", size: 8.2pt, fill: c-cyan-hi) checks 3-of-3 Ed25519 committee consent & `fee > 0`, locks 3 bonds, and PDA-CPI freezes `142 B` `FBA1` (`op 6`, pinning `bond_program` & `source_record`).
  ])
})

#step-box(484pt, 416pt, 272pt, 150pt, "3 Custodians (Ext5 3PC MPC)", accent: c-amber, tag: "304-BIT SPDZ MAC", {
  text(size: 9.8pt, fill: c-body, [
    3 bonded custodians clear #strong[256–2,000] orders off-chain inside active-malicious #mono("B61Ext5", size: 8.6pt, fill: c-amber-hi) (#mono("304", size: 8.6pt, fill: c-amber-hi)-bit SPDZ MAC) MPC with multi-level partial fills. Any deviating custodian aborts deterministically.
  ])
})

#step-box(780pt, 416pt, 348pt, 150pt, "Bonded Farkas Settle (op 5)", accent: c-violet, tag: "31,091 CU · 0 B HEAP", {
  text(size: 9.7pt, fill: c-body, [
    #mono("opcode 5", size: 8.6pt, fill: c-violet-hi) enforces pinned #mono("bond_program", size: 8.3pt, fill: c-ink) (`op 1/2` reject `142 B` bonded batches; tags `3/4` block close while `Frozen`), verifies #mono("OperatorRegistry", size: 8.3pt, fill: c-ink), and settles #strong[256 orders in 1 tx] (`31,091 CU`; `op 1` `2,000` in `167,429 CU`).
  ])
})

#step-box(1152pt, 416pt, 398pt, 150pt, "85/15 Fee Split or 50/50 Slash", accent: c-emerald, bg: c-lane, tag: "24,011 CU SETTLE", {
  text(size: 9.6pt, fill: c-body, [
    #mono("SETTLE_BONDED_FBA_BATCH", size: 8.2pt, fill: c-emerald-hi) (`24,011 CU`) checks `FBA1.settled == 1`, releases all 3 bond locks, and splits fees (`85%` custodians / `15%` treasury). Missed deadlines slash all 3 bonds `50/50` (`97,314 CU`) and refund creator.
  ])
  v(4pt)
  text(size: 9.1pt, fill: c-coral-hi, [
    #strong[Honest post-clear boundary:] Anonymized `3 B` order tape (zero pubkeys) is opened on-chain at settlement; permanent hiding of unfilled orders requires a ZK wrapper.
  ])
})

#arrow-h(461pt, 482pt, 491pt, c-cyan)
#arrow-h(757pt, 778pt, 491pt, c-amber)
#arrow-h(1129pt, 1150pt, 491pt, c-violet)

// ===========================================================================
// SWIMLANE C: UNIFIED ZERO-COPY BPS2 + ZCLB BATCH SETTLEMENT (y: 590..760pt, h = 170pt)
// ===========================================================================
#lane-bg(x: 214pt, y: 590pt, w: 1346pt, h: 170pt, accent: c-amber)
#lane-rail(
  590pt, 170pt,
  "FLOW C · UNIFIED ZCLB",
  "Zero-Copy BPS2 + ZCLB",
  [One canonical `0 B`-heap verifier: `r1`, `r2` (`n0 = 900`), and paid `PTQ1_0` batch sumcheck.],
  ("dreggference-batch-sumcheck", "dreggference-program"),
  accent: c-amber,
)

#step-box(222pt, 600pt, 238pt, 150pt, "BPS2 Sumcheck + Range IO", accent: c-cyan, tag: "S_3 ⊂ EXT5 · K=5120→8192", {
  text(size: 9.6pt, fill: c-body, [
    #mono("BPS2", size: 8.5pt, fill: c-cyan-hi) verifies dense mod-#mono("Q5", size: 8.5pt, fill: c-ink) batch matmul sumcheck over `S_3 ⊂ Ext5` (`|S_3| > 2^182`, Lean-proved), supporting zero-padded `K = 5120 → 8192`, and range-checks `(B_c, Y_c, Z_wrap)`.
  ])
})

#step-box(484pt, 600pt, 272pt, 150pt, "Succinct Zero-Copy ZCLB v3", accent: c-amber, tag: "WOPN V3 · OP2_CEIL=113", {
  text(size: 9.6pt, fill: c-body, [
    Zero plaintext weights uploaded (`OFF_TRANSCRIPT_VERSION = 3`, `PHASE_VERIFIED = 10`, `0 B` SBF heap): `r1` (`8,786 B`, `30` steps, `727k CU` peak), full `r2` (`n0 = 900`, `50 KiB`), and `n0 = 937` static openings `< 1.0M CU/tx`.
  ])
})

#step-box(780pt, 600pt, 348pt, 150pt, "SETTLE_FROM_BATCH_SUMCHECK", accent: c-violet, tag: "60,440 CU · PAID ESCROW", {
  text(size: 9.6pt, fill: c-body, [
    #mono("dreggference-program", size: 8.4pt, fill: c-violet-hi) verifies pinned `BPS2 + ZCLB` accounts bound to `(model_root, prompt_root, response_root)`, `(dim_m, dim_k, dim_n)`, and `(w_eval, r_pt)` — settling paid `$DREGG` / SPL escrow atomically with zero challenge-window wait!
  ])
})

#step-box(1152pt, 600pt, 398pt, 150pt, "Rent Reclaim & Honest Scope", accent: c-amber, bg: c-lane, tag: "100% RENT BACK", {
  text(size: 9.6pt, fill: c-body, [
    Closing temporary `PBUF`, `BPS2`, and `ZCLB` accounts returns 100% of rent. Standalone `r1`/`r2` diagnostics bind via `VERIFY_ZCLB_DIAGNOSTIC` (`7,118 CU`, zero escrow).
  ])
  v(5pt)
  text(size: 9.3pt, fill: c-coral-hi, [
    #strong[Honest scope:] Paid `SETTLE_FROM_BATCH_SUMCHECK` verifies registered dense `PTQ1_0` batch projections (`4x32x32`..`4x128x128`); full 64-layer 27B transformer folding remains future scope.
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
  title: "Measured Live SBF Envelope (4 Programs) & Companion Repositories",
  tag: "LOCALNET / DEVNET MEASURED — CONSTRUCTIONS ACTIVELY IMPROVING",
  accent: c-violet,
  bg: c-lane,
  pad-y: 9pt,
  {
    grid(
      columns: (1fr, 1fr, 1fr, 1fr),
      column-gutter: 11pt,
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-cyan.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-cyan-hi, "ZERO-CUSTODIAN & OPTIMISTIC AI")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [31.9k / 58.9k CU settle])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [ZeroCustodian direct 1-signer · Erasure verify 398,693 CU.])
      }),
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-coral.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-coral-hi, "PTJ1 & DPWT SLASHING")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [133,576 CU per cell dispute])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [H_128 bad-model deactivate 985,835 CU (no honest slash).])
      }),
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-violet.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-violet-hi, "BONDED 256-ORDER DARK FBA")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [1 tx · 31,091 CU (op 5)])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [142 B pinned registry · op 2 30,322 · 2,000 op 1 167,429 CU])
      }),
      box(width: 100%, height: 68pt, inset: (x: 11pt, y: 7pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-amber.transparentize(45%), {
        text(font: font-mono, size: 8.7pt, weight: "bold", fill: c-amber-hi, "SUCCINCT ZCLB V3 + BPS2")
        v(3pt)
        text(size: 13pt, weight: "bold", fill: c-ink, [60,440 CU atomic settle])
        v(2pt)
        text(size: 8.9pt, fill: c-dim, [0 B heap · r1 30 txs 727k peak · full r2 n0 = 900])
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
  "dreggference · Poster 02/03: On-Chain Solana SBF Flows (4 Live Programs) · Source: posters/02-onchain-flows.typ",
  "Dual-Licensed Apache-2.0 / MIT · Localnet & Devnet Research Preview · Zero Central Infrastructure"
)
