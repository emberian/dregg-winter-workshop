#import "_theme.typ": *

#show: poster-setup.with(title: "DreggOS — Whole-System Incentive-Compatible Layering (Zero Interactive Slopcourts)")

#poster-backdrop(glow-left: c-cyan, glow-right: c-amber)

// ===========================================================================
// MASTHEAD
// ===========================================================================
#masthead(
  poster-num: "04 / IC",
  accent: c-amber,
  pills: (
    badge("ZERO INTERACTIVE BISECTION COURTS", accent: c-coral),
    badge("OBSERVABILITY-TYPED SECURITY", accent: c-cyan),
    badge("IN-BAND ATOMIC DUTY PAY", accent: c-emerald),
  ),
  title: [Whole-System Incentive-Compatible Layering],
  subtitle: [Separating upfront proof, cryptographic secrecy, and 1-tx attributable work bonds — retiring multi-step courts & forkable taxes.],
  right-box: box(
    width: 470pt,
    height: 92pt,
    radius: 10pt,
    fill: c-amber-bg,
    stroke: 1.1pt + c-amber.transparentize(40%),
    inset: (x: 14pt, y: 10pt),
    {
      grid(
        columns: (1fr, auto),
        align: (left + horizon, right + horizon),
        text(font: font-mono, size: 9.2pt, weight: "bold", fill: c-amber-hi, "FUNDAMENTAL DETERRENCE & NO-GRIEF LAW"),
        badge("SUBGAME-PERFECT IC", accent: c-emerald, size: 8.2pt),
      )
      v(5pt)
      box(
        width: 100%,
        inset: (x: 9pt, y: 5pt),
        radius: 5pt,
        fill: c-bg,
        stroke: 0.7pt + c-amber.transparentize(55%),
        mono("p_detect * S_slash > G_cheat + c_work   ∧   0.10 * S_slash > c_gas", size: 9.7pt, fill: c-ink, weight: "bold"),
      )
      v(4pt)
      text(size: 9.2pt, fill: c-dim, [If `p_detect = 0` (silent read collusion), bonds do nothing → use FHE / local ZK. If verifiable in `< 25 ms`, check upfront → `0` bond, `0` court.])
    }
  ),
)

// ===========================================================================
// COLUMN 1 (LEFT, x: 40..496, w = 456pt):
// PARTITION OBLIGATIONS BY OBSERVABILITY (WHY MULTI-ROUND COURTS DIE)
// ===========================================================================
#lane-bg(x: 32pt, y: 142pt, w: 472pt, h: 806pt, label: "1 · ROUTE BY OBSERVABILITY (NEVER BOND THE UNOBSERVABLE)", accent: c-cyan)

// 1A: Layer 0 — Upfront Proof
#card(
  x: 44pt, y: 174pt, w: 448pt, h: 222pt,
  title: "Layer A · Upfront Mathematical Validity",
  tag: "0 BOND · 0 COURT · 0 WINDOW",
  accent: c-emerald,
  pad-y: 10pt,
  {
    text(size: 10.2pt, fill: c-body, [
      Whenever `sem_vm`, `ZKU1`, or `WHIR` verifies validity in `< 25 ms`, check upfront *before* mutating state. Never open a challenge window or lock operator capital.
    ])
    v(7pt)
    bullet-item(accent: c-emerald, lead: [Shielded Value & Flash CoW:])[
      `DRGPOOL5` JoinSplit + `Qrom128` PoI (`1.9 ms`), atomic Flash `CoReceipt`s, `ObliviousNaming`.
    ]
    v(4pt)
    bullet-item(accent: c-emerald, lead: [Code Upgrades & Spine Finality:])[
      `.zolean` `FloorLive` + anti-Goodhart `MeasureRatchet`; `SETTLE_SPINE_TIP_VERIFIED` (`op 91`).
    ]
    v(4pt)
    bullet-item(accent: c-emerald, lead: [Gear 2 / 3 Batched zkML:])[
      `T = 64` `Four-Russians` + `WhirModelCheckpoint` (`9.8 ms` weightless block verify).
    ]
  }
)

// 1B: Layer B — Unattributable Secrecy
#card(
  x: 44pt, y: 410pt, w: 448pt, h: 226pt,
  title: "Layer B · Confidentiality & Passive Secrecy",
  tag: "CRYPTOGRAPHY, NOT STAKE",
  accent: c-cyan,
  pad-y: 10pt,
  {
    text(size: 10.2pt, fill: c-body, [
      Three anonymous stakers who silently collude off-chain to reconstruct & sell a secret-shared prompt emit *zero on-chain evidence* (`p_detect = 0`). Token stake cannot deter unattributable leaks.
    ])
    v(7pt)
    bullet-item(accent: c-cyan, lead: [0-Council Private Compute:])[
      Local `Lair` (`50 B` `PrefixRadixUmem` blind frames) & 1-server `C_127^(7)` Matrix-FHE private LoRA.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [0-Committee Key Distribution:])[
      `EpochPIR` + `DRGDISC2` (`ML-KEM-1024`), `DRGRABE1` multi-role, `DRGBLE1` Cuckoo-BLE.
    ]
    v(4pt)
    bullet-item(accent: c-cyan, lead: [When `(t, N)` Cohorts Are Used:])[
      Explicit vendor/jurisdiction diversity (`SecGatedRelease`, `pqtlsn`, `HFHSS`); stake backs *active share faults & liveness only*, never passive non-collusion claims.
    ]
  }
)

// 1C: Layer C — Sampled Speed & Liveness Leases
#card(
  x: 44pt, y: 650pt, w: 448pt, h: 284pt,
  title: "Layer C · Sampled Speed & Liveness Leases",
  tag: "1 SHARED $DREGG WORK-BOND",
  accent: c-amber,
  bg: c-amber-bg,
  pad-y: 10pt,
  {
    text(size: 10.2pt, fill: c-body, [
      Collateral is reserved *exclusively* for roles where skipping an upfront proof buys `10–100×` speed or reserves a scarce slot — and *every* violation produces a 1-tx self-proving receipt:
    ])
    v(7pt)
    bullet-item(accent: c-amber, lead: [Gear 1 Sampled Inference & Droplets:])[
      `StreamReinsPire` private-probe RAA audits (`p_sample` secret to worker) & `DRGBRTH1` column strips signed directly under `Jorts` / `ML-DSA-44`.
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [Threshold & Fast-Lane Duties:])[
      Gate-slot releases checked against each seat's committed key (`64 B` fault seed), `BeltLatch` / fast-Spine equivocation, and `Public Operatorless Agent` keeper leases.
    ]
    v(7pt)
    box(
      width: 100%, inset: (x: 9pt, y: 6pt), radius: 5pt, fill: c-bg, stroke: 0.8pt + c-coral.transparentize(40%),
      text(size: 9.3pt, fill: c-coral-hi, [
        #strong[Retired Slopcourts:] Multi-round `Dispute58` (`dreggference-col-dispute`) and multi-tx classical `Ed448VerifyCursor` (`ed448_slash`) are deleted — replaced by 1-tx deterministic attribution.
      ])
    )
  }
)

// ===========================================================================
// COLUMN 2 (CENTER, x: 544..1056, w = 512pt):
// ATOMIC IN-BAND DUTY PAY & UNFORKABLE $DREGG WORK-BOND FLYWHEEL
// ===========================================================================
#lane-bg(x: 536pt, y: 142pt, w: 528pt, h: 806pt, label: "2 · PAY EVERY ACTIVE DUTY IN-BAND & CAPTURE VALUE WITHOUT FORKABLE TAXES", accent: c-amber)

// 2A: Atomic In-Band Micro-Compensation
#card(
  x: 548pt, y: 174pt, w: 504pt, h: 274pt,
  title: "Atomic In-Band Micro-Compensation (Zero Free-Riders)",
  tag: "PAY-ON-VALID-DELIVERY",
  accent: c-emerald,
  pad-y: 10pt,
  {
    text(size: 10.1pt, fill: c-body, [
      Unpaid committees and DA seeders either go offline or monetize via censorship. Every active service in DreggOS settles micro-pay *atomically* against delivery:
    ])
    v(7pt)
    grid(
      columns: (1fr, 1fr),
      column-gutter: 8pt,
      row-gutter: 8pt,
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-emerald.transparentize(45%), {
        mono("1. (k+r) SHARD AUCTION", size: 8.6pt, fill: c-emerald-hi, weight: "bold")
        v(3pt)
        text(size: 9.1pt, fill: c-dim, [Uniform lowest-rejected-ask clearing (`k+1` truthful dominant); newcomers run in shadow probation (`0` stall).])
      }),
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-cyan.transparentize(45%), {
        mono("2. ZODA DA & ONION STRIPS", size: 8.6pt, fill: c-cyan-hi, weight: "bold")
        v(3pt)
        text(size: 9.1pt, fill: c-dim, [`1` `DTIK0001` PayWord tick (`137 CU`) per verified `ZODA` / fountain strip or `HORNET` hop (backward-induction IC).])
      }),
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-violet.transparentize(45%), {
        mono("3. WIBE & PQTLSN SEATS", size: 8.6pt, fill: c-violet-hi, weight: "bold")
        v(3pt)
        text(size: 9.1pt, fill: c-dim, [Claim / notary requests staple a shielded micro-fee released *only* against a valid blinded share / signature.])
      }),
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-amber.transparentize(45%), {
        mono("4. RATCHET & AGENT KEEPERS", size: 8.6pt, fill: c-amber-hi, weight: "bold")
        v(3pt)
        text(size: 9.1pt, fill: c-dim, [`MeasureRatchet` pays on `Δm >= minDrop`; `Public Operatorless Agent` mail pays from `mailGasEscrow` on `S_ext`.])
      }),
    )
  }
)

// 2B: Why Forkable 15% Taxes Fail -> Unforkable Value Capture
#card(
  x: 548pt, y: 462pt, w: 504pt, h: 214pt,
  title: "Fork-Resistant Fee Design (Replacing Flat 15% Tax)",
  tag: "NO DISINTERMEDIATION",
  accent: c-violet,
  pad-y: 10pt,
  {
    text(size: 10.1pt, fill: c-body, [
      In open-source software, taxing bilateral USDC/SOL tabs at `15%` is not IC: rational workers and clients route off-contract via direct `PayWord` channels. Protocol fees attach *only* where pooling creates unforkable surplus:
    ])
    v(7pt)
    bullet-item(accent: c-cyan, lead: [Bilateral P2P Tabs (`0%` Protocol Tax):])[
      `100%` to worker (net of opt-in model creator / `MeasureRatchet` royalty). Zero incentive to bypass.
    ]
    v(4pt)
    bullet-item(accent: c-violet, lead: [Shared Anonymity & CoW Surplus (`<= 5–15 bps` + SLA Fee):])[
      `DRGPOOL5` shielded liquidity depth, `GR(2^128, 5)` Dark CoW price-improvement surplus, and bonded instant-finality SLA insurance cannot be replicated by a 2-party fork.
    ]
  }
)

// 2C: Unified $DREGG Work-Bond Sizing Vault
#card(
  x: 548pt, y: 690pt, w: 504pt, h: 244pt,
  title: "Unified $DREGG Work-Bond Vault (Capacity = VaR)",
  tag: "OPERATORBOND PDA / CELL",
  accent: c-amber,
  bg: c-card-hi,
  pad-y: 10pt,
  {
    box(
      width: 100%, inset: (x: 10pt, y: 6.5pt), radius: 6pt, fill: c-bg, stroke: 1pt + c-amber.transparentize(35%),
      grid(
        columns: (auto, 1fr), column-gutter: 10pt, align: (left + horizon, right + horizon),
        badge("INFLIGHT CAP", accent: c-amber, size: 8.2pt),
        mono("max_inflight_VaR(op) <= p_sample * (bonded + unbonding)", size: 9.8pt, fill: c-amber-hi, weight: "bold"),
      )
    )
    v(7pt)
    bullet-item(accent: c-amber, lead: [Scarcity Backed by Real Value-at-Risk:])[
      To serve more concurrent optimistic inference streams, fast-Spine tips, or keeper leases, operators must lock proportional `$DREGG` collateral across `challenge_window` slots.
    ]
    v(4pt)
    bullet-item(accent: c-emerald, lead: [Sybil-Capped Selection & No-Wash Law:])[
      `weight = min(bond, cap) * isqrt(min(epochs_clean, 15) + 1)` (`<= 4×`); volume credit is capped by real fee captured (`dregg_tab_capped_reward_zero`), making self-dealt wash tabs strictly lose gas.
    ]
  }
)

// ===========================================================================
// COLUMN 3 (RIGHT, x: 1104..1560, w = 456pt):
// SINGLE 1-TX DETERMINISTIC ATTRIBUTION RULE (ZERO BULLY LOCKUPS, ZERO SELF-REFUND)
// ===========================================================================
#lane-bg(x: 1096pt, y: 142pt, w: 472pt, h: 806pt, label: "3 · ONE 1-TX ATTRIBUTION ENGINE (SLASH_ATTRIBUTED_FAULT)", accent: c-coral)

// 3A: 5 Non-Interactive 1-Tx Self-Proving Evidence Kinds
#card(
  x: 1108pt, y: 174pt, w: 448pt, h: 358pt,
  title: "One 1-Tx Non-Interactive Fault Verifier",
  tag: "ATOMIC CONVICT OR REVERT",
  accent: c-coral,
  bg: c-coral-bg,
  pad-y: 10pt,
  {
    text(size: 10.0pt, fill: c-body, [
      Every Layer-C cheat reduces to a *single transaction* checking an operator's `Jorts` / `ML-DSA-44` signature (`DRGNDID1`) against a deterministic mismatch witness:
    ])
    v(7pt)
    stack(
      dir: ttb, spacing: 5.5pt,
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-coral.transparentize(48%), {
        mono("1. ScanColumnFault", size: 8.8pt, fill: c-coral-hi, weight: "bold")
        text(size: 9.0pt, fill: c-dim, [ — signed receipt + 1 `PTQ1_0` row/col opening (`v != <q, W_j>`).])
      }),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-coral.transparentize(48%), {
        mono("2. DropletColumnFault (PTJ1)", size: 8.8pt, fill: c-coral-hi, weight: "bold")
        text(size: 9.0pt, fill: c-dim, [ — signed `DRGBRTH1` coded strip reply + bad column.])
      }),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-coral.transparentize(48%), {
        mono("3. WibeShareFault (64 B)", size: 8.8pt, fill: c-coral-hi, weight: "bold")
        text(size: 9.0pt, fill: c-dim, [ — deterministic `seed_i` proves malformed partial share (`0` NIZK).])
      }),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-coral.transparentize(48%), {
        mono("4. EquivocationPair", size: 8.8pt, fill: c-coral-hi, weight: "bold")
        text(size: 9.0pt, fill: c-dim, [ — 2 `BeltLatch` / Spine / quorum headers at `(id, seq)` with `d_1 != d_2`.])
      }),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-coral.transparentize(48%), {
        mono("5. LeaseExpiryFault", size: 8.8pt, fill: c-coral-hi, weight: "bold")
        text(size: 9.0pt, fill: c-dim, [ — unfulfilled `Public Operatorless Agent` / FBA ticket past `deadline_slot`.])
      }),
    )
  }
)

// 3B: Why 1-Tx Verification Kills Both Bully Griefing & Self-Finding Loops
#card(
  x: 1108pt, y: 546pt, w: 448pt, h: 388pt,
  title: "Anti-Sybil 10 / 90 Slash & Zero Bully Lockup",
  tag: "NO SELF-CHALLENGE REFUND",
  accent: c-emerald,
  pad-y: 10pt,
  {
    text(size: 9.8pt, weight: "bold", fill: c-ink, [Slash Distribution (`[SEED_OPSLASH, op, fault_id]` once-only)])
    v(5pt)
    split-bar((
      (14fr, "10% Finder", c-amber),
      (86fr, "90% Permanent Burn (0% Operator Recovery)", c-coral),
    ), height: 22pt)
    v(8pt)
    bullet-item(accent: c-amber, lead: [Fixes Old 50/50 Self-Challenge Discount:])[
      Under a 50% open bounty, a cheater Sybil-challenges itself to recover half its bond. Locking `10%` to the victim `TabPayerProof` (`finder != worker` priority window) and burning `90%` forces `100%` net forfeiture (`slashBond_full_worker_loss`).
    ]
    v(5pt)
    bullet-item(accent: c-emerald, lead: [Zero Bully Capital-Freeze Griefing:])[
      Multi-slot courts had to freeze `active_disputes` while waiting for rounds — letting bullies lock honest stake. With *1-tx atomic verification*, bogus challenges simply *revert*, locking `0` honest stake for `0` slots.
    ]
    v(5pt)
    bullet-item(accent: c-cyan, lead: [Cryptographic No-Framing Guarantee:])[
      Worker-salted monotonic `sessionId` (`CourtNoFramingReduction.lean`) ensures no adversary can convict an honest operator without an EUF-CMA signature forgery or hash collision.
    ]
  }
)

// ===========================================================================
// CLEAN DIRECTIONAL ARROWS ACROSS GUTTERS (ZERO CROSSINGS)
// Gutter 1: x = 504..536   |   Gutter 2: x = 1064..1096
// ===========================================================================
#arrow-h(494pt, 546pt, 295pt, c-emerald, width: 2.2pt)
#flow-label(497pt, 268pt, "Settle", accent: c-emerald)

#arrow-h(494pt, 546pt, 792pt, c-amber, width: 2.2pt)
#flow-label(496pt, 765pt, "VaR Cap", accent: c-amber)

#arrow-ortho(((1054pt, 812pt), (1080pt, 812pt), (1080pt, 350pt), (1106pt, 350pt)), c-coral, width: 2.2pt)
#flow-label(1056pt, 560pt, "Backs", accent: c-coral)

#arrow-v(1332pt, 534pt, 544pt, c-coral, width: 2.2pt)

// ===========================================================================
// COLOPHON
// ===========================================================================
#colophon(
  "DreggOS · Whole-System Economic & Attribution Co-Design Blueprint (December 2026)",
  "Mechanized primitives: AvailabilityAndIcGames.lean · VaultInvariants.lean · CourtNoFramingReduction.lean · Lair.lean"
)
