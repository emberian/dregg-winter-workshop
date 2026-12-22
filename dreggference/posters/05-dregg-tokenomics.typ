#import "_theme.typ": *

#show: poster-setup.with(title: "$DREGG Tokenomics — Utility, Demand Drivers & Supply Sinks")

#poster-backdrop(glow-left: c-amber, glow-right: c-emerald)

// ===========================================================================
// MASTHEAD — ANSWERS "WHAT IS $DREGG AND WHY DOES IT EXIST?" IN 5 SECONDS
// ===========================================================================
#masthead(
  poster-num: "05 / TOKENOMICS",
  accent: c-amber,
  pills: (
    badge("FIXED SUPPLY · 0% INFLATION", accent: c-emerald),
    badge("WORK-BONDED CAPACITY LICENSE", accent: c-amber),
    badge("90% SLASH BURN", accent: c-coral),
  ),
  title: [\$DREGG Tokenomics: Utility & Value Flow],
  subtitle: [Users pay in USDC, SOL, or \$DREGG — Operators must lock \$DREGG proportional to the volume they serve to earn those fees.],
  right-box: box(
    width: 470pt,
    height: 96pt,
    radius: 10pt,
    fill: c-amber-bg,
    stroke: 1.1pt + c-amber.transparentize(38%),
    inset: (x: 14pt, y: 10pt),
    {
      grid(
        columns: (1fr, auto),
        align: (left + horizon, right + horizon),
        text(font: font-mono, size: 9.2pt, weight: "bold", fill: c-amber-hi, "SOLANA TOKEN-2022 · FIXED SUPPLY (NO MINT KEY)"),
        badge("100% REAL YIELD", accent: c-emerald, size: 8.2pt),
      )
      v(5pt)
      box(
        width: 100%,
        inset: (x: 9pt, y: 5pt),
        radius: 5pt,
        fill: c-bg,
        stroke: 0.7pt + c-amber.transparentize(55%),
        mono("XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump", size: 10.0pt, fill: c-ink, weight: "bold"),
      )
      v(4.5pt)
      text(size: 9.0pt, fill: c-dim, [Zero emissions, zero VC unlock schedule — 100% of operator rewards come from real user fees.])
    }
  ),
)

// ===========================================================================
// COLUMN 1 (LEFT, x: 40..464, w = 424pt):
// WHERE REAL REVENUE COMES FROM (4 LIVE FEE-PAYING WORKLOADS)
// ===========================================================================
#lane-bg(x: 32pt, y: 142pt, w: 440pt, h: 806pt, label: "1 · REAL USER DEMAND (PAID IN USDC, SOL, OR $DREGG)", accent: c-cyan)

#card(
  x: 44pt, y: 174pt, w: 416pt, h: 176pt,
  title: "1. Verifiable & Private AI Inference",
  tag: "DREGGFERENCE",
  accent: c-cyan,
  pad-y: 9pt,
  {
    text(size: 10.1pt, fill: c-body, [
      Apps & users stream per-token `PayWord` micro-payments for open-weight LLM inference (`Bonsai-27B`, `Qwen`), private FHE LoRAs, and censorship-resistant `ZODA` model downloads.
    ])
    v(6pt)
    bullet-item(accent: c-cyan, lead: [Who gets paid:])[
      GPU workers, droplet swarms, and `ZODA` model seeders.
    ]
    v(5pt)
    bullet-item(accent: c-amber, lead: [\$DREGG hook:])[
      Fast-lane workers lock `$DREGG` bond; `$DREGG` tabs get preemptive QoS.
    ]
  }
)

#card(
  x: 44pt, y: 362pt, w: 416pt, h: 176pt,
  title: "2. Shielded Swaps & Dark CoW DEX",
  tag: "DREGGFI · DRGPOOL5",
  accent: c-violet,
  pad-y: 9pt,
  {
    text(size: 10.1pt, fill: c-body, [
      Shielded multi-asset transfers, zero-capital atomic Flash `CoReceipt` swaps, `GR(2^128, 5)` Dark CoW batch auctions, cross-chain PTLCs, and blind `dregg-onion` relayers.
    ])
    v(5pt)
    bullet-item(accent: c-violet, lead: [Who gets paid:])[
      Flash solvers, blind onion relays, and fast-Spine proposers.
    ]
    v(5pt)
    bullet-item(accent: c-amber, lead: [\$DREGG hook:])[
      Solvers & proposers bond `$DREGG`; `$DREGG` settlement pays `0 bps` pool fee.
    ]
  }
)

#card(
  x: 44pt, y: 550pt, w: 416pt, h: 176pt,
  title: "3. Private Naming & Pre-Onboarding Pay",
  tag: "AUTHMESH · GATE SLOTS",
  accent: c-emerald,
  pad-y: 9pt,
  {
    text(size: 10.1pt, fill: c-body, [
      1-step zero-reveal private handles (`ObliviousNaming`) and sending USDC/SOL to `github:user` or web domains *before* the recipient even installs a wallet (a `(t, N)` gate slot + `pqtlsn`).
    ])
    v(5pt)
    bullet-item(accent: c-emerald, lead: [Who gets paid:])[
      `(t, N)` blinded WIBE extraction seats & `pqtlsn` web notaries.
    ]
    v(5pt)
    bullet-item(accent: c-amber, lead: [\$DREGG hook:])[
      Anti-squat handle deposits + `$DREGG`-bonded WIBE / notary seats.
    ]
  }
)

#card(
  x: 44pt, y: 738pt, w: 416pt, h: 196pt,
  title: "4. Public Operatorless Agents & Proof Bounties",
  tag: "COMMONSMIND · .ZOLEAN",
  accent: c-amber,
  pad-y: 9pt,
  {
    text(size: 10.1pt, fill: c-body, [
      24/7 admin-keyless autonomous agents paying permissionless Keepers cognitive gas to run episodes & attested HTTPS tool calls, plus self-optimizing `MeasureRatchet` contract bounties.
    ])
    v(5pt)
    bullet-item(accent: c-amber, lead: [Who gets paid:])[
      Permissionless Agent Keepers & `.zolean` circuit optimizers.
    ]
    v(5pt)
    bullet-item(accent: c-amber, lead: [\$DREGG hook:])[
      Keepers bond `$DREGG` on execution leases; agents lock `$DREGG` survival floors.
    ]
  }
)

// ===========================================================================
// COLUMN 2 (CENTER, x: 520..1072, w = 552pt):
// WHAT IS THE TOKEN ACTUALLY USED FOR? (THE 4 UTILITIES OF $DREGG)
// ===========================================================================
#lane-bg(x: 512pt, y: 142pt, w: 568pt, h: 806pt, label: "2 · FOUR CONCRETE UTILITIES OF $DREGG (WHY BUY, LOCK & USE IT)", accent: c-amber)

// Utility 1: Work-Bond License (The Core Demand Driver!)
#card(
  x: 524pt, y: 174pt, w: 544pt, h: 222pt,
  title: "Utility 1 · Work-Bond Collateral (License to Earn Fees)",
  tag: "CORE DEMAND ENGINE",
  accent: c-amber,
  bg: c-amber-bg,
  pad-y: 10pt,
  {
    text(size: 10.2pt, fill: c-body, [
      To earn USDC, SOL, or \$DREGG fees on *any* fast-lane role (optimistic GPU inference, fast-Spine sequencing, Agent Keeper leases, or WIBE/`pqtlsn` seats), an operator must lock `OperatorBond` collateral covering their in-flight Value-at-Risk:
    ])
    v(7pt)
    box(
      width: 100%, inset: (x: 10pt, y: 6.5pt), radius: 6pt, fill: c-bg, stroke: 1pt + c-amber.transparentize(35%),
      align(center, mono("Max Concurrent Fee-Earning Volume  <=  p_audit * Locked_$DREGG", size: 10.3pt, fill: c-amber-hi, weight: "bold"))
    )
    v(7pt)
    text(size: 9.8pt, fill: c-ink, [
      #strong[Why usage drives token demand:] `10×` more AI, DeFi, or Agent traffic requires operators to #strong[buy & lock `10×` more \$DREGG] off the open market to serve that volume.
    ])
  }
)

// Utility 2: 0-bps Unforkable Pool Tier & Priority Compute QoS
#card(
  x: 524pt, y: 408pt, w: 544pt, h: 184pt,
  title: "Utility 2 · 0-bps Pooled-Liquidity Tier & Priority GPU QoS",
  tag: "FEE DISCOUNT & QOS",
  accent: c-cyan,
  pad-y: 9pt,
  {
    bullet-item(accent: c-amber, lead: [0-bps Fee on Unforkable Pooled Surplus:])[
      Bilateral P2P tabs carry `0%` forkable tax; protocol fees attach *only* to shared `DRGPOOL5` anonymity liquidity, Dark CoW surplus, and SLA insurance — waived to #strong[0 bps] when settled in `$DREGG`.
    ]
    v(5pt)
    bullet-item(accent: c-cyan, lead: [Guaranteed Queue Priority Under Load:])[
      `$DREGG`-denominated tabs receive preemptive Weighted-Fair-Queueing (`WFQ`) admission — bounding first-token latency to `1` block during traffic spikes.
    ]
  }
)

// Utility 3: Auto-Compounding Real Yield & Up to 4x Routing Weight
#card(
  x: 524pt, y: 604pt, w: 544pt, h: 176pt,
  title: "Utility 3 · Auto-Compounding Yield & 4× Routing Multiplier",
  tag: "STAKING & REPUTATION",
  accent: c-emerald,
  pad-y: 9pt,
  {
    box(
      width: 100%, inset: (x: 10pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.8pt + c-emerald.transparentize(40%),
      align(center, mono("routing_weight = min(bond, whale_cap) * sqrt(min(clean_epochs, 15) + 1)", size: 9.5pt, fill: c-emerald-hi, weight: "bold"))
    )
    v(6pt)
    text(size: 9.9pt, fill: c-body, [
      Routing weight determines how many paid jobs an operator wins. `15` clean epochs multiply effective stake up to #strong[4×] (anti-whale capped; any slash resets `clean_epochs = 0`). With `auto_compound = 1`, earned `$DREGG` routes straight into locked bond, compounding job flow automatically.
    ])
  }
)

// Utility 4: Sybil-Proof Naming, Spam Gates & Bounties
#card(
  x: 524pt, y: 792pt, w: 544pt, h: 142pt,
  title: "Utility 4 · Anti-Squat Naming Deposits & Agent Survival Floors",
  tag: "COLLATERALIZED STATE",
  accent: c-violet,
  pad-y: 9pt,
  {
    text(size: 9.9pt, fill: c-body, [
      Global `ObliviousNaming` handles, bonded Dark CoW solver seats, and `Public Operatorless Agent` genesis survival reserves (`floorReserve` on `S_floor`) lock `$DREGG` or shielded pool notes — preventing zero-cost handle squatting and spam without KYC.
    ])
  }
)

// ===========================================================================
// COLUMN 3 (RIGHT, x: 1128..1556, w = 428pt):
// SUPPLY SINKS, BURN MECHANICS & WHY HOLDERS AREN'T DUMPED ON
// ===========================================================================
#lane-bg(x: 1120pt, y: 142pt, w: 448pt, h: 806pt, label: "3 · SUPPLY SINKS & VALUE ACCRUAL", accent: c-emerald)

// 3A: Fee Split Comparison
#card(
  x: 1132pt, y: 174pt, w: 424pt, h: 244pt,
  title: "How User Fees Split (Fork-Resistant & No Team Dumping)",
  tag: "REAL REVENUE",
  accent: c-emerald,
  pad-y: 9pt,
  {
    text(size: 9.4pt, weight: "bold", fill: c-ink, [USDC / SOL Shared-Pool & SLA Insurance Rail (P2P Tabs = 0% Tax)])
    v(4pt)
    split-bar((
      (77fr, "99%+ Workers / LPs / Keepers", c-cyan),
      (23fr, "Pool / SLA bps", c-violet),
    ), height: 22pt)
    v(7pt)
    text(size: 9.4pt, weight: "bold", fill: c-ink, [\$DREGG Native Rail (0 bps Pool & SLA Surcharge)])
    v(4pt)
    split-bar((
      (100fr, "100% Workers / Keepers / Auto-Compound Bond", c-amber),
    ), height: 22pt)
    v(8pt)
    text(size: 9.5pt, fill: c-dim, [
      #strong[Why this protects \$DREGG holders:] Bilateral channels aren't disintermediated by forkable taxes, and ops/audits are funded by #strong[USDC / SOL] pool fees — zero forced team selling or inflation of `$DREGG`.
    ])
  }
)

// 3B: Deflationary 90% Burn on Slashing
#card(
  x: 1132pt, y: 430pt, w: 424pt, h: 252pt,
  title: "Deflationary 90% Burn on Caught Cheats",
  tag: "PERMANENT SUPPLY SINK",
  accent: c-coral,
  bg: c-coral-bg,
  pad-y: 9pt,
  {
    text(size: 9.5pt, weight: "bold", fill: c-ink, [1-Tx Instant Slash Split (`bonded + unbonding`)])
    v(5pt)
    split-bar((
      (21fr, "10% Victim", c-amber),
      (79fr, "90% Permanently Burned", c-coral),
    ), height: 22pt)
    v(8pt)
    bullet-item(accent: c-coral, lead: [Permanent Supply Contraction:])[
      Every caught bad AI column, bad droplet, malformed WIBE share, or split-brain equivocation #strong[permanently burns 90%] of the slashed `$DREGG` from fixed supply.
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [10% Paid to Victim Payer (`TabPayerProof`):])[
      Clients profit from catching cheats, while a cheating operator cannot Sybil-challenge itself to recover its stake.
    ]
  }
)

// 3C: The Closed Economic Flywheel Summary
#card(
  x: 1132pt, y: 694pt, w: 424pt, h: 240pt,
  title: "The Closed $DREGG Scarcity Flywheel",
  tag: "SUMMARY",
  accent: c-amber,
  bg: c-card-hi,
  pad-y: 9pt,
  {
    stack(
      dir: ttb, spacing: 6pt,
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-cyan.transparentize(45%),
        text(size: 9.3pt, fill: c-body, [#strong[1. Usage Grows:] More AI prompts, shielded swaps, private names & autonomous agents pay real fees.])
      ),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-amber.transparentize(45%),
        text(size: 9.3pt, fill: c-body, [#strong[2. Operators Lock \$DREGG:] Workers & Keepers buy and time-lock `$DREGG` to expand their allowed fee-earning capacity.])
      ),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-emerald.transparentize(45%),
        text(size: 9.3pt, fill: c-body, [#strong[3. Yield Auto-Compounds:] `0%`-fee `$DREGG` tabs & `auto_compound` continuously move circulating tokens into locked vaults.])
      ),
      box(width: 100%, inset: (x: 9pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-coral.transparentize(45%),
        text(size: 9.3pt, fill: c-body, [#strong[4. Cheats Shrink Supply:] `0` new minting + `90%` slash burns make active float scarcer over time.])
      ),
    )
  }
)

// ===========================================================================
// CLEAN DIRECTIONAL ARROWS ACROSS GUTTERS (ZERO CROSSINGS)
// Gutter 1: x = 460..524   |   Gutter 2: x = 1068..1132
// ===========================================================================
#arrow-h(462pt, 522pt, 275pt, c-cyan, width: 2.2pt)
#flow-label(465pt, 248pt, "Fees", accent: c-cyan)

#arrow-h(462pt, 522pt, 485pt, c-violet, width: 2.2pt)
#flow-label(463pt, 458pt, "$DREGG", accent: c-violet)

#arrow-h(462pt, 522pt, 665pt, c-emerald, width: 2.2pt)
#flow-label(465pt, 638pt, "Stake", accent: c-emerald)

#arrow-h(462pt, 522pt, 855pt, c-amber, width: 2.2pt)
#flow-label(465pt, 828pt, "Locks", accent: c-amber)

#arrow-h(1070pt, 1130pt, 285pt, c-emerald, width: 2.2pt)
#flow-label(1072pt, 258pt, "Yield", accent: c-emerald)

#arrow-h(1070pt, 1130pt, 556pt, c-coral, width: 2.2pt)
#flow-label(1074pt, 529pt, "Burn", accent: c-coral)

#arrow-h(1070pt, 1130pt, 855pt, c-amber, width: 2.2pt)
#flow-label(1072pt, 828pt, "Float↓", accent: c-amber)

// ===========================================================================
// COLOPHON
// ===========================================================================
#colophon(
  "$DREGG (XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump) · Token Utility, Real-Yield & Supply-Sink Overview",
  "Fixed Token-2022 Supply · Zero Inflationary Emissions · Work-Bonded Capacity · 90% Slash Burn"
)
