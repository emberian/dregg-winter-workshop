#import "_theme.typ": *

#show: poster-setup.with(title: "dreggference — $DREGG (XkeTX) Tokenomics & Incentive Flywheel")

#poster-backdrop(glow-left: c-amber, glow-right: c-violet)

// ===========================================================================
// MASTHEAD
// ===========================================================================
#masthead(
  poster-num: "01 / 03",
  accent: c-amber,
  pills: (
    badge("TOKEN-2022 COLLATERAL", accent: c-violet),
    badge("ZERO INFLATIONARY EMISSIONS", accent: c-emerald),
    badge("ZERO HARDWARE TEEs", accent: c-cyan),
  ),
  title: [\$DREGG (#mono("XkeTX", size: 26pt, fill: c-amber-hi, weight: "bold")) Tokenomics & Incentive Flywheel],
  subtitle: [Work-bonded custodian reputation & slashing collateral — NOT an inflationary PoW block subsidy and NOT passive rent burn.],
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
        text(font: font-mono, size: 9.4pt, weight: "bold", fill: c-amber-hi, "SOLANA TOKEN-2022 MINT (FIXED SUPPLY)"),
        badge("0% SURCHARGE RAIL", accent: c-amber, size: 8.4pt),
      )
      v(5pt)
      box(
        width: 100%,
        inset: (x: 9pt, y: 5pt),
        radius: 5pt,
        fill: c-bg,
        stroke: 0.7pt + c-amber.transparentize(55%),
        mono("XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump", size: 10.2pt, fill: c-ink, weight: "bold"),
      )
      v(5pt)
      text(size: 9.6pt, fill: c-dim, [Rejects fee-on-transfer, permanent-delegate & transfer-hook mints for exact escrow conservation.])
    }
  ),
)

// ===========================================================================
// COLUMN 1 (LEFT): USER DEMAND, ESCROW SPLIT, SHARED SECURITY POOL
// x: 40..368 (w = 328pt)
// ===========================================================================

// 1A: Users & Payment Rails
#card(
  x: 40pt, y: 150pt, w: 328pt, h: 198pt,
  title: "1. Demand & Payment Rails",
  tag: "SUBMIT_PROMPT",
  accent: c-cyan,
  pad-y: 11pt,
  {
    bullet-item(accent: c-cyan, lead: [Frictionless USDC / SOL:])[
      Users & dApps pay standard settlement assets with zero mandatory token onboarding.
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [0%-Surcharge \$DREGG Rail:])[
      Paying in #mono("$DREGG", size: 9.8pt, fill: c-amber-hi) waives the #strong[15%] Builder Treasury fee — routing #strong[85%] directly to GPU compute.
    ]
    v(4pt)
    bullet-item(accent: c-violet, lead: [Private-LoRA Creator Royalty:])[
      Encrypted creator finetunes earn an opt-in royalty (#mono("<= 25%", size: 9.8pt, fill: c-violet-hi)) deducted before the base split.
    ]
  }
)

// 1B: On-Chain Escrow Split
#card(
  x: 40pt, y: 380pt, w: 328pt, h: 214pt,
  title: "2. Automatic Escrow Split",
  tag: "PROMPTJOB PDA",
  accent: c-emerald,
  pad-y: 11pt,
  {
    text(size: 10.2pt, weight: "bold", fill: c-ink, [Standard Rail — USDC / SOL (Net of Royalty)])
    v(4pt)
    split-bar((
      (70fr, "70% GPU", c-cyan),
      (15fr, "15%", c-amber),
      (15fr, "15%", c-violet),
    ), height: 22pt)
    v(3.5pt)
    grid(
      columns: (62fr, 19fr, 19fr),
      column-gutter: 4pt,
      text(font: font-mono, size: 8.3pt, fill: c-cyan-hi, "Permissionless Workers"),
      align(center, text(font: font-mono, size: 8.3pt, fill: c-amber-hi, "3 Cust.")),
      align(right, text(font: font-mono, size: 8.3pt, fill: c-violet-hi, "Treasury")),
    )
    v(8pt)
    text(size: 10.2pt, weight: "bold", fill: c-ink, [\$DREGG (XkeTX) Rail — 0% Surcharge])
    v(4pt)
    split-bar((
      (85fr, "85% GPU Compute", c-cyan),
      (15fr, "15%", c-amber),
    ), height: 22pt)
    v(8pt)
    text(size: 9.9pt, fill: c-dim, [
      Exact #mono("u64", size: 9.4pt, fill: c-emerald-hi) conservation (#mono("sum(payouts) == escrow", size: 9.4pt, fill: c-emerald-hi)). Releases after challenge window clears or stateful #mono("Ring71 + OuterLab", size: 9.2pt, fill: c-violet-hi) check passes.
    ])
  }
)

// 1C: Shared Security Pool
#card(
  x: 40pt, y: 616pt, w: 328pt, h: 144pt,
  title: "Shared Security Pool",
  tag: "3 PROTOCOLS · 1 BOND",
  accent: c-violet,
  bg: c-violet-bg,
  pad-y: 10pt,
  {
    text(size: 10.2pt, fill: c-body, [One locked #mono("$DREGG", size: 9.8pt, fill: c-amber-hi) custodian bond simultaneously underwrites three live markets:])
    v(7pt)
    grid(
      columns: (1fr, 1fr, 1fr),
      column-gutter: 6pt,
      box(width: 100%, height: 52pt, inset: (x: 5pt, y: 6pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-cyan.transparentize(45%),
        align(center + horizon, {
          text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-cyan-hi, "AI INFERENCE")
          v(2pt)
          text(size: 8.5pt, fill: c-dim, "Dark-PoUW &\nLPN compute")
        })
      ),
      box(width: 100%, height: 52pt, inset: (x: 5pt, y: 6pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-violet.transparentize(45%),
        align(center + horizon, {
          text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-violet-hi, "DARK FBA")
          v(2pt)
          text(size: 8.5pt, fill: c-dim, "Sealed Ext5\nbatch auctions")
        })
      ),
      box(width: 100%, height: 52pt, inset: (x: 5pt, y: 6pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-emerald.transparentize(45%),
        align(center + horizon, {
          text(font: font-mono, size: 8.6pt, weight: "bold", fill: c-emerald-hi, "PQ CUSTODY")
          v(2pt)
          text(size: 8.5pt, fill: c-dim, "ErasureReceipt\n& thresholds")
        })
      ),
    )
  }
)

// Arrow 1A -> 1B
#arrow-v(204pt, 350pt, 377pt, c-cyan)
#flow-label(218pt, 353pt, "Escrow Lock", accent: c-cyan)

// ===========================================================================
// COLUMN 2 (CENTER): PAYOUT RECIPIENTS + CUSTODIAN BOND VAULT
// Ordered so ZERO arrows cross anywhere on the canvas!
//   2A: GPU Workers -> 2B: Builder Treasury -> 2C: Custodians -> 2D: Bond Vault
// x: 438..1056 (w = 618pt)
// ===========================================================================

// 2A: Permissionless GPU Workers (70% / 85%)
#card(
  x: 438pt, y: 150pt, w: 618pt, h: 84pt,
  title: "Permissionless GPU Workers",
  tag: "70% USDC/SOL  ·  85% $DREGG",
  accent: c-cyan,
  pad-y: 8pt,
  {
    text(size: 10.6pt, fill: c-body, [
      Pays real electricity & GPU hardware directly. #strong[Zero \$DREGG bond required to compute] — untrusted workers are verified #strong[before decryption] (#mono("Settled", size: 9.6pt, fill: c-cyan-hi) Freivalds / exact #mono("M31", size: 9.6pt, fill: c-cyan-hi) LPN) and objectively disputable via #mono("PTJ1", size: 9.6pt, fill: c-cyan-hi).
    ])
  }
)

// 2B: Builder Treasury (15% / 0%) — directly aligned with Slashing Court 50% feed!
#card(
  x: 438pt, y: 248pt, w: 618pt, h: 78pt,
  title: "Builder Treasury (Lab Sustainability)",
  tag: "15% USDC/SOL  ·  0% ON $DREGG",
  accent: c-violet,
  pad-y: 8pt,
  {
    text(size: 10.5pt, fill: c-body, [
      Receives hard #mono("USDC / SOL", size: 9.6pt, fill: c-violet-hi) revenue to fund open-source cryptography, Lean formal proofs, and protocol R&D — #strong[zero forced \$DREGG market-selling to fund operations].
    ])
  }
)

// 2C: 3 Bonded $DREGG Custodians (15%) — directly above Custodian Bond Vault for clean vertical Auto-Compound!
#card(
  x: 438pt, y: 340pt, w: 618pt, h: 122pt,
  title: "3 Bonded $DREGG Custodians (Committee)",
  tag: "15% SPLIT (5% EACH)",
  accent: c-amber,
  bg: c-amber-bg,
  pad-y: 9pt,
  {
    text(size: 10.5pt, fill: c-body, [
      Holds mod-#mono("Q", size: 9.8pt, fill: c-amber-hi) hints (#mono("U_p = S_p W", size: 9.6pt, fill: c-amber-hi)), runs active-malicious #mono("Ext2/Ext5", size: 9.6pt, fill: c-amber-hi) 3PC & smudging-free MPC-rounded decryption, and attests #mono("1,072 B", size: 9.6pt, fill: c-amber-hi) #mono("ErasureReceipt", size: 9.6pt, fill: c-amber-hi)s.
    ])
    v(6pt)
    box(
      width: 100%,
      inset: (x: 9pt, y: 6pt),
      radius: 5pt,
      fill: c-bg,
      stroke: 0.8pt + c-amber.transparentize(45%),
      text(size: 9.9pt, fill: c-amber-hi, [
        #strong[Opt-In Auto-Compound (`auto_compound = 1`):] On #mono("$DREGG", size: 9.3pt, fill: c-amber-hi) jobs, each custodian's 5% share routes straight into their locked #mono("OperatorBond", size: 9.3pt, fill: c-amber-hi) vault — growing stake & selection weight atomically.
      ])
    )
  }
)

// 2D: Hero Card — Custodian Bond Vault & Sybil-Capped Selection
#card(
  x: 438pt, y: 498pt, w: 618pt, h: 262pt,
  title: "Custodian Bond Vault & Deterministic Committee Selection",
  tag: "OPERATORBOND PDA",
  accent: c-amber,
  bg: c-card-hi,
  pad-y: 10pt,
  {
    // Single-line formula hero strip
    box(
      width: 100%,
      inset: (x: 11pt, y: 8pt),
      radius: 7pt,
      fill: c-bg,
      stroke: 1.1pt + c-amber.transparentize(35%),
      grid(
        columns: (auto, 1fr),
        column-gutter: 10pt,
        align: (left + horizon, right + horizon),
        badge("SYBIL-CAPPED WEIGHT", accent: c-amber, size: 8.5pt),
        mono("weight = min(bond, cap) * isqrt(epochs_clean + 1)", size: 11.1pt, fill: c-amber-hi, weight: "bold"),
      )
    )
    v(9pt)
    grid(
      columns: (1fr, 1fr, 1fr),
      column-gutter: 10pt,
      // Sub-box 1: Time-Locked Unbonding
      box(
        width: 100%, height: 152pt,
        inset: (x: 10pt, y: 9pt),
        radius: 7pt,
        fill: c-lane,
        stroke: 0.8pt + c-border-h,
        {
          text(font: font-mono, size: 9.3pt, weight: "bold", fill: c-amber-hi, "TIME-LOCKED UNBOND")
          v(5pt)
          text(size: 9.9pt, fill: c-body, [
            #strong[7–14 day] unbonding cooldown enforced strictly on-chain (#mono("unbond >= challenge + erasure", size: 8.6pt, fill: c-ink)).
          ])
          v(5pt)
          text(size: 9.7pt, fill: c-dim, [
            Every #mono("PostResponse", size: 8.6pt, fill: c-ink) extends #mono("locked_until_slot", size: 8.6pt, fill: c-ink) past open disputes — closing unbond-to-evade-slash attacks.
          ])
        }
      ),
      // Sub-box 2: Anti-Whale & Clean Longevity
      box(
        width: 100%, height: 152pt,
        inset: (x: 10pt, y: 9pt),
        radius: 7pt,
        fill: c-lane,
        stroke: 0.8pt + c-border-h,
        {
          text(font: font-mono, size: 9.3pt, weight: "bold", fill: c-emerald-hi, "REPUTATION CAP")
          v(5pt)
          text(size: 9.9pt, fill: c-body, [
            Hard #mono("max_bond_cap", size: 8.8pt, fill: c-ink) caps whale dominance per slot; #mono("isqrt", size: 8.8pt, fill: c-ink) rewards clean longevity sub-linearly.
          ])
          v(5pt)
          text(size: 9.7pt, fill: c-dim, [
            Any proven slash resets #mono("epochs_clean = 0", size: 8.6pt, fill: c-coral-hi) and ejects operators below #mono("min_bond", size: 8.6pt, fill: c-ink).
          ])
        }
      ),
      // Sub-box 3: Unbiasable 3-Custodian Draw
      box(
        width: 100%, height: 152pt,
        inset: (x: 10pt, y: 9pt),
        radius: 7pt,
        fill: c-lane,
        stroke: 0.8pt + c-border-h,
        {
          text(font: font-mono, size: 9.3pt, weight: "bold", fill: c-violet-hi, "3-CUSTODIAN DRAW")
          v(5pt)
          text(size: 9.9pt, fill: c-body, [
            Deterministic 3-of-N committee selection weighted by #mono("weight", size: 8.8pt, fill: c-ink) across active registry.
          ])
          v(5pt)
          text(size: 9.7pt, fill: c-dim, [
            Mixes rolling #mono("entropy_pool", size: 8.6pt, fill: c-ink), Solana #mono("Clock", size: 8.6pt, fill: c-ink), #mono("model_root", size: 8.6pt, fill: c-ink), #mono("job_id", size: 8.6pt, fill: c-ink) & #mono("user_entropy", size: 8.6pt, fill: c-ink) to block grinding.
          ])
        }
      ),
    )
  }
)

// ===========================================================================
// COLUMN 3 (RIGHT): OBJECTIVE SLASHING COURT & DESIGN RATIONALE
// x: 1126..1560 (w = 434pt)
// ===========================================================================

// 3A: Objective Slashing Court (50/50)
#card(
  x: 1126pt, y: 150pt, w: 434pt, h: 374pt,
  title: "Objective Slashing Court",
  tag: "50 / 50  ·  ZERO GOVERNANCE",
  accent: c-coral,
  bg: c-coral-bg,
  {
    text(size: 10.4pt, fill: c-body, [
      Cryptographic fraud proofs execute directly inside Solana SBF — #strong[no subjective committees, no social slashing].
    ])
    v(7pt)
    grid(
      columns: (1fr, 1fr),
      column-gutter: 8pt,
      row-gutter: 8pt,
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-coral.transparentize(48%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-coral-hi, "PTJ1 COLUMN DISPUTE")
          v(2pt)
          text(size: 9.4pt, fill: c-dim, [Single-column #mono("PTQ1_0", size: 8.6pt, fill: c-ink) inner-product mismatch mod #mono("Q5", size: 8.6pt, fill: c-ink).])
        }
      ),
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-coral.transparentize(48%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-coral-hi, "INADMISSIBLE BLOCK")
          v(2pt)
          text(size: 9.4pt, fill: c-dim, [Shortcut/low-rank #mono("128x128", size: 8.6pt, fill: c-ink) tile (e.g., Kronecker #mono("H_128", size: 8.6pt, fill: c-ink)).])
        }
      ),
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-coral.transparentize(48%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-coral-hi, "ERASURE TIMEOUT")
          v(2pt)
          text(size: 9.4pt, fill: c-dim, [Missing or invalid #mono("1,072 B", size: 8.6pt, fill: c-ink) attested #mono("ErasureReceipt", size: 8.6pt, fill: c-ink).])
        }
      ),
      box(inset: (x: 9pt, y: 7pt), radius: 6pt, fill: c-bg, stroke: 0.8pt + c-coral.transparentize(48%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-coral-hi, "DARK FBA BREACH")
          v(2pt)
          text(size: 9.4pt, fill: c-dim, [Suboptimal / MEV-underfilled clear rejected by #mono("FBA1", size: 8.6pt, fill: c-ink) Farkas check (`~31k CU` 1-tx).])
        }
      ),
    )
    v(10pt)
    box(
      width: 100%,
      inset: (x: 10pt, y: 9pt),
      radius: 7pt,
      fill: c-bg,
      stroke: 0.9pt + c-coral.transparentize(35%),
      {
        text(font: font-mono, size: 9.2pt, weight: "bold", fill: c-coral-hi, "LOCKED + UNBONDING $DREGG SLASH SPLIT")
        v(5pt)
        split-bar((
          (50fr, "50% Challenger Bounty", c-amber),
          (50fr, "50% Builder Treasury", c-violet),
        ), height: 22pt)
        v(5pt)
        text(size: 9.6pt, fill: c-dim, [
          Draws across #mono("bonded + unbonding", size: 8.8pt, fill: c-ink) balances simultaneously; single-slash state lock prevents double-slashing on one job.
        ])
      }
    )
  }
)

// 3B: Why Work-Bonded > Subsidy / Burn
#card(
  x: 1126pt, y: 544pt, w: 434pt, h: 216pt,
  title: "Why Work-Bonded > Subsidy or Burn",
  tag: "ECONOMIC INVARIANTS",
  accent: c-emerald,
  {
    bullet-item(accent: c-emerald, lead: [No Inflationary PoW Emissions:])[
      GPU workers earn real revenue (#strong[70–85%]), not dilutive token emissions that collapse compute supply in bear markets.
    ]
    v(4pt)
    bullet-item(accent: c-amber, lead: [No Passive Rent-Burn Theater:])[
      #mono("$DREGG", size: 9.8pt, fill: c-amber-hi) demand comes from #strong[work-bonded custodian scarcity], #strong[auto-compounding yield], and the #strong[0%-surcharge] payment rail.
    ]
    v(4pt)
    bullet-item(accent: c-coral, lead: [Honest Economic Boundary:])[
      Slashing deters verifiable fraud & single-custodian deviation; #emph[offline 3-of-3 RAM collusion is bounded by stake + operator separation, never magic.]
    ]
  }
)

// ===========================================================================
// DIRECTIONAL FLOW ARROWS — ZERO CROSSINGS ANYWHERE!
// ===========================================================================

// Gutter 1 (x: 368..438): Escrow Split -> 3 Payout Recipients (zero lines behind pills!)
// 2A GPU Workers (y=192), 2B Builder Treasury (y=287), 2C Custodians (y=402)
#arrow-ortho(((368pt, 434pt), (382pt, 434pt), (382pt, 192pt), (435pt, 192pt)), c-cyan)
#arrow-ortho(((368pt, 462pt), (391pt, 462pt), (391pt, 287pt), (435pt, 287pt)), c-violet)
#arrow-ortho(((368pt, 490pt), (400pt, 490pt), (400pt, 402pt), (435pt, 402pt)), c-amber)

#flow-label(384pt, 165pt, "70/85%", accent: c-cyan)
#flow-label(393pt, 260pt, "15/0%", accent: c-violet)
#flow-label(401pt, 375pt, "15%", accent: c-amber)

// Gutter 1 bottom: OperatorBond Vault -> Shared Security Pool
#arrow-h(435pt, 371pt, 688pt, c-violet, dash: "dashed")
#flow-label(373pt, 661pt, "Secures", accent: c-violet)

// Vertical Auto-Compound arrow directly between 2C (Custodians, y=462) and 2D (Bond Vault, y=498)!
#arrow-v(747pt, 464pt, 495pt, c-amber, width: 2.4pt)
#flow-label(762pt, 470pt, "Auto-Compound ($DREGG)", accent: c-amber)

// Gutter 2 (x: 1056..1126): ZERO CROSSINGS!
// Upper: Slashing Court (50% Treasury) -> Builder Treasury (y=287)
#arrow-h(1124pt, 1059pt, 287pt, c-violet, width: 2pt, dash: "dashed")
#flow-label(1062pt, 260pt, "50% Slash", accent: c-violet)

// Lower: OperatorBond Vault (x=1056, y=628) -> Objective Slashing Court (x=1126, y=464)
#arrow-ortho(((1056pt, 628pt), (1091pt, 628pt), (1091pt, 464pt), (1123pt, 464pt)), c-coral, width: 2.3pt)
#flow-label(1068pt, 536pt, "Slash", accent: c-coral)

// ===========================================================================
// BOTTOM STRIP: INCENTIVE FLYWHEEL + MODELED ENVELOPE (y: 778..946pt)
// ===========================================================================
#card(
  x: 40pt, y: 778pt, w: 1016pt, h: 168pt,
  title: "Self-Reinforcing Work-Bonded Flywheel & Modeled Parameter Envelope",
  tag: "MODELED / BALLPARK — CONSTRUCTIONS ACTIVELY IMPROVING",
  accent: c-amber,
  bg: c-lane,
  pad-y: 10pt,
  {
    grid(
      columns: (1fr, 20pt, 1fr, 20pt, 1fr, 20pt, 1fr),
      align: horizon,
      box(inset: (x: 9pt, y: 8pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-cyan.transparentize(40%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-cyan-hi, "STEP 1 · REAL DEMAND")
          v(2pt)
          text(size: 9.8pt, fill: c-body, [Users pay USDC/SOL or 0%-fee \$DREGG for AI & Dark FBA.])
        }
      ),
      align(center, text(size: 16pt, weight: "bold", fill: c-amber, "→")),
      box(inset: (x: 9pt, y: 8pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-amber.transparentize(40%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-amber-hi, "STEP 2 · CUSTODIAN YIELD")
          v(2pt)
          text(size: 9.8pt, fill: c-body, [15% committee share rewards honest 3PC & erasure liveness.])
        }
      ),
      align(center, text(size: 16pt, weight: "bold", fill: c-amber, "→")),
      box(inset: (x: 9pt, y: 8pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-violet.transparentize(40%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-violet-hi, "STEP 3 · LOCKED STAKE")
          v(2pt)
          text(size: 9.8pt, fill: c-body, [Auto-compound + new operators lock fixed-supply \$DREGG.])
        }
      ),
      align(center, text(size: 16pt, weight: "bold", fill: c-amber, "→")),
      box(inset: (x: 9pt, y: 8pt), radius: 7pt, fill: c-card, stroke: 0.9pt + c-emerald.transparentize(40%),
        {
          text(font: font-mono, size: 9pt, weight: "bold", fill: c-emerald-hi, "STEP 4 · DEEPER SECURITY")
          v(2pt)
          text(size: 9.8pt, fill: c-body, [Higher slashable stake secures AI, Dark FBA & custody ↺])
        }
      ),
    )
    v(10pt)
    grid(
      columns: (1fr, 1fr, 1fr, 1fr),
      column-gutter: 8pt,
      box(inset: (x: 8pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-border-h,
        text(size: 9.3pt, fill: c-dim, [#mono("Settlement:", size: 8.8pt, fill: c-cyan-hi) \~pennies/req (ballpark)])
      ),
      box(inset: (x: 8pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-border-h,
        text(size: 9.3pt, fill: c-dim, [#mono("Unbond Lock:", size: 8.8pt, fill: c-amber-hi) 7–14 days (> disputes)])
      ),
      box(inset: (x: 8pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-border-h,
        text(size: 9.3pt, fill: c-dim, [#mono("LoRA Royalty:", size: 8.8pt, fill: c-violet-hi) 0–25% creator opt-in])
      ),
      box(inset: (x: 8pt, y: 5.5pt), radius: 5pt, fill: c-bg, stroke: 0.7pt + c-border-h,
        text(size: 9.3pt, fill: c-dim, [#mono("Slash Split:", size: 8.8pt, fill: c-coral-hi) 50% Hunter / 50% Lab])
      ),
    )
  }
)

// Bottom-right Honest Scope Card
#card(
  x: 1080pt, y: 778pt, w: 480pt, h: 168pt,
  title: "Honest Trust & Preview Boundary",
  tag: "NO MAGICAL THINKING",
  accent: c-coral,
  bg: c-lane,
  pad-y: 10pt,
  {
    bullet-item(accent: c-cyan, lead: [0-Trust GPU Compute:])[
      Miners hold zero secret keys and require zero stake; forged matmuls fail verification before decryption.
    ]
    v(3.5pt)
    bullet-item(accent: c-amber, lead: [Honest-Majority Custodians:])[
      Bonded \$DREGG aligns 3-custodian honesty & erasure liveness; 3-of-3 offline collusion cannot be stopped by math alone.
    ]
    v(3.5pt)
    bullet-item(accent: c-violet, lead: [Research Preview Scope:])[
      Lean 4 mechanizes vault conservation invariants; Dark FBA & PTJ1 dispute verdicts are being wired into unified CPI slashing.
    ]
  }
)

#colophon(
  "dreggference · Poster 01/03: $DREGG (XkeTX) Tokenomics & Incentive Flywheel · Source: posters/01-tokenomics.typ",
  "Dual-Licensed Apache-2.0 / MIT · Localnet & Devnet Research Preview · Modeled Figures Actively Improving"
)
