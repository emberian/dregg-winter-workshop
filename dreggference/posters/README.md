# `dreggference` Visual Architecture Posters

Publication-grade landscape (`1600pt × 1000pt`) technical posters authored in pure native [Typst](https://typst.app/) (`0.15.1`, zero external network packages) covering `$DREGG` (`XkeTX`) tokenomics, on-chain Solana SBF flows, and off-chain cryptography (with zero hardware TEEs).

> **Framing Note:** All performance envelopes shown on these posters are explicitly labeled **modeled / ballpark — constructions actively improving**, and every trust assumption & physical boundary (0-trust GPU mining vs. 3-custodian honest-majority / at most one corrupt custodian for snapshot privacy vs. 0-committee single-server FHE, Dark FBA post-clear anonymized `3 B` tape revelation, and the `Ring71 + OuterLab` `r1` `n0 = 16` verifier primitive scope vs. future 64-layer transformer folding) is stated candidly without magical thinking.

---

## 1. `$DREGG` (`XkeTX`) Tokenomics & Incentive Flywheel

**Typst source** [`01-tokenomics.typ`](01-tokenomics.typ)

---

## 2. On-Chain Solana Flows (Zero Central Infrastructure)

**Typst source** [`02-onchain-flows.typ`](02-onchain-flows.typ)

---

## 3. Off-Chain Cryptography That Makes It Real (No Hardware TEEs!)

**Typst source** [`03-offchain-crypto.typ`](03-offchain-crypto.typ)

---

## 4. Whole-System Incentive-Compatible Layering (Co-Design Blueprint — Retiring Multi-Step Courts)

**Typst source** [`04-ic-layering.typ`](04-ic-layering.typ)

*(Note: `01-tokenomics` above reflects the earlier Dreggference-only court/split poster; `04-ic-layering` maps the unified DreggOS observability-typed layering across upfront `sem_vm`/`WHIR` validity, cryptographic FHE/local-`Lair` secrecy, atomic in-band duty micro-pay, fork-resistant fee capture, and 1-tx non-interactive fault attribution with `10 / 90` payer-locked/burn slashing.)*

---

## 5. `$DREGG` Tokenomics — Utility, Demand Drivers & Supply Sinks

**Typst source** [`05-dregg-tokenomics.typ`](05-dregg-tokenomics.typ)

---

## Reproducible Build Commands (Typst `>= 0.15`)

Run this from the repository root to rebuild every numbered poster. The glob excludes the shared [theme](_theme.typ).

```bash
for src in dreggference/posters/[0-9][0-9]-*.typ; do
  typst compile "$src" "${src%.typ}.pdf" || exit 1
  typst compile --ppi 200 "$src" "${src%.typ}.png" || exit 1
done
```

Licensed under either [Apache-2.0](../LICENSE-APACHE) or [MIT](../LICENSE-MIT), at your option.
