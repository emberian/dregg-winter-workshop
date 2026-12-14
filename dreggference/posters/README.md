# `dreggference` Visual Architecture Posters

Publication-grade landscape (`1600pt × 1000pt`) technical posters authored in pure native [Typst](https://typst.app/) (`0.15.1`, zero external network packages) covering `$DREGG` (`XkeTX`) tokenomics, on-chain Solana SBF flows, and off-chain cryptography (with zero hardware TEEs).

> **Framing Note:** All performance envelopes shown on these posters are explicitly labeled **modeled / ballpark — constructions actively improving**, and every trust assumption & physical boundary (0-trust GPU mining vs. 3-custodian honest-majority / at most one corrupt custodian for snapshot privacy vs. 0-committee single-server FHE, Dark FBA post-clear anonymized `3 B` tape revelation, and the `Ring71 + OuterLab` `r1` `n0 = 16` verifier primitive scope vs. future 64-layer transformer folding) is stated candidly without magical thinking.

---

## 1. `$DREGG` (`XkeTX`) Tokenomics & Incentive Flywheel

- **Vector PDF:** [`01-tokenomics.pdf`](01-tokenomics.pdf) · **200 DPI PNG:** [`01-tokenomics.png`](01-tokenomics.png) · **Typst Source:** [`01-tokenomics.typ`](01-tokenomics.typ)

![$DREGG (XkeTX) Tokenomics & Incentive Flywheel](01-tokenomics.png)

---

## 2. On-Chain Solana Flows (Zero Central Infrastructure)

- **Vector PDF:** [`02-onchain-flows.pdf`](02-onchain-flows.pdf) · **200 DPI PNG:** [`02-onchain-flows.png`](02-onchain-flows.png) · **Typst Source:** [`02-onchain-flows.typ`](02-onchain-flows.typ)

![On-Chain Solana Flows — Zero Central Infrastructure](02-onchain-flows.png)

---

## 3. Off-Chain Cryptography That Makes It Real (No Hardware TEEs!)

- **Vector PDF:** [`03-offchain-crypto.pdf`](03-offchain-crypto.pdf) · **200 DPI PNG:** [`03-offchain-crypto.png`](03-offchain-crypto.png) · **Typst Source:** [`03-offchain-crypto.typ`](03-offchain-crypto.typ)

![Off-Chain Cryptography That Makes It Real (No Hardware TEEs!)](03-offchain-crypto.png)

---

## 4. Whole-System Incentive-Compatible Layering (Co-Design Blueprint — Retiring Multi-Step Courts)

- **Vector PDF:** [`04-ic-layering.pdf`](04-ic-layering.pdf) · **200 DPI PNG:** [`04-ic-layering.png`](04-ic-layering.png) · **Typst Source:** [`04-ic-layering.typ`](04-ic-layering.typ)

*(Note: `01-tokenomics` above reflects the earlier Dreggference-only court/split poster; `04-ic-layering` maps the unified DreggOS observability-typed layering across upfront `sem_vm`/`WHIR` validity, cryptographic FHE/local-`Lair` secrecy, atomic in-band duty micro-pay, fork-resistant fee capture, and 1-tx non-interactive fault attribution with `10 / 90` payer-locked/burn slashing.)*

![Whole-System Incentive-Compatible Layering](04-ic-layering.png)

---

## Reproducible Build Commands (Typst `>= 0.15`)

All three posters share the zero-dependency dark-editorial design primitives in [`_theme.typ`](_theme.typ). From the repository root:

```bash
# Poster 01 — $DREGG (XkeTX) Tokenomics & Incentive Flywheel
typst compile posters/01-tokenomics.typ posters/01-tokenomics.pdf
typst compile --ppi 200 posters/01-tokenomics.typ posters/01-tokenomics.png

# Poster 02 — On-Chain Solana Flows (Zero Central Infrastructure)
typst compile posters/02-onchain-flows.typ posters/02-onchain-flows.pdf
typst compile --ppi 200 posters/02-onchain-flows.typ posters/02-onchain-flows.png

# Poster 03 — Off-Chain Cryptography That Makes It Real (No Hardware TEEs!)
typst compile posters/03-offchain-crypto.typ posters/03-offchain-crypto.pdf
typst compile --ppi 200 posters/03-offchain-crypto.typ posters/03-offchain-crypto.png
```

Or rebuild all three in one loop:

```bash
for name in 01-tokenomics 02-onchain-flows 03-offchain-crypto; do
  typst compile "posters/${name}.typ" "posters/${name}.pdf"
  typst compile --ppi 200 "posters/${name}.typ" "posters/${name}.png"
done
```

Licensed under either [Apache-2.0](../LICENSE-APACHE) or [MIT](../LICENSE-MIT), at your option.
