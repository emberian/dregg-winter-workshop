#import "_style.typ": *

#show: apply-manual-style

// Title Page (Zenodo System Monograph & Architecture Manual)
#page(header: none, numbering: none)[
  #v(0.85in)
  #text(size: 10.5pt, weight: "bold", tracking: 0.12em, fill: rgb("#1f4e78"))[
    ARCHITECTURAL MONOGRAPH & PROTOCOL SPECIFICATION
  ]
  #v(10pt)
  #{
    set par(justify: false)
    set text(hyphenate: false)
    text(size: 24.5pt, weight: "bold", fill: luma(12))[
      DreggOS: A Post-Quantum Distributed Capability Operating System and Semantic zkVM
    ]
    v(10pt)
    text(size: 12.8pt, fill: luma(55))[
      Private Execution Lairs, Proof-Carrying Protocol Classes, Constrained Dataflow Pipelining, Escrow-Free Post-Quantum Naming and Value Exchange, and the Public Operatorless Agent
    ]
  }
  #v(16pt)
  #line(length: 100%, stroke: 1.4pt + rgb("#1f4e78"))
  #v(14pt)
  #grid(
    columns: (95pt, 1fr),
    row-gutter: 7pt,
    text(weight: "bold", fill: luma(50))[Author], [ember arlynx (`ember@lunar.town`)],
    text(weight: "bold", fill: luma(50))[Date], [December 2026],
    text(weight: "bold", fill: luma(50))[Mechanization], [Lean 4 (`v4.37.0`, zero Mathlib, zero `sorry`, standard axioms only)],
    text(weight: "bold", fill: luma(50))[Settlement], [Local `Lair` / Browser `Cipherclerk` WASM · Layerless Spine · Solana `SBPFv3` · Cancun EVM (`Jaune`)],
  )
  #v(20pt)
  #block(
    width: 100%,
    fill: rgb("#f5f8fc"),
    stroke: 0.5pt + rgb("#c5d5e6"),
    radius: 3pt,
    inset: 13pt,
  )[
    #set text(size: 9.5pt)
    #set par(leading: 0.55em)
    *Abstract.* Conventional blockchain virtual machines conflate *validity* (whether a computation obeyed its rules) with *ordering* (which of two conflicting spends by strangers came first), forcing private state and ordinary message passing onto a globally replicated computer. DreggOS separates mechanism from policy across six orthogonal primitives: sovereign private execution homes (`Lair`), mobile durable instances (`Cell`) over prefix-radix memory with 50-byte blind spatial frames, anchor-free protocol classes (`Bushel` and reflective `MetaBushel`) governed by Lean 4 proof-carrying upgrade floors (`.zolean`) and anti-Goodhart self-optimizing ratchets, single-assignment constrained dataflow variables (`Soonvar<T>`) with remote target-and-argument pipelining and standing reactivity, minimal stateless consensus accumulators (`NecessityState`), and a narrow host syscall membrane (`Anchorcall` and `Powercall`). Across trust cuts, heterogeneous computations—from Lean 4 CIC derivations and 1-RTT post-quantum TLS attestations (`pqtlsn`) to shielded value transfers (`DRGPOOL5`), 1-step zero-reveal private naming (`ObliviousNaming` + `EpochPIR`), four escrow-free post-quantum encryption regimes (`DRGDISC2`, `DRGRABE1`, `DRGWIBE1`, `DRGBLE1`), unbounded-hop lattice PTLCs, real-time causal VOLE physics, quantized zkML, and the *Public Operatorless Agent*—compose in zero knowledge inside `sem_vm` across salted 48-byte cospan ports (`DRGLINK/BUS/v1`).

    Written in the style of a capability-kernel reference manual rather than a compressed conference abstract, this document explains each construction from first principles with vector diagrams, packet layouts, worked algorithms, structured specification cards, and explicit formal trust boundaries.
  ]
  #v(1fr)
]

// Table of Contents
#page(numbering: "i")[
  #counter(page).update(1)
  #text(size: 16pt, weight: "bold", fill: rgb("#163857"))[Contents]
  #v(4pt)
  #line(length: 100%, stroke: 0.9pt + rgb("#1f4e78"))
  #v(8pt)
  #outline(title: none, indent: 1.4em, depth: 3)
]

#counter(page).update(1)

#include "ch01-overview.typ"
#include "ch02-lairs-cells-memory.typ"
#include "ch03-bushels-metabushel.typ"
#include "ch04-soonvars-reactivity.typ"
#include "ch05-anchors-syscalls.typ"
#include "ch06-semvm-and-cospans.typ"
#include "ch07-zolean-metatheory.typ"
#include "ch08-dreggfi-value-and-exchange.typ"
#include "ch09-naming-and-pq-authmesh.typ"
#include "ch10-interchain-ptlc-onion.typ"
#include "ch11-public-operatorless-agent.typ"
#include "ch12-mechanization-and-boundaries.typ"
