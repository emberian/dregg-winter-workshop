#import "_style.typ": *

#show: apply-manual-style

// Title Page (Zenodo System Monograph & Architecture Manual)
#page(header: none, numbering: none)[
  #v(0.40in)
  #text(size: 10.2pt, weight: "bold", tracking: 0.12em, fill: rgb("#1f4e78"))[
    ARCHITECTURAL MONOGRAPH & PROTOCOL SPECIFICATION
  ]
  #v(8pt)
  #{
    set par(justify: false)
    set text(hyphenate: false)
    text(size: 23.5pt, weight: "bold", fill: luma(12))[
      DreggOS: A Post-Quantum Distributed Capability Operating System and Semantic zkVM
    ]
    v(8pt)
    text(size: 12.2pt, fill: luma(55))[
      Private Execution Lairs, Proof-Carrying Protocol Classes, Constrained Dataflow Pipelining, Escrow-Free Post-Quantum Naming and Value Exchange, and the Public Operatorless Agent
    ]
  }
  #v(12pt)
  #line(length: 100%, stroke: 1.4pt + rgb("#1f4e78"))
  #v(11pt)
  #grid(
    columns: (95pt, 1fr),
    row-gutter: 6pt,
    text(weight: "bold", fill: luma(50))[Author], [ember arlynx (`ember@lunar.town`)],
    text(weight: "bold", fill: luma(50))[Date], [December 2026],
    text(weight: "bold", fill: luma(50))[Mechanization], [Lean 4 (`v4.37.0`, zero Mathlib, zero `sorry`, standard axioms only)],
    text(weight: "bold", fill: luma(50))[Settlement], [Local `Lair` / Browser `Cipherclerk` WASM · Layerless Spine · Solana `SBPFv3` · Cancun EVM (`Jaune`)],
  )
  #v(14pt)
  #block(
    width: 100%,
    fill: rgb("#f5f8fc"),
    stroke: 0.5pt + rgb("#c5d5e6"),
    radius: 3pt,
    inset: 11pt,
  )[
    #set text(size: 9.2pt)
    #set par(leading: 0.50em, spacing: 0.72em)
    *Abstract.* Blockchain virtual machines usually fuse *validity* (whether a state transition obeyed its program and capability rules) with *ordering* (which of two conflicting spends by strangers came first), forcing private state and ordinary object messaging onto a globally replicated computer. DreggOS separates the two across six distinct kernel abstractions: private execution homes (`Lair`), mobile durable instances (`Cell`) backed by prefix-radix memory with 50-byte blind spatial frames, anchor-free protocol classes (`Bushel` and reflective `MetaBushel`) governed by Lean 4 proof-carrying upgrade floors (`.zolean`) and anti-Goodhart self-optimizing ratchets, single-assignment constrained dataflow variables (`Soonvar<T>`) with callee-target pipelining and standing reactivity, minimal stateless ordering accumulators (`NecessityState`), and a narrow bidirectional syscall membrane (`Anchorcall` and `Powercall`). Across trust cuts, heterogeneous computations—from Lean 4 dependent type derivations and 1-RTT post-quantum TLS attestations (`pqtlsn`) to shielded value transfers (`DRGPOOL5`), one-step zero-reveal private naming (`ObliviousNaming` and `EpochPIR`), four escrow-free post-quantum encryption regimes (`DRGDISC2`, `DRGRABE1`, `DRGWIBE1`, `DRGBLE1`), unbounded-hop lattice PTLCs, real-time causal VOLE physics, quantized zkML, and the *Public Operatorless Agent*—compose in zero knowledge inside `sem_vm` across salted 48-byte cospan ports (`DRGLINK/BUS/v1`).

    Written as a self-contained systems and cryptography reference book rather than a compressed conference paper, this manual builds each mechanism from the naive design that breaks, follows a concrete running trace across Chapters 1–6, and closes with four pedagogical foundations appendices (Appendices A–D) covering capability kernels, sumcheck and proximity IOPs, lattice cryptography and Galois rings, and dependent type checking, SAT certificates, and exact numerics.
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
#include "ch10-interchain-ptlcs.typ"
#include "ch11-onion-zktls-and-keygate.typ"
#include "ch12-qsag-custody-and-credentials.typ"
#include "ch13-verifiable-inference-and-zoda.typ"
#include "ch14-confidential-and-droplet-tensors.typ"
#include "ch15-realtime-worlds-and-poa.typ"
#include "ch16-verification-and-boundaries.typ"

#show: appendices
#include "appA-capability-systems.typ"
#include "appB-iops-and-proximity.typ"
#include "appC-lattices-and-pq.typ"
#include "appD-cic-and-numerics.typ"
