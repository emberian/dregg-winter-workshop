#import "_style.typ": *

#set document(title: "DreggOS · Architecture and Protocol Manual", author: "ember arlynx",
  description: "Distributed capabilities, proof compilation, settlement and independent recovery")
#show: apply-manual-style

#page(header: none, numbering: none, margin: (x: 0.9in, top: 0.85in, bottom: 0.8in))[
  #set par(justify: false)
  #set text(hyphenate: false)
  #let navy = rgb("#14374c")
  #let sea = rgb("#16615a")
  #let tag(txt) = text(size: 9pt, weight: "bold", tracking: 0.10em, fill: sea, txt)
  #grid(columns: (1fr, auto), tag[ARCHITECTURE AND PROTOCOLS], tag[26 DECEMBER 2026])
  #v(5pt)
  #line(length: 100%, stroke: 1pt + navy)
  #v(22pt)
  #text(size: 53pt, fill: navy, weight: "bold")[DreggOS]
  #v(4pt)
  #text(size: 20pt, fill: navy)[A distributed capability operating system]
  #v(7pt)
  #text(size: 13.2pt, fill: sea)[Private execution, semantic proofs and independent recovery]
  #v(27pt)
  #block(width: 100%, radius: 4pt, fill: navy, inset: (x: 19pt, y: 18pt))[
    #set text(fill: white)
    #set par(leading: 0.65em)
    #text(size: 13pt)[Alice authorizes a payment to Bob. Her machine goes offline.]
    #v(12pt)
    #for (i, title, q) in (
      ("01", "Validity", "Did the computation obey the approved rules?"),
      ("02", "Ordering", "Which use of the balance became final?"),
      ("03", "Recovery", "Can Bob find the output and spend it alone?"),
    ) {
      line(length: 100%, stroke: 0.45pt + rgb("#4c6b7e"))
      v(3pt)
      grid(columns: (25pt, 76pt, 1fr), align: horizon,
        text(size: 10pt, fill: rgb("#a6e6c8"), i),
        text(weight: "bold", size: 11pt, title),
        text(size: 10.5pt, q))
      v(4pt)
    }
  ]
  #v(21pt)
  #tag[ABOUT THIS MANUAL]
  #v(4pt)
  #set text(size: 11pt)
  #set par(leading: 0.62em, spacing: 0.95em)
  DreggOS lets a participant keep private state, delegate a bounded action
  and require evidence before accepting its consequences. A semantic virtual
  machine checks computations. Ordering services resolve conflicting claims.
  Wallets and returning processes need enough evidence and authority to finish
  the work after another participant leaves.

  This edition is built around Solana², a ledger that settles on Solana by
  proofs. It follows a batch through ordering and settlement, asks what
  stays hidden, and examines how a verifier can be replaced and which
  claims a holder can collect after every operator is gone. Worked examples
  identify the assumptions of each construction, the artifacts a reader
  can check and the costs that remain after verification.
  #v(1fr)
  #line(length: 100%, stroke: 0.55pt + navy)
  #v(6pt)
  #grid(columns: (1fr, auto),
    text(size: 11pt, weight: "bold", fill: navy)[ember arlynx],
    text(size: 10pt, fill: sea)[#manual-version])
]

// Table of Contents
#page(numbering: "i")[
  #counter(page).update(1)
  #text(size: 16pt, weight: "bold", fill: rgb("#163857"))[Contents]
  #v(4pt)
  #line(length: 100%, stroke: 0.9pt + rgb("#1f4e78"))
  #v(8pt)
  #outline(title: none, indent: 1.4em, depth: 2)
]

#counter(page).update(1)

#include "ch01-overview.typ"
#include "ch02-lairs-cells-memory.typ"
#include "ch03-bushels-metabushel.typ"
#include "ch04-soonvars-reactivity.typ"
#include "ch05-anchors-syscalls.typ"
#include "ch06-semvm-and-cospans.typ"
#include "ch07-zolean-metatheory.typ"
#include "ch08-ledger-and-private-value.typ"
#include "ch09-naming-and-pq-authmesh.typ"
#include "ch10-interchain-ptlcs.typ"
#include "ch11-onion-and-witnessed-calls.typ"
#include "ch12-one-time-keys-and-sealed-orders.typ"
#include "ch13-verifiable-inference-and-zoda.typ"
#include "ch14-confidential-and-droplet-tensors.typ"
#include "ch15-consensus-and-agents.typ"
#include "ch16-verification-and-boundaries.typ"

#include "ch17-evidence-compiler.typ"
#include "ch18-recursive-histories.typ"
#include "ch19-browser-payments.typ"
#include "ch20-foreign-execution.typ"
#include "ch21-paid-computation.typ"
#include "ch22-operations.typ"
#include "ch23-pool5-program.typ"
#include "ch24-realtime-worlds.typ"

#show: appendices
#include "appA-capability-systems.typ"
#include "appB-iops-and-proximity.typ"
#include "appC-lattices-and-pq.typ"
#include "appD-cic-and-numerics.typ"
