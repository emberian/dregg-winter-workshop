#import "style.typ": *

#let sec(label, tag) = [#text(size: 10.5pt, weight: "bold", fill: muted, tracking: 0.5pt, label) #h(4pt) #tag]
#let vatp(name, id, c, init, spec, tree, treetag, ht: auto, extra: none) = box(width: 100%, height: ht, stroke: 1.8pt + c, radius: 6pt, inset: 11pt, fill: white,
  stack(spacing: 9pt,
    [#text(size: 19pt, weight: "bold", fill: c.darken(15%), name) #h(6pt) #text(size: 12pt, fill: muted)[vat #id] #h(1fr) #box(fill: tint(c, a: 88%), radius: 3pt, inset: (x: 6pt, y: 3pt), text(size: 11.5pt, fill: c.darken(25%), init))],
    sec("IN THE SPEC", live), pad(bottom: 6pt, text(size: 14pt, spec)),
    ..if extra != none { (pad(bottom: 6pt, extra),) } else { () },
    sec("IN THE TREE", treetag), text(size: 14pt, tree)))
#let stage(n, c, act, body) = (
  align(right, text(size: 11pt, weight: "bold", fill: muted, str(n))),
  box(width: 9pt, height: 9pt, radius: 5pt, fill: c, baseline: -1pt),
  [#mono(act, size: 12.5pt) #h(3pt) #text(size: 13.3pt, body)])
#let mech(l, name, body) = (
  box(width: 17pt, height: 17pt, radius: 9pt, fill: c-pz, align(center + horizon, text(fill: white, size: 10.5pt, weight: "bold", l))),
  text(size: 13.2pt)[*#name.* #body])

#let p03 = [
  #header(3, "Four systems, one network", [A public mind, a private inference service, a key custodian and a confined sub-agent have no rule of their own. Each is a `VatState` and a `Behavior`; `IdealVat.Demo` runs all four in one world.], part: "I · Meaning")
  #grid(columns: (1fr, 404pt, 1fr), column-gutter: 12pt,
    stack(spacing: 10pt,
      vatp("CommonsMind", 0, c-pz, [`hosts = []` · floor 20 · mailbox `joined`], ht: 586pt,
        [`postMail` is exactly one `step_confluent` on `cmVat` (`commonsMind_postMail_is_confluent_step`). Any keeper's turn on a hostless vat is the same turn (`commonsMind_any_keeper_steps`). `CMInv` gives the floor reserve (`commonsMind_reserve`).],
        [`veil/CommonsMind.lean` model-checks the full adversarial protocol: 241,209 reachable states, 0 violations; 331 / 331 unbounded SMT conditions; 19 locked attack traces. `panzk-zkvm/src/commons_mind.rs` carries the lease and binary-split state (`SealedInboxBatch`); seal, beacon, lease, settle and upgrade as turns of `cmVat`, and the full Rust weld, are #flight.],
        live,
        extra: box(width: 100%, fill: tint(c-pz, a: 95%), radius: 4pt, inset: 8pt, grid(columns: (19pt, 1fr), column-gutter: 7pt, row-gutter: 9pt,
          ..mech("A", "Two-phase seal", [the inbox frontier is sealed before the beacon is drawn; ordinary sampling and deferred decryption leave nothing to reroll or peek.]),
          ..mech("B", "Three-way HTTP fault split", [401/403/429 forfeits the lease fee; 5xx costs nothing; 400/413/422 needs a quorum of `m` keepers, then binary-splits the batch until the poison mail is isolated.]),
          ..mech("C", "Mail pays its own gas", [`mail_gas_escrow` funds mail episodes; the treasury funds only self-scheduled wake-ups and never dips under `floor_reserve`.]),
          ..mech("D", [`K`-episode reaffirmation], [silence hibernates, never downgrades; a successor needs `K` reaffirmations and one dissent vetoes; a bonded deprecation claim dies to one canary `200 OK`.]),
          ..mech("E", "Respond or slash", [spine tips over three fault classes settle through the keyless `ZkSpineVault` (page 11).])))),
      vatp("SensorySubVat", 3, c-id, [mount `⟨PrivateInfer, [true]⟩` · hosts `[13]`], ht: 246pt,
        [Reads its parent's table through the mount and writes only its own page. Its steps change no other vat; no `MemOp` applies to a mounted view (`vat_sensory_confinement`, `runTurn_depends_only_on_mounts`).],
        [`!` is `pcmCore` (`realizes_sensory`). `panzk-zkvm/src/bushel_host.rs` has the one exact slice merge, `AuthGrant::slices_adjacent` / `combine_adjacent`, under the side conditions of `says_sep_combine`.],
        landed)),
    panel([One world, four vats, every rule], c-vat, tag: live, ht: 842pt, sub: [`IdealVat.Demo.trace`: 18 stages, 23 kernel-checked guards. Total value 154 and Keygate's units are conserved end to end.],
      stack(spacing: 9pt,
        grid(columns: (16pt, 10pt, 1fr), column-gutter: 6pt, row-gutter: 12pt,
          ..stage(1, c-pz, "confluent", [mail joins CommonsMind's mailbox; its gas is deposited]),
          ..stage(2, c-pz, "turn ✗", [a bad message is refused: the world is the same world]),
          ..stage(3, c-pz, "suspend", [a wake-up asks PrivateInfer, pays 5, waits on hole 7 until era 3]),
          ..stage(4, c-pz, "confluent", [mail still lands on the suspended vat]),
          ..stage(5, c-hf, "turn", [PrivateInfer computes on its sealed leaf and replies]),
          ..stage(6, c-pz, "resume", [the reply fills the hole; CommonsMind runs again]),
          ..stage(7, c-pz, "burst", [a local transaction commits one write]),
          ..stage(8, c-kg, "burst ✗", [a burst that cannot apply aborts: `w → w`]),
          ..stage(9, c-kg, "turn ✗", [Keygate refuses a request that carries no slice]),
          ..stage(10, c-kg, "turn", [with a slice it signs, and keeps the slice]),
          ..stage(11, c-id, "turn", [the sub-vat sums the table it sees through its mount]),
          ..stage(12, c-hf, "post ×2", [PrivateInfer posts one true and one false bonded claim]),
          ..stage(13, c-bad, "slash", [the false one: payout returned, 1 to the finder, 9 to treasury]),
          ..stage(14, c-hf, "finalize", [the true one pays after its window]),
          ..stage(15, c-pz, "suspend", [CommonsMind asks again; this time the peer vanishes]),
          ..stage(16, c-pz, "timeout", [past the deadline anyone unlocks it]),
          ..stage(17, c-pz, "turn", [the fallback message runs as an ordinary turn]),
          ..stage(18, c-kg, "bounce", [undelivered mail returns to its origin])),
        note(size: 13pt)[*What the demo is not.* The four vats are ordinary vats by construction here. Only CommonsMind's `postMail` is tied to an existing model by theorem; PrivateInfer, Keygate and the sub-vat are not yet linked to their Rust implementations.])),
    stack(spacing: 10pt,
      vatp("PrivateInfer", 1, c-hf, [`sealed (fheGraded owner 3)` · hosts `[11]`], ht: 440pt,
        [Weights and prompts are `sealed` leaves; a turn writes only `writeSealed`. It is paid by envelope value and speaks through `step_optimistic_post`: a claim with `bond ≥ valueAtRisk` and a deadline. A block its substrate cannot carry on the server is a `suspend` / `resume` cut to the owner (`streamReinsPire_cuts`, `singleServerFhe_cuts`, `threeParty_cuts`).],
        extra: box(width: 100%, fill: tint(c-hf, a: 94%), radius: 4pt, inset: 8pt, kv(kw: 150pt, size: 13pt, gap: 3pt,
          key("StreamReinsPIRe"), [runs anything; one cut per nonlinear block],
          key("single-server FHE"), [never cuts; degree ≤ 2 within its level budget],
          key("3PC committee"), [runs anything with no cut; readable at `t` corruptions])),
        [This is the dreggference serving path: a sovereign human, an untrusted GPU worker, and a bonded receipt (pages 5–9). StreamReinsPIRe serves today; C₁₂₇ single-server FHE and malicious 3PC are restored and elevated, with no node caller yet. The ideal `fheGraded` grade is static: a dynamic noise ledger (`NoiseGrade` wired into a step) is an open model obligation.],
        live),
      vatp("Keygate", 2, c-kg, [`sealed (mpcThreshold 2 [a, b, c])` · hosts `[12]`], ht: 392pt,
        [The key never leaves a `sealed (mpcThreshold t cohort)` leaf. The behaviour signs only requests that carry a budget slice, and the slice is linear: it is kept, not copied. An adversary holding `t` of the cohort reads the leaf (`tooth_threshold_cohort_reads_at_t`); below `t` it sees one `ShamirIndependence` hop.],
        extra: box(width: 100%, fill: tint(c-kg, a: 94%), radius: 4pt, inset: 8pt, text(size: 13pt)[In the demo: the request carrying slice `⟨kg, 0, 10, 50⟩` is answered and the slice stays with Keygate; the same request without a slice is refused and the world is unchanged; the refused mail later bounces to its sender.]),
        [`keygate/`: daemon, CLI, and a broker with admission, tickets, macaroons, an audit journal and a Solana signing policy, spoken to over a Unix socket (`keygate-broker/src/unix.rs`). The same shape now guards the worker: `signer-daemon` holds the operator, ML-DSA-44 and Ed448 keys behind a `0600` Unix socket with peer-uid checks, signs only semantic statements, and keeps the anti-equivocation journal where the key is (#landed).],
        live)))
  #footer("panzk/lean/PanZk/Bushel/IdealVatWorld.lean sections 13-15; CommonsMindModel.lean; veil/CommonsMind.lean and veil/CommonsMind/*.lean (five suites); panzk-zkvm commons_mind.rs, bushel_host.rs; keygate/crates/*; RefinementContract.lean section 5.")
]
