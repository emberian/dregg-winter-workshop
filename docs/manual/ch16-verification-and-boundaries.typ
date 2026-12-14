#import "_style.typ": *
#import "_diagrams.typ": *

// Inline code inside vector figures uses a small mono face instead of the body-size raw box.
#let fig-raw16(body) = {
  show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 6.2pt, it.text)
  body
}

= Formal verification and trust boundaries <ch-verification>

Dijkstra drew a line that every verified system has to draw again: on one side, the properties a proof establishes about a mathematical model; on the other, the unproved assumptions that the model describes the running system and that the world behaves as the model assumes (`[Dij76]`). A manual that blurs the line overstates what was proved. A manual that never draws it leaves the reader unable to tell a theorem from a test.

This closing chapter draws the line for all fifteen chapters. It explains what the word *mechanized* means in this manual and which mechanisms enforce that meaning. It describes the eight Lean 4 verification roots in the workshop, records a chapter-by-chapter ledger of the claims each chapter rests on together with the boundary each claim stops at, and gathers the outer trust boundaries into one place. The bibliography for the main text and Appendices A–D follows.

== What a mechanized claim means

The naive meaning of "verified" is "the proof assistant accepted the file". That meaning fails in at least six concrete ways, and each failure has been seen in practice. A file can contain `sorry`, a placeholder the kernel accepts as a proof of anything. It can declare a custom `axiom`, which proves whatever it asserts. It can close goals with `native_decide`, which trusts the compiled evaluator instead of the kernel. It can state a theorem that is true but empty, such as an implication from a false premise or a conclusion `P` derived from the hypothesis `P`. Its definitions can drift from the code they claim to describe, so that the proof concerns a mirror rather than the system. And a later edit can weaken a theorem statement while the build stays green. The workshop closes each gap with a separate mechanism, and the rest of this section takes them in turn.

=== Axioms: a subset check rather than an exact pin

The six roots on the shared toolchain assert their axioms with `#assert_std_axioms`, defined in `Dsig/Tactics/StdAxioms.lean`, either at the end of each proof file or in one central audit file per root. For each listed constant, the command collects the axioms its proof depends on and fails the build unless they form a subset of Lean's three standard axioms: propositional extensionality (`propext`), the axiom of choice (`Classical.choice`), and quotient soundness (`Quot.sound`). It explicitly rejects `sorryAx`, every declared `axiom`, and the auxiliary axioms that `native_decide` and `bv_decide` introduce. Two self-tests in the same file confirm that a probe theorem proved with a custom axiom, and another proved with `native_decide`, are both refused.

The check is a subset test, and the reason is mundane. Lean `v4.37` moved well-founded recursion and the `omega` decision procedure onto `Classical.choice`, so a theorem whose printed axiom list was `[propext, Quot.sound]` on one toolchain prints all three on the next without any change to the proof. Pinning exact sets would turn every toolchain bump into a flood of false alarms, and a gate that cries wolf gets switched off. The `qsag/lean` root goes the other way and is stricter: its `audit-axioms` executable walks the transitive closure of every public and private declaration and allows only `propext` and `Quot.sound`, with no `Classical.choice` at all.

In-file assertions cover only the constants someone remembered to list. A repository-wide gate, `scripts/check_lean_spec_lock.py --axioms`, closes that gap by running `AxiomGate.lean` over the built `.olean` files. It reads the exported axiom extension for every theorem each root owns, listed or not, and applies the same three-axiom allowlist. Two modules in this manual, `CommonsMindModel.lean` and `GaloisRingRlweFba.lean`, carry no in-file assertions and rely on the gate alone.

#example-box("What the axiom check sees")[
  Take `kkt_contact_certificate_conserves_momentum_and_nonpenetration` from Chapter 15. Its proof uses `omega` and well-founded sums, so `#print axioms` reports `[propext, Classical.choice, Quot.sound]`. That is a subset of the allowlist, and the build continues.

  Now suppose someone shortened the proof of the integer Cauchy–Schwarz lemma it depends on by closing a concrete inequality with `native_decide`. The lemma would now depend on an auxiliary axiom named `_native.native_decide.ax_…`, which asserts that the compiled evaluator's answer is true. The dependency propagates through every theorem that uses the lemma, and `#assert_std_axioms` fails on the KKT theorem with that axiom named in the error. The same happens with a forgotten `sorry`, which shows up as `sorryAx`. The proof cannot be committed in that state without the gate saying so.
]

=== Anti-cheat scanning and locked specifications

The axiom check runs only on built trees. A cheaper scan runs on source: `check_lean_spec_lock.py` strips comments and string literals and rejects the tokens `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` and `@[extern]` across seven roots. Four baseline exceptions are recorded by hand, and the `--tighten` flag can only lower them. The largest deserves a sentence: `qsag/lean/QsagChallenge.lean` holds 132 `sorry` placeholders because it is a generated comparator file that states the challenge theorems for an external checker to compare against the proved versions. It contains statements only, and no proof in the workshop imports it.

Weakened statements are caught by locking them. The same script stores SHA-256 digests of 42 specification files, among them the onion combiner game, the Cauchy ramp floors, the court non-framing reduction and the binary polynomial-commitment security files. Editing a locked specification fails the gate until someone deliberately re-locks it, which turns "the statement changed" from an invisible event into a reviewed one. A list of 23 protected constructions is checked for existence, so that research constructions without current callers are not deleted as dead code.

=== Definitional and substantive claims

Some theorems are true by construction. `meta_is_instance_of_itself` in Chapter 3 holds because of how identifiers are assigned, and it would be misleading to count it beside a soundness theorem. The ledger below marks such identities `[Mech-Def]` and marks substantive inductive, algebraic and cryptographic theorems `[Mech]`. The tags are an editorial convention of this manual. No script checks them, and a reader who disagrees with a tag can check the statement directly.

Vacuity is attacked from two directions. In `dsig-v2/lean`, the `#audit_iacr_theorem` command flags any audited theorem whose conclusion is `True`, whose premises include `False`, or whose conclusion is one of its own hypotheses. Across all roots, every major invariant is paired with a refuter: a concrete counterexample, proved in Lean, showing that removing one guard from the protocol admits a specific exploit. A refuter does more than illustrate. If the invariant were vacuous, dropping the guard would change nothing, and the refuter could not be proved.

#counterexample-box(
  "Without the notary, a fabricated record is accepted",
  [The provenance model of the post-quantum TLS notary in Chapter 11 proves that a discharged record came from the pinned server through the notary committee. Its paired refuter takes the same acceptance check with the notary clause removed and exhibits a record that no server sent, accepted in a world where no signature is forged, no hash collides, no proof is forged and no authenticated encryption is broken. None of the excuses the soundness theorem allows is available, so the notary clause carries the guarantee.],
  src: "PanZk/Bushel/ZkTlsProvenance.lean (discharge_sound, discharge_provenance, threshold_discharge_provenance)",
)

=== Collisions as values rather than axioms

Binding theorems about hash commitments face a counting problem: a hash from 512 bits to 256 bits cannot be injective, so an axiom asserting injectivity is false and would make the logic inconsistent. Following Rogaway's treatment of collision resistance without keys (`[Rog06]`), the workshop states binding as a constructive sum in `Type`. Given two openings of one commitment, a function returns either a proof that the openings agree or an explicit `CollisionAmong H`, a pair of distinct inputs with equal hash; lattice variants return a short Module-SIS vector instead. Two of these, `blindedPort_compose_or_collision` (Chapter 6) and `cuckoo_tree_binding_extracts_short_msis` (Chapter 9), are definitions whose result type carries the claim, and the ledger lists them as such. The security argument then becomes a reduction: an adversary that breaks binding hands you a collision.

=== Fast evaluators proved equal to their specifications

Mathematical definitions are written for proof, not speed. A binomial coefficient defined by Pascal's rule takes exponential time; a binary-tower multiplication defined by the tower recursion is slower than Karatsuba. When the same definitions must also run (inside a KAT, a `#guard`, or an emitter), the workshop writes a fast version and proves it equal to the specification, then tags the equation `@[csimp]` so that compiled code uses the fast version. Twelve such equations exist in `dsig-v2/lean`, among them `chooseNat_eq_chooseNatFast` in `TailExtraction.lean`, and one in `qsag/lean`, `towerMul_eq_karatsuba`. The kernel never sees the substitution; only compiled evaluation does, and the equation makes the substitution harmless.

=== One source for every artifact

The last gap, drift between proof and code, is the hardest, and the workshop's answer is a rule it calls Law \#1: relations are authored in Lean, and other languages consume bytes that Lean emits. @fig-verif-pipeline shows the path. A Lean module defines a circuit, a verifier book or a contract; theorems about that definition are checked by the kernel and the axiom gate; an emitter executable serializes the same definition into an artifact; and Rust, WebAssembly, Solana and EVM consumers load the artifact, usually pinned by a 48-byte digest.

#figure(
  fig-raw16({
    set text(size: 7.6pt)
    set par(justify: false, leading: 0.42em)
    diagram(
      spacing: (22pt, 20pt),
      node-stroke: 0.7pt + luma(60),
      edge-stroke: 0.8pt + rgb("#1f4e78"),
      node((0, 0), fill: rgb("#eaf0f6"), inset: 5pt, corner-radius: 4pt, width: 78pt)[
        *Lean definition*\
        #text(size: 6.6pt)[circuit, book, contract, descriptor]
      ],
      node((1, 0), fill: rgb("#f3faf4"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
        *Kernel-checked*\ *theorems*\
        #text(size: 6.6pt)[`#assert_std_axioms`, `AxiomGate`, refuters]
      ],
      node((2, 0), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
        *Emitter executable*\
        #text(size: 6.6pt)[`panzk-zkvm-emit`, `emit-dreggfi-evm`, `aikwua-emit`, `dsig-emit`]
      ],
      node((3, 0), fill: rgb("#f3eef9"), inset: 5pt, corner-radius: 4pt, width: 86pt)[
        *Artifact bytes*\
        #text(size: 6.6pt)[`.sembook`, `.slbc`,\ `.bin`, `.dsig.cbor`]
      ],
      edge((0, 0), (1, 0), "->"),
      edge((1, 0), (2, 0), "->"),
      edge((2, 0), (3, 0), "->"),
      node((3, 1), fill: rgb("#eef4fa"), inset: 5pt, corner-radius: 4pt, width: 86pt)[
        *Consumers*\
        #text(size: 6.6pt)[Rust, WASM, Solana, EVM (48 B digest pin)]
      ],
      edge((3, 0), (3, 1), "->"),
      node((1.5, 1), fill: luma(246), inset: 5pt, corner-radius: 4pt, width: 196pt)[
        *Side gates in* `check_lean_spec_lock.py`\
        #text(size: 6.6pt)[`--check` locked specs and anti-cheat scan · `--axioms` olean axiom gate · `--artifacts` kernel type check of each emitted constant · `--kats` compiled vectors]
      ],
      edge((1.5, 1), (1, 0), "->", stroke: (paint: luma(120), thickness: 0.7pt, dash: "dashed")),
      edge((1.5, 1), (3, 0), "->", stroke: (paint: luma(120), thickness: 0.7pt, dash: "dashed")),
    )
  }),
  kind: image,
  supplement: [Figure],
  caption: [Single-source emission (Law \#1). The definition the theorems talk about is the definition the emitter serializes; side gates lock specifications, check axioms on built trees, type-check each artifact constant against its semantic target, and run compiled known-answer tests.],
) <fig-verif-pipeline>

The emitters are concrete. `panzk-zkvm-emit` writes the `sem_vm` verifier books (`.sembook`, including the `.zolean` checker of Chapter 7) and permuted-conservation and salted-cell `.slbc` circuits. `emit-dreggfi-evm` writes the EVM runtime bytecode (`.bin`) of Chapter 5's portal and Chapter 8's vault; Foundry installs those exact bytes with `vm.etch`, no Solidity compiler is involved, and each `.bin` carries a refinement theorem against the `jaune` EVM semantics (`[Bae26]`). `emit-oblivious-name` writes Chapter 9's naming circuit. `aikwua-emit` writes Chapter 15's telemetry descriptor as canonical dCBOR and has a `--check` mode that compares the checked-in file byte for byte. `dsig-emit` writes the proof-system descriptors and their KATs. The artifact gate goes one step further for selected artifacts: it type-checks in the kernel that the emitted constant satisfies its semantic target, for example that the `.zolean` book's regions are sound with respect to the higher-order logic derivation relation of Chapter 7.

#pseudocode("Repository gate, as run after every merge")[
  check\_lean\_spec\_lock.py \-\-check\
  #h(1.2em);for each locked spec: sha256(file) == lock[file], else FAIL "spec changed"\
  #h(1.2em);for each root in {panzk, dsig, hfhss, dreggference, dragons-breath, qsag, veil}:\
  #h(2.4em);src := strip\_comments\_and\_strings(file)\
  #h(2.4em);count(sorry, admit, axiom, native\_decide, unsafe, implemented\_by, \@[extern])\
  #h(3.6em);<= baseline[file], else FAIL\
  #h(1.2em);for each protected construction: exists(decl), else FAIL\
  check\_lean\_spec\_lock.py \-\-axioms  #h(1.2em);\/\/ needs built .olean files\
  #h(1.2em);for each theorem t owned by root R:\
  #h(2.4em);axioms(t) ⊆ {propext, Classical.choice, Quot.sound}, else FAIL t\
  check\_lean\_spec\_lock.py \-\-artifacts  #h(1.2em);\/\/ kernel type check per artifact\
  check\_lean\_spec\_lock.py \-\-kats  #h(1.2em);\/\/ lake exe dsig-kats
]

== The eight verification roots

The workshop does not have one proof tree. It has eight, because they grew around different deliverables and because two of them need toolchains the others cannot share. None depends on Mathlib. Six build on Lean `v4.37.0-rc2` and import the shared `dsig-v2/lean` library as a path dependency; `qsag/lean` and the Veil project build on `v4.35.0` and stand alone. @fig-verif-roots shows the dependency structure and which gate covers which root.

#manual-table(
  (88pt, 58pt, 50pt, 1fr),
  [*Root*], [*Files / theorems*], [*Axiom check*], [*What it carries*],
  [`dsig-v2/lean`], [431 / ~12,300], [in-file + gate], [The proof-system foundation: binary fields and towers, sumcheck and PIOP cores, `BinPcs` and `ZKU1` soundness and hiding, `Ring71` lattice protocols (`SecGatedRelease`, `WitnessKemAndPolicyRabe`, `CuckooModuleBleRbe`, `PqPtlcUnboundedHops`, `GaloisRingRlweFba`, `TailExtraction`), `TensorZoda`, `CoAkita71`, `StreamingVoleAndKkt`, `CutTheHash`, the categorical port calculus (`Dsig.Category`) and the spine verifiers (`Dsig.Spine`).],
  [`panzk/lean`], [322 / ~8,000], [in-file + gate], [The kernel abstractions: `Lair`, `PrefixUmem`, `Meta` (protocol classes and the measure ratchet), `Soonvar`, `Pool5CellBridge`, `CommonsMindModel`, `ZkTlsProvenance`; `sem_vm` refinement (`SemBookWP`, `SemVmRefine`, `PancakeSemVmWeld`); the `.zolean` checker (`ZkLean`, 42 files); `Layerless` conservation and fork choice; nine `Authmesh` circuit emitters.],
  [`dreggference/lean`], [35 / ~810], [in-file + gate], [Applications and settlement: `ObliviousNaming`, `InterchainConservation`, `TabEscrow`, `ZivCanonicalMatmul`, `VaultInvariants`, `FlappyRunSlabEmit`, and the EVM layer (`DreggPortal`, `Zku1SemVmVerifier`, `PikkuFoldVerifier`, `VaultRefine`) refined against `jaune`.],
  [`qsag/lean`], [392 / ~18,600], [closure audit, no choice], [Post-quantum signature aggregation: `ZkHemV2JohnsonCert` and `ZkHemV2RateHalfCert` schedule certificates, `Qsag.Cred.TabAllowance`, and `SpirvPoseidon2FullEquiv` (GPU shader equivalence). Toolchain `v4.35.0`.],
  [`hfhss/lean`], [204 / ~3,800], [central audit file], [Homomorphic and secret-shared inference: `StreamReinsPire` and its IND-CPA game, `MaxFreeSoftmax`, `MaliciousTreeDoram`, and the `C127` single-server FHE chain (`C127SingleServerFhe`, `C127Rescale30`, `C127LeveledChain30`, `C127CoeffGemm`, `C127OutputSwitch`).],
  [`dragons-breath/lean`], [12 / ~300], [central audit file], [Droplet tensors and onion keys: `DropletSwarm`, `CauchyRampAndFloors`, `PositiveCryptanalysis`, `OnionHybridKemGame`, `TwistedPauli`.],
  [`aikwua/lean`], [9 / 83], [own `Axioms.lean`], [Telemetry state chain: `Envelope`, `EnvelopeDescriptor`, `AntiKleptoPq`, `SecurityTiers`, `StateChain`, `StateChainSound`.],
  [`veil/`], [7 / none], [SMT and finite checks], [The Public Operatorless Agent as a `verse-lab/veil` 2.0 specification (`[PGK+25]`): one coupled model and five sub-protocols. Toolchain `v4.35.0`, depends on `lean-smt` and `cvc5` (`[BBB+22]`).],
)

#figure(
  fig-raw16(cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#1f4e78")
    let green = rgb("#2f6b3c")
    let grey = luma(120)
    let box-at(c, w, h, title, sub, f, s) = {
      let (x, y) = c
      rect((x - w / 2, y - h / 2), (x + w / 2, y + h / 2), radius: 0.1, fill: f, stroke: s)
      content((x, y + 0.14), text(size: 7.4pt, weight: "bold")[#title])
      content((x, y - 0.2), text(size: 6.1pt, fill: luma(70))[#sub])
    }
    // gate region (v4.37 family)
    rect((0.1, 0.1), (11.0, 5.4), radius: 0.18, fill: rgb("#fafcfe"), stroke: (paint: blue, thickness: 0.6pt, dash: "dashed"))
    content((0.3, 5.15), anchor: "west", text(size: 6.8pt, fill: blue)[Lean `v4.37.0-rc2`, no Mathlib])
    box-at((5.55, 2.7), 2.7, 0.95, [`dsig-v2/lean`], [shared foundation], rgb("#eaf0f6"), 0.9pt + blue)
    let sat = (
      ((2.0, 4.4), [`panzk/lean`], [kernel, `sem_vm`, `.zolean`]),
      ((9.1, 4.4), [`dreggference/lean`], [apps, EVM]),
      ((2.0, 1.0), [`hfhss/lean`], [FHE, DORAM]),
      ((5.55, 0.75), [`dragons-breath`], [droplets, onion]),
      ((9.1, 1.0), [`aikwua/lean`], [telemetry]),
    )
    let arrows = (
      ((2.6, 3.95), (4.7, 3.175)),
      ((8.5, 3.95), (6.4, 3.175)),
      ((2.6, 1.45), (4.7, 2.225)),
      ((5.55, 1.2), (5.55, 2.225)),
      ((8.5, 1.45), (6.4, 2.225)),
    )
    for (p0, p1) in arrows {
      line(p0, p1, stroke: 0.7pt + blue, mark: (end: ">", fill: blue))
    }
    for (c, t, sb) in sat {
      box-at(c, 2.7, 0.9, t, sb, white, 0.7pt + luma(60))
    }
    // redraw center on top of arrows
    box-at((5.55, 2.7), 2.7, 0.95, [`dsig-v2/lean`], [shared foundation], rgb("#eaf0f6"), 0.9pt + blue)
    // jaune
    box-at((9.1, 2.7), 1.9, 0.75, [`jaune`], [EVM semantics], rgb("#fdf8f2"), 0.6pt + rgb("#7a4b1e"))
    line((9.1, 3.95), (9.1, 3.08), stroke: 0.7pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))
    // aikwua outside gate marker
    content((9.1, 0.32), text(size: 5.9pt, fill: rgb("#8a2424"))[outside repo-wide gate])
    // v4.35 family
    rect((11.5, 0.1), (15.7, 5.4), radius: 0.18, fill: rgb("#fbf8f3"), stroke: (paint: rgb("#7a4b1e"), thickness: 0.6pt, dash: "dashed"))
    content((11.7, 5.15), anchor: "west", text(size: 6.8pt, fill: rgb("#7a4b1e"))[Lean `v4.35.0`])
    box-at((13.6, 4.0), 3.8, 0.95, [`qsag/lean`], [`propext`, `Quot.sound` only], white, 0.7pt + luma(60))
    box-at((13.6, 2.1), 3.8, 0.95, [`veil/`], [`verse-lab/veil` 2.0], white, 0.7pt + luma(60))
    box-at((13.6, 0.75), 3.8, 0.75, [`lean-smt` + `cvc5`], [SMT back end], rgb("#f3eef9"), 0.6pt + rgb("#5b3f86"))
    line((13.6, 1.62), (13.6, 1.14), stroke: 0.7pt + rgb("#5b3f86"), mark: (end: ">", fill: rgb("#5b3f86")))
  })),
  kind: image,
  supplement: [Figure],
  caption: [The eight verification roots. Five roots import `dsig-v2/lean` by path on one toolchain; `dreggference` additionally refines its EVM artifacts against `jaune`. `qsag` and the Veil project build on `v4.35.0`. The repository axiom gate and anti-cheat scan cover every root except `aikwua`, which carries its own axiom file.],
) <fig-verif-roots>

#rationale("Why the agent is specified twice")[
  Chapter 15's Public Operatorless Agent appears in two roots: a universal Lean model with compile-time model checks in `panzk/lean`, and a Veil specification in `veil/`. Keeping both was deliberate. The Lean model proves properties for every parameter set; the Veil model has a richer adversary and discharges invariants for unbounded state through SMT. Written independently, the two disagreed about one policy, automatic fallback when the frontier endpoint falls silent, and the disagreement is recorded in Chapter 15 rather than resolved by deleting one model.
]

== Mechanization ledger, Chapters 1–15

The table below records, for each chapter, the primary Lean modules, the claims they mechanize, and the boundary at which the mechanized claim stops. Module paths are relative to the root named in the first row of each group. Identifiers are exact; a claim not listed here is not claimed to be mechanized.

#{
  set text(size: 8.0pt)
  show raw.where(block: false): it => {
    let s = it.text
      .replace("_", "_\u{200b}")
      .replace("/", "/\u{200b}")
      .replace(".", ".\u{200b}")
      .replace("::", "::\u{200b}")
      .replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
    text(font: "DejaVu Sans Mono", size: 6.9pt, fill: luma(28), hyphenate: false, s)
  }
  manual-table(
    (70pt, 116pt, 1fr, 120pt),
    [*Chapter / scope*], [*Primary Lean modules*], [*Mechanized claims*], [*Boundary of the claim*],

    [*Ch. 1–2*\ `Lair`, `Cell`, `BeltLatch`, `PrefixRadixUmem`],
    [`panzk`: `PanZk/Bushel/Lair.lean`, `PrefixUmem.lean`],
    [`[Mech]` `emit_preserves_historyUnique`, `slashBond_full_worker_loss`, `disjoint_iff_diverges`, `getAt_setAt_disjoint`, `blindFrame_root_invariant`, `unblinded_root_binding_or_collision`; refuters for forged exports and unauthorized cell freezes.],
    [Rust `lair.rs` and browser `Cipherclerk` WASM mirror the transitions and are tested, not refined; `WebAuthn prf` hardware and OS entropy are assumed.],

    [*Ch. 3*\ `Bushel`, `MetaBushel`, measure ratchet],
    [`panzk`: `PanZk/Bushel/Meta.lean` (incl. ratchet), `TabFloorInstance.lean`, `ProtocolClassElab.lean`],
    [`[Mech-Def]` `meta_is_instance_of_itself`. `[Mech]` `upgrade_never_bricks`, `dead_code_refines_every_floor`, `unilateral_floor_exit_survives_any_upgrade`, `spatial_floor_exit_layout_free`, `ratchet_chain_finite_bounded_by_initial_measure`, `ratchet_chain_length_le_initial_measure`, `ratchet_preserves_floor_and_exit`, `ratchet_without_drop_refused`, `ratchet_feature_loss_refused`.],
    [`FloorTheory` is abstract and instantiated per class; faithfulness of user classes to their circuits rests on `protocol_class` elaboration and `SemBookWP`.],

    [*Ch. 4*\ `Soonvar<T>`, reactivity],
    [`panzk`: `PanZk/Bushel/Soonvar.lean`],
    [`[Mech]` `soonPortHeader_binding_or_collision`, `join_assoc`, `triggersLowerGuard_sound`, `resolve_prevents_second_resolve`, `evictExpiredAndCascade_preserves_settledIds`, `fireOnEvent_stays_active_and_blocks_replay`; four attack refuters.],
    [Binding reduces to an explicit `CollisionAmong H`; Rust `soonvar.rs` mirrors the `SoonTable` state machine under test.],

    [*Ch. 5*\ Anchors, migration, `Anchorcall`, `Powercall`],
    [`panzk`: `PanZk/Layerless/`, `PanZk/Bushel/Meta.lean`; `dsig`: `Dsig/Spine/StatelessGapAndClockWheel.lean`; `dreggference`: `Evm/DreggPortal.lean`, `Evm/VaultRefine.lean`],
    [`[Mech]` `no_dual_spend_window_across_anchors`, `one_phase_migration_double_spends` (refuter), `stateless_delta_ring_fastforward_sound`, `positive_lease_non_amplification_and_wheel_eviction_sound`, `lax_split_inflates_supply` (refuter), `dpwtSpineStep_weight_sound_or_collision`, `dreggPortal_refine`, `dreggPortal_refine_entered`.],
    [`DreggPortal.lean` defines the contract and holds no theorems itself; its refinement lives in `VaultRefine.lean`. Source-anchor finality is assumed by migration; Solana `SBPFv3` programs are checked by LiteSVM tests.],

    [*Ch. 6*\ `sem_vm`, `ZKU1`, cospans, EVM sub-verifiers],
    [`panzk`: `PanZk/Zkvm/SemBookWP.lean`, `SemVmRefine.lean`, `PancakeSemVmWeld.lean`; `dsig`: `Dsig/Crypto/UniformZkWholeProofHvzk.lean`, `Dsig/Category/`, `Dsig/Spine/UniformZkVerifySound.lean`; `dreggference`: `Evm/Zku1SemVmVerifier.lean`],
    [`[Mech]` `prove_sembook_sound`, `certifiedTable_of_tree_freeze`, `compile_refines`, `book_sound_ports`, `pancake_semvm_bus_weld_sound`, `uniform_whole_proof_prhl_zero_dist`, `shipped_uniform_plans_pad_null_ge_five`, `uniformZkVerify_sound_extracts_sat`, `openPiop_kirchhoff_sound`, `independent_pads_preserve_zk_budget`, `zku1Prog_refines`. Constructive definition: `blindedPort_compose_or_collision`. Refuters: uncertified depth overflow; `pad_null < 5` leaks claim coupling.],
    [HVZK is proved for the interactive protocol with ideal commitments; Fiat–Shamir and salted Merkle hiding sit outside. `Zku1SemVmVerifier.bin` covers sub-verifiers only, and the module is outside the axiom gate's import root (it carries its own assertion).],

    [*Ch. 7*\ `.zolean`, `Swar128` inductives, reflective tactics],
    [`panzk`: `PanZk/ZkLean/` (`SemVmBook.lean`, `ZkLeanKernelRefine.lean`, `ReflectiveTacticLratU64.lean`, and 39 more)],
    [`[Mech]` `rankedTable_sound`, `modusPonens_busLink48_sound_on`, `zkHolSemVm_exports_sound`, `zlCheckEqStructSrc_refines_kernel`, `zlCheckEtaLam_refines_defEq`, `zlRootSrc_refines_closed_hasType`, `lratRupBook_u64_roundtrip_forall_sound` (all 64-bit inputs, 258 variables, 643 clauses, no `native_decide`); refuter: `sorryAx` is refused by the book.],
    [The `lean4export` parser and `ProofCompiler` are untrusted witness generators; soundness rests on the book pinned by its 48 B digest and on the artifact gate's `zkHolSemBook_regions_sound`.],

    [*Ch. 8*\ `DRGPOOL5`, flash `CoReceipt`, dark CoW, tabs],
    [`panzk`: `PanZk/Bushel/Pool5CellBridge.lean`, `PanZk/Authmesh/Pool5SpendSlabEmit.lean`; `dsig`: `Dsig/Crypto/GaloisRingRlweFba.lean`; `dreggference`: `TabEscrow.lean`, `VaultInvariants.lean`, `Evm/VaultRefine.lean`],
    [`[Mech]` `preimageBytes_eq_135`, `pool5_cell_port_delta_conservation`, `pool5_cell_port_seq_zero_inflation`, `pool5SpendCircuit_sound`, `gr128_all_31_points_pairwise_diffs_invertible`, `farkas_cert_global_gap_sound`, `per_order_complementary_slackness_prevents_surplus_theft`, `never_overpays`, `refund_conservation`, `slash_split_conserves_bond`, `reputation_weight_capped_by_sqrt`, `dreggFiVault_refine_entered`; refuters: duplicate nullifier unsatisfiable, uncapped zero-fee reward admits wash trading.],
    [`GaloisRingRlweFba.lean` relies on the olean axiom gate (no in-file list). Solana flash and PayWord programs are covered by LiteSVM and Rust parity suites.],

    [*Ch. 9*\ `ObliviousNaming`, `EpochPIR`, `DRGDISC2`/`RABE1`/`WIBE1`/`BLE1`],
    [`dreggference`: `ObliviousNaming.lean`; `dsig`: `SecGatedRelease.lean`, `WitnessKemAndPolicyRabe.lean`, `CuckooModuleBleRbe.lean`],
    [`[Mech]` `zero_reveal_name_syntax_and_gap_uniqueness_sound`, `obliviousNameCircuit_sound`, `pir_query_zero_leak_pRHL`, `directory_zone_non_enumerable_pRHL`, `sec_unauthorised_coalition_cannot_certify`, `identifiable_abort_blames_only_deviating_seat`, `rabe1_wire_bytes_exact_and_le_4096`, `honest_seat_never_slashed`, `ble_arity_cost_minimized_at_ternary`, `ble_level_hop_reduces_to_mlwe_and_smudge`. Constructive definition: `cuckoo_tree_binding_extracts_short_msis`.],
    [Core-SVP estimates are computed in Rust (`lwe_estimator.rs`); Module-LWE and Module-SIS hardness are assumed; relational reductions run in ideal MLWE hybrids.],

    [*Ch. 10*\ `Ring71` PTLCs, interchain conservation],
    [`dsig`: `PqPtlcUnboundedHops.lean`, `RlweIpfeAndPqAdaptor.lean`; `dreggference`: `InterchainConservation.lean`],
    [`[Mech]` `ptlc_unbounded_hop_norm_const`, `ptlc_atomic_extract_or_msis`, `ptlc_verified_hop_link_atomic_extract_or_msis`, `ptlc_post_settlement_prhl_zero_loss_256`, `rlwe_ipfe_eval_correct`, `rlwe_ipfe_ind_cpa_prhl_reduction`, `pq_adaptor_adapt_completeness`, `shipped_ipfe_profiles_noise_valid`, `multichain_value_conserved`, `async_2phase_refund_challenge_blocks_inflight_race`; refuter: target fill and origin refund cannot both occur.],
    [Three-phase persistence in `pq_ptlc.rs` and cross-chain timeouts are tested end to end; chain finality is assumed.],

    [*Ch. 11*\ Onion routing, `pqtlsn`, identities, `keygate`],
    [`dragons-breath`: `OnionHybridKemGame.lean`; `panzk`: `PanZk/Bushel/ZkTlsProvenance.lean`],
    [`[Mech]` `hybrid_kem_ind_cca_of_mlkem`, `hybrid_kem_ind_cca_of_decaf448`, `drgblnd1_link_decorrelation`; refuters: an unframed combiner is CCA-malleable, a stateless hello replays the session key. `discharge_sound`, `discharge_provenance`, `threshold_discharge_provenance`; refuter: without the notary a fabricated record is accepted.],
    [`dregg-onion` and `panzk-zktls` (distributed handshake, threshold notary) are Rust, tested against the formal models; `keygate` is specified in prose; ML-KEM, Decaf448 and TLS 1.3 (`[RFC8446]`) security assumed.],

    [*Ch. 12*\ Signature aggregation, custody, credentials],
    [`qsag`: `Qsag/Protocol/Aggregation/ZkHemV2JohnsonCert.lean`, `ZkHemV2RateHalfCert.lean`, `Qsag/Cred/TabAllowance.lean`, `Qsag/Machine/SpirvPoseidon2FullEquiv.lean`; `dsig`: `Dsig/Crypto/CutTheHash.lean`; `panzk`: `Authmesh/UniformBlindVcSlabEmit.lean`],
    [`[Mech]` `zkHemV2_deployed_johnson400_succinct_qrom_soundness_128`, `inhabited_deployedJohnsonScheduleCert_all13`, `zkHemV2_rateHalf_all13_budget_lt_128`, `tab_trace_preserves_invariant`, `disjoint_budget_intervals_prevent_cross_payee_overcommit`, `spirv_poseidon2_perm12_entry_kat_and_equiv`, `spirv_fp_mul_refines_goldilocks`, `cutTheHash_abort_zero_secret_leakage`, `beltLatch_disjoint_leases_under_byzantine_minority`, `uniformBlindVcCircuit_sound`; refuters: a 256-bit digest violates the QROM budget, caveat escalation is unsatisfiable.],
    [`qsag` allows only `propext` and `Quot.sound`. `QsagChallenge.lean` holds 132 `sorry` statements for an external comparator and is imported by no proof. Hash functions are modeled as random oracles.],

    [*Ch. 13*\ Verifiable inference, ZODA],
    [`dsig`: `TensorZoda.lean`, `Dsig/Category/HypergraphOptic.lean`; `dreggference`: `ZivCanonicalMatmul.lean`; `hfhss`: `StreamReinsPire.lean`, `StreamReinsPireGame.lean`],
    [`[Mech]` `unique_decodability_ball`, `zoda_tensor_check_equals_mle_eval`, `zoda_das_128_rate4_bound`, `zoda_qrom128_rbr_rate4_bound`, `split_prefix_fold_equals_unified`, `mulLayer_sumcheck_soundness`, `hadamard_selfAdjoint`, `bf16_rn_unique`, `ziv_cross_hardware_bit_deterministic`, `direct_sound`, `verdict_secret_independent`, `stream_reins_pire_ind_cpa_two_hop`.],
    [Quantized sumcheck modes (four-Russians, `MXFP4`) are tested, not mechanized; MoE routing and VRF sampling rest on Rust tests and the cited lookup arguments.],

    [*Ch. 14*\ Confidential inference, distributed tensors],
    [`hfhss`: `C127SingleServerFhe.lean`, `C127Rescale30.lean`, `RnsTruncation.lean`, `C127LeveledChain30.lean`, `C127OutputSwitch.lean`, `MaxFreeSoftmax.lean`, `MaliciousTreeDoram.lean`; `dsig`: `CoAkita71.lean`; `dragons-breath`: `DropletSwarm.lean`, `CauchyRampAndFloors.lean`, `PositiveCryptanalysis.lean`, `TwistedPauli.lean`],
    [`[Mech]` `joint_vector_indcpad_flooding_bound`, `ckks_rescale_round_err_bound`, `leveled_chain_rescale_invariant`, `switch_decrypts`, `score_in_table`, `maliciousTree_sublinear_and_1tib_bounds`, `stage1_preopen_selective_failure_immunity_and_forgery_bound`, `no_mod_p61_wrap_of_bounded_shares`, `smudging_drowning_prhl_triple`, `t_collusion_privacy`, `droplet_reconstruction_exact`, `cauchy_ramp_disjoint_t_privacy`, `postcommit_freivalds_k_probe_exact_cheat_rate`, `dual_distance_fools_low_degree`, `matrix_triple_reconstruction`; refuters: broadcasting every droplet breaks ramp privacy, a value-dependent abort leaks a secret bit.],
    [`hfhss` has no single run-level malicious UC theorem (`[Can01]`); lattice hardness and FHE noise estimates are assumed beyond the proved per-step bounds.],

    [*Ch. 15*\ Real-time worlds, telemetry, Public Operatorless Agent],
    [`dsig`: `StreamingVoleAndKkt.lean`; `dreggference`: `FlappyRunSlabEmit.lean`; `aikwua`: `AntiKleptoPq.lean`, `StateChain.lean`, `StateChainSound.lean`, `Envelope.lean`; `panzk`: `PanZk/Bushel/CommonsMindModel.lean`; `veil/`: `CommonsMind.lean` and five sub-protocols],
    [`[Mech]` `sliding_bitmap_at_most_once_sound`, `causal_vole_quicksilver_tick_sound`, `causal_vole_tick_mask_hiding`, `pipeline_state_machine_checkpoint_verified_only`, `kkt_contact_certificate_conserves_momentum_and_nonpenetration`, `kkt_bitvec_sep_normal_13bit_refines_int`, `flappyRunCircuit_sound`, `subliminal_channel_capacity_zero`, `staticPk_keccak_reduction`, `envDfa_accepts_iff`, `stateChainDescriptor_sound`, `stateChain_multi_epoch_sound`, `cmInv_reachable`, `openWeights_unique_next_thought`, `mail_pump_never_drains_treasury`, `frontier_abandon_always_forfeits_bond`, `floor_reserve_spatial_exit_preserved`; compile-time BFS and three mutation `#guard`s; Veil `#check_invariants` over five sub-protocols.],
    [VOLE hiding assumes fresh uniform masks, not LPN expansion; `#guard` checks trust Lean's evaluator; Veil invariants trust SMT; `aikwua` composed HVZK is open upstream and `aikwua` sits outside the repository gate; no build target regenerates `flappy_run_v1.slbc` from `flappyRunSlbcBytes`.],
  )
}

== Outer trust boundaries

Everything outside the kernel-checked core is assumed, tested, or checked by a weaker engine. @fig-verif-trust arranges these layers by the strength of the evidence behind them. The subsections that follow say what sits in each layer, so that an auditor deploying the system knows what to monitor.

#figure(
  fig-raw16(cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let layers = (
      ((0.2, 0.0), (15.4, 6.5), rgb("#fbf3ea"), rgb("#7a4b1e"), rgb("#5c3612"), 6.2, [Assumed: lattice and hash hardness, QROM bounds, chain finality, hardware entropy]),
      ((0.9, 0.65), (14.7, 5.9), rgb("#f6f1fa"), rgb("#5b3f86"), rgb("#5b3f86"), 5.6, [Tested against the models: Rust runtime, WASM, Solana programs, `dregg-onion`, `panzk-zktls`]),
      ((1.6, 1.2), (14.0, 5.3), rgb("#eef4fa"), rgb("#1f4e78"), rgb("#163857"), 5.0, [Engine-checked: `#guard` checks and KATs (Lean evaluator), Veil (SMT)]),
      ((2.3, 1.75), (13.3, 4.7), rgb("#eaf5ec"), rgb("#2f6b3c"), rgb("#1e4d28"), 4.4, [Kernel-checked]),
    )
    for (a, b, f, s, tc, ly, lbl) in layers {
      rect(a, b, radius: 0.25, fill: f, stroke: 0.8pt + s)
      content((7.8, ly), text(size: 7pt, weight: "bold", fill: tc)[#lbl])
    }
    content((7.8, 3.2), box(width: 9.5cm, align(center, {
      set par(justify: false, leading: 0.42em)
      text(size: 6.8pt)[theorems whose axioms lie in {`propext`, `Classical.choice`, `Quot.sound`}; EVM bytecode refined against `jaune`; emitted artifact constants type-checked against their semantic targets; `@[csimp]` equations]
    })))
    content((7.8, 0.3), text(size: 6.4pt, fill: luma(60))[Between the kernel and the assumed layer: Fiat–Shamir compilation and salted Merkle hiding of `ZKU1`; LPN expansion behind the VOLE masks])
  })),
  kind: image,
  supplement: [Figure],
  caption: [Layers of evidence. Kernel-checked theorems carry only the standard axioms. Around them sit results checked by other engines (Lean's compiled evaluator for `#guard` and known-answer tests, SMT solvers for Veil), then implementations checked by tests against the formal models, then the cryptographic, physical and economic assumptions that no artifact in this repository can discharge.],
) <fig-verif-trust>

=== Cryptographic hardness and proximity bounds

Post-quantum soundness rests on Module-LWE and Module-SIS over `Ring71` (#link(<app-lattices-pq>)[Appendix C]), on FIPS 203 `ML-KEM` and FIPS 204 `ML-DSA`, on `TurboSHAKE128/256` and width-16 `Poseidon2` behaving as random oracles, and on Reed–Solomon proximity bounds (#link(<appB-rs-whir>)[Appendix B.2]). The proximity bounds deserve the most care, because the conjectured bounds near list-decoding capacity have published counterexamples (`[CS25]`, `[KKH26]`). The workshop uses bounds proved in the literature, the affine-combiner theorem of `[CWYZ26]` up to the Johnson radius and the beyond-Johnson decoding results of `[DKT26]`, and carries them as named hypotheses with the QROM transform of `[CDHZ25]`. Where a parameter set depends on a bound, the dependence is a hypothesis of the theorem, visible in its statement.

=== Interactive proofs and their Fiat–Shamir compilation

`ZKU1` honest-verifier zero knowledge (`uniform_whole_proof_prhl_zero_dist`) is proved for the interactive protocol with ideal commitments. The non-interactive proof additionally relies on salted Merkle openings for hiding and on the Fiat–Shamir transform for soundness, both outside the mechanized statement. The causal VOLE stream of Chapter 15 has the analogous gap: its hiding theorem assumes uniform one-time masks, while the implementation derives them from LPN expansion of short seeds, a computational step the theorem does not model.

=== Checks run by engines other than the kernel

Three kinds of check in this manual are not kernel proofs. `#guard` commands, including the breadth-first model checks and mutation tests of the Public Operatorless Agent, evaluate a Boolean with Lean's compiled evaluator, so they trust the compiler and the `@[csimp]` substitutions (which are themselves proved). Known-answer tests run by `lake exe dsig-kats` are evaluated the same way. Veil's `#check_invariants` hands its verification conditions to `lean-smt` and `cvc5`, and its `#model_check` explores finite instances only. These checks are strong evidence, of a different kind from a theorem, and the ledger names them separately.

=== Host lowering

The Cancun EVM artifacts are the deepest lowering in the workshop. Six contracts are emitted from Lean as runtime bytecode (`DreggPortal`, `DreggFiVault`, `DreggFiSpineBridge`, `KeccakReceiptVerifier`, `PikkuFoldVerifier` and `Zku1SemVmVerifier`), and each is refined against the `jaune` EVM semantics inside Lean: the first five through `dreggFiArtifacts_refine`, the sixth through its own `zku1Prog_refines`. Everything else crosses into another language through a tested seam. The Rust `Lair` runtime, `dregg-onion`, `panzk-zktls` and the Solana `SBPFv3` programs consume Lean-emitted artifacts or mirror Lean state machines, and are checked by parity suites, end-to-end tests and LiteSVM rather than by machine-code refinement. `Zku1SemVmVerifier.bin` verifies modular `ZKU1` sub-steps on chain and omits a single-block `verifyReceipt`; single-transaction Ethereum settlement routes through `PikkuFoldVerifier.bin` at `12.77M–15.34M` gas.

=== Links that are not yet wired

Single-source emission is a discipline, and a few links in it are still manual. `FlappyRunSlabEmit.lean` defines `flappyRunSlbcBytes`, but no executable writes those bytes and no gate compares them with the checked-in `flappy_run_v1.slbc` that the game and the devnet daemon load. Several `Authmesh` circuit emitters are library functions without an executable target. `Zku1SemVmVerifier.lean` is imported only by the EVM emitter, so the olean axiom gate does not reach it, although it carries its own in-file assertion. Each of these is a place where the proved object and the deployed bytes could diverge without a red build.

=== Gate coverage

The anti-cheat scan and the olean axiom gate cover seven roots. `aikwua/lean` is not among them: it runs its own `Axioms.lean` with eleven assertions over its main theorems, and its source is not scanned for forbidden tokens by the repository gate. The two `v4.35.0` roots differ in a second way: `qsag/lean` audits the closure of every declaration against a stricter allowlist, while `veil/` contains no Lean theorems at all, only Veil checks.

=== Open upstream obligations

Some theorems that the deployed system would need are stated in the repositories as open. In `aikwua`, a composed honest-verifier zero-knowledge theorem for the hiding prover and a byte-level refinement from the Rust verifier to the descriptor's satisfaction predicate remain open in `dsig-v2`, and an in-circuit ML-DSA-65 signature check over the enrolled key leaf is a separate composition. In `hfhss`, there is no single run-level malicious UC theorem; the security of a full inference run is assembled from per-component results. In `qsag`, the challenge statements in `QsagChallenge.lean` are the specification an external comparator checks the proofs against.

== Bibliography

#{
  set text(size: 8.6pt)
  set par(justify: false, leading: 0.44em, spacing: 4.2pt, hanging-indent: 1.8em)
  let refs = (
    [[ACFY25] G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, "WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification", EUROCRYPT 2025 (IACR ePrint 2024/1586).],
    [[ADPS16] E. Alkim, L. Ducas, T. Pöppelmann, P. Schwabe, "Post-quantum Key Exchange—A New Hope", USENIX Security 2016.],
    [[AE18] J.-P. Aumasson, G. Endignoux, "Improving Stateless Hash-Based Signatures", CT-RSA 2018.],
    [[AES+26] M. Arzaki, M. F. Esgin, M.-J. O. Saarinen, A. Sakzad, R. Steinfeld, "LaTSEC: Lattice-Based Threshold Signatures with Native Non-Interactive Identifiable Abort and Compact Per-Party Storage", arXiv:2611.30063, 2026.],
    [[AHU19] A. Ambainis, M. Hamburg, D. Unruh, "Quantum Security Proofs Using Semi-classical Oracles", CRYPTO 2019.],
    [[Bae26] S. Baek, "Verifying Deployed Bytecode Against Executable EVM Semantics, with Exact Gas and No Added Axioms", arXiv:2610.19764, 2026.],
    [[BBB+22] H. Barbosa, C. Barrett, M. Brain, G. Kremer, H. Lachnitt, M. Mann, A. Mohamed, M. Mohamed, A. Niemetz, A. Nötzli, A. Ozdemir, M. Preiner, A. Reynolds, Y. Sheng, C. Tinelli, Y. Zohar, "cvc5: A Versatile and Industrial-Strength SMT Solver", TACAS 2022.],
    [[BBBV97] C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, "Strengths and Weaknesses of Quantum Computing", SIAM J. Comput. 26(5), 1997.],
    [[BBL+26] B. Biasioli, M. Bolboceanu, V. Lyubashevsky, A. Merino-Gallardo, M. Osadnik, G. Seiler, P. Steuer, "A Toolkit for Succinct Lattice-Based Zero Knowledge Proofs", IACR ePrint 2026/1289, 2026.],
    [[BCG+19] E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, "Efficient Pseudorandom Correlation Generators: Silent OT Extension and More", CRYPTO 2019.],
    [[BCIKS20] E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, "Proximity Gaps for Reed–Solomon Codes", FOCS 2020 (J. ACM 2023).],
    [[BCS16] E. Ben-Sasson, A. Chiesa, N. Spooner, "Interactive Oracle Proofs", TCC 2016.],
    [[BDH11] J. Buchmann, E. Dahmen, A. Hülsing, "XMSS – A Practical Forward Secure Signature Scheme Based on Minimal Security Assumptions", PQCrypto 2011.],
    [[BGIN19] E. Boyle, N. Gilboa, Y. Ishai, A. Nof, "Practical Fully Secure Three-Party Computation via Sublinear Distributed Zero-Knowledge Proofs", ACM CCS 2019.],
    [[BHKN+19] D. J. Bernstein, A. Hülsing, S. Kölbl, R. Niederhagen, J. Rijneveld, P. Schwabe, "The SPHINCS+ Signature Framework", ACM CCS 2019.],
    [[BLS01] D. Boneh, B. Lynn, H. Shacham, "Short Signatures from the Weil Pairing", ASIACRYPT 2001.],
    [[BM69] E. R. Berlekamp, _Algebraic Coding Theory_, McGraw-Hill, 1968; J. L. Massey, "Shift-Register Synthesis and BCH Decoding", IEEE Trans. Inf. Theory 15(1), pp. 122–127, 1969.],
    [[BS23] W. Beullens, G. Seiler, "LaBRADOR: Compact Proofs for R1CS from Module-SIS", CRYPTO 2023.],
    [[Can01] R. Canetti, "Universally Composable Security: A New Paradigm for Cryptographic Protocols", FOCS 2001.],
    [[CCXY18] I. Cascudo, R. Cramer, C. Xing, C. Yuan, "Amortized Complexity of Information-Theoretically Secure MPC Revisited", CRYPTO 2018.],
    [[CDHZ25] A. Chiesa, Z. Di, Z. Hu, Y. Zheng, "How to Prove Post-Quantum Security for Succinct Non-Interactive Reductions", #link("https://eprint.iacr.org/2025/2166")[IACR ePrint 2025/2166], 2025.],
    [[CS25] E. Crites, A. Stewart, "On Reed–Solomon Proximity Gaps Conjectures", IACR ePrint 2025/2046, 2025.],
    [[CWYZ26] A. Chiesa, G. Weissenberg, E. Yogev, K. Z. Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", IACR ePrint 2026/2863, 2026.],
    [[Dia25] B. E. Diamond, "Zero-Knowledge Polynomial Commitment in Binary Fields", IACR ePrint 2025/1015, 2025.],
    [[Dij76] E. W. Dijkstra, _A Discipline of Programming_, Prentice-Hall, 1976.],
    [[DKT26] Q. Dao, S. D. Kominers, J. Thaler, "Reed–Solomon Codes Beyond Johnson: Efficient Decoding and Smaller Cryptographic Proofs", #link("https://eprint.iacr.org/2026/2056")[IACR ePrint 2026/2056], 2026.],
    [[DP24] B. E. Diamond, J. Posen, "Polylogarithmic Proofs for Multilinears over Binary Towers (Binius)", IACR ePrint 2024/504, 2024.],
    [[DTW26] Q. Dao, J. Thaler, R. Wambsgans, "Hotwire: Linking zkVM Tables without Fingerprints", IACR ePrint 2026/3226, 2026.],
    [[EA25] A. Evans, G. Angeris, "The Accidental Computer: Polynomial Commitments from Data Availability", IACR ePrint 2025/918, 2025.],
    [[EMA25] A. Evans, N. Mohnblatt, G. Angeris, "ZODA: Zero-Overhead Data Availability", IACR ePrint 2025/034, 2025.],
    [[FIPS203] NIST FIPS 203, "Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)", 2024.],
    [[FIPS204] NIST FIPS 204, "Module-Lattice-Based Digital Signature Standard (ML-DSA)", 2024.],
    [[FIPS205] NIST FIPS 205, "Stateless Hash-Based Digital Signature Standard (SLH-DSA)", 2024.],
    [[FKdP23] D. Fiore, D. Kolonelos, P. de Perthuis, "Cuckoo Commitments: Registration-Based Encryption and Key-Value Map Commitments for Large Spaces", ASIACRYPT 2023.],
    [[FLNW17] J. Furukawa, Y. Lindell, A. Nof, O. Weinstein, "High-Throughput Secure Three-Party Computation for Malicious Adversaries and an Honest Majority", EUROCRYPT 2017.],
    [[FO99] E. Fujisaki, T. Okamoto, "Secure Integration of Asymmetric and Symmetric Encryption Schemes", CRYPTO 1999.],
    [[FPR26] T. Feneuil, K. Provin, M. Rivain, "Sum-Checking SmallWood: Smaller Hash-Based Zero-Knowledge Arguments", IACR ePrint 2026/2880, 2026.],
    [[GGJ+25] S. Garg, A. Goel, A. Jain, B. Roberts, S. Sekar, "Malicious Security in Collaborative zk-SNARKs: More than Meets the Eye", IACR ePrint 2025/1026, 2025.],
    [[GGM86] O. Goldreich, S. Goldwasser, S. Micali, "How to Construct Random Functions", J. ACM 33(4), pp. 792–807, 1986.],
    [[GHMR18] S. Garg, M. Hajiabadi, M. Mahmoody, A. Rahimi, "Registration-Based Encryption: Removing Private-Key Generator from IBE", TCC 2018.],
    [[Gir87] J.-Y. Girard, "Linear Logic", Theoretical Computer Science 50(1), pp. 1–101, 1987.],
    [[GKS23] L. Grassi, D. Khovratovich, M. Schofnegger, "Poseidon2: A Faster Version of the Poseidon Hash Function", AFRICACRYPT 2023.],
    [[GL25] C. Gentry, Y. Lee, "Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2025/1935, 2025.],
    [[GYW+23] X. Guo, K. Yang, X. Wang, W. Zhang, X. Xie, J. Zhang, Z. Liu, "Half-Tree: Halving the Cost of Tree Expansion in COT and DPF", EUROCRYPT 2023.],
    [[HA20] J. M. Hellerstein, P. Alvaro, "Keeping CALM: When Distributed Consistency Is Easy", Commun. ACM 63(9), pp. 72–81, 2020.],
    [[Hab22] U. Haböck, "Multivariate Lookups Based on Logarithmic Derivatives", IACR ePrint 2022/1530, 2022.],
    [[Har85] N. Hardy, "The KeyKOS Architecture", ACM SIGOPS Operating Systems Review 19(4), pp. 8–25, 1985.],
    [[Har88] N. Hardy, "The Confused Deputy (or why capabilities might have been invented)", ACM SIGOPS Operating Systems Review 22(4), pp. 36–38, 1988.],
    [[HKB17] M. J. H. Heule, M. Kiesl, A. Biere, "Short Proofs Without New Variables (LRAT)", CADE 2017.],
    [[HKRY23] A. Hülsing, M. Kudinov, E. Ronen, E. Yogev, "SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost", IEEE S&P 2023.],
    [[HLS+26] Y. He, S. Ling, Y. Shi, B. H. M. Tan, H. Wang, A. S. Yang, "Fully Homomorphic Encryption on the Ring of Gaussian Periods", IACR ePrint 2026/927, 2026.],
    [[HP22] S. Ho, J. Protzenko, "Aeneas: Rust Verification by Functional Translation", ICFP 2022.],
    [[IKOS07] Y. Ishai, E. Kushilevitz, R. Ostrovsky, A. Sahai, "Zero-Knowledge from Secure Multiparty Computation", STOC 2007.],
    [[JLC+26] Y. Jiang, L. Liu, Z. Liu, R. Chen, B. Sun, Y. Xue, Y. Luo, S. Fu, "Efficient Three-Party Function Secret Sharing for Secure Transformer Inference", arXiv:2612.16294, 2026.],
    [[KAE+09] G. Klein, K. Elphinstone, G. Heiser, J. Andronick, D. Cock, P. Derrin, D. Elkaduwe, K. Engelhardt, R. Kolanski, M. Norrish, T. Sewell, H. Tuch, S. Winwood, "seL4: Formal Verification of an OS Kernel", SOSP 2009.],
    [[KBF26] H. Khodaiemehr, K. Bagheri, C. Feng, "Ziv Meets Sumcheck: Zero-Knowledge Proofs of Floating-Point LLM Inference", arXiv:2611.29188, 2026.],
    [[KKH26] D. Krachun, S. Kazanin, U. Haböck, "Failure of Proximity Gaps Close to Capacity", IACR ePrint 2026/782, 2026.],
    [[KLST26] I. Keidar, A. Lewis-Pye, E. Shapiro, N. Talmon, "Constitutional Consensus for Democratic Governance", arXiv:2505.19216, 2026.],
    [[KT51] H. W. Kuhn, A. W. Tucker, "Nonlinear Programming", Proc. Second Berkeley Symposium on Mathematical Statistics and Probability, pp. 481–492, 1951.],
    [[Kul13] U. W. Kulisch, _Computer Arithmetic and Validity: Theory, Implementation, and Applications_, 2nd ed., De Gruyter, 2013.],
    [[Kup14] L. Kuper, R. R. Newton, "LVars: Lattice-Based Data Structures for Deterministic Parallelism", FHPC 2013 / POPL 2014.],
    [[LCH14] S.-J. Lin, W.-H. Chung, Y. S. Han, "Novel Polynomial Basis and Its Application to Reed–Solomon Erasure Codes", FOCS 2014.],
    [[LFKN92] C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic Methods for Interactive Proof Systems", J. ACM 39(4), pp. 859–868, 1992.],
    [[LHJ26] J. Lee, G. Hanrot, S. Jeon, "One Algebra to Multiply Them All: Fast Homomorphic Linear Algebra in Every Encoding", IACR ePrint 2026/3066, 2026.],
    [[LS18] V. Lyubashevsky, G. Seiler, "Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT 2018.],
    [[LSWS07] M. Luby, A. Shokrollahi, M. Watson, T. Stockhammer, "Raptor Forward Error Correction Scheme for Object Delivery", IETF RFC 5053, 2007.],
    [[Lub02] M. Luby, "LT Codes", FOCS 2002, pp. 271–280.],
    [[Mil06] M. S. Miller, "Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control", PhD Thesis, Johns Hopkins University, 2006.],
    [[Mil09] R. Milner, _The Space and Motion of Communicating Agents_, Cambridge University Press, 2009.],
    [[Moy15] P. B. Moyer, _The Public Universal Friend: Jemima Wilkinson and Religious Enthusiasm in Revolutionary America_, Cornell University Press, 2015.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[PGK+25] G. Pîrlea, V. Gladshtein, E. Kinsbruner, Q. Zhao, I. Sergey, "Veil: A Framework for Automated and Interactive Verification of Transition Systems", CAV 2025.],
    [[PH23] S. Papini, U. Haböck, "Improving Logarithmic Derivative Lookups using GKR", IACR ePrint 2023/1284, 2023.],
    [[PMP+16] O. Padon, K. L. McMillan, A. Panda, M. Sagiv, S. Shoham, "Ivy: Safety Verification by Interactive Generalization", PLDI 2016.],
    [[RFC6979] T. Pornin, "Deterministic Usage of the Digital Signature Algorithm (DSA) and Elliptic Curve Digital Signature Algorithm (ECDSA)", IETF RFC 6979, 2013.],
    [[RFC8446] E. Rescorla, "The Transport Layer Security (TLS) Protocol Version 1.3", IETF RFC 8446, 2018.],
    [[RFC9861] B. Viguier, D. Wong, G. Van Assche, Q. Dang, J. Daemen, "KangarooTwelve and TurboSHAKE", #link("https://www.rfc-editor.org/rfc/rfc9861")[IETF RFC 9861], 2025.],
    [[Rog06] P. Rogaway, "Formalizing Human Ignorance: Collision-Resistant Hashing without the Keys", VIETCRYPT 2006 (IACR ePrint 2006/281).],
    [[Roy22] L. Roy, "SoftSpokenOT: Quieter OT Extension from Small-Field Silent VOLE in the Minicrypt Model", CRYPTO 2022.],
    [[Sho06] A. Shokrollahi, "Raptor Codes", IEEE Trans. Inf. Theory 52(6), pp. 2551–2567, 2006.],
    [[Sim83] G. J. Simmons, "The Prisoners' Problem and the Subliminal Channel", CRYPTO 1983, pp. 51–67, Plenum, 1984.],
    [[SP800-185] NIST SP 800-185, "SHA-3 Derived Functions: cSHAKE, KMAC, TupleHash and ParallelHash", 2016.],
    [[ST25] S. Setty, J. Thaler, "Twist and Shout: Faster Memory Checking Arguments via One-Hot Addressing and Increments", IACR ePrint 2025/105, 2025.],
    [[ST96] D. E. Stewart, J. C. Trinkle, "An Implicit Time-Stepping Scheme for Rigid Body Dynamics with Inelastic Collisions and Coulomb Friction", Int. J. Numer. Methods Eng. 39(15), pp. 2673–2691, 1996.],
    [[Var87] G. Varghese, T. Lauck, "Hashed and Hierarchical Timing Wheels: Data Structures for the Efficient Implementation of a Timer Facility", SOSP 1987.],
    [[Win86] G. Winskel, "Event Structures", Advances in Petri Nets, LNCS 255, pp. 325–392, 1986.],
    [[XLC+26] Y. Xue, L. Liu, R. Chen, Y. Jiang, Y. Luo, B. Sun, S. Fu, "Actively Secure Two-Party Function Secret Sharing with Dynamic Cross-Phase Verification", IACR ePrint 2026/1697, 2026.],
    [[YSWW21] K. Yang, P. Sarkar, C. Weng, X. Wang, "QuickSilver: Efficient and Affordable Zero-Knowledge Proofs for Circuits and Polynomials over Any Field", ACM CCS 2021.],
    [[YY96] A. Young, M. Yung, "The Dark Side of 'Black-Box' Cryptography, or: Should We Trust Capstone?", CRYPTO 1996.],
    [[Zha19] M. Zhandry, "How to Record Quantum Queries, and Applications to Quantum Indifferentiability", CRYPTO 2019.],
    [[ZLW+26] Z. Zhou, J. Liu, W. Wang, L. Li, S. Li, X. Tang, "Argand: Graph Compilation and Level-Aware Key-Switching for Complex-Packed CKKS Nonlinear Evaluation", IACR ePrint 2026/3271, 2026.],
  )
  for r in refs {
    par(r)
  }
}
