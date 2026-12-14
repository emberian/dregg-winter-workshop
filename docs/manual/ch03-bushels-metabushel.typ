#import "_style.typ": *
#import "_diagrams.typ": *

= Protocol classes and upgrades <ch-bushels>

Chapter 2 established where private state lives (`Lair`s and `PrefixRadixUmem`) and how individual `Cell` instances guard their capabilities. This chapter specifies how program behavior is defined, upgraded, and optimized without forking asset identities, bricking user funds, or handing confiscation power to an upgrade multisig.

== Bushel classes and reflective MetaBushel

Smart-contract platforms usually force protocol authors into a painful binary choice. If an application's asset identity is derived from a fixed code or verification-key hash (`AssetId = H(vk)`), fixing a bug or adopting a faster proving circuit changes `vk` and splits every circulating token and liquidity pool into two incompatible namespaces (`vk_derived_id_forks`). The usual alternative—routing every call through an on-chain mutable proxy owned by a developer multisig—preserves the address, yet gives the multisig unrestricted power to replace the logic with code that steals or freezes every user's balance.

DreggOS escapes both halves of that dilemma through the *`Bushel`*: an anchor-free behavioral and conservation class whose instances are `Cell`s. Rather than storing class descriptors inside a privileged chain-level registry, every `Bushel`'s class descriptor is itself an object—an instance of the reflective root class `MetaBushel` (`metaBushelId = 0`). Because `MetaBushel` governs all class descriptors including its own, it forms a reflective fixed point (`meta_is_instance_of_itself`, a definitional identity over ID assignment). Upgrading a class, rotating its circuit, or pinning a transfer hook is therefore an ordinary capability-authenticated invocation against that class's `MetaState` object (@fig-metabushel-hierarchy).

Each class descriptor's `MetaState` holds seven fields:
- `vk` (`Digest50`): digest of the currently active `methodTable` (`SVB6` `.sembook`).
- `floorSpec` (`Digest50`): the *immutable* genesis safety-and-liveness floor specification that no future upgrade can weaken or overwrite.
- `upgradePolicy` (`AuthPolicy`): the class controller principal together with an optional `ratchetMinDrop` threshold enabling permissionless circuit optimization.
- `defaultDomain`: advisory default ordering domain for newly spawned `Cell`s (live custody belongs per-cell in `CellAnchorRecord`, never on `MetaState`).
- `minConservationGrade`: minimum asset-conservation verification tier enforced across the class.
- `transferHook` (`Option Digest50`): optional pinned `SVB6` `IssuerHook` residual membrane that must co-sign every non-zero `MixedJoint` or `CoReceipt` transfer delta involving this class's issued asset.
- `layout` (`Digest50`) and `layoutEpoch` (`Nat`): the state-commitment layout identifier and its monotonic migration counter.

#figure(
  diagram(
    spacing: (16pt, 18pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((1, 0), fill: rgb("#eaf0f6"), inset: 6.5pt, corner-radius: 4pt, width: 175pt)[
      #set par(justify: false, leading: 0.42em)
      *`MetaBushel` (`metaBushelId = 0`)*\
      #text(size: 7.4pt)[
        Reflective root class (`MetaOp`):\
        `upgradeVk` · `ratchetOptimize` · `setTransferHook`
      ]
    ],
    node((2, 0), stroke: none, fill: none, inset: 4pt, width: 105pt)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 7.3pt, fill: rgb("#1f4e78"))[
        *`InstanceOf`*\
        _(reflective fixed point:\ `meta_is_instance_of_itself`)_
      ]
    ],
    edge((1, 0), (2, 0), "->", bend: -24deg, stroke: 0.8pt + rgb("#1f4e78")),
    edge((2, 0), (1, 0), "->", bend: -24deg, stroke: 0.8pt + rgb("#1f4e78")),
    node((1, 1), fill: rgb("#f3f7ee"), inset: 6.5pt, corner-radius: 4pt, width: 225pt)[
      #set par(justify: false, leading: 0.42em)
      *`Bushel` Class Object (`BushelId = 7`)*\
      #text(size: 7.4pt)[
        • Immutable: `BushelId = 7`, `floorSpec`, `AssetId == 7`\
        • Evolvable: `vk` (method table), `layout` + `layoutEpoch`, optional `SVB6` `IssuerHook`
      ]
    ],
    edge((1, 0), (1, 1), "->", label-side: right, label: text(size: 7.2pt)[`classInstance 7`]),
    node((0, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`Cell (7, 1)`*\
      #text(size: 7.3pt)[
        Treasury on Spine\
        Survives `vk -> vk'`
      ]
    ],
    node((1, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`Cell (7, 2)`*\
      #text(size: 7.3pt)[
        Grant pool on Solana\
        Independent `CellAnchorRecord`
      ]
    ],
    node((2, 2), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Issued Asset*\
      #text(size: 7.3pt)[
        `AssetId == 7`\
        Upgrade-invariant\
        (zero liquidity fork)
      ]
    ],
    edge((1, 1), (0, 2), "->"),
    edge((1, 1), (1, 2), "->"),
    edge((1, 1), (2, 2), "->", stroke: 0.8pt + rgb("#7a4b1e")),
  ),
  caption: [Reflective `MetaBushel` hierarchy illustrated on `Bushel #7`. `MetaBushel` (`id = 0`) is its own class object; `Bushel #7` separates immutable identity (`AssetId == 7`, `floorSpec`) from mutable proving code (`vk`), while sibling instances `Cell (7, 1)` and `Cell (7, 2)` retain independent anchor custody.],
) <fig-metabushel-hierarchy>

=== Upgrade-invariant asset identity and surface elaboration

Because `AssetId` is defined directly as the issuing `BushelId`—never as a hash of `vk`—an accepted `upgradeVk` rotates the active proving circuit while leaving `BushelId = 7`, every existing `CellId` such as `(7, 1)` and `(7, 2)`, and every circulating note of `AssetId = 7` intact.

Authors write bushels in Lean 4 using the `protocol_class` surface elaborator. The elaborator checks packed `<= 64`-bit state layouts (`sem_packed`), named `DRGLINK/BUS/v1` ports (`conservation`, `promise`, `notify`, `issuerHook`), and `@confluent` versus `@ordered` method annotations. It also verifies statically that one and only one `floor` exit method sets `exitMethodBit = 0x8000000000000000` (while clearing that bit on every non-floor method), compiling the verified specification directly into a canonical `SVB6` `.sembook`.

#counterexample-box(
  "VK-derived asset forking and instance-grant escalation",
  [Two structural refuters pin class boundaries in `Meta.lean`. First, any injective mapping from `vk` to `AssetId` produces distinct asset identifiers before and after a nontrivial circuit upgrade, stranding circulating balances and splitting liquidity pools. Second, a capability grant scoped to instances of a bushel (such as Bob's stipend grant on `Cell (7, 1)`) can never invoke `upgradeVk` on the bushel's `MetaBushel` class object, even if the caller attempts to spoof `AuthCtx.target`.],
  src: "PanZk/Bushel/Meta.lean",
)

== Proof-carrying upgrade floors and unilateral exit

When a controller calls `MetaOp.upgradeVk newTable newLayout cert`, `MetaBushel` does not rely on a timelock or social consensus to keep the controller honest. Instead, `metaStep` gates the upgrade on three cryptographic checks. First, the caller's self-bound `AuthCtx` must act for `upgradePolicy.controller` on operation bit `0` of the class object itself. Second, if `newLayout != layout`, the certificate must satisfy `checkLayout`, proving that every state commitment readable under the old layout remains readable under `newLayout` and advancing `layoutEpoch` by one. Third, and most importantly, a `.zolean` proof (#link(<appD-cic>)[Appendix D.1], Chapter 7) must pass `FloorTheory.check`, certifying *both* safety refinement (`Refines`: every transition admitted by `vk'` is permitted by `floorSpec`) *and* liveness (`FloorLive`: from every state that `floorSpec` considers live, `vk'` admits a progress transition).

#rationale("Why safety refinement alone lets an attacker brick the class")[
  A subtle trap catches naive proof-carrying upgrade designs: *dead code refines every safety specification*. A circuit that unconditionally rejects every invocation has an empty set of admitted transitions, so every transition it admits vacuously satisfies the genesis safety predicate (`dead_code_refines_every_floor`). Under a safety-only gate, a hostile or buggy controller could push a bricked circuit and freeze every user's assets forever. Requiring `FloorLive` alongside `Refines` proves `dead_code_has_no_certificate` and makes `metaStep` reject dead upgrades with `.refused .floorRegression`.
]

=== Layout-free genesis exit

Even a valid `FloorLive` proof establishes only that a live transition *exists* mathematically for `vk'`; it cannot force a hostile controller to publish the proving key or circuit source of `vk'` off-chain. If the controller upgrades to a valid circuit and then hides its proving key, users still cannot generate proofs under `vk'`.

DreggOS closes proving-key withholding through the admission predicate `admitsTurnVk ms isExit turnVk`. Ordinary turns (`isExit = false`) are admitted only under the current active `ms.vk`, preventing users from bypassing upgraded business rules by replaying old code. Floor exits (`isExit = true`), by contrast, are permanently admitted under *either* `ms.vk` *or* the immutable genesis `ms.floorSpec` (`unilateral_floor_exit_survives_any_upgrade`).

When an upgraded bushel extends its memory spatially on `PrefixRadixUmem` as $S_"new" = S_"floor" * S_"ext"$ (`pFloor ⊥ pExt`), a user exercising genesis floor exit runs the original genesis circuit directly over `S_floor` (prefix `[0, 1]` in Alice's `Cell (7, 1)`) while carrying `S_ext` as an untouched `50 B` `blindSibling` digest—needing zero layout-migration cooperation from the controller (`spatial_floor_exit_layout_free`).

#spec-card(
  "Proof-carrying class upgrade and permanent floor exit",
  tag: "MetaOp.upgradeVk / admitsTurnVk",
  purpose: [Upgrade a `Bushel`'s proving code and optional memory layout without changing `BushelId` or `AssetId`, while guaranteeing safety, liveness, and permanent unilateral user exit.],
  inputs: [Class `MetaState`, self-bound controller `AuthCtx`, candidate `newTable`, `newLayout`, and `.zolean` `FloorTheory` certificate `cert`.],
  outputs: [Updated `MetaState` with `vk := tableDigest newTable`, unchanged `floorSpec` and `BushelId`, and `layoutEpoch + 1` if `newLayout != layout`.],
  law: [(1) `Refines vk' floorSpec` and `FloorLive vk' floorSpec` hold in every reachable state; (2) `admitsTurnVk` permanently accepts floor exits proved under immutable `floorSpec`; (3) under spatial extension `S_floor * S_ext`, floor exit executes layout-free.],
  refusals: [`.unauthorizedCaller` (wrong principal or instance-scoped grant), `.floorRegression` (safety violation or dead/bricking code), `.incompatibleLayout` (unreadable prior commitments), or attempting a non-exit turn under `floorSpec`.],
  proof: [PanZk/Bushel/Meta.lean (upgrade_keeps_identity, meta_floor_invariant, unilateral_floor_exit_survives_any_upgrade, spatial_floor_exit_layout_free)],
)

#counterexample-box(
  "Dead code refines every floor, and genesis floors refuse non-exits",
  [A dead verification key that rejects every call satisfies `T.Refines vk' floor` vacuously (`dead_code_refines_every_floor`). Coupling `FloorLive` into `FloorTheory.check` proves `dead_code_has_no_certificate` and causes `metaStep` to return `.refused .floorRegression`. Conversely, invoking a non-exit method under an older genesis `floorSpec` is refused so users cannot bypass upgraded business logic.],
  src: "PanZk/Bushel/Meta.lean",
)

== Permissionless circuit optimization with MeasureRatchet

Suppose an external cryptographer discovers a tighter `sem_vm` compilation that cuts `Bushel #7`'s proving cost from `1,000` rows to `600` rows without altering its semantics. Requiring the original controller to stay online forever to sign performance improvements re-introduces a human bottleneck.

When a class sets `upgradePolicy.ratchetMinDrop = some d` with `d >= 1`, `MetaOp.ratchetOptimize` lets *any* unprivileged stranger install a cheaper circuit `vk'` with zero controller signature (`stranger_optimization_accepted`). Making permissionless optimization safe, however, requires defeating two attacks that break a naive "accept any smaller circuit passing `FloorTheory`" rule (@fig-upgrade-ratchet-gates).

The first attack is *Goodhart feature lobotomy*. If the cost metric counts circuit rows, an attacker can "optimize" a rich protocol by deleting optional methods that users rely on. Because the stripped circuit still satisfies genesis safety and still admits the genesis floor exit, it sails past `Refines` and `FloorLive`! `MeasureRatchet` blocks this by requiring `FloorTheory.PreservesDefined oldVk newVk`: every behavior admitted by the currently active `oldVk` must remain admitted by `newVk`. Any candidate that drops an existing behavior is refused as `.goodhartFeatureLoss`.

The second attack is *zero-drop cache churn*. Without a positive descent requirement, a griefer could repeatedly submit equivalent circuits of equal cost (or drop cost by zero) to invalidate every client's proving-key cache forever. `ratchetOptimize` therefore mandates `s'.currentMeasure + d <= s.currentMeasure` with `d >= 1`. Sub-threshold submissions fail with `.measureNotReduced`, and because `currentMeasure` is a natural number, every chain of accepted ratchets is finite—bounded above by the initial measure divided by `d`.

#example-box("Accepting a 600-row speedup while blocking a 200-row lobotomy on Bushel #7")[
  Suppose `Bushel #7` runs `vk_1`, which admits `{exit, spendPartial}` at `currentMeasure = 1,000` rows with `ratchetMinDrop = some 100`.
  1. *Honest stranger optimization:* An external researcher compiles `{exit, spendPartial}` into `vk_2` at `600` rows with a `.zolean` certificate proving `Refines`, `FloorLive`, layout compatibility, and `PreservesDefined vk_1 vk_2`. Because `600 + 100 <= 1,000`, `metaStep` accepts `vk_2` with no controller signature; `AssetId = 7` and `Cell (7, 1)` continue undisturbed at `40%` lower proving cost.
  2. *Adversarial feature lobotomy:* A malicious stranger strips `spendPartial` to submit an exit-only circuit `vk_lob` at `200` rows. Although `vk_lob` refines `floorSpec`, remains `FloorLive`, and beats `600` by `400` rows, it fails `PreservesDefined vk_2 vk_lob` and is rejected as `.refused .goodhartFeatureLoss`.
  3. *Zero-drop griefing:* Resubmitting an isomorphic `600`-row circuit fails `600 + 100 <= 600` and is rejected as `.refused .measureNotReduced`.
]

#figure(
  diagram(
    spacing: (20pt, 18pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eaf0f6"), inset: 5.5pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *`upgradeVk`*\
      #text(size: 7.1pt)[Controller `AuthCtx`\ (semantic evolution)]
    ],
    node((2, 0), fill: rgb("#f3f7ee"), inset: 5.5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`ratchetOptimize`*\
      #text(size: 7.1pt)[Any stranger when\ `ratchetMinDrop = some d >= 1`]
    ],
    node((1, 1), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 146pt)[
      #set par(justify: false, leading: 0.42em)
      *Gate 1: Floor safety & liveness*\
      #text(size: 7.1pt)[`Refines vk' floorSpec` $and$\ `FloorLive vk' floorSpec`]
    ],
    edge((0, 0), (1, 1), "->"),
    edge((2, 0), (1, 1), "->"),
    node((2, 1), fill: rgb("#fcf6f6"), inset: 5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Refuse: `.floorRegression`*\
      #text(size: 6.9pt)[Blocks safety drift &\ dead-code bricking]
    ],
    edge((1, 1), (2, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.9pt, fill: rgb("#8a2424"))[fail]),
    node((1, 2), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 146pt)[
      #set par(justify: false, leading: 0.42em)
      *Gate 2: Layout compatibility*\
      #text(size: 7.1pt)[`newLayout == layout` or\ `checkLayout` passes]
    ],
    edge((1, 1), (1, 2), "->", label: text(size: 6.9pt)[pass]),
    node((2, 2), fill: rgb("#fcf6f6"), inset: 5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Refuse: `.incompatibleLayout`*\
      #text(size: 6.9pt)[Blocks unreadable state\ commitment stranding]
    ],
    edge((1, 2), (2, 2), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.9pt, fill: rgb("#8a2424"))[fail]),
    node((1, 3), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 146pt)[
      #set par(justify: false, leading: 0.42em)
      *Gate 3 (Ratchet only)*\
      #text(size: 7.1pt)[`PreservesDefined oldVk vk'`\ $and$ `measure' + d <= measure`]
    ],
    edge((1, 2), (1, 3), "->", label: text(size: 6.9pt)[ratchet]),
    node((2, 3), fill: rgb("#fcf6f6"), inset: 5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Refuse: `.goodhartFeatureLoss`\ / `.measureNotReduced`*\
      #text(size: 6.9pt)[Blocks feature lobotomy\ & zero-drop churn]
    ],
    edge((1, 3), (2, 3), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.9pt, fill: rgb("#8a2424"))[fail]),
    node((0, 3), fill: rgb("#e8f5e9"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Admit `vk'`*\
      #text(size: 7.1pt)[`AssetId` unchanged;\ genesis exit intact]
    ],
    edge((1, 2), (0, 3), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label-pos: 0.42, label: text(size: 6.9pt, fill: rgb("#2f6b3c"))[`upgradeVk`]),
    edge((1, 3), (0, 3), "->", stroke: 0.85pt + rgb("#2f6b3c"), label: text(size: 6.9pt, fill: rgb("#2f6b3c"))[pass]),
  ),
  caption: [Threefold verification gate governing `upgradeVk` and permissionless `ratchetOptimize`. Each gate corresponds directly to a mechanized attack class refuted in Lean 4.],
) <fig-upgrade-ratchet-gates>

#pseudocode("MetaBushel upgrade and anti-Goodhart MeasureRatchet evaluation")[
  fn metaStep(theory, ctx, state, op):\
  #h(1.2em)let is\_ratchet = match op \{ ratchetOptimize(..) => true, \_ => false \}\
  #h(1.2em)if is\_ratchet:\
  #h(2.4em)let Some(d) = state.upgradePolicy.ratchetMinDrop with d >= 1\
  #h(3.6em)else require\_controller(ctx, state)\
  #h(1.2em)else:\
  #h(2.4em)require\_controller(ctx, state)   \/\/ else .refused(.unauthorizedCaller)\
\
  #h(1.2em)let vk' = tableDigest(op.newTable)\
  #h(1.2em)if !theory.checkFloor(vk', state.floorSpec, op.cert):\
  #h(2.4em)return .refused(.floorRegression)  \/\/ blocks safety drift & dead code\
  #h(1.2em)if op.newLayout != state.layout and !theory.checkLayout(state.layout, op.newLayout, op.cert):\
  #h(2.4em)return .refused(.incompatibleLayout)\
  #h(1.2em)if is\_ratchet:\
  #h(2.4em)if !theory.checkPreservesDefined(state.vk, vk', op.cert):\
  #h(3.6em)return .refused(.goodhartFeatureLoss)\
  #h(2.4em)if theory.measure(vk') + d > state.currentMeasure:\
  #h(3.6em)return .refused(.measureNotReduced)\
\
  #h(1.2em)return .accepted(state with \{\
  #h(2.4em)vk := vk', currentMeasure := theory.measure(vk'),\
  #h(2.4em)layout := op.newLayout,\
  #h(2.4em)layoutEpoch := state.layoutEpoch + (if op.newLayout != state.layout then 1 else 0)\
  #h(1.2em)\})
]

#spec-card(
  "Permissionless self-optimization (MeasureRatchet)",
  tag: "MetaOp.ratchetOptimize / FloorTheory.PreservesDefined",
  purpose: [Allow any unprivileged principal to replace a class's active proving circuit with a cheaper circuit without sacrificing safety, liveness, or existing user features.],
  inputs: [Class `MetaState` with `ratchetMinDrop = some d` (`d >= 1`), candidate `newTable`, `newLayout`, and certificate `cert` proving floor, layout, and `PreservesDefined`.],
  outputs: [Updated `MetaState` with smaller `currentMeasure` (`s'.currentMeasure + d <= s.currentMeasure`), intact `floorSpec`, and preserved `AssetId`.],
  law: [(1) `ratchet_preserves_floor_and_exit`; (2) `ratchet_preserves_old_behaviours` (`PreservesDefined s.vk s'.vk`); (3) `ratchet_strictly_decreases_measure`; (4) `ratchet_chain_finite_bounded_by_initial_measure` (any accepted ratchet chain has length `<= initialMeasure`).],
  refusals: [`.unauthorizedCaller` (when `ratchetMinDrop` is `none` or `some 0` and caller is not controller), `.goodhartFeatureLoss` (dropping any old admitted behavior), `.measureNotReduced` (drop `< d` or zero-drop griefing).],
  proof: [PanZk/Bushel/Meta.lean (stranger_optimization_accepted, ratchet_strictly_decreases_measure, ratchet_chain_finite_bounded_by_initial_measure, ratchet_feature_loss_refused)],
)

#counterexample-box(
  "Goodhart feature lobotomy and zero-drop griefing are refused",
  [`RatchetDemo` in `Meta.lean` constructs a concrete protocol admitting `{exit, spendPartial}` at measure `1,000` and a hostile "optimized" circuit admitting only `{exit}` at measure `200`: although the lobotomized circuit refines the floor and remains live, `metaStep` returns `.refused .goodhartFeatureLoss`. Submitting a zero-drop circuit or invoking a closed-policy ratchet as a stranger is likewise refused with `.measureNotReduced` or `.unauthorizedCaller`.],
  src: "PanZk/Bushel/Meta.lean",
)
