#import "_style.typ": *
#import "_diagrams.typ": *

= Bushels, MetaBushel, Proof-Carrying Upgrade Floors, and Self-Optimization

Chapter 2 specified where private state lives (`Lair`s and `PrefixRadixUmem`) and how isolated objects (`Cell`s) guard their capabilities. This chapter specifies how *program behavior* is defined, evolved, and optimized without forking asset identities, bricking user funds, or trusting a human upgrade multisig.

== Anchor-Free Bushel Classes and Reflective `MetaBushel`

In conventional smart-contract platforms, an application's identity is fused to either one immutable code hash (making bug fixes or circuit upgrades fork every asset and liquidity pool) or one mutable proxy address on a single chain (handing an admin multisig arbitrary confiscation power).

DreggOS resolves this tension by introducing the *`Bushel`*: an anchor-free behavioral and conservation class whose instances are `Cell`s. Crucially, a `Bushel`'s own class descriptor is itself an object—specifically, an instance of the reflective root class `MetaBushel` (`metaBushelId = 0`). Because `MetaBushel` governs all class descriptors including its own, `MetaBushel` is a reflective fixed point (`meta_is_instance_of_itself`, a definitional identity over ID assignment). Upgrading a class, changing its advisory defaults, or pinning a transfer hook is therefore not a privileged chain-level backdoor; it is an ordinary capability-authenticated call against that class's `MetaState` object (@fig-metabushel-hierarchy).

Each class descriptor's `MetaState` carries seven fields:
- *`vk` (`Digest50`):* The digest of the currently active `methodTable` (`SVB6` `.sembook`).
- *`floorSpec` (`Digest50`):* The *immutable* genesis safety-and-liveness floor specification that no future upgrade can ever weaken or overwrite.
- *`upgradePolicy` (`AuthPolicy`):* The class controller principal together with an optional `ratchetMinDrop` threshold enabling permissionless circuit self-optimization.
- *`defaultDomain`:* Advisory default ordering domain for newly spawned `Cell`s (mutable custody lives strictly per-cell in `CellAnchorRecord`, never on `MetaState`).
- *`minConservationGrade`:* Minimum asset-conservation verification tier enforced across the class.
- *`transferHook` (`Option Digest50`):* Optional pinned `SVB6` `IssuerHook` residual membrane that must co-sign every non-zero `MixedJoint` or `CoReceipt` transfer delta involving this class's issued asset.
- *`layout` (`Digest50`) & `layoutEpoch` (`Nat`):* The state-commitment layout identifier and its strictly monotonic migration counter.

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
      *`Bushel` Class Object (`BushelId = b`)*\
      #text(size: 7.4pt)[
        • Immutable: `BushelId = b`, `floorSpec`, `AssetId == b`\
        • Evolvable: `vk` (method table), `layout` + `layoutEpoch`, optional `SVB6` `IssuerHook`
      ]
    ],
    edge((1, 0), (1, 1), "->", label-side: right, label: text(size: 7.2pt)[`classInstance b`]),
    node((0, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`Cell (b, 1)`*\
      #text(size: 7.3pt)[
        Live on Spine Anchor\
        Survives `vk -> vk'`
      ]
    ],
    node((1, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`Cell (b, 2)`*\
      #text(size: 7.3pt)[
        Live on Solana / EVM\
        Independent `CellAnchorRecord`
      ]
    ],
    node((2, 2), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Issued Asset*\
      #text(size: 7.3pt)[
        `AssetId == b`\
        Upgrade-invariant\
        (zero liquidity fork!)
      ]
    ],
    edge((1, 1), (0, 2), "->"),
    edge((1, 1), (1, 2), "->"),
    edge((1, 1), (2, 2), "->", stroke: 0.8pt + rgb("#7a4b1e")),
  ),
  caption: [Reflective `MetaBushel` hierarchy. `MetaBushel` (`id = 0`) is its own class object; each `Bushel` class `b` separates immutable identity (`AssetId == b`, `floorSpec`) from mutable proving code (`vk`), while every `Cell` instance retains independent anchor custody.],
) <fig-metabushel-hierarchy>

=== Upgrade-Invariant Asset Identity and Surface Elaboration

Because `AssetId` is defined directly as the issuing `BushelId`—never as a hash of `vk`—an accepted `upgradeVk` updates the class's active proving circuit while leaving `bushelId`, every existing `CellId`, and every circulating `AssetId` completely intact. By contrast, any protocol whose asset identifier is derived injectively from its verification key unavoidably forks its asset namespace on every upgrade (`vk_derived_id_forks`).

Authors declare bushels in Lean 4 using the `protocol_class` surface elaborator. The elaborator checks packed `<= 64`-bit state layouts (`sem_packed`), named `DRGLINK/BUS/v1` ports (`conservation`, `promise`, `notify`, `issuerHook`), `@confluent` versus `@ordered` method annotations, and statically verifies that exactly one `floor` exit method sets `exitMethodBit = 0x8000000000000000` (while clearing that bit on every non-floor method), compiling the verified specification directly into a canonical `SVB6` `.sembook`.

#tooth-box(
  "VK-Derived Asset Forking and Instance-Grant Privilege Escalation",
  [Two structural teeth protect class boundaries: `vk_derived_id_forks` proves that any injective `vk -> AssetId` mapping produces distinct asset IDs before and after any nontrivial circuit upgrade, breaking fungibility and stranded pools. `tooth_tab_grant_cannot_upgrade_class_selfBound` proves that a capability grant scoped to instances of a bushel can never invoke `upgradeVk` on the bushel's `MetaBushel` class object, even if the attacker spoofs `AuthCtx.target`.],
  src: "PanZk/Bushel/Meta.lean (vk_derived_id_forks, tooth_tab_grant_cannot_upgrade_class_selfBound)",
)

== Proof-Carrying Upgrade Floors and Permanent Unilateral Exit

When a controller calls `MetaOp.upgradeVk newTable newLayout cert`, `MetaBushel` does not trust the controller's reputation or a time-delayed multisig vote. Instead, the upgrade must pass three independent cryptographic gates:

1. *Controller authority:* The caller's self-bound `AuthCtx` must act for `upgradePolicy.controller` on operation bit `0` of the class object itself.
2. *Safety and liveness floor certificate (`FloorTheory.check`):* A `.zolean` proof must certify *both* safety (`Refines`: every behavior admitted by `vk'` is permitted by the immutable `floorSpec`) *and* liveness (`FloorLive`: from every situation that `floorSpec` considers live, `vk'` admits a progress transition).
3. *Layout readability preservation (`checkLayout`):* If `newLayout != layout`, the certificate must prove that every state commitment readable under the old layout remains readable under `newLayout`, incrementing `layoutEpoch` by one.

#rationale("Why Safety Refinement Alone Cannot Prevent Bricking")[
  A subtle failure mode traps naive proof-carrying upgrade systems: *dead code refines every safety floor*. A circuit that unconditionally refuses every invocation exhibits an empty set of behaviors, so every behavior it exhibits trivially satisfies the genesis safety predicate (`dead_code_refines_every_floor`). Under a safety-only gate, a malicious or buggy controller could push a bricked circuit and freeze every user's assets forever. Requiring `FloorLive` alongside `Refines` proves `dead_code_has_no_certificate` and forces `metaStep` to refuse dead upgrades outright.
]

=== Permanent Unilateral Floor Exit

Even a valid `FloorLive` certificate proves only that a live transition *exists* mathematically for `vk'`—it cannot prevent a hostile controller from withholding the proving key or source circuit for `vk'` off-chain. DreggOS eliminates circuit-withholding censorship through the admission rule `admitsTurnVk ms isExit turnVk`:

- *Ordinary turns (`isExit = false`):* Admitted strictly under the current active `ms.vk` (`tooth_floor_refused_for_non_exit`).
- *Floor exits (`isExit = true`):* Admitted under *either* `ms.vk` *or* the immutable genesis `ms.floorSpec` (`unilateral_floor_exit_survives_any_upgrade`).

When an upgraded bushel extends its state spatially on `PrefixRadixUmem` as $S_"new" = S_"floor" * S_"ext"$ (`pFloor ⊥ pExt`), a user exercising the immutable genesis floor exit runs the original genesis circuit directly over `S_floor` while carrying `S_ext` as an untouched `50 B` `blindSibling` digest—requiring zero layout-migration trust and zero cooperation from the controller (`spatial_floor_exit_layout_free`).

#spec-card(
  "Proof-Carrying Class Upgrade & Permanent Floor Exit",
  tag: "MetaOp.upgradeVk / admitsTurnVk",
  purpose: [Upgrade a `Bushel`'s proving code and optional memory layout without changing `BushelId` or `AssetId`, while guaranteeing safety, liveness, and permanent unilateral user exit.],
  inputs: [Class `MetaState`, self-bound controller `AuthCtx`, candidate `newTable`, `newLayout`, and `.zolean` `FloorTheory` certificate `cert`.],
  outputs: [Updated `MetaState` with `vk := tableDigest newTable`, unchanged `floorSpec` and `BushelId`, and `layoutEpoch + 1` if `newLayout != layout`.],
  law: [(1) `Refines vk' floorSpec` and `FloorLive vk' floorSpec` hold in every reachable state; (2) `admitsTurnVk` permanently accepts floor exits proved under immutable `floorSpec`; (3) under spatial extension `S_floor * S_ext`, floor exit executes layout-free.],
  refusals: [`.unauthorizedCaller` (wrong principal or instance-scoped grant), `.floorRegression` (safety violation or dead/bricking code), `.incompatibleLayout` (unreadable prior commitments), or attempting a non-exit turn under `floorSpec`.],
  proof: [PanZk/Bushel/Meta.lean (upgrade_keeps_identity, meta_floor_invariant, unilateral_floor_exit_survives_any_upgrade, spatial_floor_exit_layout_free)],
)

#tooth-box(
  "Dead Code Refines Every Floor (and Floor Refused for Non-Exits)",
  [`dead_code_refines_every_floor` proves constructively that a dead verification key rejecting every call satisfies `T.Refines vk' floor` vacuously. Coupling `FloorLive` into `FloorTheory.check` yields `dead_code_has_no_certificate` and `tooth_dead_upgrade_refused_by_metaStep` (`.refused .floorRegression`). Conversely, `tooth_floor_refused_for_non_exit` ensures users cannot bypass upgraded business logic by replaying non-exit methods under an older genesis `floorSpec`.],
  src: "PanZk/Bushel/Meta.lean (dead_code_refines_every_floor, tooth_dead_upgrade_refused_by_metaStep, tooth_floor_refused_for_non_exit)",
)

== Permissionless Self-Optimization (`MeasureRatchet`)

Suppose a researcher discovers an algebraic optimization or narrower `sem_vm` compilation that cuts a `Bushel`'s proving cost in half while preserving its exact semantics. Requiring the original controller to stay online forever to sign performance patches re-introduces an operator bottleneck.

Whenever a class's `upgradePolicy.ratchetMinDrop` specifies a positive minimum improvement `d >= 1` (`openRatchet = true`), `MetaOp.ratchetOptimize` allows *any* unprivileged stranger to install a strictly cheaper circuit `vk'` without controller signatures (`stranger_optimization_accepted`). Making permissionless self-optimization safe requires blocking two subtle attacks (@fig-upgrade-ratchet-gates):

1. *Goodhart feature lobotomy:* If a cost metric counts only circuit rows or proving time, an attacker could "optimize" a rich protocol class by deleting optional user methods—for instance, replacing `{exit, spendPartial}` (measure `1,000`) with a stripped exit-only circuit (measure `200`). That lobotomized circuit still refines `floorSpec` and remains `FloorLive`! `MeasureRatchet` therefore enforces `FloorTheory.PreservesDefined oldVk newVk`: *every* behavior admitted by the old `vk` must remain admitted by `vk'`. Any feature deletion is unconditionally refused as `.goodhartFeatureLoss`.
2. *Zero-drop griefing and infinite churn:* Without a strict descent step, an adversary could spam equivalent or 0-improvement circuits forever to thrash caches. `ratchetOptimize` mandates `s'.currentMeasure + d <= s.currentMeasure`. Zero-drop or sub-threshold submissions are refused as `.measureNotReduced`, and every sequence of accepted ratchets is strictly finite—bounded above by the initial natural-number measure!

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
      *Gate 1: Floor Safety & Liveness*\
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
      *Gate 2: Layout Compatibility*\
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
      *Gate 3 (Ratchet Only)*\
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
  caption: [Threefold verification gate governing `upgradeVk` and permissionless `ratchetOptimize`. Every gate corresponds directly to a mechanized attack class refuted in Lean 4.],
) <fig-upgrade-ratchet-gates>

#pseudocode("MetaBushel Upgrade and Anti-Goodhart MeasureRatchet Evaluation")[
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
  "Permissionless Self-Optimization (MeasureRatchet)",
  tag: "MetaOp.ratchetOptimize / FloorTheory.PreservesDefined",
  purpose: [Allow any unprivileged principal to replace a class's active proving circuit with a strictly cheaper circuit without sacrificing safety, liveness, or existing user features.],
  inputs: [Class `MetaState` with `ratchetMinDrop = some d` (`d >= 1`), candidate `newTable`, `newLayout`, and certificate `cert` proving floor, layout, and `PreservesDefined`.],
  outputs: [Updated `MetaState` with strictly smaller `currentMeasure` (`s'.currentMeasure + d <= s.currentMeasure`), intact `floorSpec`, and preserved `AssetId`.],
  law: [(1) `ratchet_preserves_floor_and_exit`; (2) `ratchet_preserves_old_behaviours` (`PreservesDefined s.vk s'.vk`); (3) `ratchet_strictly_decreases_measure`; (4) `ratchet_chain_finite_bounded_by_initial_measure` (any accepted ratchet chain has length `<= initialMeasure`).],
  refusals: [`.unauthorizedCaller` (when `ratchetMinDrop` is `none` or `some 0` and caller is not controller), `.goodhartFeatureLoss` (dropping any old admitted behavior), `.measureNotReduced` (drop `< d` or zero-drop griefing).],
  proof: [PanZk/Bushel/Meta.lean (stranger_optimization_accepted, ratchet_strictly_decreases_measure, ratchet_chain_finite_bounded_by_initial_measure, ratchet_feature_loss_refused)],
)

#tooth-box(
  "Goodhart Feature Lobotomy and Zero-Drop Griefing Refused",
  [`RatchetDemo.tooth_goodhart_feature_lobotomy_refused` constructs a concrete protocol whose old circuit admits `{exit, spendPartial}` at measure `1,000` and a hostile "optimized" circuit admitting only `{exit}` at measure `200`: although the lobotomized circuit refines the floor and remains live, `metaStep` unconditionally returns `.refused .goodhartFeatureLoss`. Complementarily, `RatchetDemo.tooth_zero_drop_ratchet_grief_refused` proves that submitting a zero-drop circuit (or invoking a closed-policy ratchet as a stranger) is refused with `.measureNotReduced` or `.unauthorizedCaller`.],
  src: "PanZk/Bushel/Meta.lean (RatchetDemo.tooth_goodhart_feature_lobotomy_refused, tooth_zero_drop_ratchet_grief_refused)",
)
