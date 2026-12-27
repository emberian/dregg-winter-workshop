#import "_style.typ": *
#import "_diagrams.typ": *

// Inline code inside vector figures uses a small mono face instead of the body-size raw box.
#let fig-raw16(body) = {
  show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 6.2pt, it.text)
  body
}

= Formal verification and trust boundaries <ch-verification>

A worker restarts after a crash. The buyer's funded note is spent. Has the worker been paid?

In the signed `short_close_d12` experiment, two local banks start from the same funded Pool5 lease. At expiry one accepts five earned ticks, paying the worker 5,000 units and returning 7,000 to the buyer. The other accepts a timeout and returns all 12,000 to the buyer. Both produce a 152-byte account at the same address. The first 145 bytes are identical. A wallet reading only that prefix sees the same evidence in both worlds. If it credits the worker, it is wrong in one of them.

The public close for opcode 116 writes seven more bytes. They encode the opcode, version, tick and first output index. Now the wallet can distinguish the outcomes. To spend the result, it must also establish which bank to believe, which output belongs to it and whether that output remains unspent.

#manual-table(
  (102pt, 1fr, 155pt),
  [*Question*], [*Evidence in the short-close example*], [*Where the claim ends*],
  [What was recorded?], [`ShortReceipt.lean` proves the round trip for ticks through 16 and nonzero 32-bit indices. It characterizes accepted records with `observe_iff`. A zero tick denotes timeout.], [The model starts with the seven-byte suffix. The lease, account address, deployment and authenticated prefix come from the caller.],
  [What can I spend?], [`spendable_iff` requires a definite `some false` from the spent check. `entitlement` derives ownership of the amount at the selected index and freshness.], [The proof takes authenticated membership and sound negative answers as hypotheses. An unavailable lookup leaves the wallet waiting.],
  [Does the implementation agree?], [`docs/notes/check-recovery.sh` feeds Lean vectors to the Rust SDK test. The separate signed LiteSVM test rejects a zeroed suffix and restoration against the other branch's root.], [The vectors compare particular inputs. The signed test exercises the program and fresh wallets on two local histories. Neither selects a canonical remote bank.],
)

The declarations in the table are in `docs/notes/ShortReceipt.lean`. The signed fixture, `pool5_short.rs` under the SDK's `tests/support`, uses a local 4 KiB packet allowance and synthetic credentials. It checks both withdrawals after collection and the buyer's withdrawal after timeout.

Use this method throughout the manual. Write down the decision the receiver intends to take. Read the exact conclusion of each theorem, then find the source of every premise needed for that decision. Keep an example that would pass a weaker check. It tells you why the next step is necessary.

== What a mechanized claim means

A Lean theorem certifies a proposition in a particular environment. Its hypotheses may include a working signature verifier, an ordered history, or a bound on the mass of a bad event. Lean checks the implication even when no one has established those hypotheses for a particular installation. A state-machine or API theorem describes calls to the functions in its statement. Connecting that result to a Rust process that decodes a packet, updates persistent storage and acknowledges a caller requires a further argument about those operations.

=== Axiom dependencies

The command `#assert_std_axioms` in `Dsig/Tactics/StdAxioms.lean` follows the dependencies of named constants. Their axioms must form a subset of `propext`, `Classical.choice` and `Quot.sound`. A subset test lets a proof use fewer axioms and tolerates changes to the implementation of tactics within that allowance. A forgotten `sorry` introduces `sorryAx`. A helper using `native_decide` can introduce an auxiliary axiom for compiled evaluation. Either dependency propagates to a theorem that uses the helper. The file constructs negative probes in a temporary environment to exercise these refusals.

The repository check `--axioms` imports each configured root and inspects theorem declarations owned by modules under the selected prefix. It reads axiom information from built `.olean` files and follows dependencies. The import graph matters. For example, `Dreggference.lean` imports `Evm.GuardKat`, which imports `Evm.Zku1SemVmVerifier`. A sibling module built only for an executable can be absent from that graph. A stale build can describe yesterday's source.

=== How to read the repository checks

The manifest `scripts/lean_spec_locks.json` defines the scope of `scripts/check_lean_spec_lock.py`. For an audit of a particular revision, read its `anticheat.roots`, `axiom_roots`, `artifact_theorems` and `kat_exes` alongside the result. The sets differ. Use the package's own toolchain and matching builds for checks that read compiled modules.

#manual-table(
  (72pt, 1fr, 155pt),
  [*Option*], [*What a successful check says*], [*What to inspect separately*],
  [`--check`], [Locked files match their SHA-256 digests. Scanned tokens fit the exceptions. Protected files and applicable Rust module declarations are present. The trust tables and finding limits check against the manifest. No build is needed.], [A locked file can import an unlocked definition. Review changed locks.],
  [`--built`], [For one built package it runs the applicable axiom, artifact and statement checks, including the artifact self-test where artifacts are named. Known answers run separately.], [A package that the manifest does not name passes with nothing read. Look at `axiom_roots`, `artifact_theorems` and `statement_roots`.],
  [`--axioms`], [Theorems in the chosen import closure and module prefixes pass the repository allowlist.], [Check that the declaration is reachable. Definitions returning data can also carry a security claim.],
  [`--artifacts`], [Requires the selected builds. `ArtifactGate.lean` examines listed theorem types, the occurrence of artifact and target constants, their logical placement and axiom dependencies.], [Inspect the hypotheses and the meaning of the target predicate. Compare serialized bytes independently.],
  [`--self-test`], [The artifact gate distinguishes its positive and negative probes, including a disconnected helper and a reversed implication.], [A structural check can miss a logically vacuous statement.],
  [`--statements`], [`olean-audit` passes its probes and reports no new finding beyond the package’s list in `scripts/lean_known_findings`.], [Read the reasons in column three. The manifest caps `to prove`, `trust`, `cited`, `vacuous` and `unread`. Listing a premise leaves it to be met.],
  [`--kats`], [Runs the configured compiled known-answer and rejection checks, including `dsig-kats`. The integration cycle runs that one through the test target `lean_known_answers` of `dsig-piop`.], [Record the tested inputs. A passing vector gives one observation of compiled behavior.],
)

For example, to inspect the book check on a prepared tree, select the root and the artifact module independently.

```sh
python3 scripts/check_lean_spec_lock.py --axioms PanZk
python3 scripts/check_lean_spec_lock.py --artifacts PanZk.ZkLean.SemVmBookSound
```

=== What falsifies an invariant?

A useful negative control can be another theorem. Chapter 3's `dead_code_refines_every_floor` shows how to pass a one-sided refinement test by accepting no behaviors. `dead_code_not_live` then exhibits the missing obligation whenever the floor has a live situation. In `upgrade_never_bricks`, look for the successful run from genesis and the situation that was live at the original floor. The conclusion gives that situation an exit under the resulting verifier key. It says nothing about a participant's ability to recover a lost witness or obtain inclusion.

#counterexample-box(
  "A signed response the server never sent",
  [In Chapter 11's threshold model, `threshold_discharge_provenance` requires the pinned keys and threshold and the protocol’s release rule. It yields provenance or one of six named failures. In the counterexample the committee size and threshold are one. Nobody is corrupt, but the sole member’s share is released early. The response passes, the server sent nothing and none of the six failures occurred. Delaying that share alone makes the record a ciphertext forgery in the model.],
  src: "ZkTlsProvenance.lean  ·  tooth_without_deferred_release_a_fabricated_response_is_accepted",
)

A refuter establishes the effect of the particular change it models. To check that a theorem also has useful positive instances, exhibit an admitted run and show how a caller obtains its premises. A declaration that follows by unfolding definitions, such as `meta_is_instance_of_itself`, serves yet another purpose. It checks that the representation has the intended identity.

=== Collisions as values

A function from 512 bits to 256 bits cannot be injective. A useful binding result narrows the claim to the inputs that matter in a particular dispute. Chapter 6's `blindedPort_compose_or_collision` returns a composition or concrete collision evidence. Chapter 9's `cuckoo_tree_binding_extracts_short_msis` extracts a short Module-SIS witness under its stated conditions. Both are definitions whose result types carry information. This form of reduction lets a caller recover evidence of the exceptional case. Bounding the probability of producing that evidence is another argument.

== From a definition to the running system

When Lean supplies a shared definition, the proof and the emitter can start at the same place. @fig-verif-pipeline separates their jobs. A proved `@[csimp]` equation such as `chooseNat_eq_chooseNatFast` authorizes a faster definition for compiled evaluation. The equation is one link in the path through the compiler, serializer, loader and consumer.

#figure(
  fig-raw16({
    set text(size: 7.6pt)
    set par(justify: false, leading: 0.42em)
    diagram(
      spacing: (12pt, 18pt),
      node-stroke: 0.7pt + luma(60),
      edge-stroke: 0.8pt + rgb("#1f4e78"),
      node((0, 0), fill: rgb("#eaf0f6"), inset: 5pt, corner-radius: 4pt, width: 78pt)[
        *Lean definition*\
        #text(size: 6.6pt)[circuit, book, contract, descriptor]
      ],
      node((0, 1), fill: rgb("#f3faf4"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
        *Statement*\ *and proof*\
        #text(size: 6.6pt)[`#assert_std_axioms`, `AxiomGate`, refuters]
      ],
      node((1, 0), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
        *Emitter executable*\
        #text(size: 6.6pt)[`panzk-zkvm-emit`, `emit-dreggfi-evm`, `aikwua-emit`, `dsig-emit`]
      ],
      node((2, 0), fill: rgb("#f3eef9"), inset: 5pt, corner-radius: 4pt, width: 86pt)[
        *Artifact bytes*\
        #text(size: 6.6pt)[`.sembook`, `.slbc`,\ `.bin`, `.dsig.cbor`]
      ],
      edge((0, 0), (0, 1), "->"),
      edge((0, 0), (1, 0), "->"),

      edge((2, 0), (3, 0), "->"),
      node((3, 0), fill: rgb("#eef4fa"), inset: 5pt, corner-radius: 4pt, width: 86pt)[
        *Consumers*\
        #text(size: 6.6pt)[Rust, Wasm, Solana, EVM]
      ],
      edge((1, 0), (2, 0), "->"),
      node((2, 1), fill: luma(246), inset: 5pt, corner-radius: 4pt, width: 132pt)[
        *Selected checks in* `check_lean_spec_lock.py`\
        #text(size: 6.6pt)[`--check` source locks and scanner · `--axioms` theorem dependencies · `--artifacts` theorem structure · `--kats` compiled vectors]
      ],
      edge((2, 1), (0, 1), "->", stroke: (paint: luma(120), thickness: 0.7pt, dash: "dashed")),
    )
  }),
  kind: image,
  supplement: [Figure],
  caption: [Single-source emission. The theorem and the emitter share a definition. The receiver checks the identity of the resulting bytes and the conditions under which the theorem applies.],
) <fig-verif-pipeline>

=== Which meaning travels with a program?

The artifact manifest pairs `zkHolSemBook` with `Deriv` through `zkHolSemBook_regions_sound`. Open the theorem in `PanZk/ZkLean/ZkHolBookSound.lean`. A successful entry at region zero, an empty carry, a committed theory tree, well-formed tables and the specified hashes figure among its premises. The result allows a collision or an empty-leaf preimage. Otherwise it supplies a checked derivation of the requested sequent under the theory axioms and a matching settled root. The receiver must approve those axioms. A perfectly valid derivation from a theory chosen by the sender could be useless.

For the upgrade examples of Chapter 7, run `lake exe zklean-upgrade-emit --check ../crates/panzk-zkvm/artifacts` in `panzk/lean` to compare the regenerated private witnesses, public statements and interfaces with pinned files. In the Rust integration suite, `zklean_upgrade_gate_trace_satisfies_pinned_circuit` exercises the resulting floor. A weak statement executes under its own weak policy and fails under the strong floor. Keep the policy pin independent of the packet.

Single sourcing also has a limit visible in Chapter 24. `flappyRunCircuit_sound` gives public words and `FlappyRunValid` from circuit satisfaction. The game embeds `flappy_run_v1.slbc`, which `emit-flappy-run` writes from `flappyRunSlbcBytes`. The theorem says nothing of the prover and the verifier that read the file, nor of what anybody does with an accepted run.

=== Two compiler theorems with different conclusions

In `PanZk/Zkvm/SemVmRefine.lean`, `compile_refines` starts from an enabled compiled region, positive cost below $2^64$, circuit satisfaction and `FieldSat`. Source evaluation using the trace's arguments, carry and replies reproduces the return, remaining fuel, status and effects log. This direction is useful for checking a supplied trace. A caller must still justify the replies and the starting state. The public read projection in `docs/notes/ReadProjection.lean` fixes the initial heap on the receiver's side. `raw_projection` characterizes the admissible routed reads and their enable masks. #link(<ch-compiler>)[Chapter 17] follows those obligations into a running compiler.

The EVM theorem compares two executions. In `Dreggference/Evm/VaultRefine.lean`, the list `dreggFiArtifacts` includes the portal, vault, bridge, Keccak and PikkuFold verifiers and the join-split vault. Given list membership, successful compilation, matching code in the frame and a running entry from `Jaune.enter`, `dreggFiArtifacts_refine_entered` equates the settled result of bytecode execution with the settled structured program result under `jaune`. The emitter in `Evm/EmitMain.lean` also has `extraArtifacts`. Check the theorem for the program in use. For instance `P3NativeRegular.joint_refines` gives `ExitObsEq` from an empty stack with matching code.

A compiler can faithfully implement a verifier that accepts the wrong statement. To establish a payment, inspect the arithmetic and acceptance predicate, the caller's scope and destination checks, the deployed code and the effect on live balances. To claim a fee, also supply a transaction and a host configuration. A local Osaka receipt answers that last question for its recorded execution.

== Finding the relevant proof tree

@fig-verif-roots maps the main packages used in Chapters 1–15. Every package is at Lean `v4.37.1` by its `lean-toolchain`; the figure leaves out `dsig-v2/lean-proximity`. The source scan includes `aikwua/lean`, which has its own `Axioms.lean` but no entry in `axiom_roots`. The built axiom gate follows that list. Some entries name a single import such as `PanZk` or `ClosedWorld.SovereignAgent`. Others, such as `SolanaLift.+`, select every module below a directory. A Veil check has its own evidence even when its module is imported.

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
    // the workshop's own packages
    rect((0.1, 0.1), (11.0, 5.4), radius: 0.18, fill: rgb("#fafcfe"), stroke: (paint: blue, thickness: 0.6pt, dash: "dashed"))
    content((0.3, 5.15), anchor: "west", text(size: 6.8pt, fill: blue)[Around the shared foundation])
    box-at((5.55, 2.7), 2.7, 0.95, [`dsig-v2/lean`], [shared foundation], rgb("#eaf0f6"), 0.9pt + blue)
    let sat = (
      ((2.0, 4.4), [`panzk/lean`], [kernel, `sem_vm`, `.zolean`]),
      ((9.1, 4.4), [`dreggference/lean`], [apps, EVM]),
      ((2.0, 1.0), [`hfhss/lean`], [FHE, DORAM]),
      ((5.55, 0.75), [`dragons-breath/lean`], [droplets, onion]),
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
    // aikwua has its own theorem checks
    content((9.1, 0.32), text(size: 5.9pt, fill: rgb("#8a2424"))[own axiom assertions])
    // packages that bring an outside project with them
    rect((11.5, 0.1), (15.7, 5.4), radius: 0.18, fill: rgb("#fbf8f3"), stroke: (paint: rgb("#7a4b1e"), thickness: 0.6pt, dash: "dashed"))
    content((11.7, 5.15), anchor: "west", text(size: 6.8pt, fill: rgb("#7a4b1e"))[With outside packages])
    box-at((13.6, 4.0), 3.8, 0.95, [`solana-lift/lean`], [`Svm`, `trjitt`], white, 0.7pt + luma(60))
    box-at((13.6, 2.1), 3.8, 0.95, [`veil/`], [`verse-lab/veil` at `b14c7a61`], white, 0.7pt + luma(60))
    box-at((13.6, 0.75), 3.8, 0.75, [`lean-smt` + `cvc5`], [SMT back end], rgb("#f3eef9"), 0.6pt + rgb("#5b3f86"))
    line((13.6, 1.62), (13.6, 1.14), stroke: 0.7pt + rgb("#5b3f86"), mark: (end: ">", fill: rgb("#5b3f86")))
  })),
  kind: image,
  supplement: [Figure],

  caption: [Selected proof packages and their dependencies. The arrows point to libraries. Gate coverage follows the manifest and imported modules.],
) <fig-verif-roots>

The map covers selected roots. For example, `dsig-v2/lean-proximity`, `dsig-v2/lean-real` and `hfhss/lean-real` have separate Lake configurations with Mathlib dependencies. The short-close and settlement models in `docs/notes` also need their own checks. To locate a claim, find the declaration, its enclosing namespace, its imports and the command that builds or exercises it. Counting files or theorem names misses each of these distinctions.

#rationale("What the second model buys")[
  For the Public Operatorless Agent, `reserve_never_touched` starts in a good state. For any mind the treasury keeps at least the lesser of its starting balance and the reserve. Under `OneThought`, `episode_output_unique` compares two successful cranks of the same cut. Veil's model checker searches runs of the same `step` function to a bounded depth, and has to find a run for each of eight planted faults. `#guard` evaluates known answers in Lean, and `#tooth` marks negative controls. A second model in another language would have to be kept in agreement by hand; a search over the definition itself does not.
]

== Mechanization ledger

The middle column names selected declarations and the conclusions to look for. Each row also gives a way to tell whether a stronger interpretation would be justified. Module names are searchable within the package shown. Read all binders before applying a result to a new profile.

#{
  show raw.where(block: false): it => {
    let s = it.text
      .replace("_", "_\u{200b}")
      .replace("/", "/\u{200b}")
      .replace(".", ".\u{200b}")
      .replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
    text(font: "DejaVu Sans Mono", size: 7.3pt, fill: luma(28), hyphenate: false, s)
  }
  manual-table(
    (87pt, 1.2fr, 1fr),
    [*Chapter and source*], [*Checked statement*], [*Question at the boundary*],
    [*1–2* · `panzk`\ `Lair`, `PrefixUmem`],
    [`emit_preserves_historyUnique` keeps the recorded sequence numbers distinct and below the next counter. `getAt_setAt_disjoint` protects a disjoint read through a successful write.],
    [Who keeps the latest head after a restart? An old copy of the latch can satisfy its local invariant.],
    [*3* · `panzk`\ `Bushel/Meta`],
    [`upgrade_never_bricks` preserves modeled exits. `ratchet_chain_length_le_initial_measure` bounds the length of a decreasing chain.],
    [Does the class supply a live situation and its witness? Dead code passes refinement alone.],
    [*4* · `panzk`\ `Soonvar`],
    [`resolve_prevents_second_resolve` refuses a second resolution on the returned table. `fireOnEvent_stays_active_and_blocks_replay` advances a standing trigger and refuses the same event.],
    [Can a restart recover both the trigger cursor and the associated state change? Replay the same event across that cut.],
    [*5* · `panzk`\ `Bushel/Meta`],
    [`no_dual_spend_window_across_anchors` gives equality of domains for two enabled transitions in a reachable migration state.],
    [`one_phase_migration_double_spends` enables both domains when the destination goes live while the source remains live. Who authenticates the freeze?],
    [*6* · `panzk`, `dsig-v2`\ `SemVmRefine`, `UniformZkVerifySound`],
    [`compile_refines` relates satisfying traces to evaluation. `uniformZkVerify_sound_extracts_sat` extracts a witness above the acceptance bound given honest list members, BaseFold soundness, no trace collision and binding of four terminal evaluations. The multiplier and lookup sumcheck bounds are proved here.],
    [One accepted receipt gives no measurement of that mass. Where are the verifier coins, replies and initial heap bound?],
    [*7* · `panzk`\ `ZkLean`],
    [`rankedTable_sound` lifts local validity through ranked dependencies. `zkHolSemVm_exports_sound` derives a checked export relative to the DAG's axioms.],
    [Change an allowed axiom or the goal. Does the receiver still check the intended theory and sequent?],
    [*7* · `panzk`\ `AgileVerifier*`],
    [`genealogy_chain_sound` leads the state behind an account's last root back to its first by steps within the floor, or names a bad challenge or a second preimage. `agile_admits_consistent_below_three` needs a proof in the specified environment using only `Prop`, `Type` and `Type 1`.],
    [Which labels does the identity permit? Each is an assumption about an outside verifier.],
    [*8* · `panzk`\ `SolanaSquaredBook`],
    [Barring a hash clash or a zero digest, `settles` gives a ledger run from the specified book run, state and crossings. For a reachable vault and corresponding ledger, `windout_solvent` bounds outstanding deposits, exits and balances by its lamports.],
    [The public Devnet vault is Rust, compared with the model by tests. Does every claim that a batch leaves get checked?],
    [*8* · `solana-lift`\ `Vault/ProgramWorld`],
    [Given `Names` and `Life` for the emitted program, fewer than $2^36$ runs and clock below $2^62$, `the_closed_world` gives reachable vaults and matching records, or a hash collision, zero digest or claim clash.],
    [Which file is deployed? What does the runtime do with it?],
    [*23* · `dreggference`\ `TabEscrow`],
    [`never_overpays` equates paid value to settled ticks times price and bounds it by the deposit. `refund_conservation` adds the returned refund to recover the deposit.],
    [The refund equation requires an actual refund in the modeled run. A pending claim or a vanished submitter can leave the tab open.],
    [*9* · `dreggference`\ `ObliviousNaming`],
    [`one_time_pad_query_pRHL` gives equal observer mass for two bucket queries under a one-time pad.],
    [The RLWE lookup needs a separate assumption that its masks look uniform. Does the observer also see timing, retries or the selected network endpoint? Add those observations before applying a privacy claim.],
    [*10* · `dsig-v2`, `dreggference`\ `PqPtlcUnboundedHops`, `InterchainConservation`],
    [`ptlc_verified_hop_link_atomic_extract_or_msis` relates verified linked hops to extraction or a short vector. `multichain_value_conserved` is a separate state invariant.],
    [Which observations place the two settlements on admitted histories? An algebraic linkage supplies no chain finality.],
    [*11* · `panzk`\ `ZkTlsProvenance`],
    [`threshold_discharge_provenance` binds the claimed response to the protocol assumptions or a named bad event. `tooth_repeated_signer_refused` rules out duplicate signers.],
    [Can the claimant control the threshold or receive keys early? A signed injected record is possible in the countermodel above.],
    [*12* · `dsig-v2`\ `BeltWal`, `CutTheHash`],
    [`no_leaf_twice_across_crashes` holds from any first state. `abort_exact` gives surviving signatures the lone signer's distribution.],
    [Is the checkpoint kept where the disk's owner cannot roll it back?],
    [*12* · `panzk`\ `SlotEncryption`, `SuccinctOpening`],
    [`twin_block_stays_sealed` bounds the keys that another batch gets. `honest_never_voided` protects a well-formed order.],
    [How many members are corrupt, and does each keep one key set to one locked batch?],
    [*15* · `panzk`\ `Samasika/*`],
    [Given `Rule` and `Pivots`, `Run.theorem2` gives the four chain properties. In `conflict_convicts`, two diverging final chains convict more than a third of one table’s stake.],
    [Does each winning producer see the honest blocks at least four slots old? The probability of the counts is a separate file.],
    [*15* · `panzk`\ `SovereignAgent`],
    [For one cut, `episode_output_unique` needs `OneThought`. From a good state `reserve_never_touched` holds for every mind.],
    [A producer can keep a block to itself and pass over its draw, at the price of the block.],
    [*13* · `dreggference`\ `ZivCanonicalMatmul`],
    [`ziv_cross_hardware_bit_deterministic` gives identical canonical rounding for two evaluations with valid error bounds about the same exact result.],
    [Who checked the intervening nonlinear operations? Omitting SiLU passed the isolated matrix checks in `docs/notes/nonlinear-replay.md`. Full replay exposed the changed tensor.],
    [*14* · `dragons-breath`\ `CauchyRampAndFloors`],
    [`cauchy_ramp_disjoint_t_privacy` covers the specified disjoint evaluation points for a coalition within its share limit.],
    [Count everything the coalition receives across retries and roles. Component privacy alone gives no malicious security theorem for an entire inference run.],
    [*24* · `dsig-v2`, `aikwua`\ `StreamingVoleAndKkt`, `StateChain`],
    [`causal_vole_tick_mask_hiding` assumes uniform masks. `stateChain_multi_epoch_sound` concerns telemetry accounting under the modeled checks.],
    [Deriving the masks from short seeds by LPN expansion needs a computational argument. Does the byte verifier enforce the descriptor, and where is the enrolled signature checked?],
  )
}

== Composing evidence across boundaries

Two sound checks can leave a gap if they refer to different requests, histories or moments in time. A receiver should be able to point to the value that joins each pair. In the Powercall example in `docs/notes/powercall-evidence.md`, sibling requests had identical arguments and identical statement and output digests. The proof for one failed under the other's pending form. Test the converse too. Two different proofs can justify the same single-use effect.

#figure(
  manual-table(
    (92pt, 1fr, 154pt),
    [*Receiver asks*], [*Bind before accepting*], [*Negative control*],
    [Is this my result?], [The approved program, inputs, public outputs and pending form.], [Swap sibling proofs with equal output digests.],
    [Is it still usable?], [The live handler, scope, current head, expiry and owner authorization.], [Restore an earlier image or use a superseded handler.],
    [What changes once?], [A consumption key for the approved effect and an atomic state change in the same ordering domain.], [Submit two valid encodings concurrently, then retry after losing the reply.],
    [What can I recover?], [The authenticated outcome, retained private opening and independently obtained current state.], [Remove the issuer, supply the other branch's root or withhold a spent lookup.],
  ),
  kind: image,
  supplement: [Figure],
  caption: [Following a result into use. Each row asks for additional evidence. A failed recovery may leave a valid payment inaccessible.],
) <fig-verif-trust>

#link(<ch-recursion>)[Chapter 18] illustrates the third row of @fig-verif-trust. A receiver experiment on the retired terminal DAG formats (SDG1 and SDG2) verified one approved history with a trusted native binary. It used the full graph statement as the SQLite key. Two fresh processes raced and recorded one checkpoint. A changed child passed the statement check and failed native verification. The checkpoint covered that database. As recorded in #link("https://github.com/emberian/dregg-winter-workshop/blob/227105f14228f909ced6cce75d3538d105d1218d/docs/notes/receipt-terminal.md")[`docs/notes/receipt-terminal.md`] at revision `227105f142`, the driver set `evmAuthorized` to false. A second database, rollback or a payout after the commit needs its own treatment.

=== Privacy and post-quantum claims

Attach a security claim to a game, adversary, parameter set and view of the transcript. In `SuccinctOpening.lean`, `rate32_query_soundness_lt_2_neg_128` bounds the 134th power of the passing fraction by $2^(-128)$ for every positive even subgroup size. This is the unique-decoding calculation for 134 independent uniform column draws at rate $1\/32$. It says nothing of the hash that picks the columns, nor of any other proof in this book. Recheck the proximity regime, hash model and budgets for each schedule (#link(<appB-rs-whir>)[Appendix B]). A reduction to a short vector likewise depends on the chosen lattice instance (#link(<app-lattices-pq>)[Appendix C]). Follow the entire route through custody, authorization and any foreign signatures before assigning a security level to a payment.

For hiding, `uniform_whole_proof_prhl_zero_dist` equates the distributions of the modeled interactive ZKU1 view for two valid witnesses at fixed verifier coins under its mask and coupling hypotheses. The statement audit still lists `PadKernelReachesCoupling` for the shipped coupling as `to prove`. The view includes opened pads, claim coupling, sumcheck polynomials and fold information. Applying this argument to the serialized noninteractive proof requires accounting for the actual commitment openings and Fiat–Shamir transcript. A concrete failure in the same file, `tooth_pad_null_lt_five_prhl_maximal_dist`, gives a distinguishing view for a deficient mask construction. For another example, `MixedLaneDisclosure.counterexample` exhibits two tables with equal diagonal claims and equal mixed scalar whose additional projected measurement differs for every mixing challenge. Giving a verifier one extra measurement can change the privacy question.

The historical browser route in #link(<ch-browser>)[Chapter 19] has its own analysis in `dreggference/lean/Dreggference/Evm/P3Hiding.lean`. For one fixed tape, `s03_tape` gives equal view multiplicities for a non-Boolean first challenge, linear maps, a checked column certificate and a full enumeration of the coins. In `P3HidingOpening.lean`, `s03_hiding` and `exit_hiding` supply the maps for their respective layouts. Both still require the certificate check. `released` equates the packets a linked prover releases with those of a sampler that reads the public fibers only. `retries` preserves the multiset of observations of bounded, ordered attempts when both implementations satisfy the screening model over a complete uniform coin space. `untilHit` treats a finite adaptive classical observer until a hidden query. The accompanying argument in `p3-salted-simulation.md` uses ideal randomness and classical oracle hybrids. Applying it to seeded wallet code needs the implementation link, the randomness argument and the actual screening policy. Witness indistinguishability in that model leaves efficient simulation and quantum observers open. At revision `818992368`, the since-removed `dreggference-p3` crate screened both S03 and ExitP before release and had opening replay tests for both. Those tests sampled the link to the implementation. The local rate-5 two-recipient and change run in `p3-salted-joint.md` predates that and omitted the check. Its successful withdrawals test recovery and settlement.

=== Finality, recovery and production

#invariant-box("A resumed search keeps the same history")[
  Fix one order and an ordered chain with a persistent fill marker. In `docs/notes/ResumedSettlement.lean`, `exclusive_after_restart` rules out both a timely committed fill and a later empty marker reached by resumed searches from the same tip. Page boundaries may differ. The theorem `control` shows why the history matters. At time two one fixture commits the fill and the other reverts. At time three only the second can answer “empty”. Authenticating the selected tip and the interpretation of receipt and storage bytes remains the receiver's job.
]

#link(<ch-foreign>)[Chapter 20] follows that problem across hosts. In the private Osaka replay of archived local Agave orders, `BankGate` itself holds publication authority. A direct publication from the earlier signer fails. The recorded profile assumes valid execution and one enrolled validator with all stake, uses a BLS certificate and restricts the deployment and epoch. The WebAuthn order run uses a separate trusted RPC publisher. Transferring the bank checks from one report to the other would change who authorized the payment. See `docs/notes/solana-bank-gate.md`.

For a purchase in #link(<ch-purchase>)[Chapter 21], keep evidence of the requested work, the buyer's spending authority, the accepted bill and the worker's collection separate. The theorem `recovered_balance` in `docs/notes/MarketAllocation.lean` starts with actual funds covering the reservation and an approved award with ticks within bounds. Change plus refund equals initial funds less earned payment. Substituting the buyer's spending cap for initial funds can satisfy a budget check while predicting the wrong balance. In `docs/notes/market-native.md` a worker can collect after the buyer leaves using retained local records. A copied old directory can fork that history. Check that the buyer can reopen the result and reconcile change against an independently retained head.

Finally, #link(<ch-operations>)[Chapter 22] distinguishes the installed services from these local experiments. `/health` checks that a process answers. Read each service’s `/ready` handler to see which further conditions, if any, it checks. To substantiate a production payment, identify the actual network, approved deployment, verifier keys, ordering authority and transaction, then recover the intended output under the recipient's own credentials. An operator can keep a service running while every one of those questions remains unanswered.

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
    [[BMRS20] J. Bonneau, I. Meckler, V. Rao, E. Shapiro, "Coda: Decentralized Cryptocurrency at Scale", IACR ePrint 2020/352, 2020 (Ouroboros Samasika is its section 7).],
    [[BM69] E. R. Berlekamp, _Algebraic Coding Theory_, McGraw-Hill, 1968; J. L. Massey, "Shift-Register Synthesis and BCH Decoding", IEEE Trans. Inf. Theory 15(1), pp. 122–127, 1969.],
    [[BS23] W. Beullens, G. Seiler, "LaBRADOR: Compact Proofs for R1CS from Module-SIS", CRYPTO 2023.],
    [[Can01] R. Canetti, "Universally Composable Security: A New Paradigm for Cryptographic Protocols", FOCS 2001.],
    [[CCXY18] I. Cascudo, R. Cramer, C. Xing, C. Yuan, "Amortized Complexity of Information-Theoretically Secure MPC Revisited", CRYPTO 2018.],
    [[CDHZ25] A. Chiesa, Z. Di, Z. Hu, Y. Zheng, "How to Prove Post-Quantum Security for Succinct Non-Interactive Reductions", #link("https://eprint.iacr.org/2025/2166")[IACR ePrint 2025/2166], 2025.],
    [[CHH+17] L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, P. Schneider-Kamp, #link("https://arxiv.org/abs/1612.02353")["Efficient Certified RAT Verification"], CADE 2017.],
    [[CS25] E. Crites, A. Stewart, "On Reed–Solomon Proximity Gaps Conjectures", IACR ePrint 2025/2046, 2025.],
    [[CWYZ26] A. Chiesa, G. Weissenberg, E. Yogev, K. Z. Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", IACR ePrint 2026/2863, 2026.],
    [[Dia25] B. E. Diamond, "Zero-Knowledge Polynomial Commitment in Binary Fields", IACR ePrint 2025/1015, 2025.],
    [[Dij76] E. W. Dijkstra, _A Discipline of Programming_, Prentice-Hall, 1976.],
    [[DKT26] Q. Dao, S. D. Kominers, J. Thaler, "Reed–Solomon Codes Beyond Johnson: Efficient Decoding and Smaller Cryptographic Proofs", #link("https://eprint.iacr.org/2026/2056")[IACR ePrint 2026/2056], 2026.],
    [[DP24] B. E. Diamond, J. Posen, "Polylogarithmic Proofs for Multilinears over Binary Towers" (Binius), IACR ePrint 2024/504, 2024.],
    [[DTW26] Q. Dao, J. Thaler, E. Wambsgans, "Hotwire: Linking zkVM Tables without Fingerprints", #link("https://eprint.iacr.org/2026/3226")[IACR ePrint 2026/3226], 2026.],
    [[EA25] A. Evans, G. Angeris, "The Accidental Computer: Polynomial Commitments from Data Availability", IACR ePrint 2025/918, 2025.],
    [[EMA25] A. Evans, N. Mohnblatt, G. Angeris, "ZODA: Zero-Overhead Data Availability", IACR ePrint 2025/034, 2025.],
    [[FIPS203] NIST FIPS 203, "Module-Lattice-Based Key-Encapsulation Mechanism Standard" (ML-KEM), 2024.],
    [[FIPS204] NIST FIPS 204, "Module-Lattice-Based Digital Signature Standard" (ML-DSA), 2024.],
    [[FIPS205] NIST FIPS 205, "Stateless Hash-Based Digital Signature Standard" (SLH-DSA), 2024.],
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
    [[Kup13] L. Kuper, R. R. Newton, "LVars: Lattice-Based Data Structures for Deterministic Parallelism", FHPC 2013.],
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
    [[Win87] G. Winskel, "Event Structures", _Advances in Petri Nets 1986, Part II_, LNCS 255, pp. 325–392, 1987.],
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
