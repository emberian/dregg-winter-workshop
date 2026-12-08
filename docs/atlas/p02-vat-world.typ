#import "style.typ": *

#let op(sym, name, body) = (
  align(center + horizon, text(size: 19pt, weight: "bold", fill: c-vat, sym)),
  stack(spacing: 6pt, text(size: 13.5pt, weight: "bold", name), text(size: 13pt, body)))
#let rule(name, who, body) = (
  mono(name, size: 13pt, c: c-vat.darken(10%)),
  text(size: 12pt, fill: muted, who),
  text(size: 13.2pt, body))
#let life(n, name, c, body) = box(width: 100%, height: 132pt, stroke: (left: 4pt + c, rest: 0.8pt + faint), radius: 3pt, inset: 9pt, fill: white,
  stack(spacing: 7pt, [#text(size: 11pt, weight: "bold", fill: muted, n) #h(4pt) #text(size: 15pt, weight: "bold", fill: c.darken(10%), name)], text(size: 12.8pt, body)))
#let atk(n, name, verdict, c, body) = box(width: 100%, height: 92pt, stroke: 0.9pt + faint, radius: 3pt, inset: 8pt, fill: white,
  stack(spacing: 6pt,
    [#text(size: 11pt, weight: "bold", fill: muted, str(n)) #h(3pt) #text(size: 13.5pt, weight: "bold", name) #h(1fr) #text(size: 10.5pt, weight: "bold", fill: c, upper(verdict))],
    text(size: 12.5pt, body)))

#let p02 = [
  #header(2, [`IdealVatWorld`: what a distributed actor program means], [The cryptography-free meaning: memory is a prefix-radix tree of values, it changes only through `MemOp`, and every rule is an executable partial function.], part: "I · Meaning")
  #grid(columns: (400pt, 1fr, 500pt), column-gutter: 12pt,
    panel("A vat, a world", c-vat, tag: live, ht: 428pt,
      stack(spacing: 11pt,
        kv(kw: 96pt, size: 13.2pt, gap: 4pt,
          mono("mem"), [`UmemValueTree`: prefix-radix tree of values],
          mono("slices"), [linear `SaysSlice` budget, conserved per issuer],
          mono("facts"), [static read-only `SensoryMount`s],
          mono("balance"), [one conserved asset (a `Nat`)],
          mono("status"), [`running`, or `suspended holeId expectedPort expiryEra onTimeoutFallback`],
          mono("hosts"), [who may run its turns; `[]` means anyone],
          mono("mailbox"), [prefix of its confluent `joined` leaf],
          mono("floorReserve"), [no step takes `balance` below it]),
        line(length: 100%, stroke: 0.8pt + faint),
        kv(kw: 96pt, size: 13.2pt, gap: 4pt,
          mono("world"), [`era`, `vats`, `soup`, `pending`, `treasury`],
          mono("Envelope"), [`origin dest port payload value slices expiry`; port 0 is every vat's confluent mailbox],
          mono("PendingClaim"), [`worker says[bonded(G, bond, Δt)] stmt`: bond, `valueAtRisk`, deadline, and the payout that waits]),
        text(size: 12.5pt, fill: muted)[A cut without a deadline and a fallback cannot be written: both are constructor arguments of `suspended`.])),
    panel([The memory algebra #h(4pt) #text(size: 12pt, weight: "regular", fill: muted)[`UmemPcm`: an Iris-style PCM over `PrefixUmem`]], c-vat, tag: live, ht: 428pt,
      stack(spacing: 9pt,
        grid(columns: (46pt, 1fr), column-gutter: 8pt, row-gutter: 13pt,
          ..op([!], [`pcmCore`: the persistent core, KeyKOS transitive _Sensory_], [Keeps read-only tables; folds every exclusive leaf to its 50 B digest. Idempotent, same root, and it refuses every `rwTwistPage` step. Ideal side: `sensory`, which turns each exclusive leaf into a `hole` (`realizes_sensory`).]),
          ..op([∗ F], [`blindSibling h`: a 50 B frame], [Composes with any subtree whose root is `h`. A strict frame-preserving update cannot change the root (`tooth_strict_fpu_forces_root_eq`), so each write is a Merkle-`ReanchoredFPU`: one exclusive leaf moves, every disjoint prefix is untouched (`realizes_memOp`).]),
          ..op([¡#sub[$union.sq$]], [`confluentJoin`: the zero-contention mailbox], [A join-semilattice leaf. Two distinct deliveries commute to the same world, to the same mailbox or not, whether or not the vat is suspended (`vat_confluent_diamond`).]),
          ..op([says], [`SaysSlice` / `AuthGrant`: linear budget], [A slice `[lo, hi)` of an issuer's units. Two slices merge only when `SlicesAdjacent`, with exact unit conservation (`combineGrant_unitIn_exact`); the hull of gapped slices would mint the gap (`tooth_gapped_says_hull_forges_units`).])),
        note(size: 12.5pt)[*Leaves.* `rw` · `ro` (the only duplicable kind) · `joined` · `sparse` · `sealed f` with `f` ∈ `opaqueFrame`, `localZk p`, `fheGraded owner ν`, `mpcThreshold t cohort` · `hole` (absent from this view).])),
    panel([Eleven rules #h(4pt) #text(size: 12pt, weight: "regular", fill: muted)[`IdealStep`]], c-vat, tag: live, ht: 428pt,
      grid(columns: (74pt, 50pt, 1fr), column-gutter: 7pt, row-gutter: 11pt,
        ..rule("turn", "host", [deliver one envelope; an accepted turn replaces the vat and emits envelopes; a refusal leaves the world equal]),
        ..rule("burst", "host", [local transaction: all its `MemOp`s commit, or none]),
        ..rule("confluent", "anyone", [join mail into the mailbox and deposit its value]),
        ..rule("suspend", "host", [turn that ends awaiting a reply: locks the whole vat]),
        ..rule("resume", "host", [the awaited reply arrives on the expected port]),
        ..rule("timeout", "anyone", [after `expiryEra`: unlock, deliver the fallback to self]),
        ..rule("post", "host", [bonded claim; refused when `bond < valueAtRisk`]),
        ..rule("finalize", "anyone", [true claim past its deadline pays out]),
        ..rule("slash", "anyone", [false claim inside its window: effect cancelled, bond forfeited]),
        ..rule("bounce", "anyone", [undelivered mail past `expiry` returns to its origin]),
        ..rule("tick", "anyone", [the era advances]),
        grid.cell(colspan: 3, v(2pt)),
        grid.cell(colspan: 3, note(size: 12.5pt)[*Over every trace.* Total value and each issuer's units are conserved (`idealSteps_conserved`); every reachable vat holds its floor reserve (`idealStep_preserves_inv`); `runActions` is sound for `IdealSteps`, so a trace is checked by running it.]))))
  #v(9pt)
  #grid(columns: (1fr, 1fr, 1fr, 1fr, 1fr), column-gutter: 9pt,
    life("LIFETIME 1", "Ephemeral", c-id, [`TurnYield.scratch` is produced by a turn and never stored. Programs differing only in scratch take the same turns (`ephemeral_scratch_unobservable`).]),
    life("LIFETIME 2", "Semipersistent", c-hf, [A burst commits everything or is `w → w` (`vat_local_abort_refines_id`). A refusal is the identity on the whole world (`vat_refusal_preserves_state`).]),
    life("LIFETIME 3", "Durable", c-dreg, [Accepted turns and cross-vat cuts. Ticks plus one timeout always free a suspended vat with state intact (`vat_suspended_no_permanent_lock`).]),
    life("OPTIMISM", "Watched or unwatched", c-warn, [`IdealStep` has post, finalize and slash only. A false claim finalising unrefuted is `UnwatchedStep`; the two coincide exactly under `HonestWatcherWithin` (`watched_step_is_ideal`).]),
    life("SLASHING", "Forfeiture, not restitution", c-bad, [The false effect never pays, the author loses a bond ≥ `valueAtRisk`; a tenth goes to the finder and the rest to the treasury. Nobody is paid `valueAtRisk`.]))
  #v(9pt)
  #grid(columns: (1fr, 1fr, 1fr, 1fr), column-gutter: 8pt, row-gutter: 8pt,
    atk(1, "Rerolling keeper", "forbidden", c-ok, [The stepper is not an input of `runTurn` (`commonsMind_any_keeper_steps`). Sampling randomness must arrive in the envelope or the state.]),
    atk(2, "State-withholding host", "contained", c-warn, [Blocks only its own vat's turns, bursts and claims. Deposits, peers' timeouts and bounces take no stepper.]),
    atk(3, "Peer vanishes inside a cut", "forbidden", c-ok, [`vat_suspended_no_permanent_lock`, `envelope_no_permanent_lock`; resume and timeout are never both enabled.]),
    atk(4, "Unrefuted false claim", "assumption", c-dsig, [Not an `IdealStep`. Excluded exactly by `HonestWatcherWithin`; the trace is `tooth_unwatched_false_claim_finalizes`.]),
    atk(5, "Under-bonded claim", "forbidden", c-ok, [`postStep` refuses `B < valueAtRisk`; otherwise a refuted lie costs 3 against a gain of 10 (`tooth_bond_below_value_at_risk`).]),
    atk(6, "Minting value, mail pump", "forbidden", c-ok, [No step changes total value or any issuer's total units (`vat_value_and_slice_conservation`).]),
    atk(7, "Writing through a mount", "forbidden", c-ok, [`vat_sensory_confinement`: nothing applies to a mounted view (`tooth_bang_leaking_rw_breaks_confinement`).]),
    atk(8, "Fabricated spine tip", "realisation", c-vat, [The ideal world has no roots to fabricate. Handled by `realizes_root_binding` and the ZK extraction on page 4.]))
  #footer("panzk/lean/PanZk/Bushel/IdealVatWorld.lean (sections 1-12 and the attack list), UmemPcm.lean (sections 1-4), PrefixUmem.lean. Model limits: one asset, static facts, slice expiry carried but not enforced, a List soup (no Mathlib). A false claim that outlives its window stays frozen in IdealStep.")
]
