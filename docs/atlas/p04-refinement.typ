#import "style.typ": *

#let rep(ideal, real, thm) = (mono(ideal, size: 12pt, c: c-vat.darken(10%)), text(size: 13pt, fill: muted, sym.arrow.r), mono(real, size: 12pt), text(size: 11.5pt, fill: muted, thm))
#let verdict(name, c, when, body) = box(width: 100%, stroke: (left: 4pt + c, rest: 0.8pt + faint), radius: 3pt, inset: 9pt, fill: tint(c, a: 95%),
  stack(spacing: 6pt, [#text(size: 14.5pt, weight: "bold", fill: c.darken(15%), name) #h(6pt) #text(size: 11.5pt, fill: muted, when)], text(size: 14pt, body)))
#let hc(name, locus, c, body) = (
  stack(spacing: 4pt, mono(name, size: 13pt, c: c.darken(15%)), text(size: 12pt, fill: muted, locus)),
  text(size: 14pt, body))

#let p04 = [
  #header(4, [`RefinementContract`: how untrusted hosts realise the meaning], [What the cryptography must deliver for a run on untrusted hosts to be a run of `IdealVatWorld`. Structural lemmas are proved; cryptographic facts enter as typed hypotheses, never as axioms.], part: "I · Meaning")
  #grid(columns: (1fr, 1fr, 1fr), column-gutter: 12pt,
    panel("Representation", c-vat, tag: live, ht: 446pt, sub: [`RealizesMem C v t := eraseBlinds t = commitView C v`. `RealizesVat` adds root equality and slice presentation.],
      stack(spacing: 10pt,
        grid(columns: (auto, auto, 1fr), column-gutter: 8pt, row-gutter: 13pt,
          ..(
            ("UmemValueTree", "UmemTree", "values become `LeafCommit`s"),
            ("hole", "blindSibling", "50 B · `realizes_blindFrame`"),
            ("MemOp", "ReanchoredFPU", "`realizes_memOp`"),
            ("sensory", "pcmCore", "`realizes_sensory`"),
            ("mergeSlices", "combineGrant", "exact units, `SlicesAdjacent`"),
            ("SaysSlice", "AuthGrant", "`sliceGrant_bounds`"),
          ).map(((a, b, c)) => (mono(a, size: 13.5pt, c: c-vat.darken(10%)), [#text(fill: muted, sym.arrow.r) #h(2pt) #mono(b, size: 13.5pt)], text(size: 13pt, fill: muted, eval(c, mode: "markup")))).flatten()),
        note(size: 14pt)[*Root binding.* Two fully opened trees with one root realise the same memory, or a hash or commitment collision is in hand (`realizes_root_binding`). A blinded tree depends on its frame only through the 50 B root (`blind_view_depends_only_on_root`).],
        note(size: 14pt)[*One write, one proof.* Under `SpineWordModel`, a realised `MemOp` satisfies exactly the relation the prefix-spine circuit proves, for every salt (`realizes_memOp_is_framed_transition`).])),
    panel("Contract 1 · integrity", c-vat, tag: live, ht: 446pt, sub: [`real_trace_extracts_ideal_or_slashes`: every accepted trace of a `RealSystem` gets one of three verdicts.],
      stack(spacing: 10pt,
        verdict("ideal", c-ok, [`immediateZk`, or a watched optimistic message], [The trace is a trace of `IdealStep`. Pure-ZK traces need no watcher and no data assumption (`real_zk_trace_extracts_ideal`).]),
        verdict("forfeits", c-bad, [refuted inside its window], [The false message's author loses at least `valueAtRisk`; conservation still transfers (`real_trace_conserves_or_forfeits`).]),
        verdict("unwatched", c-dsig, [no watcher, or the data was withheld], [Nothing is promised. Under `honestWatcherWithin` and `dataAvailable` this verdict cannot occur (`real_trace_watched_extracts_ideal_or_forfeits`).]),
        note(size: 13.8pt)[*The ZK link.* `slab_circuit_knowledge_soundness_bridge` ∘ `prefixSpineSlabCircuit_sound`: an accepting proof above the `zkErr` floor yields a `FramedLeafTransition` (`zk_prefix_spine_extracts_framed_transition`). A ZK proof about an optimistic input does not launder it (`tooth_zk_does_not_launder_optimistic`).])),
    panel("Contract 2 · confidentiality", c-vat, tag: live, ht: 446pt, sub: [`real_view_noninterference` over the adversary's partial view `π_Adv` (`advPartial`), one carrier hop per unreadable region.],
      stack(spacing: 9pt,
        grid(columns: (150pt, 1fr), column-gutter: 9pt, row-gutter: 10pt,
          ..hc("ZkHiding", [`Locus.zk prover`], c-dsig, [the prover's witness. Carried by the HVZK slab and Catena provers (page 15).]),
          ..hc("RlweIndCpaD", [`Locus.fhe owner`], c-hf, [regions under the owner's homomorphic key: StreamReinsPIRe and C₁₂₇ (pages 5–6).]),
          ..hc("ShamirIndependence", [`Locus.mpc t cohort`], c-kg, [shares below the threshold: 3PC and threshold custody.]),
          ..hc("OpaqueHiding", [`opaqueFrame`], c-misc, [a frame nothing is computed on.])),
        note(size: 13.8pt)[*What it says.* Worlds agreeing on `π_Adv` agree on all public state; the views refine one root (`advPartial_refines`). Under a per-program `Unwinding`, agreement survives any schedule (`noninterference_along_trace`).],
        note(size: 13.8pt)[*Teeth.* A corrupt owner sees plaintext (`tooth_corrupt_owner_sees_plaintext`); a cohort reads at `t` (`tooth_threshold_cohort_reads_at_t`); a colliding hash breaks root binding.])))
  #v(10pt)
  #grid(columns: (430pt, 1fr, 1fr), column-gutter: 12pt,
    panel("Grades", c-vat, tag: live, ht: 376pt,
      kv(kw: 100pt, size: 14pt, gap: 8pt,
        mono("Locus"), [where a region is computed, so who sees its plaintext: `pub`, `zk P`, `fhe P`, `mpc t cohort`.],
        mono("NoiseGrade"), [tropical: sequencing adds, branching takes the max; `fits budget`. Mirrored in Rust by `C127TropicalNoiseCarrier` (`@ fhe(K; ν)`).],
        mono("CertGrade"), [`immediateZk`, or `optimisticWindow minBond windowSlots`. `join` takes the weaker bond and the longer window; a composite admits a value at risk exactly when every part does (`join_admits_iff`).])),
    panel("Assumed, as typed hypotheses", c-dsig, tag: assumed, ht: 376pt,
      stack(spacing: 9pt,
        kv(kw: 164pt, size: 13.8pt, gap: 6pt,
          mono("IntegrityCarriers"), [what the ZK extractor, the spine and the court deliver per accepted message: `zk_extracts`, `optimistic_extracts`, `cert_admits`.],
          mono("honestWatcherWithin"), [someone checks each optimistic message inside its window.],
          mono("dataAvailable"), [the watcher can obtain the bytes it must check.],
          mono("HidingCarriers"), [the four relations above, on sealed-region digests.],
          mono("SpineWordModel"), [ties the abstract `UmemHash` to the circuit's word-level node hash.]),
        text(size: 13pt, fill: muted)[The headline theorems depend only on `propext`, `Quot.sound` and `Classical.choice`. `scripts/check_lean_spec_lock.py` pins both spec files by SHA-256 (page 17).])),
    panel([Locked obligations · `VatProofs/`], c-warn, tag: flight, ht: 376pt,
      stack(spacing: 8pt,
        text(size: 14pt)[`VatProofs/CarrierInstances.lean` is being written against the locked statements:],
        kv(kw: 14pt, size: 13.8pt, gap: 5pt,
          [1], [`(prefixSpineSlabCircuit d).WF` and a `SpineWordModel` for the TurboSHAKE node hash; the converse of the framed-transition lemma needs the circuit's `hiZeroRow` canonicality exported.],
          [2], [`optimistic_extracts` and `cert_admits` from the court rules, with `forfeit` instantiated from the program's slash split (10 % finder, 90 % treasury).],
          [3], [The four `HidingCarriers`, and `Unwinding B A` per program.],
          [4], [CommonsMind in full: seal, beacon, lease, settle and upgrade as turns of `cmVat`.],
          [5], [Model gaps: multi-asset balances (`DeltaVec`), run-time fact delegation, a dynamic noise ledger, slice expiry.]))))
  #footer("panzk/lean/PanZk/Bushel/RefinementContract.lean (55 theorems, 5 teeth, no sorry, no axiom); VatProofs/CarrierInstances.lean; dsig-v2/lean Dsig/Piop/SlabExtractorBridge.lean; PanZk/Bushel/PrefixSpineSlabEmit.lean; hfhss dark-pouw c127_coeff_gemm.rs (C127TropicalNoiseCarrier).")
]
