# Survey frame: toward a logic of the cryptographic world computer

This is the shared frame for a survey of ember's research repos (obend, breadstuffs, minidregg,
fhegg, degg-research) and of the dregg-winter-workshop. It was distilled on 2026-12-10/11 from a long
discussion. The survey's question: **what has already been built, in fits and starts, toward a
dynamic epistemic logic (and the wider logic) of a cryptographic world computer, and what is
missing?** Map findings onto the frame below; where the code disagrees with the frame, say so —
the frame is a hypothesis, not doctrine.

## 1. The epistemic skeleton (the hypothesis to test hardest)

A world computer moves facts between knowledge modalities under adversarial conditions:

- **K_a φ, individual knowledge**: a proof makes a fact *transferable* (the verifier comes to know
  φ without trusting the prover). Zero knowledge: K φ without K w.
- **C φ, common knowledge**: consensus/finality manufacture an *approximation* of it.
  Halpern–Moses (1990, coordinated attack): common knowledge is unattainable over unreliable
  channels, so finality is always approximate, bought with synchrony, stake or probability.
- **D_G φ, distributed knowledge**: thresholds/MPC: what a group knows together.
- **Restricted knowledge**: encryption, hiding, membranes: who may know.
- **Knowledge at a time**: time-locks, commit–reveal, VDFs, lag-one finality: when.
- **Dynamic epistemic logic (DEL)**: how *actions* change who knows what. Public announcements
  (a ZK proof is an announcement that reveals only its truth), action models (private/semi-private
  events), declassification (a secret becoming known at a controlled moment). Hypothesis: nobody has
  built DEL as the logic of a world computer; ember has been carving toward it in fits and starts.

## 2. The structural-rule ladder (solid, with a physical bottom)

What a resource may be: reordered (exchange), copied (contraction), dropped (weakening). Each
forbidden rule costs something: timestamps (no exchange), permutation arguments (no contraction),
consensus (no commutativity, CALM), heat (Landauer: weakening costs kT ln 2), and quantum physics
forbids contraction and deletion outright (no-cloning, no-deleting). Double-spending is contraction;
a blockchain makes classical bits behave linearly. Graded/quantitative type theory (QTT: 0/1/ω),
linear logic, Lambek, Eₙ operads (E₁ associative … E∞ commutative; braided E₂ = reorder but
remember how) are the languages of this ladder.

## 3. The ten ingredients of a cryptographic world computer

1. **Representation**: commitments; five kinds of opening: derivative (one-hole contexts: Merkle,
   KZG quotients), dual (functional openings: sum-check, MLE evaluation; one-hot pointer = dual
   vector of a position), fold (homomorphic monoid images: multiset hashes, grand products, LogUp,
   Ajtai), morphism (openings *between* commitments: consistency/update proofs, folding,
   accumulation), proximity (codes + spot checks).
2. **Checking**: structural rules choose the argument; expansion (codes, Cayley graphs, HDX) and
   *late randomness* (challenges drawn after binding) do the amplifying; concentration of measure.
3. **State and time**: morphisms between commitments, deferred openings, conditional finality.
4. **Knowledge**: the epistemic skeleton above, including declassification.
5. **Availability**: validity ≠ availability; data-availability sampling = locally testable codes
   at network scale; information a future verification needs cannot be compressed away.
6. **Authority**: capabilities with their own grades (copyable rights, linear assets, attenuating
   delegation, affine one-shot tickets).
7. **Physics**: which structural rules nature grants, which the system pays to forbid.
8. **Economics**: proofs give safety, never liveness; incentives buy liveness (FLP).
9. **Meaning**: specifications, intents, refinement; the human-legible statement is the last
   trust boundary (drift = two faithful implementations of two meanings).
10. **Trust roots and federation**: Gödel/Löb/Thompson: no system verifies its own soundness;
    upgrades as proved morphisms between verifiers; translation between machines' logics.

Candidate unifying languages surveyed: Poly (polynomial functors: data, derivatives, interaction,
wiring), linear HoTT (parametrized spectra; Goodwillie derivatives), session/choreographic types,
game semantics, resource theories (Coecke–Fritz–Spekkens; Broadbent–Karvonen composable crypto),
guarded/clocked type theory (▷ = later: late randomness, lag-one), multimodal/information-flow type
theory, sheaf semantics (local-to-global; LTCs as sheaf cocycles), algebraic effects and handlers
(sem_vm coprocessors as handlers).

## 4. Report format (every lane)

Write `/Users/ember/dev/dregg-winter-workshop/docs/foundations/survey/<lane>.md`:
1. **Inventory**: what exists in your area relevant to the frame, with `file:line` and the exact
   statements of key definitions/theorems (copy them; do not paraphrase what a theorem says).
2. **Map onto the frame**: which modalities, structural rules and ingredients it realizes, and how
   deeply (definitions only? theorems? executable? used by real code?). Separate what you read [R]
   from what you infer [I].
3. **Fits and starts**: recurring ideas that appear in several places half-built; ideas that were
   abandoned and why (git log, docs history); contradictions with the frame.
4. **Gaps**: what the frame predicts should exist and does not; what your area has that the frame
   lacks (the frame is incomplete; say what it is missing).
5. **The three most important things** a synthesis should take from your area.
Be specific, cite, and be honest about depth (a definition with no theorems is a sketch; a theorem
nothing uses is research; a checked artifact on a real path is engineering).
