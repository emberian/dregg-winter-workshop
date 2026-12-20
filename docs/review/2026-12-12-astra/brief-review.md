# Brief for an outside reviewer: a hostile read of three days of protocol change

Written 2026-12-12 by the workshop's coordinating agent, for a reviewer who has only a clone of this
repository. You edit nothing on `main`. Your output is one report file per target, appended as you
go, under `docs/review/2026-12-12-astra/`, and each finding as a failing test or a precise argument
with file and line. Deliver them the way your own coordinator directs.

## What this repository is, in five lines

A proof system and the programs on it. One committed bit table (`dsig-v2/crates/dsig-slab`);
sub-protocols ("coprocessors") that reduce their checks to evaluation claims on the table; one claim
batch; one polynomial-commitment opening, `BinPcs` (`dsig-v2/crates/dsig-binfield/src/pcs.rs`): a
BaseFold-style opening of an additive Reed-Solomon code in characteristic 2, folded with the affine
combiner of arXiv 2611.15128 inside the Johnson radius, challenges in `GF(2^320)`. On it, a
"semantic zkVM" (`panzk/crates/panzk-zkvm/src/sem_vm.rs`; Lean in `panzk/lean/PanZk/Zkvm/`): one row
per function call, rows joined through typed ports. Constraint systems are authored in Lean and
emitted. The security policy is in `dsig-v2/crates/dsig-binfield/src/accounting.rs`: at most 2^-128
after 2^64 queries classically, and a QROM bound. `docs/map/MAP.md` is the map.

In three days about 200 commits changed the protocol. They were checked by tests, by Lean where it
exists, and by the agents that wrote them. The one adversarial read so far (of the hiding mode) found
a leak. Nothing below has had independent eyes. Find what is wrong.

## Rules of the review

- A finding is a concrete sequence that makes a false statement verify, or lets a verifier learn what
  a proof should hide, or a statement in Lean that says less than its name, shown with the file, the
  line, each step, and who gains. An invented finding is worse than none. Say plainly what you
  checked and found sound, and what you did not reach.
- Known and not findings: the opening's query phase rests on an unproved proximity hypothesis
  (`CWYZ26_AffineBaseFoldSound`; `dsig-v2/notes/proximity-lean.md` section 6); Fiat-Shamir is applied,
  not derived; no theorem composes coprocessor checks, claim batch and opening
  (`dsig-v2/notes/explore-pcs.md` section 11); the hiding mode has no Lean simulator for what ships;
  everything in `panzk/docs/DRIFT_LEDGER.md`. A consequence of one of these that nobody has written
  down is a finding.
- Never run an unfiltered `cargo test -p <crate>`: name the tests. Some suites take hours and tens of
  gigabytes. `scripts/fast_gate.sh` lists the quick named checks.

## Target 1 (most urgent): the wire format about to be switched

`dsig-v2/notes/wire.md`, all of it; section 0a is what the owner approved and section 9 is the plan
being executed now. The flip has not happened: a finding here is cheapest today.

- **The transcript without labels or lengths** (2.1 to 2.5; Rust `dsig-v2/crates/dsig-field/src/duplex.rs`;
  Lean `dsig-v2/lean/Dsig/Emit/Duplex.lean`). The claim is that a "schedule" exists: what is absorbed
  or drawn next is a function of what was absorbed before, so distinct message sequences give
  distinct sponge inputs. The note checked that premise on three traced proofs, not coprocessor by
  coprocessor. Read every prover and verifier in `dsig-v2/crates/dsig-slab/src/`, `dsig-keccak-gkr`,
  `dsig-twist`, `dsig-ring-switch`, the hiding openings (`zk_ligero.rs`, `zk_basefold.rs`), and the
  prime-field and lattice protocols that speak on a binary proof's transcript (2.4), for a message
  whose length or kind the prover controls without a count absorbed first, or a branch on a value
  that is not yet bound. Rejection-sampled challenges draw a variable number of words: does the
  schedule still exist?
- **What stops being absorbed** (2.3). The claim batch will absorb claim values and not points; an
  opening inside a proof will bind neither root nor parameters nor claim again. Find a claim point,
  a weight, an index or a shape that the prover chooses and that would then be bound by nothing.
  Candidates the note itself names: the hiding mode's linear queries and the word claim's indices
  and coefficients ("only if the prover chooses them").
- **The header** (2.3) and cross-protocol separation now that labels are gone: two protocols, programs,
  shapes or modes whose headers coincide. The rule added after the note: an opening inside a proof
  starts on a block boundary.
- **The canopy-path encoding** (3.3): that it accepts exactly the leaf sets the merged encoding
  accepts, including repeated queries and the top levels sent once.
- **The 384-bit accounting** (4.3; `dsig-v2/notes/wire/accounting.txt`): the arithmetic, and whether
  any term of the envelopes was left at 400 bits by reasoning rather than by computation. Related:
  the list-decoding charge of `explore-pcs.md` section 11.

## Target 2: what landed in the transparent machine

- **Ports as rows** (`4eac8a8f`): `dsig-v2/crates/dsig-slab/src/pointer_link.rs`, Lean
  `dsig-v2/lean/Dsig/Piop/PointerLinkRows.lean` and `PointerLinkBatch.lean`, note
  `dsig-v2/notes/pointer-link.md` section 10. The port index is now a variable of the link's
  sum-check and the port list a public gather. One departure from the design: a row of no port holds
  zero and the mirror check weights by the rows that are ports. No single Lean statement covers
  `PointerLinkCo::verify`.
- **Reads without a lookup** (`f11bdcc0`, `066c4c3a`, `6d88cd81`): fixed-offset, fixed-row,
  cross-region and public-table reads (`adjacent_link.rs`; `panzk/lean/PanZk/Zkvm/PortChecks.lean`;
  `dsig-v2/notes/ports.md` sections 12 to 16). A rule was found by forgery: a read by position
  guarantees only "some valid row there". Find the next instance of that class in the verifier
  program (`SemVmTranscript.lean`, `SemVmQueryPhase.lean`) or in a test program.
- **The statement names the program by a digest** (`86009698`): `sem_vm.rs` `statement_bytes`, the
  slab's `bind`, `SemVmBookDigest.lean`. No coprocessor of `sem_vm` absorbs a description any more.
  What is now bound only through the digest, and is everything a verifier uses actually determined by
  the digested bytes (port lists, public tables, entry circuits, the hash kind, the layout)? Is the
  encoding injective (no Lean decoder exists)?
- **Hosted circuits** (`9dad3bc6`): `SOp.block` in `SemVmRegionsEmit.lean`, `SemVmRefine.lean`,
  `SemVmChaCha.lean`. A region's rows contain an emitted circuit; the reply is held to the circuit's
  relation. No theorem ties the ChaCha20 model to RFC 8439, and the region's trap is tested, not
  proved.
- **The verifier as a program** (`SemVmTranscript.lean`, `SemVmQueryPhase.lean`;
  `dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean` is its specification): each compiled row computing the
  model's step is tested on 51 cases, not proved. Find a proof the model refuses and the program
  accepts.

## Target 3: the hiding mode's new shape

`dsig-v2/notes/hiding.md`, all of it.

- **The layer** (`461f2f01`, `bc883592`): `dsig-v2/crates/dsig-slab/src/hidden.rs`, `run_hidden` in
  `zk.rs`, Lean `dsig-v2/lean/Dsig/Crypto/HiddenAlgebra.lean`. Every value a prover sends is padded
  from a committed bank; the verifier's checks become linear queries on the bank; products cost
  extra slots. Attack soundness (a pad reused, a product check skipped by shape, a hidden value
  treated as public) and zero knowledge (what the shape, the queries and their number reveal).
- **The single hiding opening** (`15b82cba`, `42225023`, `5a752377`): `pcs_uniform.rs`,
  `pcs_fiber_pads.rs`, Lean `OpeningMask.lean`, `FiberPads.lean`; hiding.md sections 5 and 5.5. The
  transparent opening run on a table with uniform rows and a pad block, the code on a coset. Before
  the first fold the opening sends 440 words that no uniform row has masked; the design has the
  prover check that its uniform words explain the view at the coins it drew, and re-draw otherwise.
  Does that check depend only on public values, as claimed? Does conditioning on it bias anything?
  The stage-0 leaves are unsalted: is "256 bits of entropy from nine rows" right? The Lean states
  three conditions and a theorem; it does not prove the real opening meets them.
- **Mathematics, if you prefer a proof to an attack:** show that the two ranks of
  `UniformPlan::general_position` are nonzero polynomials in the coins, with a bound on how often
  they vanish that survives the entries being `GF(2^64)` limbs of `GF(2^320)` challenges
  (hiding.md 5.5, "route (ii)"). That would remove the prover's check.
- The two older hiding openings and the ten hand-written hiding coprocessors still serve every
  deployed path; an earlier audit covered them (`5811626a`, `46b80afa`, `f8375096`). They are in
  scope only where the new layer meets them.

## Stopping processes: exact PIDs only, never a pattern (incident 2026-10-10; orphans 2026-12-12)

A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **Launch so the PID file is enough.** Every detached job has a time limit and is its own process
  group, and its PID file holds the group leader, not a wrapper:
  `nohup setsid timeout 2h <cmd> > job.log 2>&1 & echo $! > job.pid` (the Mac has no `setsid`: `set -m`
  in bash gives a background job its own group). Stop it with `kill -- -"$(cat job.pid)"`, which takes
  its children too.
- **An orphan of your own job may be stopped by its exact PID** when its PID file is lost or named a
  wrapper: read `ps -o pid,etime,args -p <pid>` immediately before, confirm the command line sits in
  your own lane or scratch directory, `kill <pid>`, and say what you stopped. One PID you have read,
  never the output of a search.
- Anything you cannot show is yours: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.
