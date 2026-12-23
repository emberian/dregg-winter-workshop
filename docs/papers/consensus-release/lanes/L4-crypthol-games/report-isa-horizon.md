# The horizon statements in Isabelle, and the base heap

Lane `proofs`, 2026-12-22, started 20:55. Written as the work goes; the last section says where it stands.

## 1. The base heap

**What was wrong.** Every session of the tree started from `Game_Based_Crypto` (an AFP session that no theory
of the tree imports), and each lane that ran in private settings or under renamed sessions rebuilt Pure, HOL,
HOL-Analysis, HOL-Probability and CryptHOL for itself. The shared store held 119 heaps, most of them renamed
copies of this tree (`CF_*`, `G3_*` to `G6_*`, `P4*`, `O55_*` and others). At 18:04 a lane ran `isabelle build
-b -f`; `-f` "forces a fresh build of all selected sessions and their requirements" (system manual), and the
store then held a fresh Pure (18:05) and HOL (19:20) under which every other heap, CryptHOL included, was stale.
Two builds then rebuilt HOL-Analysis at the same time and collided in the store's database for that session
(the deduplication lane's log: `SQLITE_CONSTRAINT_PRIMARYKEY`, then `cannot commit - no transaction is active`).
When I started, `isabelle build -n` reported HOL-Analysis and HOL-Probability as needing a rebuild.

**What I built.** Session `Consensus_Release_Libs` (directory `isabelle/libs/`, first session of `ROOT`),
parent `HOL-Probability`, with every library theory that some theory of the tree imports, found by collecting
the session-qualified imports of all 240 theory files, `export/` included: CryptHOL (with GPV_Bisim and
Monad_Normalisation), Polynomial_Interpolation's Lagrange interpolation, Pratt_Certificate, HOL-Number_Theory's
Residues, HOL-Computational_Algebra's Polynomial, Polynomial_Factorial and Field_as_Ring, HOL-Analysis's
Infinite_Sum and Finite_Cartesian_Product, HOL-Probability's PMF theories, HOL-Eisbach and eleven HOL-Library
theories. The first attempt put them all in one theory and failed: `HOL-Library.Product_Lexorder` and
`Product_Order` (loaded by HOL-Analysis) give pairs two conflicting instances of `inf`. So
`Product_Lexorder` has a theory of its own (`libs/Libs_Lexorder.thy`), and no theory of the tree imports both.
`Consensus_Release_Base`, `Threshold_MLKEM_Release`, `Lattice_Assumptions` and `Game_Tools` now have the base as
parent in place of `Game_Based_Crypto`; every other session sits on one of them.

Cost, measured: HOL-Analysis 18 min 25 s and HOL-Probability 2 min 39 s of wall time (rebuilt in their own
names, at 4 threads, load average about 90), then the base 2 min 47 s (4 min 52 s CPU), a 146 MB heap. A
one-lemma theory importing CryptHOL, HOL-Analysis and Lagrange interpolation, in a dev session whose parent is
the base: 3 s for the session (1 s for the theory) and 23 s for the command, nearly all of it the build tool
reading the AFP's 1,100 session ROOTs before it starts.

`isabelle/README-building.md` says how to check a theory in seconds (a dev session of one's own, parent the
real session, no `-b`), how to build a real session, and what never to do (private settings or renamed copies,
`-f`, two builds of one missing heap, `process_theories`). Announced on the bus at 21:39.

**A second incident while this ran.** At 21:45 the store's Pure was rebuilt again, and HOL at 21:52, followed by
the pqois atomic-commit sessions (21:55, 21:58). Pure's input digest had not changed, so the rebuild was forced.
It killed my first whole-tree build at 21:51 ("the parent for this saved state does not match") and made the
base stale, so HOL-Analysis, HOL-Probability and the base were built a second time. I asked on the bus who ran
it (no answer yet), and made the launcher refuse `build -f` (exit 97 with a message; the previous launcher is in
my lane's scratch directory). The store's own Pure and HOL shadow the read-only heaps that the distribution ships
in `Isabelle2026.app/Contents/Resources/heaps`; a forced build rewrites the store's copies. Removing those two
copies, so that every build starts from the distribution's, is a decision for ember: I did not create them.

## 2. The twin theorem (docs/horizon/01-mempool.md, sections 2.2 to 2.3)

**What the note says, checked.** Lemma 1 (two identities whose hash values differ agree at at most k - 1
members under the Reed-Solomon index) and Lemma 3 (the leaves of the challenge identity that a slot's releases
expose number at most f + h* + the sum of the agreements) are correct as stated, and are proved here. The
theorem of section 2.3 is presented as "a corollary of a result the silent-release paper already has", and
section 2.3 itself then says which result it rests on: not the machine-checked statement for a policy chosen
after the keys (which sums the fixed-policy bound over a listed family, "useless" here) but the argued one, with
one term per pair of an honest committed key and a leaf. I checked the session: every machine-checked statement
of `Consensus_Release_A` in which the policy is chosen after the keys is of the family form
(`Secrecy_Adaptive_Hash_Policy.policy_secrecy`, `Tickets_Late_Named.ticket_late_named_secrecy`,
`Tickets_Policy.ticket_policy_secrecy`): the advantage is at most the sum, over the policies of the family, of
the fixed-policy bound for a reduction that plays only when that policy is named. For the code index the family
is indexed by the hash value, q^k = 2^256 policies, and each fixed-policy bound carries additive terms that do
not shrink with the probability that its policy is named (2(qp0 + qp1)δ per leaf, 2(qd0 + qd1)/|K|, and the
hash layer's collision terms). Summed over 2^256 policies they exceed 1. So the family form proves nothing for
code-indexed schedules, and the (key, position) form is **not** a corollary of anything in the session: it is
a new theorem. For the ticketed lanes the two forms coincide (every member uses the same ticket, so the family
has 2^bits members and the (key, position) count is N·2^bits), which is why the ticketed statements did not need
it.

**What the (key, position) theorem needs**, from reading the proofs. The secrecy proof of `Secrecy_Adaptive`
is "identical until bad": the real and ideal games differ only when the adversary asks the pad oracle at a leaf's
encapsulated key (`flx l`) or the derivation oracle at the challenge point (`bad2x`), and each event is bounded
by an explicit reduction (`ideal_leaf` via `cpa_redA` and `DL`, `ideal_bad2`, `cpa_redA_random`). Every one of
these bounds is a probability of an event in one game, so they can be partitioned instead of summed: for leaf
l, the event `flx l` splits by which key a the named policy holds at l, and one reduction per (l, a) runs every
policy that holds a at l. What has to be redone is (i) the game with the policy named by stage 0 rather than a
locale parameter, (ii) the weighted form of the constant bounds (the bound times the probability that stage 0
names a policy, so that they sum to the constant once rather than once per policy), and (iii) the same at the
hash layer (`Secrecy_Adaptive_Hash`, terms per honest atom) and the GGM layer (`Secrecy_Adaptive_GGM`, tree
terms per atom). The structure of the existing proofs supports it; it is a re-proof of about four theories
(Secrecy_Adaptive, Secrecy_Adaptive_Hash, Secrecy_Adaptive_GGM, Secrecy_Adaptive_Hash_Policy, together some
4,300 lines), and I did not do it in this lane. It is the one statement of this lane that remains open.

(Sections on what was machine-checked for each part follow as the checks land.)
