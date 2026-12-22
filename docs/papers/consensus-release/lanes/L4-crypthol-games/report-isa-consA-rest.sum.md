# consA-rest, part SUM: summed release with late corruption, and tags that interleave (item 3)

22 December 2026. Fork SUM of lane `consA-rest`. Isabelle2026, AFP 2026-12-20. Code: `pqtr` branch `dev` at
`a68bcc3`; no Rust file was changed by this part.

## The answer first

| Sub-item | Side that was short | Status |
|---|---|---|
| 3.1 The pad: PRF or hash | **the model**; the code is already the hash form | The code's pad is `SHAKE256("pqtr/v2/linear-wrap" ‖ ss ‖ h_o ‖ j ‖ block)`: the KEM secret, the order digest and the member's position under a label, the same shape as the envelope wrap. No code change. |
| 3.1 A member corrupted between its key and its release | proof | **Proved with a loss that is stated**: `late_split`, `late_secure`, `late_ind_cca` (theory `Route_M_Late`). Corruption one member at a time, from the moment the keys are seen until the batch is fixed. The bound is the static bound summed over the admissible final corrupted sets. **Not proved**: the bound without that sum (it needs the pad as a random oracle), and the game with the keys from the members' trees. |
| 3.2 Tags that interleave | proof | **Proved**: `route_m_interleaved`, `route_m_interleaved_ind_cca` (theory `Route_M_Interleave`). Any interleaving of the tags' sealings and batches, chosen as the adversary goes. Keys of different tags are independent; the tree is not in the statement. |

No statement of the predecessor was changed. The three new theories are new files; no existing file is touched.

## 3.1 Which side is short

`crates/pqtr-sched/src/linear.rs`:

```rust
fn pad(&self, ss: &[u8; 32], order: &Hash, j: usize) -> Zeroizing<Vec<u64>> {
    uniform(&[b"pqtr/v2/linear-wrap", ss, order, &(j as u32).to_le_bytes()], self.ticks)
}
```

`uniform` is SHAKE256 over the parts and a block counter, with words at or above p rejected. `order` is h_o =
SHA3-256(`pqtr/v2/linear-order` ‖ head ‖ all n KEM ciphertexts), and the head is the policy header (the tag and
a hash of threshold, ticks, roster, commitments and key hashes), the context digest and y. So the pad is a hash
of the KEM shared secret with everything the proof needs bound to it: tag, policy, context, masked vector, every
ciphertext of the order, the member's position. `envelope.rs` `mask` is
`SHAKE256("pqtr/v2/wrap" ‖ secret ‖ digest ‖ leaf)`: the same form. The test
`a_wrap_is_the_share_plus_the_keyed_pad` recomputes the pad from those four inputs, and the mutations
`pad-ignores-secret`, `pad-ignores-order-digest`, `pad-ignores-member` of `research/mutate_linear.py` are killed
(the predecessor's run; not run again here, since nothing changed).

The model (`Route_M`) has the same function, `G (ss) (h_o, j)`, and assumes it is a pseudorandom function keyed
by the KEM secret. That assumption is weaker than a random oracle and is enough for a corrupted set fixed before
the keys. For a member corrupted later it is not: the wrap u = s + G(ss)(h_o, j) commits to the share, and a
reduction that has put an IND-CCA challenge into a member's key cannot hand out that member's seed. So nothing
in the code has to change; what is missing is a proof in which that one SHAKE256 call is a random oracle.

## 3.1 What is proved: `Route_M_Late.thy`

Locale `route_m_late` is `route_m` with no new assumption (C is now the set corrupted from the start, with the
adversary's own keys).

**The game** `late_game b A1 A2 A3`:
1. A fresh seed for every member outside C.
2. Stage 1 sees the encapsulation keys. It has a corruption oracle: `QCor j` returns member j's seed if j is a
   member outside C and the corrupted members, with j added, stay below t; otherwise it is refused. Stage 1
   outputs what stage 1 of `rm_game` outputs: header parts, two families of vectors for N honest orders, the
   keys of the members in C.
3. The N orders are sealed exactly as in `rm_game` (the code's `LinearPolicy::seal`: every encapsulation before
   any pad, the pad keyed by secret, order digest and position, added in the field).
4. Stage 2 sees the sealed orders, has the same corruption oracle (the corrupted set carries over), and outputs
   the batch.
5. If the two vector families have equal sums over the honest orders in the batch (the condition of
   `rm_game`), stage 3 gets, for every member outside C that is not corrupted, its index and its sum over the
   batch, or nothing if the batch rule refuses the batch. Stage 3 guesses b.

`late_adv` is the difference between b = True and b = False.

```isabelle
definition adm :: "nat set set" where "adm = {X. C ⊆ X ∧ X ⊆ {..<n} ∧ card X < t}"

lemma late_static:
  "late_game b (λpks. lift_spmf (A1 pks)) (λs os. lift_spmf (A2 s os)) (λs2 r. A3 s2 (map_option (map snd) r))
   = rm_game b A1 A2 A3"

theorem late_split:
  "spmf (late_game b A1 A2 A3) True = (∑T∈adm. spmf (S.rm_game T b (W1 T A1) (W2 T A2) (W3 T A3)) True)"

theorem late_secure:
  "late_adv A1 A2 A3 ≤ (∑T∈adm. S.rm_adv T (W1 T A1) (W2 T A2) (W3 T A3))"

theorem late_ind_cca:
  "late_adv A1 A2 A3 ≤ (∑T∈adm.
       2 * (real (length (S.hp T)) * fail_delta) + 2 * (real (length (S.tl3 T)) * coll_delta)
     + (∑h<length (S.hp T). K.pcca_adv (S.E1 T h (W1 T A1)) (S.E2 T h (S.rB2 T True (W2 T A2))) (S.E3 T h (S.rB3 T (W3 T A3))))
     + (∑h<length (S.hp T). K.pcca_adv (S.E1 T h (W1 T A1)) (S.E2 T h (S.rB2 T False (W2 T A2))) (S.E3 T h (S.rB3 T (W3 T A3))))
     + S.prf_adv T (S.rD1 T True (W1 T A1)) (S.rD2 T True (W2 T A2)) (S.rD3 T (W3 T A3))
     + S.prf_adv T (S.rD1 T False (W1 T A1)) (S.rD2 T False (W2 T A2)) (S.rD3 T (W3 T A3))
     + cr_adv digest (S.rR3 T True (W1 T A1) (W2 T A2)) + cr_adv digest (S.rR3 T False (W1 T A1) (W2 T A2)))"
```

- `adm`: the sets of fewer than t members that contain C. These are the sets that can be corrupted when the
  batch is fixed.
- `S.… T` is theory `Route_M` and `Route_M_CCA` with corrupted set T (an interpretation of `route_m` for every
  T; `S.rm_game T` is the static game in which the members of T have the adversary's keys).
- `W1 T`, `W2 T`, `W3 T` are definitions. `W1 T A1` makes the keys of the members of T outside C itself, runs
  stage 1 and answers its corruption queries for those members, and stops when a member outside T is asked for.
  `W2 T A2` goes on in the same way and stops unless the corrupted set at the batch is exactly T. `W3 T A3`
  puts the indices beside the sums. Each runs the adversary once.
- `late_static`: an adversary that asks no corruption query plays `rm_game`. The adaptive game extends the
  static one.
- `late_split` is an equality: no hybrid, no guess that is sampled, nothing divided. The right-hand side of
  `late_ind_cca` is, for every admissible T, the right-hand side of `route_m_ind_cca` for corrupted set T: per
  honest (order, member) pair the failure term and one single-key IND-CCA advantage for each challenge bit, the
  PRF advantage of G, the collision terms.

**The loss.** The sum has one term for every set in `adm`: at most Σ_{k < t − |C|} C(n − |C|, k) terms. For
n = 4, t = 2 that is 5; for n = 7, t = 5 it is 99; for n = 13, t = 9 it is 7,099. For a committee of a hundred
it says nothing. It is the bound of the argument "guess the corrupted set", with the guess replaced by an exact
case split.

**How it is proved.** `exec_T` (with `exec_gpv_stop` of theory `Exec_Stop`): a run of the corruption oracle,
kept only when the corrupted set ends inside T, is a run of the oracle that stops outside T. That oracle reads
only the seeds of T. `sampf_split`: the seeds of the members outside C are the seeds of T outside C and the
seeds of the members outside T, independently; `coins_merge`: the same for the encapsulation coins.
`late_T_mid` and `static_T_mid` bring the adaptive game cut by "the final set is T" and the static game for T
against the wrapped adversary to one common form.

**What the game gives against the code.**

| Code | Game |
|---|---|
| a member's KEM key for the tag from a seed (`Master::key_pair`) | fresh seed per member outside C; `QCor j` returns it |
| `Master::release_sum`: a member sums the decided batch, releases, punctures | every uncorrupted member's sum over the one batch |
| a corrupted member does not release (the adversary has its key) | members in the corrupted set are left out of the release |
| corruption after the release: the member has punctured the tag | not a query; with independent seeds the state after the release says nothing about the tag |
| the batch rule, the pad, the order digest | as in `rm_game` |

**Not covered, and what each would take.**

1. **The bound without the sum over sets.** With the pad a random oracle H(ss, h_o, j), the route is:
   (a) the game with an oracle for H at every stage; (b) after the decapsulation-failure step, replace the rows
   H(ss_ij, ·, j) of the honest encapsulated secrets by fresh rows (exact, the rows are fixed by the keys and
   coins alone); (c) until-bad to the game in which a pad query at an honest secret of an uncorrupted member
   is answered from the old function, and a member's sum reads rows by ciphertext, not by decapsulated secret;
   the bad events are: such a query, a batch ciphertext that is not an honest one and decapsulates to an honest
   secret, two honest encapsulations to one member with one secret; (d) each bad event for a pair (order,
   member) by one reduction to the single-key game `pcca_game` that stops when that member is corrupted, plus
   (queries + batch length + N)·δ for the random-key world, as `cpa_redA_random` does in `Secrecy_Adaptive`;
   (e) change of variables to uniform padded shares; (f) the shift of every order's polynomial along the
   polynomial that is 1 at zero and 0 at the members corrupted at the batch, split by the final set (`exec_T`
   of this theory is the tool), with `cf4_split` of `Route_M` for the sums. I estimate 1,500 to 2,000 lines;
   it is the size of `Secrecy_Adaptive`, as the predecessor said. Not started in Isabelle. No code change is
   needed for it.
2. **The keys from the members' trees, the dealer's seed, the signed release** (the game of
   `route_m_seeded_ind_cca`). `late_game` has fresh seeds and returns the KEM seed on corruption; a corrupted
   member's state in the code is its master, which holds an ancestor of the tag's node. The same case split
   works at that level (for each T the wrapped adversary makes the whole trees of the late members, so it can
   hand out their roots), but `code_game` gives stage 1 the side nodes as one flat list over the honest
   members, and the wrapped adversary has to weave its own members' side nodes into the list of the others. I
   did not write that. Until it is written, the late-corruption statement is for a member whose key for the tag
   is independent of everything else it holds.
3. **Corruption queries after the release.** Not in the game (see the table). With tree-derived keys they
   return the punctured state, which `code_game` already gives from the start.
4. **Honest orders one at a time**, and several tags with late corruption. Unchanged.

## 3.2 Tags that interleave: `Route_M_Interleave.thy`

In context `route_m`; T tags.

**The game** `il_game T β A`: seeds for every (tag, honest member); the adversary A is one program (a `gpv`)
that sees every key of every tag and asks queries `(τ, Seal1 ch)` and `(τ, Batch1 bt)` in any order and number.
Each tag is an instance of the oracle `o1`:
- `Seal1 ch` in phase Fresh: the tag's N honest orders are sealed as in `rm_game`, for the vector family
  `β τ`, and returned; the tag is Sealed.
- `Batch1 bt` in phase Sealed: if the families have equal sums over the honest orders in `bt`, every honest
  member's sum (or nothing if the batch rule refuses) is returned; the tag is Closed.
- anything else, and a batch that fails the condition: no answer, and the tag's flag goes down for good.

The game's output is A's guess if every tag's flag is up, and False otherwise. `il_adv T A` is the difference
between all tags on the first family and all on the second.

```isabelle
theorem route_m_interleaved:
  "il_adv T A ≤ (∑k<T. rm_adv (I1 T k (bkl k) A) (I2 T k) (I3 T k))"

theorem route_m_interleaved_ind_cca:
  "il_adv T A ≤ (∑k<T. 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (∑h<length hp. K.pcca_adv (E1 h (I1 T k (bkl k) A)) (E2 h (rB2 True (I2 T k))) (E3 h (rB3 (I3 T k))))
     + (∑h<length hp. K.pcca_adv (E1 h (I1 T k (bkl k) A)) (E2 h (rB2 False (I2 T k))) (E3 h (rB3 (I3 T k))))
     + prf_adv (rD1 True (I1 T k (bkl k) A)) (rD2 True (I2 T k)) (rD3 (I3 T k))
     + prf_adv (rD1 False (I1 T k (bkl k) A)) (rD2 False (I2 T k)) (rD3 (I3 T k))
     + cr_adv digest (rR3 True (I1 T k (bkl k) A) (I2 T k)) + cr_adv digest (rR3 False (I1 T k (bkl k) A) (I2 T k)))"
```

No premise on A (it need not be lossless or bounded). `I1 T k β A`, `I2 T k`, `I3 T k` are the three stages of
an adversary for `rm_game`: `I1` draws the other tags' seeds, runs A with the other tags answered by `o1`
itself (first family before k, second after k) up to A's first query for tag k, and outputs that sealing
query; its state is the suspended program. `I2` resumes it with the sealed orders up to the batch query; `I3`
resumes it with the sums and runs it to the end, where any further query for tag k lowers the flag. `bkl k` is
"tags before k". The bound is the one of `route_m_tags` (the tags in order), now for every interleaving.

**How it is proved.** `comp_orc` and CryptHOL's `exec_gpv_inline`: the T-tag oracle with tag k's bit and seeds
set apart is tag k's oracle composed with a converter that answers the other tags. `o1_fresh`, `o1_sealed`,
`o1_closed`, `o1_false`: one tag's oracle against a program is `rm_game`'s body against the three stages cut
out of that program (one unfolding of `exec_gpv` per stage). `il_chain` is the hybrid over the tags.

**Against the code.** One sealing and one batch per tag is the lane's rule (`Resolver::found_aggregate`,
`Resolver::submit_batch`: at most one batch per lane, before the deadline). In the code the honest orders of
a tag arrive one by one from different senders; here, as in `rm_game`, they are sealed together (the
predecessor's open point "honest orders one at a time", unchanged).

**Not covered.**
- **Keys of the tags from one tree per member.** Every (tag, member) seed is fresh. The step to the tree is
  the forest step of `Route_M_Code` for a cut of each member's tree with one tip per tag; it was not written
  (the seeds would have to be re-indexed from the forest's list of tips to the game's table, and the releases
  signed).
- **Late corruption together with interleaving.** `route_m_interleaved` ends in the static `rm_adv`.
- An adversary that asks a tag's queries out of order loses here. An adversary that wants to do so can keep
  the phases itself and not ask; nothing is learned from a refused query.

## Files

In `S/sum/deliver/` with S = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`
(for the parent to put into `docs/papers/consensus-release/isabelle/`; nothing was written into the workshop
tree but this report):

| File | Lines | md5 | Content |
|---|---:|---|---|
| `Route_M_Late.thy` | 553 | `a305a9c956a1972a762463f0ebc457bb` | `sampf_split`, `spmf_bind_split_set`, `coins_merge`, locale `route_m_late`, `late_game`, `late_static`, `exec_T`, **`late_split`**, **`late_secure`**, **`late_ind_cca`** |
| `Route_M_Late_Instance.thy` | 19 | `7134989bc12419ff9ceab27ea3151490` | `ex_route_m_late` (three members over GF(3329), threshold two, nobody corrupted at the start), `ex_late_sets` (three of its admissible sets) |
| `Route_M_Interleave.thy` | 386 | `98320f26513ed4126adf9c9bcba854b0` | `exec_gpv_map_state`, the tag oracle `o1`, `il_game`, **`route_m_interleaved`**, **`route_m_interleaved_ind_cca`** |
| `ROOT-lines.txt` | | | where the three names go in `Consensus_Release_A` |

`Route_M_Interleave` adds no locale (it is in context `route_m`, whose instance is in `Instances`). The sources
with Unicode symbols are in `S/sum/src/`; `S/sum/gen.sh` writes `deliver/` (Isabelle symbol escapes) and
`lane/` (the same with `CAR_A.` in the import lines).

## Builds

All on the Mac (`~/tools/isabelle`, threads 4), one at a time, each detached with a time limit and a PID file.
Nothing was built on the two boxes by this part.

```
lane/build-i7.log   session CAR_SUM_L = CAR_A + Route_M_Late, Route_M_Late_Instance, Route_M_Interleave
  Finished CAR_SUM_L (0:00:20 elapsed time, 0:00:18 cpu time, factor 0.91)
  Finished at Tue Dec 22 05:34:52 GMT-5 2026
rehearsal/build-r2.log   session CAR_SUM_R = CAR_Base + the 34 theories of the snapshot and the three
                         delivered files, byte-identical to deliver/, in one directory
  CAR_SUM_R: theory CAR_SUM_R.Route_M_Late 100% (19.462s cumulated time)
  CAR_SUM_R: theory CAR_SUM_R.Route_M_Late_Instance 100% (8.600s cumulated time)
  CAR_SUM_R: theory CAR_SUM_R.Route_M_Interleave 100% (47.785s cumulated time)
  Finished CAR_SUM_R (0:05:30 elapsed time, 0:03:54 cpu time, factor 0.71)
  Finished at Tue Dec 22 05:41:26 GMT-5 2026
```

Twelve builds in all: `l1`, `l2` red on proofs, `l3` green (`Route_M_Late`); `i1` red on a `ROOT` error, `i2` to
`i4` red on proofs, `i5` green (all three theories); `i6` red, `i7` green (with `late_static` added); `r1`
green (the rehearsal before `late_static`), `r2` green (the rehearsal of the delivered files). No process was stopped
by hand. No heap was stored for the lane's sessions.

## For the paper (silent-release, "Revision 6 input")

What the paper may state about summed release, beyond what `OUTLINE-NOTES.md` part 3 already has:

- The pad of a wrap is a hash of the KEM secret, the order digest and the member's position, as the envelope
  wraps are. The checked proof uses it as a pseudorandom function keyed by the KEM secret.
- Late corruption: the adversary may corrupt members one at a time after it has seen the keys and after it has
  seen the sealed orders, until it fixes the batch, as long as fewer than t are corrupted; a corrupted member
  does not release. The advantage is at most the static bound summed over the sets of fewer than t members
  that contain the initially corrupted ones (`late_ind_cca`). The paper must say that this is a bound with a
  factor in the number of such sets, useful for a committee of a dozen and empty for a hundred, and that the
  bound without the factor needs the pad as a random oracle and is not machine-checked. It must also say that
  this statement is for fresh member keys: it is not composed with the tree-derived keys, the dealer's seed
  and the signed release of `route_m_seeded_ind_cca`.
- Several tags: the statement holds for tags whose sealings and batches interleave in any order the adversary
  chooses, at the same bound as for tags in order: the sum over the tags of the single-tag bound
  (`route_m_interleaved_ind_cca`). Keys of different tags are independent in that statement.
- Not to be claimed: adaptive corruption at a bound independent of the committee size; late corruption with
  the code's key tree; interleaved tags with the code's key tree; honest orders sealed one at a time.

## For the parent at integration

- Copy the three `.thy` files; add the three names to `Consensus_Release_A` as in `ROOT-lines.txt`.
- `Route_M_Tags.thy`'s header says "an adversary that interleaves two tags … is not covered": a pointer to
  `Route_M_Interleave` belongs there (I left the file untouched), and the main report's "Left open" for gap 1.
- Constants this part adds to context `route_m` (`encc`, `allp`, `mrc`, `osb`, `o1`, `orcM`, `il_game`,
  `il_adv`, `cvk`, `fo`, `dch`, `P1`, `I1`, `I2`, `I3`, `oD`) and the global datatypes `tagq`, `tagr`, `tagph`
  with constructors `Seal1`, `Batch1`, `RSeal`, `RBatch`, `RNone`, `Fresh`, `Sealed`, `Closed`: none clashes
  with a name in the 34 theories (the rehearsal loads them in one session; they only meet in a theory that
  imports both).
