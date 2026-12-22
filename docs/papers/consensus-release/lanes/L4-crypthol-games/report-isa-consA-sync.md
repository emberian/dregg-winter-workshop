# Construction A: the code and the proofs set against each other

22 December 2026. Lane `consA-sync` (one parent and four forks: LEAF, TIX, ADAPT, RK). Isabelle2026, AFP
2026-12-20. Code: `pqtr` branch `dev`. Rule of the lane: a proof is about the code as built; where model
and code differ, the proof moves to the code or the code is fixed.

Part reports, beside this file, hold the statements in full, what each covers, and the build lines:
`report-isa-consA-sync.leaf.md` (gaps 2 and 6), `.tix.md` (gap 3), `.adapt.md` (gap 4), `.rk.md` (gap 5).
This file has gap 1, the erasure fix, gap 7, and one section per fork with what changed and what is left.

## The answer first

| Gap | Side that changed | Status | Left open |
|---|---|---|---|
| 1. One batch for summed release | **code**, then proof | closed: the library fixes one batch per tag; the theorem is restated for the code's keys, dealer and signed releases; several tags in order | a member corrupted between its key and its release; tags that interleave |
| 2. The seed hashes | proof (static); **code** for keys members decapsulate with | static theorems restated over (ek, seed-leaf hash) with the hash a random oracle the adversary queries, ending in plain IND-CPA | the hash as an oracle in the *adaptive* game (checked only with the hiding terms explicit); the ticket chain still carries the hiding term by name |
| 3. Tickets | proof | closed: one adaptive game, the sum over the 2^bits tickets, several challenge ciphertexts at a factor n + 1 | a different policy per challenge; corruption between ciphertext and resolution |
| 4. Late corruption | proof | transfer lemma, oracles before the challenge, tree-derived seeds with corruption of members' states: checked | a policy chosen after the keys; several ciphertexts; see gap 2 for the hash |
| 5. Round-key layer | **code** (dealer state) and proof | one layer is secret with the tags in the model, adaptive opening, random oracles | the hybrid over dealers and rounds to `sealed_once_decided_otherwise` |
| 6. Recipient and mixer keys | proof | recipient mode under IND-CCA with the code's decryption oracle; a mixer layer unlinkable | several challenges per recipient key; the cascade as a whole |
| 7. Builds under the sessions' own names | | see §7 | |
| (added) erasure in `Master::puncture_prefix` | **code** | fixed, tested at the allocator | stack copies, as before |

No statement was weakened. Where a theorem's game changed, it changed toward the code (keys from the tree,
labels that hash index and seed, oracles before the challenge, signed releases). Every new locale has an
instance in a theory of its own.

## Gap 1. Summed release needs one common batch

**Which side was wrong: the code.** `Master::release_sum(epoch, policy, ctx, orders)` took the orders from
its caller. Nothing bound them to a decision, so nothing gave every honest member the same batch. The
theorem `route_m_ind_cca` was correct for its game, in which all honest members sum one batch; the
library did not provide that premise, and puncturing does not (it limits one member to one sum).

**Why the premise is needed** (now a lemma and a test, not only an audit remark):

```isabelle
theorem two_batches_open_one_mask:   (* Route_M_Code, context linear_release *)
  assumes "distinct js" "inj_on pt (set js)" "length js = t"
    and "distinct js'" "inj_on pt (set js')" "length js' = t" and "1 ≤ t"
    and "⋀ω'. ω' ∈ set (ω # ωs) ⟹ length (snd ω') = t - 1"
  shows "interp (map (λj. (pt j, msum (ω # ωs) j)) js) m - interp (map (λj. (pt j, msum ωs j)) js') m = fst ω m"
```

Sums over a batch from one threshold of members and over the batch without one order from another
threshold give that order's mask, hence the order. Rust test `two_batches_of_one_tag_would_open_an_order`
runs it with real keys (n = 4, t = 2: members 0, 1 sum two orders, members 2, 3 sum one; the difference
is the first order's vector).

### 1.1 The code change (pqtr `1b21b90`; the erasure fix `c9b146d` is in its own section below)

- **An aggregate lane resolves to a batch.** `Resolver::found_aggregate(lane, deadline, &policy)` founds a
  lane of kind `Aggregate` for one `LinearPolicy` (the founding record carries `policy.id()`).
  `Resolver::submit_batch(height, &policy, ctx, orders)` applies the block that lists the orders: it checks
  the batch rule and fixes the batch digest, before the deadline, at most once per lane, never at a
  committed height. `Resolver::decision` issues the lane's `Decision` only after the local commit of that
  block, and the decision carries the digest (`Decision::batch`). A lane that reaches its deadline with no
  batch closes with `batch() == None`.
- **A member sums the decided batch and no other.** `Master::release_sum(epoch, policy, ctx, orders,
  &decision)` refuses with `WrongSlot` a decision of another tag and with `WrongBatch` any orders whose
  batch digest is not the decision's, before it decapsulates anything; the refusal leaves the tag
  unpunctured, so the member still releases for the decided batch. Agreement of the home chain on the
  committed block is what gives every honest member the same batch. The library cannot see consensus; it
  now takes nothing but a `Decision`, which only a `Resolver` makes.
- **The release is signed.** `SumRelease` has a `signature`: a one-time signature (the crate's WOTS+C,
  `ots`) over D(`pqtr/v2/linear-sum` ‖ batch digest ‖ sum). The key is derived from the tag's node as
  X(`pqtr/v2/sum-key` ‖ node ‖ member ‖ tag), and its holder is committed in the Aggregate leaf, in the
  place where other leaves hold a seed hash. `LinearPolicy::verify_sum` checks one release; `combine`
  refuses a release that does not verify.
- **A second batch is refused with evidence.** The chain fixes one batch, so an honest member never sees a
  second decision. A member that signs a second sum is convicted either way: by two differing signed
  releases (`SumEquivocation`, `LinearPolicy::verify_equivocation`), or by one signed release for a batch
  the lane did not fix (`Resolver::verify_wrong_batch`, which needs the lane's decision). "Where
  possible": t colluding members that kept their keys can still sum a second batch privately and never
  publish a signature; no evidence exists for what is not published. That is the threshold assumption.
- **No hash of an Aggregate seed is published any more** (this closes audit-4 P1-6 for summed release on
  the code side). An Aggregate seed is never released, so its hash committed to nothing that anyone opens,
  while the key it belongs to decapsulates ciphertexts that others chose. The CPA leaf-hiding lemma does
  not transfer to such a key: decapsulation uses the z half of the seed (implicit rejection), and a
  member's sum carries the pad of whatever a builder puts in the batch. Fork LEAF reached the same
  conclusion from FIPS 203 (see gap 2).

API changes: `release_sum` has a `Decision` argument; `SumRelease` has a `signature` field;
`PublishedKey::seed_hash` of an Aggregate tag is the release key's holder; `Error::WrongBatch`; a
`Resolution` of kind `Aggregate` is valid with exactly one outcome (it was never valid). Dependents:
`research/function-release-rs` and `research/ef-mempool-a` do not use linear release; both pass
`cargo check --all-targets` unchanged. `demo/clearing-price/wasm` does not compile in the working tree for
a reason that is not this change: `missing field late in initializer of Adversary` (another lane's
uncommitted edit of `pqtr-mpc`); it does not use linear release either.

Tests (bench host, `cargo test -p pqtr-sched --lib linear::`: **16 passed**, was 13;
`cargo test -p pqtr-sched --test extensions`: **12 passed**, was 10; 8 of them are summed release, was 6):

| Test | What it shows |
|---|---|
| `two_batches_of_one_tag_would_open_an_order` | the attack the rule prevents, run with the private keys directly |
| `a_member_sums_only_the_decided_batch` | sub-batch, reordered batch, closed lane, another lane's decision: refused; then the decided batch releases; then `Punctured` |
| `a_sum_release_is_signed_by_the_leaf_key` | the leaf holds the release key's holder and not `keccak(seed)`; the signature covers batch and sum; another member's name, a foreign master: refused |
| `linear_lane_fixes_one_batch` | founding, wrong policy, evidence never resolves the lane, the batch rule at the chain, at most one batch, applied is not committed, deadline closes the lane, committed heights |
| `linear_release_needs_one_shot_and_erasure` (extended) | members that kept their keys release a second sum: each second release is `verify_wrong_batch` evidence and, beside the first, a `SumEquivocation`; forged variants are refused |
| `linear_altered_padded_shares_are_corrected` | a builder alters padded shares of 2 of 7 members: their signed sums verify, the total decodes; with 3, decoding fails |

Mutation run (`crates/pqtr-sched/research/mutate_linear.py`, 36 mutations: the 15 earlier ones and 21 for
the rules of this change): see §1.4.

### 1.2 The game and the code, point by point

| Code | Game (`Route_M`, `Route_M_Code`) |
|---|---|
| one batch for all honest members, fixed by the lane's decision | one `bt` for all j in `hm` (`rm_game`, `code_body`) |
| the member's KEM seed and signing seed are X(label ‖ node ‖ …) of the node at the tag's path in its GGM tree | `E j (node s (path j))`, one master per honest member (`code_game`, forest of spines) |
| what the member publishes or keeps for all its other tags | the nodes beside the path, handed to stage 1 (`lefts zs`); `side_nodes_are_the_punctured_state` |
| the leaf: encapsulation key and release-key holder, no seed hash | stage 1 gets `kem_pk (σ j)` and `vkey (τ j)` |
| the commitment (Merkle root) | a public function of what stage 1 holds; not modelled separately |
| an order's mask and coefficients from one seed (`LinearPolicy::seal`) | `seeded_game`: `iid N (map_spmf dexp dseed_gen)` |
| the release: sum and one-time signature over batch and sum | `signed τ bt j (member_sum …)` to stage 3 |
| the builder replaces a padded share of an order | a batch stage 2 may output; `altered_share_is_a_known_shift` |
| decoding with error correction (`combine`) | not modelled: the adversary gets every honest member's raw signed sum, which is more |

```isabelle
theorem altered_share_is_a_known_shift:   (* context route_m *)
  assumes "i < length bt" "fst ord' = fst (bt ! i)" "fst (snd ord') = fst (snd (bt ! i))"
  shows "B.accepts (bt[i := ord']) = B.accepts bt"
    and "Hset os (bt[i := ord']) = Hset os bt"
    and "valid ch os (bt[i := ord']) = valid ch os bt"
    and "B.member_sum dec j (bt[i := ord'])
       = B.member_sum dec j bt + (snd (snd ord') ! j - snd (snd (bt ! i)) ! j)"
```

What the game says about a builder that shifts a member's sum by a known amount: such a batch has the
same verdict of the batch rule, counts the same honest orders, and moves member j's sum by exactly the
difference of the two padded shares, for every decapsulation function. It is one of the batches the
adversary may choose, so the secrecy theorem covers it. The member then signs a sum that is wrong by a
public amount; the signature says who summed what, not that the sum is right, and `combine` corrects up
to (m − t)/2 such sums (test `linear_altered_padded_shares_are_corrected`).

### 1.3 The theorem for the code as built

```isabelle
theorem route_m_seeded_ind_cca:   (* locale route_m_code *)
  "seeded_adv A1 A2 A3 ≤ 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (∑h<length hp. K.pcca_adv (E1 h (W1 A1)) (E2 h (rB2 True (W2 A2))) (E3 h (rB3 (W3 A3))))
     + (∑h<length hp. K.pcca_adv (E1 h (W1 A1)) (E2 h (rB2 False (W2 A2))) (E3 h (rB3 (W3 A3))))
     + prf_adv (rD1 True (W1 A1)) (rD2 True (W2 A2)) (rD3 (W3 A3))
     + prf_adv (rD1 False (W1 A1)) (rD2 False (W2 A2)) (rD3 (W3 A3))
     + cr_adv digest (rR3 True (W1 A1) (W2 A2)) + cr_adv digest (rR3 False (W1 A1) (W2 A2))
     + T.gbF forest (code_dist True A1 A2 A3) + T.gbF forest (code_dist False A1 A2 A3)
     + dprg_adv (dD True A1 A2 A3) + dprg_adv (dD False A1 A2 A3)"
```

No premise. `seeded_game b`: one master per honest member; stage 1 gets the nodes beside each member's
path, the encapsulation keys and the release verification keys, and outputs N pairs of vectors and the
corrupted members' keys; the orders are sealed from one dealer seed each; stage 2 outputs any batch;
stage 3 gets every honest member's signed sum over it. On the right, beyond `route_m_ind_cca`:
- `T.gbF forest …` per challenge bit: one advantage against the tree's length-doubling generator per bit
  of every honest member's path, one against the expansion of the node into (KEM seed, signing seed) per
  honest member (theory `GGM`, theorem `forest`);
- `dprg_adv` per challenge bit: the dealer's expansion against uniform masks and coefficients, in the
  form with N independent seeds;
- the single-key game is `pcca_game` (renamed from `cca1_game`: one challenge, then one list of
  decapsulation queries asked together; it was never CCA1). `prf_adv` is the multi-key PRF game of
  `Route_M` (one key per honest (order, member) pair, two queries each), as before.

Nothing is assumed about the signature scheme: secrecy does not rest on it. The intermediate statements
are `route_m_code_secure` (to `rm_adv` of the wrapped adversary) and `route_m_code_ind_cca` (uniform
dealer).

**Corruption.** C (fewer than t members) is fixed before the keys. The adversary also holds, from the
start, the punctured state of every honest member (the side nodes), so corrupting any member *after its
release* is covered at no cost, and so is knowledge of every secret of every other tag of every member.

**Several tags, and what is not done.**
- *Several tags: done for tags played in order* (theory `Route_M_Tags`):

  ```isabelle
  theorem route_m_tags:   (* locale route_m_tags *)
    "mt_adv ≤ (∑k<T. rm_adv (R1 k (bk k)) (R2 k) (R3 k (bk k)))"
  theorem route_m_tags_ind_cca:
    "mt_adv ≤ (∑k<T. 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
       + (∑h<length hp. K.pcca_adv (E1 h (R1 k (bk k))) (E2 h (rB2 True (R2 k))) (E3 h (rB3 (R3 k (bk k)))))
       + … the terms of route_m_ind_cca for the reduction (R1 k (bk k), R2 k, R3 k (bk k)) …)"
  ```

  `mt_game`: the adversary sees every honest key of all T tags at the start; for tag 0, 1, …, T − 1 it
  chooses that tag's honest orders, sees them sealed, chooses that tag's batch and sees every honest
  member's sum, carrying its state from tag to tag; one hidden bit selects the vector family in every
  tag; no premise on the adversary. The reduction for tag k draws the other tags' keys itself and plays
  the tags before k with the first family and those after k with the second. Limits: the tags are played
  in order (an adversary that sees one tag's orders before it fixes another tag's batch is not covered);
  the keys of different tags are fresh and independent here, where the code takes them from one tree per
  member (the single-tag theorem `route_m_seeded_ind_cca` has the tree, and gives the adversary the
  member's punctured state, which is what the other tags' secrets are derived from; the two are not
  composed into one statement).
- *A member corrupted between the keys and its release.* The wraps commit to the shares (the pad is a PRF
  of the KEM secret here, not a random oracle), so the static proof does not extend. The shape of
  `Secrecy_Adaptive` would carry over with the pad as a random oracle (its Lemma B) and decapsulation
  oracles in the embedding step (its Lemma A with IND-CCA instead of IND-CPA). That is a new proof of the
  size of `Secrecy_Adaptive`; not attempted.
- *Honest orders chosen one at a time.* All N honest orders are chosen by stage 1 at once (audit-4
  target-4 item 3). Unchanged.
- *Evidence soundness as a theorem.* That an honest member is never convicted by `SumEquivocation` or
  `verify_wrong_batch` is one-time unforgeability of the release key plus agreement on the decision: the
  framing game is the one-time signature game itself. Tested, not stated in Isabelle. The WOTS+C argument
  for this crate's tweaks is still the paper's open reading item.

### 1.4 Runs

Rust, on the shared 24-thread bench host, a per-lane copy of the tree with its own target directory:
- `cargo test --release -p pqtr-sched --lib --test extensions --test tickets --test protocol --test erasure`:
  47, 12, 16, 11 and 3 passed, 0 failed.
- `research/mutate_linear.py`, 36 mutations: first run 35 killed and 1 survived
  (`equivocation-first-unverified`; no test had the forged release in first position). The test case was
  added and that mutation and its twin run again: both killed.
- `research/mutate_erasure.py`: 3 of 3 killed.
- `cargo check --all-targets` in `research/function-release-rs` and `research/ef-mempool-a`: clean.
  `demo/clearing-price/wasm` did not compile in the working tree at 02:30 for another lane's reason (a field
  `late` missing in an initializer of `pqtr-mpc`'s `Adversary`); not re-checked.

Isabelle: §7.

## Erasure in the puncturable master (added during the lane, from a read-only audit)

`Master::puncture_prefix` took the nodes out of its list with `drain`. Each node was moved out, the wipe on
drop hit the moved copy, and the list's buffer was freed with the punctured ancestor (for a fresh master the
master secret itself) and the punctured subtree in it. The state after a puncture did not hold those values;
memory the process had given back did. Every forward-secrecy statement of this development (`punct`,
`puncture_forward_secure`, `resolved_forward_secure`, the node-level corruption of `adaptive_secrecy_ggm`)
models the state after a puncture as the co-path alone, so the code fell short of the model.

Fixed in pqtr `c9b146d`: the new state is built from copies into a list that has room for all of it (so it
never reallocates), and the old list is dropped with its nodes in place, which wipes each value where it lies.
`tests/erasure.rs` installs a global allocator that searches every freed block for the node values the master
held before the puncture: a tag of a fresh master, a lane, an epoch, `Master::resolve`, and the drop of the
master all give back none; a control test shows the allocator sees a value at any offset. Against the code as
it was the test fails (that is mutation `puncture-takes-nodes-out`; `research/mutate_erasure.py`, 3 of 3
killed). The set of nodes a master holds after a puncture is unchanged, so no theory changes.

## Gap 2. The seed hashes (fork LEAF; adaptive half fork ADAPT)

- **The fact**, from FIPS 203 Algorithm 16 (`(ek_PKE, dk_PKE) ← K-PKE.KeyGen(d); ek ← ek_PKE; dk ←
  (dk_PKE‖ek‖H(ek)‖z)`), Algorithm 18 (z enters only `K̄ ← J(z‖c)`) and libcrux-ml-kem 0.0.13
  (`ind_cca.rs:228-229` splits the 64 bytes at 32): the encapsulation key depends on d alone. Quotes in the
  LEAF report.
- **Static theorems** (`Leaf_Hiding`, `Leaf_Hiding_GGM`): the seed is (d, z), the public key (ek(d), label),
  label = F(tw a, seed) for a random function F that both stages of the adversary query.
  `leaf_secrecy: ladv 𝒜1 𝒜2 ≤ P.rom_bound q (W1 𝒜1) (W2 𝒜2) + 2 * (|hs| * (|atoms| + qH) / CARD('z))`, and
  `leaf_ggm_secrecy` with tree-derived seeds. `P.rom_bound` is the bound of `rom_secrecy` for the KEM whose
  public key is ek alone. One hiding term per honest atom and challenge bit (the hash is removed once, before
  any hybrid), not the eight of direct substitution through `labelled_cpa`. New premise: stage 1 lossless.
- **Keys members decapsulate with**: the lemma does not transfer (a member's sum carries a pad derived from
  J(z‖c) on a malformed ciphertext). Closed on the code side: an Aggregate leaf holds no seed hash (§1.1).
- **Adaptive game** (ADAPT): `adaptive_secrecy_labelled` is the tree theorem for a public key that carries
  any fixed function of the seed, with two `lh_adv` terms per IND-CPA term through `labelled_cpa`. **Not
  checked:** the hash as an oracle in `agame` and the bound on those terms (bad event: the hash asked at the
  seed of an unopened atom; (q_H + n)/2^256 per term). LEAF's logging-oracle lemmas (`hor`, `exec_hor_stop`,
  `z_guess`) are the tools; the reductions of `Secrecy_Adaptive` would have to become oracle algorithms.
- **Tickets**: `ticket_static_secrecy` and the two new ticket theorems still carry `lh_adv` by name; the
  count through `labelled_cpa` is eight per honest leaf and ticket, and the theory text now says so.

## Gap 3. Tickets (fork TIX)

Proof side; the code was right and the model was short in three places, all fixed in `Tickets.thy` and the
new `Tickets_Adaptive.thy`: the leaf label hashes the ticket index and the seed (`lfi`), stage 1 also gets
any function of the nodes beside the tag's path (the member's other publications), and the release is for
whichever outcome is decided.

```isabelle
theorem ticket_adaptive_secrecy:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)" "abudget q 𝒜1 𝒜2 𝒜3"
  shows "atk_adv 𝒜1 𝒜2 𝒜3 ≤ (∑j<2 ^ bits. S.tk_bound j q (S.A1of j oth 𝒜1) (S.A2of j 𝒜2 𝒜3))"
theorem multi_hybrid:   (* Tickets_Multi *)
  "matk_adv n 𝒜1 𝒜c 𝒜2 𝒜3 ≤ (∑k<Suc n. atk_adv (B1 k (λi. i < k) 𝒜1 𝒜c) (B2 (n - k) k (λi. i < k) 𝒜c 𝒜2) (B3 𝒜3))"
```

`ro_agree` shows the per-ticket oracles are one function, `atk_split` is the finite-sum identity, and the
static theorem's premises are discharged from premises on the three stages. Left: one policy serves every
challenge; challenges across outcomes of one lane; corruption between ciphertext and resolution; the sum
over outcomes for `branch_secrecy`.

## Gap 4. Late corruption (fork ADAPT)

All in `Secrecy_Adaptive.thy` (rewritten) and `Secrecy_Adaptive_GGM.thy` (new):
- `cpa_redA_random`: the carried probability is at most `(qp0 + qp1) * δ`; `adaptive_secrecy` has the closed
  bound, with interaction bounds on the two stages as premises and an instance that meets them.
- Stage 0 has both random oracles; the challenge reads the oracle tables; both bad events count stage 0's
  queries.
- `adaptive_secrecy_ggm`: seeds from each member's tree, opening by seed or by node (a corruption is one
  node query per node the `Master` holds), each leaf's term bounded by `puncture_forward_secure` at that
  atom's path.
- `act_is_enc_with`: the game's ciphertext is `enc_with` of `Secrecy_ROM` with an additive mask. The
  composition with `Scheme.enc_with_is_seal` into one lemma is not written.
Left: corruption chosen adaptively before the challenge where the context or messages depend on it; a policy
chosen after the keys; several challenge ciphertexts; tickets and recipient delivery under late corruption.

## Gap 5. The round-key layer (fork RK)

- **What the tags are for**: `RoundKeys::open_with_pads` admits a share to the interpolation only if the
  dealer's tag for that seat matches; without them one false pad grant makes the key wrong and nobody can
  tell which share did it. They stay. Any hash-only replacement publishes a hash of every pad and needs the
  same argument.
- **Code fixed** (pqtr `eb32b79`, `ed7b89f`): `RoundBook.pads` held every share of the dealer's own sealing
  keys for the whole epoch and `decide` erased only the seeds, so a validator corrupted after a decision
  could open the layers it had sent; the stand-in pad for a missing grant was one secret per epoch. Both are
  now destroyed with the height. Tests: `tests_roundkey` 14 passed; mutations 7 of 7 killed.
- **Statement** (`Round_Layer.thy`, locale `round_layer`): `layer_secrecy`, for an honest dealer's layer with
  pad, tag and sealing-key hashes as random oracles, all n tags published, seeds opened one at a time up to
  below the threshold, false grants as known seats with arbitrary pads:
  `layer_adv A ≤ ot_adv (ot_red A) + 2 * (qk / |F^m| + n * (qt / |F^m|) + n * (qp / |seeds|))`.
  `losing_layer_below_threshold` (`coupling/Round_Key.thy`) gives the count that the game's refusal rule
  needs, in every state before a conflicting decision.
- **Left**: the hybrid over honest dealers and rounds ending in `sealed_once_decided_otherwise`. The two
  theorems sit in different sessions and are joined by inspection. `layer_secrecy` is one layer, a dealer
  honest until it has decided, no oracle queries before the layer is seen. `Round_Pad.thy`'s closing "not
  formalized" text is out of date in three points. Replacement sentences for paper 1 are in §7 of the RK
  report.

## Gap 6. Recipient and mixer keys (fork LEAF)

The mode stays; the proof is under IND-CCA, which ML-KEM has. `recipient_cca_secrecy` (`Recipient_CCA`): the
adversary gets the full result of `decrypt_as` on any (x, aad, c_R, body) before and after the challenge
except the challenge itself; bound `2·fail_prob + 2 KEM IND-CCA + 2 PRF(combine) + one-time IND-CCA of the
body`, no hypothesis on the adversary. `mixer_unlinkable` (`Mixer_CCA`) and `cascade_layer_unlinkable`
(`Cascade_Layer`, with the layer coins as `Cascade::hide` derives them). Left: several challenges per
recipient key, recipient anonymity, the cascade as a whole.

## 7. Builds

**Under the sessions' own names**, on the bench host, from a copy of the workshop tree that is byte-identical
to it (md5 of `ROOT` and all 53 theory files of the four sessions' directories):

```
Finished Threshold_MLKEM_Release (0:00:30 elapsed time, 0:01:07 cpu time, factor 2.21)
Finished Consensus_Release_Base (0:00:23 elapsed time, 0:00:56 cpu time, factor 2.46)
Finished Consensus_Release_A (0:01:03 elapsed time, 0:03:47 cpu time, factor 3.60)
Finished Consensus_Coupling (0:00:36 elapsed time, 0:01:19 cpu time, factor 2.20)
Finished at Tue Dec 22 04:36:17 GMT-5 2026
```

- `Consensus_Release_A`: 34 theories checked (15,142 lines), every theory the session lists.
  `Consensus_Coupling`: 7 theories, with `Round_Key`. Command: `isabelle build -v -o threads=6 -b -d .
  Consensus_Release_A Consensus_Coupling`. Log on the bench host:
  `/home/ember/mdpool/isabelle/work/consA-sync/real/build-real.log`.
- `ROOT`: only the theory list of `Consensus_Release_A` changed. Now, in order: Primitives, Formula_Sharing,
  Construction_A, Evidence, Secrecy, Secrecy_ROM, Scheme, GGM, Secrecy_GGM, Linear_Release, Route_M,
  Route_M_CCA, **Route_M_Code, Route_M_Tags**, Framing_GGM, Modes, Tickets, **Tickets_Adaptive,
  Tickets_Multi**, Round_Pad, Instances, **Route_M_Code_Instance, Route_M_Tags_Instance, Leaf_Hiding,
  Leaf_Hiding_GGM, Recipient_CCA, Mixer_CCA, Cascade_Layer, Leaf_Instances**, Secrecy_Adaptive,
  **Secrecy_Adaptive_GGM**, Secrecy_Adaptive_Instance, **Round_Layer, Round_Layer_Instance** (new in bold).
  `Consensus_Coupling`'s list is unchanged.
- The heaps of the four sessions in the shared store are now those of this build. Sessions whose parent is
  one of them (`Function_Release`, `C1_Release`, `TSKE_Release`, `MPC_Adaptive` and what follows them) will
  rebuild from these on their next build. `Function_Release` imports `Linear_Release`, in which only comments
  changed; it was not rebuilt by this lane.
- Before the real-name build the same files were built under lane-private names: `CSY_INT2` (the 34
  theories, 0:01:13) and `CSY_INT2C` (coupling, 0:00:19), log `consA-sync/int2/build-1.log`.
- The workshop tree is not committed.

**Renamed**: `cca1_game`, `cca1_adv`, `mcca_le_cca1` in `Route_M_CCA` are `pcca_game`, `pcca_adv`,
`mcca_le_pcca` (audit-4 target-4 item 6: the game is one challenge and then one list of decapsulation
queries, not CCA1). Stale comments fixed in `Route_M.thy` (the pad) and `Linear_Release.thy` (two places).

## New and changed files

In `docs/papers/consensus-release/isabelle/`:

| File | Lines | By | Content |
|---|---:|---|---|
| `Route_M_Code.thy` | 409 | parent | `two_batches_open_one_mask`, `altered_share_is_a_known_shift`, `route_m_code_ind_cca`, `route_m_seeded_ind_cca` |
| `Route_M_Tags.thy` | 297 | parent | `route_m_tags`, `route_m_tags_ind_cca` |
| `Route_M_Code_Instance.thy`, `Route_M_Tags_Instance.thy` | 20, 20 | parent | `ex_route_m_code`, `ex_route_m_tags` |
| `Leaf_Hiding.thy`, `Leaf_Hiding_GGM.thy` | 774, 121 | LEAF | `leaf_secrecy`, `leaf_ggm_secrecy` |
| `Recipient_CCA.thy`, `Mixer_CCA.thy`, `Cascade_Layer.thy` | 400, 394, 248 | LEAF | `recipient_cca_secrecy`, `mixer_unlinkable`, `cascade_layer_unlinkable` |
| `Leaf_Instances.thy` | 57 | LEAF | five instances |
| `Tickets.thy` (changed) | 1,234 | TIX | indexed labels, release for the decided outcome, `besides` |
| `Tickets_Adaptive.thy`, `Tickets_Multi.thy` | 337, 856 | TIX | `ticket_adaptive_secrecy`, `multi_hybrid`, `ticket_multi_secrecy` |
| `Secrecy_Adaptive.thy` (rewritten) | 1,952 | ADAPT | closed bound, oracles before the challenge |
| `Secrecy_Adaptive_GGM.thy` | 407 | ADAPT | `adaptive_secrecy_ggm`, `adaptive_secrecy_labelled` |
| `Secrecy_Adaptive_Instance.thy` (rewritten) | 80 | ADAPT | `ex_late`, `ex_late_ggm`, `ex_late_lab` |
| `Round_Layer.thy`, `Round_Layer_Instance.thy` | 1,310, 20 | RK | `layer_secrecy`, `ex_round_layer` |
| `coupling/Round_Key.thy` (changed) | 362 | RK | + `losing_layer_below_threshold` |
| `Route_M.thy`, `Route_M_CCA.thy`, `Linear_Release.thy`, `Modes.thy` | | parent, LEAF | comments; the rename |
| `ROOT` | | parent | the list above |

pqtr commits of the lane (branch `dev`, unsigned, not pushed): `1b21b90` (one batch, signed sums),
`c9b146d` (erasure; mutation lists), `eb32b79`, `ed7b89f` (round-key dealer state), `da91b9a`, `1a91522`,
`2f43179`, `85aa095` (reports and the paper's notes), and `73ccdea` (README paragraph on what is proved for
linear release, `pqtr-a-2.md`, `OUTLINE-NOTES.md` part 3).

## What remains, in one place

1. Summed release: a member corrupted between key generation and its release; interleaved tags; the tree
   and several tags in one statement; evidence soundness as a theorem (it is the one-time signature game).
2. The seed hash as a random oracle inside the adaptive game, and inside the ticket chain.
3. Tickets: a policy per challenge, challenges across outcomes, late corruption, the sum over outcomes for
   branches.
4. Late corruption: a policy chosen after the keys, several ciphertexts, recipient delivery.
5. Round keys: the hybrid from `layer_secrecy` to `sealed_once_decided_otherwise`; `Round_Pad.thy`'s closing
   text.
6. Recipient mode: several challenges per key; the cascade as a whole.
7. Not read by a cold reader: every theory of this lane.

## Machines and processes

- Bench host: lane directory `/home/ember/mdpool/isabelle/work/consA-sync/` (sources, logs; subdirectories
  `main`, `p1`, `p1r`, `int`, `int2`, `real` and the forks' `leaf`, `tix`, `adapt`, `rk`) and lane-private
  heaps `CSY_*` in the shared store; Rust copies `pqtr-lanes/consA-sync`, `consA-sync-mut` and the forks'
  `consA-sync-*` with their `target-*` directories. Nothing of the lane is running there. Nothing was removed.
- Stopped by the parent: one process, PID 2740630 (`timeout 2h … isabelle build … CSY_LEAF2`, working
  directory `consA-sync/leaf`, output `leaf/build-6.log`), an orphan of fork LEAF's build with a looping proof
  that held the lane's build lock for 18 minutes. Its PID file named `flock`, and `timeout` had made a process
  group of its own, so the fork's group kill had missed it; the wrapper script is fixed (`timeout` is now the
  group leader). The forks list what they stopped in their part reports.
- The lane was stopped once by a usage limit and resumed; the forks were resumed from their transcripts.
