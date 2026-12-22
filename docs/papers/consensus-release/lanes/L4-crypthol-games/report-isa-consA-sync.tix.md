# Tickets: the adaptive game, the sum over tickets, several challenges

22 December 2026. Lane `consA-sync`, part TIX (gap 3 of the lane brief). Isabelle2026.

## The answer first

| Item | Status | Side that changed |
|---|---|---|
| (a) One adaptive ticket game, with what the code publishes | **defined and checked against the code** (`ticket_adaptive.atk_game`) | proof (the old `adj_game` gave less than the code publishes) |
| (b) Adaptive advantage ≤ sum over the 2^bits tickets of the static bound | **proved** (`ticket_adaptive_secrecy`) | proof |
| (c) Several challenge ciphertexts | **proved, at a factor n + 1** (`multi_hybrid`, `ticket_multi_secrecy`), one policy over members for all challenges | proof |
| (d) Audit accuracy items | **fixed in the theory text**; paper sentences in `OUTLINE-NOTES.md` | proof text |
| Hiding term of the seed leaf in the random-oracle model, inside the ticket bound | **not done**: the ticket bound still carries `lh_adv` through `labelled_cpa` | |

No Rust changed. Nothing in the code was found wrong for this gap; the differences were all on the model's side.

## 1. What was wrong with the model, against the code

Read: `crates/pqtr-sched/src/tickets.rs` (`ticket_seed`, `seed_leaf`, `TicketTable::build`, `PublishedTicketKey`),
`src/master.rs` (`commit_ticketed`, `ticket_release`, `resolve_tickets`, `puncture_lane`), `src/lanes.rs`
(`Resolver::decision`, `Decision::included`), `src/policy.rs` (`Roster::ticketed`).

1. **The label.** The theory had one label function `lf σ` for every ticket. The code's seed leaf is
   `keccak("pqtr/v2/ticket-seed-leaf" ‖ j ‖ seed)`: the index is hashed with the seed. Now `lfi :: nat ⇒ 'seed ⇒ 'l`,
   and ticket j's labelled key is `(ek, lfi j σ)`. The reduction for ticket jt rebuilds the one common table with
   every index's own label (`tblx_tbl`). The published ticket key shows the seed leaves only through the root of
   the tree over them (`PublishedTicketKey.seeds`); the game gives every leaf label, which is more.
2. **What else a member publishes from the same master.** `adj_game` gave stage 1 the ticket tables of the tag
   and nothing else. A member's commitment covers every tag of the epoch, all derived from one master. Stage 1
   now also receives `besides oth`: any function `oth` of the nodes beside the path to the tag (the cuts along the
   lane's path and along the outcome bits). Every other key, seed hash, table and Merkle root of that member is
   such a function.
3. **The resolution.** `resolve_tickets` releases the cover of the decided outcome's ticket list, whatever the
   outcome is. The old game let the adversary name an included set for the challenge's own tag only. Now stage 2
   names an outcome of the lane and an included set, and the release is for that outcome's tag. The challenge
   survives if the outcome is another one, or the set omits the ticket (`rel_ok`).
4. **Premises.** `ticket_static_secrecy` needs a lossless second stage and a query bound. Nothing derived them for
   the stages built from a three-stage adversary. Now `A2of_lossless` and `derived_budget` do (premises: stages 2
   and 3 lossless; `abud q`: at most q points in the oracle's table when each stage ends).
5. **`jt < 2^bits` was a locale assumption**, so there was one locale instance per valid ticket and no place to
   write a sum. It is now a premise of the theorems that need it; `ticket_static` exists for every j.

`adj_leak` is still an equality of the probability of True only. The two games lose mass in different places
when the adversary names another ticket, and the text now says so. An advantage needs no more.

## 2. Statements

All in `docs/papers/consensus-release/isabelle/`.

### `Tickets.thy` (changed)

```isabelle
definition rel_ok where "rel_ok oc S ⟷ length oc = length ot ∧ (oc = ot ⟶ ¬ S jt)"

theorem ticket_static_secrecy:
  assumes "jt < 2 ^ bits" "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" and <at most q oracle points per run>
  shows "¦spmf (leak_game tlk True 𝒜1 𝒜2) True - spmf (leak_game tlk False 𝒜1 𝒜2) True¦ ≤ tk_bound q 𝒜1 𝒜2"

theorem adj_leak:
  assumes "jt < 2 ^ bits" "distinct (map (λi. tat i jt) mems)"
  shows "spmf (adj_game b oth 𝒜1 𝒜2 𝒜3) True = spmf (leak_game tlk b (A1of oth 𝒜1) (A2of 𝒜2 𝒜3)) True"

theorem adj_static:
  assumes "jt < 2 ^ bits" "distinct (map (λi. tat i jt) mems)"
    and "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)" "abud q 𝒜1 𝒜2 𝒜3"
  shows "¦spmf (adj_game True oth 𝒜1 𝒜2 𝒜3) True - spmf (adj_game False oth 𝒜1 𝒜2 𝒜3) True¦
     ≤ tk_bound q (A1of oth 𝒜1) (A2of 𝒜2 𝒜3)"
```

- `tlk i s`, the leak of honest member i: the leaf node of every ticket other than jt; for every outcome `oc` and
  set S with `rel_ok oc S`, the nodes of the cover of S below the tag of `oc`; the punctured lane; the nodes beside
  the outcome bits. `trc_tlk` computes all of it from the cuts of the spine to ticket jt.
- `tk_bound q 𝒜1 𝒜2` is the bound of `ggm_secrecy` for the adversary that computes the leak from the cuts:
  `rom_bound` for the KEM labelled with `lfi jt`, plus the two forest terms.
- `rel_real`, `oth_real`: what the reduction hands to the adversary is the real release
  (`map (λc. node s (pl @ oc @ c)) (cover bits S)`), the real kept state (`punct s pl`) and the real `besides`.

### `Tickets_Adaptive.thy` (new)

Locale `ticket_adaptive`: one policy `pol` over members; honest members `mems`, each with a master; corrupted
members `cmems`, fixed before the keys, who register keys of their own, with `¬ sat (set cmems) pol`; the atom of
member i's ticket j is `tat i j`, injective in i. For every j it has the sublocale `S: ticket_static` (policy
`map_formula (λi. tat i j) pol`).

```isabelle
definition atk_game where
  "atk_game b 𝒜1 𝒜2 𝒜3 = bind_spmf (iid (length mems) node_gen) (λss.
     bind_spmf (exec_gpv (S.ro 0) (𝒜1 (tables ss) (T.besides oth pl ot mems ss)) Map.empty) (λz.
       if fst (fst z) < 2 ^ bits then S.adj_cont (fst (fst z)) b 𝒜2 𝒜3 ss z else return_spmf False))"

lemma ro_agree: "S.ro j = S.ro 0"

lemma atk_split:
  "spmf (atk_game b 𝒜1 𝒜2 𝒜3) True = (∑j<2 ^ bits. spmf (S.adj_game j b oth 𝒜1 𝒜2 𝒜3) True)"

theorem ticket_adaptive_secrecy:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)"
    and "abudget q 𝒜1 𝒜2 𝒜3"
  shows "atk_adv 𝒜1 𝒜2 𝒜3 ≤ (∑j<2 ^ bits. S.tk_bound j q (S.A1of j oth 𝒜1) (S.A2of j 𝒜2 𝒜3))"
```

- The game: masters; stage 1 sees every honest table and `besides`, names the ticket, the context (with the
  corrupted members' keys), two messages; the challenge is sealed to that ticket's policy; stage 2 sees the
  ciphertext and names the resolution; stage 3 receives every honest member's release and kept state and
  guesses. A resolution that includes the challenge ticket, and a ticket outside the space, are losses. All
  three stages query the key-derivation oracle.
- `ro_agree`: the oracle of every per-ticket instance is one function (an answer holds coefficients per gate and
  coins per leaf of the policy; the policies of two tickets differ only in their atoms). So one adversary runs
  against all of them and `abudget` is one premise.
- The right-hand side is a finite sum of defined quantities. The adversaries in term j are the reductions
  `S.A1of j` and `S.A2of j`, each running the three stages once. No guess is sampled and nothing is divided.
- Instance `ex_adaptive`: two members under a two-of-two policy, the second corrupted, one-bit outcome, two
  tickets, atoms (member, ticket); trivial primitives. It shows the locale's assumptions are consistent.

### `Tickets_Multi.thy` (new)

```isabelle
lemma (in secrecy_rom) seal_query:
  "bind_spmf (sel tab x) (λρ. map_spmf fst (exec_gpv (ro_at x ρ) (A ρ) tab))
   = bind_spmf (ro tab x) (λyt. map_spmf fst (exec_gpv ro (A (fst yt)) (snd yt)))"

theorem atk_gpv:
  "atk_game b 𝒜1 𝒜2 𝒜3 = bind_spmf (iid (length mems) node_gen) (λss.
     map_spmf fst (exec_gpv (S.ro 0) (sprog b (tables ss) (T.besides oth pl ot mems ss) (S.rls ss) 𝒜1 𝒜2 𝒜3) Map.empty))"

theorem multi_hybrid:
  "matk_adv n 𝒜1 𝒜c 𝒜2 𝒜3
   ≤ (∑k<Suc n. atk_adv (B1 k (λi. i < k) 𝒜1 𝒜c) (B2 (n - k) k (λi. i < k) 𝒜c 𝒜2) (B3 𝒜3))"

theorem ticket_multi_secrecy:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜c st ct)" "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)"
    and "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)"
    and "⋀tb u. adds (S.ro 0) q1 (𝒜1 tb u)" "⋀st ct. adds (S.ro 0) qc (𝒜c st ct)"
    and "⋀st ct. adds (S.ro 0) q2 (𝒜2 st ct)" "⋀st r. adds (S.ro 0) q3 (𝒜3 st r)"
  shows "matk_adv n 𝒜1 𝒜c 𝒜2 𝒜3
   ≤ (∑k<Suc n. ∑j<2 ^ bits. S.tk_bound j (q1 + n * Suc qc + q2 + q3)
         (S.A1of j oth (B1 k (λi. i < k) 𝒜1 𝒜c)) (S.A2of j (B2 (n - k) k (λi. i < k) 𝒜c 𝒜2) (B3 𝒜3)))"
```

- The game `matk_game`: n + 1 challenges, one after another; for each the adversary names a ticket, a context and
  two messages after it has seen the earlier ciphertexts; all are sealed left or all right; then one resolution of
  the lane, the releases and kept states, the guess. A resolution that includes any challenge ticket is a loss.
- `seal_query` and `chal_sealg`: the challenger of theory `Secrecy_ROM` (take the oracle's value at the sealing
  point, then answer that point with it) is one oracle query. `ek_tables`: the key function a sender uses is a
  function of the published tables. With both, the single-challenge game is one program against the oracle
  (`atk_gpv`), and the hybrid is an equality of programs (`hyb_prog`): the run whose challenge k carries bit b is
  the single-challenge game for a reduction that seals the other challenges itself.
- Cost: the factor n + 1, and n more oracle points per run (the reduction's sealing queries; the challenger's own
  is the (n+1)-th). `adds oracle c p`: from any table, a run of p leaves at most c more points in it.

## 3. What these do not cover

- **Corruption between the ciphertext and the resolution.** The corrupted members are fixed before the keys.
  After the resolution every member is corrupted (stage 3 has every kept state). The window in between is the
  late-corruption theorem's subject (`Secrecy_Adaptive`), which is not carried to tickets.
- **The hiding term in the random-oracle model.** `tk_bound` has the IND-CPA terms of the KEM labelled with the
  seed leaf; `ticket_cpa_term` (`labelled_cpa`) turns each into a plain IND-CPA term plus two `lh_adv` terms.
  `rom_bound` has four such terms for an honest leaf (two bits, each with the guess and with the test of the
  derivation point), so the count is **eight hiding terms per honest leaf and ticket**, not two. Theory
  `Leaf_Hiding_GGM` of this lane (`secrecy_leaf_ggm.leaf_ggm_secrecy`) proves the static theorem with the hash as
  a random oracle and tree-derived seeds, with one term `(|atoms| + q_H)/|Z|` per honest atom and bit, and its
  tweak `tw a` is the place of the ticket index. The ticket chain is not rebased on it: `spine_leak`,
  `ticket_static` and the two new theories would have to be stated over `lggm_game`, with the hash oracle given to
  every stage. Until then the term is a named quantity in the ticket bound.
- **Different policies for different challenges, or for different tickets.** One formula over members is a
  parameter. The oracle's answer distribution depends on the formula's shape, so a family of policies needs an
  oracle indexed by policy, a change in `Secrecy_ROM`.
- **Challenges to tickets of different outcomes of the lane.** All challenges are to tickets of one tag.
- **The sum for branches.** `branch_secrecy` fixes the losing and the realized outcome before the keys. The same
  splitting argument gives a sum over the lane's outcomes; it is not written.
- Quantum queries. A member that does not erase. That the challenge ticket is in fact excluded: the game counts
  an included challenge ticket as a loss, and on the chain that is the admission rule's job.

## 4. Audit items

| Audit | Item | Now |
|---|---|---|
| audit-4 target 4, 9 | `adj_leak` is for the restricted game; the unrestricted game is never defined; `A1of` gives the honest tables only | `atk_game` defined; `atk_split`, `ticket_adaptive_secrecy`; `besides oth` added |
| astra P1-9 | one `lf σ` for every index; root commitment in the ticket key | `lfi j σ`; all leaf labels given, the root is a function of them |
| astra P1-9 | "two hiding terms per key" against eight by substitution | text of `ticket_cpa_term` says eight; §3 above |
| astra P2-4 | one event preserved; mass lost on the wrong ticket; premises not discharged; no unrestricted game | text at `adj_leak`; `A2of_lossless`, `derived_budget`, `adj_static`; `atk_game` |
| astra P2-4 | the toy instance uses unit messages and constant names | `ex_adaptive` has atoms (member, ticket), distinct across tickets; messages are still unit |
| audit-4 target 4, 8 | `resolved_forward_secure` has S fixed before the master; p3:577 overstates | text before `resolved_cuts`; paper note |
| audit-4 target 4, 10 | `branch_secrecy` fixes both outcomes in advance | text of the branch section; paper note |
| audit-4 target 4, 11 | `ticket_cpa_term` not folded into the static bound | unchanged: see §3, hiding term |

## 5. Build

Bench host, Isabelle2026, AFP 2026-12-20, lane-private session names, one build at a time behind the lane lock.
Directory `/home/ember/mdpool/isabelle/work/consA-sync/tix/`.

```
build-final.log (session CSY_TIX_Final: the three delivered files beside the workshop's own
                 Primitives … Secrecy_GGM and Modes, one directory, as in Consensus_Release_A)
CSY_TIX_Final: theory CSY_TIX_Final.Tickets 100% (12.021s cumulated time)
CSY_TIX_Final: theory CSY_TIX_Final.Tickets_Adaptive 100% (2.784s cumulated time)
CSY_TIX_Final: theory CSY_TIX_Final.Tickets_Multi 100% (5.830s cumulated time)
Finished CSY_TIX_Final (0:00:24 elapsed time, 0:00:57 cpu time, factor 2.30)
Finished at Tue Dec 22 04:25:06 GMT-5 2026
```

- The built files are the workshop's with `Threshold_MLKEM_Release.` read as the lane's `CSY_T.` in one import
  line of `Tickets.thy` and nothing else changed.
- Earlier green runs of the layered sessions: `build-7.log` (`CSY_TIX_T`, Tickets), `build-10.log`
  (`CSY_TIX_A`, Tickets_Adaptive), `build-13.log` (`CSY_TIX_M`, Tickets_Multi).
- Not done by this part: the build of `Consensus_Release_A` under its own name. For `ROOT`, after `Tickets`:
  `Tickets_Adaptive`, then `Tickets_Multi`.

## 6. Files

| File | Lines | Content |
|---|---:|---|
| `Tickets.thy` | 1234 (was 1057) | indexed labels, the wider leak, `adj_game` with `besides`, `tk_bound`, `adj_static`, premises derived, text corrections |
| `Tickets_Adaptive.thy` | 337 | new: `ticket_adaptive`, `atk_game`, `ro_agree`, `atk_split`, `ticket_adaptive_secrecy`, instance |
| `Tickets_Multi.thy` | 856 | new: sealing as a query, the game as a program, the hybrid, `ticket_multi_secrecy` |

Nothing else in the workshop tree was touched; `ROOT` is the parent's. Nothing is committed there.

## 7. Machines

Bench host only: `consA-sync/tix/` (sources, logs, PID files) and three heaps `CSY_TIX_Core`, `CSY_TIX_T`,
`CSY_TIX_A` (with log database entries of `CSY_TIX_M`, `CSY_TIX_Final`). No process was stopped by this part.
`tix/ROOT` repeats the lane's `CSY_T` and `CSY_Base` entries with directories under `../main`, a workaround from
the time `main/ROOT` did not load; the entries are identical to the parent's.
