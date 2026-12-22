# Adaptive corruption with erasures for the pqtr-mpc key generation (Isabelle/CryptHOL)

2026-12-21. Lane `isa-adaptive`. Theories: `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/` (five files, 2,213 lines). Nothing is committed.

## 0. The answer

**Main statement (English).** Take the key generation as a protocol in which every party erases everything except its share of ŝ after the checks pass and before any share of t̂ is published. Let an adversary corrupt up to f parties in total, each choice depending on what the parties corrupted so far have seen: a party corrupted before the opening gives up its whole state, a party corrupted after it gives up only its kept shares. Then the protocol game equals, as a distribution, the release game of `Threshold_Release` (ideal `f_keygen`) run by an explicit simulator. So the adversary's advantage is at most M times the IND-CCA advantage of the release reduction run on that simulator.

- **This is proved** for the session model of `Core_Protocol.thy` (unpacked, degree-f Shamir over GF(3329), public squares, bits as affine functions of shares, linear maps to ŝ and t̂, opening of all t̂ shares).
- **The simulation is perfect** (an equality of games, no error term).
- **The simulator runs the protocol honestly up to the checks** and switches to the ideal key only at the opening. It therefore never has to explain a state it did not really have. That is why seeds, signatures, commitments and the pairwise PRF masks need no programming, and why a dispute replay of a discarded attempt is trivially simulated.

**What this does not yet cover** (details in §5):
- Before the opening the adversary only observes and corrupts; it does not send wrong messages. Check soundness against an active adversary is not in the model.
- A corrupted party's state before the opening is modelled as its shares of the x values. Its dealt polynomials, mask shares, blinds and the check openings are not in the proved instance (§5 says what each needs).
- Abort-and-retry is not modelled as an adversary move. All sessions of the pool finish their checks before any opening.

## 1. Erasure requirements found

**E1 (the one that matters).** Between "the checks of this session have passed" and "this party's t̂ share is visible to anyone", an honest party erases: its session seed and every tape derived from it, its dealt polynomials, its inbox and outbox, its pair seeds, and all extracted rows (x shares, zero-sharings, blinds). It keeps its ŝ share per key and its long-term signing key.
- It cannot be earlier: the dispute replay needs seed, inbox and outbox until the checks pass.
- It cannot be later: after the opening the key is the functionality's, and the simulator's honest run belongs to a different key. A seed is a commitment to the whole run, so no simulator can produce one that explains the other key.
- With ideal (not seed-derived) randomness the kept state could be explained without erasing. I did not formalize that argument. The deployed protocol derives everything from a 32-byte seed, so E1 is needed there.

**E1 has an ordering condition.** Every honest party must have erased before *any* honest t̂ share is visible to the adversary. Per-party "erase, then post" is not enough.
- The failing schedule: honest A erases and posts; the adversary reads A's share, then corrupts honest B before B has erased. B's true state fixes t̂-share values of the simulator's own run, while the simulated t̂ polynomial is already pinned by the key, the earlier corruptions and A's post.
- In the model the opening is one atomic step, which is what a synchronous round gives.
- **Protocol change:** t̂ shares may be posted only after the check round is final on the chain, and a party erases when it sees that finality, before posting. As far as I read `protocol.rs`, `Party` keeps `seed`, `rows` and `pair_seeds` through `keygen_output`, and `run_session` keeps the `seeds` map. There is no erasure step today.

**E2.** The replay must never be callable on a session past its checks. "Abort only before t̂" is therefore also what makes E1 implementable, not only what stops key selection.

**E3.** Seeds must be fresh per attempt and independent of anything long-lived. A dispute publishes them.

**D1's pair seeds** fall under E1. Before the opening they are in the state and the simulator hands out the true ones. After it they are gone.

**"A party corrupted between deal and erase"** (the brief's example) is simulatable: the simulator's run is honest there, so it returns the true state. The step that cannot be simulated is the one under the ordering condition above.

## 2. The model

| Piece | Where | What it is |
|---|---|---|
| Interface of a session before its opening | `Adaptive_Core.thy`, locale `adaptive_keygen` | Randomness `μ`, `view C r` (everything the set C holds and everything public, nothing erased), kept share `ssh`, opening `opn`, key `kp`; simulator parts `aux`, `sopn`, `tr`. Built on `threshold_release`, so it is not tied to Shamir or to GF(3329). |
| The one obligation of a session design | assumption `pre_open_static` | For a fixed set C of at most d parties: (view of C, opening, key, all kept shares) is distributed as (view of C in an independent run, simulated opening, fresh `key_and_shares`, translated shares). No interaction, no adversary. |
| Protocol game | `real_game` | One session per slot. The adversary corrupts one party at a time (`σ`, each choice a function of the views so far, at most d). Then all sessions open, and the second stage `𝒜` plays against `game_oracle` on the protocol's own key table, starting with those parties corrupted. A later `QCorrupt` yields kept shares only: this is where erasure is in the model. |
| Simulator | `Adaptive_Sim.thy`, `sim` | Reads every ek; runs every session honestly with that ρ; replays the corruptions to the functionality; reads the corrupted parties' ideal shares; publishes simulated openings; then forwards every query, translating the shares in the answers. |
| Core session | `Core_Protocol.thy`, locale `core_session` | n ≤ 3328 parties at points 1..n, degree d < n. Per bit, a sharing of x with secret uniform on the nonzero residues. Public y = x². Bit share = (x-share · u + 1)/2 with public u = 1/croot(y). ŝ = `Ls`(bits), ê = `Le`(bits), t̂ = `A ρ` ŝ + ê, ek = `enc ρ t̂`. Opening = all n shares of t̂. |
| Sharing algebra | `Share_Through.thy` | Sharings add; a share-wise linear map sends a sharing to a sharing; a sharing is fixed by its secret and d values; translation `trsh`; uniform images of surjective homomorphisms. |
| Reading rule | `Replay_Read.thy` | `readable`, `Chain::get`, `Chain::relay`, `inbox_map` of `protocol.rs` at commit cf77693, as one definition used by party and resolver. The one rule is from 7e73ddb. cf77693 landed during this run: a message is now readable if its body is canonical and it opens under the Merkle root its sender signed and posted in that round. So `verify` takes the chain as an argument, and the session is bound inside the leaf, not checked separately. |

**Assumptions of `core_session`** (all hold for ML-KEM-768 and for the instance `toy_core`):
- `Ls`, `Le`, `A ρ` are linear (CBD₂ on field-valued bits, NTT and Â∘ are);
- `(Ls, Le)` is jointly surjective (s and e use disjoint bits);
- ρ and t̂ can be read off ek;
- the usual `mpc_release` conditions.

The KEM is unconstrained.

**The translation.** The functionality samples the corrupted parties' shares itself, but in the protocol those shares were fixed before the opening. The simulator therefore shows `v + Δ(k)` for the functionality's share v of party k. Δ is the degree-≤d sharing of zero that is `(run share − ideal share)` on C and 0 on the other parties of a fixed list of d parties containing C. It uses only the ideal shares of C (`tr_local`).

## 3. Statements

All of the following are proved in Isabelle. There is no unproved statement in the five theories; what is missing is listed in §5 and exists only as prose.

**`Adaptive_Sim.real_is_ideal`** (in `adaptive_keygen`):
```
theorem real_is_ideal: "real_game b σ 𝒜 = release_game b (sim σ 𝒜)"
```
For every corruption strategy σ and every second stage 𝒜, the protocol game is the release game with ideal key generation, run by the simulator.

**`Adaptive_Sim.adaptive_keygen_secure`**:
```
theorem adaptive_keygen_secure:
  "real_adv σ 𝒜 ≤ length slot_list * cca_adv (release_reduction (sim σ 𝒜))"
```

**`Core_Protocol.core_static`** (in `core_session`): `pre_open_static` for the core session. This is the information-theoretic core. Its proof writes both experiments as one function `Om` of independent samples (seed, squares, bits, d "slots") and shows the samples have one distribution:
- squares are independent of bits (`gf_mpc_keygen_exact`);
- a party outside C contributes only (its ŝ share, its t̂ share), and that pair is uniform (`uniform_linear_pair`, from joint surjectivity);
- a party in C contributes its bit share, which is the same in both experiments.

**`Core_Protocol.core_real_is_ideal`, `core_adaptive_secure`**: the two theorems above for the core session (by the sublocale `core_session ⊆ adaptive_keygen`).

**`Core_Protocol.core_real_is_leak_game`, `core_adaptive_secure_leak`**:
```
theorem core_real_is_leak_game: "real_game b σ 𝒜 = leak_game b (λ_. sim σ 𝒜)"
theorem core_adaptive_secure_leak:
  "real_adv σ 𝒜 ≤ length slot_list * cca_adv (leak_reduction (λ_. sim σ 𝒜))"
```
The form `mpc_release_secure` consumes. The simulator ignores the squares the leak game hands it, because its own honest run already contains squares. So the composition with `f_keygen` alone (`release_game`) is the natural one, and the leak form is a corollary.

**`Adaptive_Core.adaptive_from_static`** (in `aindex`): from an identity for every fixed index to the identity for the index an adaptive adversary reaches.
- Its content: the event "the adversary ends at index ι" is a function of the view at ι (`arun_coincide`), so the experiment splits over ι (`bind_spmf_split_finite`).
- It is generic in the index. Corruption sets are one instance (`cidx`); an index with attempt numbers would be another.

**`Share_Through`**: `shamir_eval_linear` (the "verified linear map between sharings" interface), `trsh_through`, `trsh_local`, `evpts.cat_uniform`, `uniform_hom_image` (one honest contribution to a sum makes it uniform), `iid_map_pos`.

**`Replay_Read`**: `inbox_backed`, `inbox_honest`, `unreadable_or_late_relay_ignored`, `cget_canonical`.
- `inbox_honest`: if a message that opens under an honest sender's signed root was sent by it (signature unforgeability and Merkle binding, taken as the premise), then what any reader attributes to an honest sender was sent by it. This is the property the old rule lacked.
- The model does not define the Merkle opening or the ML-DSA signature; `verify` is abstract. bft.rs votes (7b5c52e) are outside this development.

**Instances.** `toy_core` (global interpretation of `core_session`: 4 parties, degree 1, 3 slots, 2 bits, the insecure toy KEM of `GF3329`, so no advantage is forced to 0); `cidx` (`aindex`); `toy_reading` (`reading`). `adaptive_keygen` is instantiated by the sublocale from `core_session`; `evpts` by `padl_points`.

## 4. Module interfaces

- **A session design** (unpacked, P1, PK) is an instance of `adaptive_keygen`. It must give: a sharing with `shares_uniform` for the *stored* shares; a translation `tr` with `tr_local`; and `pre_open_static`. The simulator, the adaptive argument and the composition are then inherited unchanged.
- **A verified linear map between sharings** is `vlinear L`; `shamir_eval_linear` is what it delivers. A conversion that opens a masked value must also show the opened value together with what is kept is jointly uniform (the role `se_surj` plays for t̂ here).
- **A mask stream** (dealt zero-sharings, or D1's pairwise PRF) adds components to `view`. Its obligation is `pre_open_static` with those components. For D1 it holds only up to a PRF advantage, so the interface needs an error term (§5).
- **The replay** is `Replay_Read.reading`: a deterministic function of the chain and of what is presented, read by one rule, run only on a discarded session.

**What each packing option must supply:**

| | P1 (inside one key) | PK / P2 (across keys, then transpose) |
|---|---|---|
| Stored sharing | degree f+w−1, w slots of one key; any f shares uniform | the same, per key after the transpose |
| "Fixed by secret and d values" (`evs`/`cat`) | the version with w slot values and f share values | the same |
| Linear-map obligations | conversion pairs for the last NTT layers, for ŝ and ê | transpose tiles |
| Session shape | one key per session: fits `adaptive_keygen` as it is | w keys per session: `pool_static` needs the chunk form (a list of keys per session). The adaptive argument and the simulator do not change. |
| Extra invariant | none | nothing opened unmasked may mix keys; it must be part of `view` |

Both also need the three shared mechanisms of `pqtr-mpc-improve.md` §5.1 (square check at degree ≤ 2f, masked committed opening of t̂, release anchors). The second changes `opn`/`sopn`. Reed–Solomon decoding no longer guarantees the output, so "the opening never aborts" needs its own argument there.

## 5. Not done

1. **Active adversary before the opening.** The session interface has no adversary input. The simulator needs no change for it (it runs honestly). What is needed is `pre_open_static` for runs that pass the checks, with a statistical error (≤ 3·3329⁻¹¹ per session by the fix report), and so an ε version of `real_is_ideal`. Neither exists.
2. **The rest of a corrupted party's state before the opening.** On paper each of these is a view-preserving shift of the hidden randomness. None is formalized, and (b) and (c) are easy to get wrong.
   - (a) Own dealt polynomials and inbox: fine while total corruptions ≤ f and n − f rows are extracted. `uniform_hom_image` is the group-level fact; it is not wired into the session.
   - (b) Zero-sharing masks and public masked squares: the mask absorbs x².
   - (c) Check openings C1–C3: each blind absorbs one combination.
3. **x = 0 and spare rows.** The session samples x uniform on the nonzero residues. That selecting spare rows by the public y gives this distribution is not proved.
4. **Abort and retry as an adversary move.** `adaptive_from_static` supports an index with attempt numbers, but the session functor "κ discarded attempts, fully revealed, then one that opens" is not written.
5. **Interleaving.** All sessions pass their checks before any opening, and all openings precede the release phase. A pool refilled while slots are being released is not covered.
6. **Statistical or computational modules.** `real_is_ideal` is an equality. D1 and check soundness need an advantage-preserving version.
7. **Refresh and reshare sessions**; **the first stage is deterministic** (a randomized one follows by averaging, since the theorem is an equality; not stated).
8. **Session not built under its ROOT name.** See §6.

## 6. Build

Session added to `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/ROOT` (my lines only, appended):
```
session MPC_Adaptive in mpc_adaptive = Threshold_MLKEM_Release +
  options [timeout = 900]
  theories
    Adaptive_Core
    Adaptive_Sim
    Share_Through
    Core_Protocol
    Replay_Read
```

**What was built:** on the build host, in `/home/the build host/lanes/isa-adaptive/isabelle/`, the same five theories as session `Isa_MPC_Adaptive` over `Isa_Adaptive_Base`. The base is a copy of seven `threshold_mlkem` theories (`Sqrt_Bits`, `Sqrt_Bits_3329`, `Exec_Stop`, `Threshold_Release`, `Shamir`, `GF3329`, `MLKEM_Keygen`) under another session name, so the shared `Threshold_MLKEM_Release` heap was not rebuilt. The only source difference is the import qualifier (`Threshold_MLKEM_Release.` → `Isa_Adaptive_Base.`, by the staging script).

**`MPC_Adaptive` itself has not been built under its ROOT name.**

```
cd /home/the build host/lanes/isa-adaptive/isabelle && SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane isa-adaptive \
  /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -D . -o threads=6
```
Last run (build 14, 20:16): `Finished Isa_Adaptive_Base (0:00:29 elapsed time)`, `Finished Isa_MPC_Adaptive (0:00:10 elapsed time, 0:00:23 cpu time)`. It ran against the then-current `Threshold_Release.thy` (md5 `132f5588…`) and `MLKEM_Keygen.thy` (md5 `f1eac330…`). A sibling lane changed both during my run; builds 13 and 14 are after that change. If they change again, this session has to be rebuilt.

- Log: `<scratch>`
- Scripts: `<scratch>`, `<scratch>`, `<scratch>`, `<scratch>`

**Processes stopped: one, my own.** Build 3 looped in an `unfolding` (my lemma rewrote into itself). I read `ps -o pid,pgid,etime,args -p 999666` (`timeout 40m …/swarm-slot --lane isa-adaptive … isabelle build -v -D . -o threads=6`) and ran `kill -- -999666`. The slot was released.

**Deleted on the build host, my own files only**, in `/home/the build host/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/`: `Isa_Adaptive_Base` (28.5 MB), `log/Isa_Adaptive_Base.db` (0.9 MB), `log/Isa_Adaptive_Base.gz`, `log/Isa_MPC_Adaptive.db` (0.8 MB), `log/Isa_MPC_Adaptive.gz` (deleted after build 13 and again after build 14). The lane directory (under 1 MB: staged sources and 14 build logs) remains.

**Per the coordinator's change:** no oracle-check theory was written.

## 7. Files

- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Adaptive_Core.thy` (450 lines)
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Adaptive_Sim.thy` (474)
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Share_Through.thy` (337)
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Core_Protocol.thy` (793)
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Replay_Read.thy` (159)
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/ROOT` (one session appended)
