# Audit 4 · Astra · What the release games establish

22 December 2026 · Independent internal statement review

**P0 0 · P1 10 · P2 7**

The shared-`z` step is sound after reduction to a single key. The passive core carries adaptive corruptions through opening into Tendermint under rule (a). The active checks, seeded bound and executable release still have separate proof obligations. Availability links a consensus state to unique reconstruction given enough honest posts, with no guarantee those posts arrive. The papers describe hash-derived `z`, while the live Rust tree shares 34 extra field elements and the composed Isabelle example uses extra bits and a wider public vector. I would keep the model theorems and revise the implementation claims, threshold conditions and quantitative bounds before citing them as system guarantees.

I count one finding per distinct correction or proof obligation. P0 would invalidate a central claimed result even in its intended formal model. P1 changes the advertised guarantee, its cost or its applicability to the code. P2 narrows interpretation, improves a witness or fixes a boundary case. This review concerns statements and their use. It does not certify a build.

**Reading the references.** Paths to theories are relative to `isabelle/`. CR, TMK, SR and CP denote `~/dev/pqtr/papers/{consensus-release,threshold-mlkem,silent-release,clearing-price}/main.tex` respectively. Rust paths are relative to `~/dev/pqtr/crates/`. I read working files, including modified and untracked ones, with repository HEADs `72ceb4814` and `7339c44` at inspection. Those commits alone do not reproduce this snapshot. CR changed during review. CR line numbers use the revised 1,058-line working copy (Git blob `bbe8a165`). CR₀ refers to the initial 1,105-line text at `7339c44`. The other papers use `7339c44`. The [source quotations](#source-quotations) below preserve the Isabelle syntax and line numbers of the claims. The tables give the paper verdicts, including places where a sentence is accurate only for the named model.

## Which results can be combined?

| Game on the left | Result on the right | What the adversary gets |
|---|---|---|
| `Shared_Z.thy:323–324`, `mpc_shared_z_leak_secure` | M times seeded CCA, two seed-expansion gaps and two G gaps | Ideal pool, all squares, budgeted release. This theorem lives in `Shared_Z`. |
| `Coupled_Shared_Z.thy:206–207,221–222,258–260,269–271` | The `_std` pair uses `keys0` and two G gaps. The `_seeded` pair adds the seed switch. | Same ideal pool with rule (a), either freshness guard. No generation-time corruptions. |
| `Composed_Keygen.thy:234–238,448–457` | Exact simulated game for the checked form, then M times CCA for the core's own key law | Pre-opening views, adaptive corruptions and retries, then openings and consensus on those keys. |
| `Composed_Shared_Z.thy:41,58–60,69–71` | M times `sz_bound`, hence `keys0` CCA and two G gaps | The preceding passive core with an extra independent component assumed in its key law. No `std_bound` here. |
| `Coupled_ROM.thy:323–344,449–460` | M times seeded CCA, two expansion gaps, two table hits and, absent termination, two missing masses | Ideal pool and classical hash queries. Rule (a) has both forms. Rule (b) has only the conflicting-decision form. |
| `Core_Active.thy:248–250` | M times CCA plus twice the per-attempt error summed over the pool | Restricted deviations before opening, then budgeted release. No consensus wrapper in this theorem. |

Here M is the length of a fixed, distinct, nonempty slot list. The GF(3329) results require `d < n ≤ 3328`, so the Tendermint instances with `n = 3f+1` have `f ≤ 1109`. A theorem comparing explicit advantages says nothing by itself about their size, the running time of the reductions or successful decapsulation.

## P1 findings

### P1-1 · The working tree shares raw rows for z

**What works.** `Shared_Z.thy:35–58,72–73,91–95` draws `r` independently and runs exactly the same single-key adversary in `z_dist b`. For each bit, the real and reference games factor through that test with inputs distributed respectively as `map_spmf G rgen` and `zgen`. Two triangle inequalities give the two charges. This reasoning works for subprobabilities. There is no stop-at-hit comparison that needs a missing-mass term.

The placement is essential. The *release* game actually releases the pair on other slots. A direct replacement there would have to preserve consistency with revealed `r`. Instead `Threshold_Release.thy:244–269,1260,1326` first reduces to a guessed slot, answering its allowed shares lazily and forwarding its challenge and decapsulations. The CCA interface at :65–80 gives the reduction only the public key and oracle responses. It never gives it the target's raw `r`. The simulator can still have unrelated local tapes and other slots' keys. The additional step at `Shared_Z.thy:276–311` tests the **joint** seed expansion into ρ and bits, drawing z independently. Neither uniform `zgen`, a good generator, a correct expansion length nor an efficient implementation is forced by those definitions.

**Where the match ends.** `Shared_Z.thy:151` assumes factorization in the generic locale. The bit-splitting instance proves it at :230–262 by partitioning independent coins. The composed locale assumes it again as `cr_indep`. `mpc_adaptive/Core_Protocol.thy:118–122,139–145,203–213` requires joint surjectivity of `(Ls,Le)` on **field vectors**, linearity and a left inverse for the entire encoded public vector. These are meaningful for full-rank maps. They do not say bit strings cover the field. They also prevent silently dropping the extra public coordinates when the kept dimension grows. `Composed_Shared_Z.thy:91–109,128–135,149–156` proves the split for four bits, keeping `(s,r)` and publishing `(s+e,j)` with independent j. This proves consistency for a different public key. The header at :15–18 flags the shape problem correctly.

In `pqtr-mpc/src`, **HEAD** `7339c44:release.rs:73–75,138` uses the papers' tagged hash. The **working tree** `lib.rs:234–245` and `protocol.rs:1188–1215` keep 768 transformed coefficients and 34 separately extracted field rows per key. Those rows enter the degree check and bypass squaring and conversion to bits. Only 768 public coordinates open. `release.rs:74–102,186–190` uses the little-endian base-3329 integer modulo 2²⁵⁶. This is a legitimate choice of G for the generic step. The source comment's statistical estimate is not discharged by that step. In particular no deterministic `rof` on a fixed finite string of fair bits gives **exact** uniformity on 3329³⁴ points, since the denominator is a power of two. Nor does a proof about extra *opened squares* for bits establish security of this raw-row transcript.

The current unpacked payload is **1,203 bytes** by `lib.rs:184–205` and `release.rs:48–52`, namely 802 × 12 bits. Packed payloads also gain 51 bytes at unchanged width. The 1,152 bytes at `release.rs:187` are still the encoded secret vector inside the final key. Label the older protocol and measurements by revision. For the new one, separate the kept and public index types, account for the actual raw-row randomness jointly with checks and openings, and instantiate the G comparison for that law. This gap affects CR 152–168,729–731,777–780 and TMK 66–72,215–233,538–545,557–566.

### P1-2 · Adaptive across the boundary, with one batch and a partial start function

`Composed_Keygen.thy:40–43` is an equality of returned Boolean distributions for each K, bit and adversary. It starts with a reachable state, **empty release history and no challenge**. The release-side corrupted set C need only be a subset of already corrupted in-range seats. The wrapper can register other corruptions when shares are requested (`Coupled_Release.thy:98–114`). It is not a restart theorem for an arbitrary previous release transcript. `composed_is_ideal` uses this bisimulation and `Attempts.thy:464–466,624`. The latter adapts a joint fixed-set simulation (`Attempts:341–348`), proved for the core by `Core_Protocol:561–566` and extended by `Full_State:460–463`. This is substantive composition, beyond expanding `wrap`.

* Before opening, σ is a deterministic function of the current list of views. It chooses one new corruption or one slot abort at a time, up to d corruptions total and κ aborts per slot. Views include a per-slot public seed reused across retries, prior aborted tapes in full and the current view of the growing set (`Attempts:25–32,184–189,202–209,231–232`). Restriction reconstructs smaller views. The type has no separate random tape, auxiliary session interface or arbitrary message schedule.
* `comp_game` hands the final index, views and **all** openings to a probabilistic interactive second stage. The simulator obtains the corrupted parties' ideal shares and translates subsequent replies (`Attempts:272–305`). `tm_start` initializes exactly C. More `Corrupt` events can occur before or after the challenge, up to f **including** C. `PShare` then gives the retained share for any slot. The game also grants whole keys for other slots and decapsulation except for the challenged pair. A previously released slot cannot be challenged.
* Generic `cstart_ok` at :146 constrains only `Some`, so an everywhere-`None` start satisfies it. A failed current verdict or missing start returns no mass (:165–169). Advantage measures unconditional True masses (:185–187). At `d > f` a strategy can legally reach `f+1` during generation and never enter consensus. No conditioning on success, lower bound on opening probability or security for a continuation of those runs follows. `tm_start_total` at :463–465 removes this concern at `d=f` for valid sets. In `tendermint_core` the initial set is empty and `ok` is always true (:428–433). The concrete passive game at that degree does not require a lucky check to start.
* The concrete view (`Full_State:196–213`) includes public challenges, all square messages, all three check families and corrupt shares of blinds and masks. It samples independent ideal sharings and starts with nonzero x. The Rust party also holds seeds, messages and pair seeds (`protocol.rs:753–773`), uses pairwise streams (`lib.rs:243–245`) and can select spare rows. A single Rust session can produce several keys. The model has independent slot sessions, one atomic opening, no overlapping pools, no refresh, no mobile corruptions and no later access to unerased tapes. The live driver fixes corruptions at :2072 and explicitly permits late erasure at :2044–2058,2124–2132. Runs with a still-unerased honest party at first visibility fall outside the simulation.

**Paper replacement.** “The passive, unpacked core with ideal masks, retries and a common erasure boundary now composes with model Tendermint under rule (a). It does not cover the active checks, packed generation, the full implementation or the random-oracle step.” This corrects CR₀ 660–664 and TMK 812–815,830–831 without implying that the papers' actual ROM games changed. Revised CR 647–651 now correctly limits its claim to that paper.

### P1-3 · The active theorem requires more than an honest-looking transformed run

`Active_Checks.thy:66–73,79–99,356–358` needs the base joint simulation and a finite pre-challenge observation recoverable from every permitted enlarged view. Each fixed valid deviation preserves the tape **law**, acts equivariantly on that observation on support, and acts injectively on observations. Mapping every tape to one possible honest tape would meet a mere existence reading of TMK 767–770 and fails the distribution requirement. The invalid-case bound is for every tape and fixed deviation over the independent challenge. The proof charges all M(κ+1) pre-sampled attempts in each bit world. Equality with the ideal game holds for the version rejecting all invalid deviations.

There is one rule `Δ(pre h)` across slots and attempts. No independent slot index, public seed, previous transcript, challenge or late corruption feeds it. The adaptive observer can still corrupt and abort. Invalid **passing** attempts use `kp, ssh, opn` of `eff` (:262–264). In `Core_Active.thy:105–141,164–167,224–234` the valid action shifts only nonconstant coefficients. A C1 blind/row syndrome affects the test. The invalid view uses `cv2`, and the key still comes from the shifted core. This is a real linear test with error 3329⁻ᴷ, not a semantics of malformed wire messages. It does not combine the active test with the three-check `fview`. A failing check does not itself run a publication/retry transition despite `Active_Checks:22–23`. Explicit aborts publish tapes, while ending on a failed verdict loses the run.

`protocol.rs:1160–1185,1367–1410,1691–1705,2096–2111` includes a stateful traffic replacement callback, missing posts, complaints, multiple families, computed square checks, and dispute handling. The driver fixes the set at session start but can vary messages much more widely. TMK 669–671,765–778 should specify the law, observation and strategy conditions before quantifying over “every strategy”. An arbitrary C1 message has no proved translation to that syndrome interface.

### P1-4 · The exposure theorem gives a sufficient threshold for conflicting decisions

`Consensus_Coupling.thy:91–97,175–189,223–225` counts the **union** of corrupt and sent seats. Current honesty matters. Exposure grows even when an honest sender becomes corrupt. Apply the state-local bound again at any later conflicting decision and there cannot be more than 2f exposed seats. `Tendermint_Model.thy:800–806` also allows decisions of v in any round as evidence for membership in S. This is the right adaptive future statement. It entails neither a future decision nor agreement on a round. `six_w_cannot_lose` is a valid application, though :906 already records a decision.

CR₀ 168–175 defined E using a binding “never decided”. At the prefix of :891–893 just before `Decide 0 5 True`, two honest precommits and corrupt seat 3 already count for (5, True), with f=1 and no decision. No progress premise forces an extension. Even a decision of the same value in another round does not conflict (`Coupled_ROM:435`). Revised CR 171–179 correctly counts still-honest senders where a **conflicting value** is decided. Keep that change and use the exposed union for a threshold test. An upper bound of f on corruptions is not automatically f additional distinct shares in every run. This also corrects the shorthand at `roundkey.rs:8` and `bft.rs:970–972`.

CR 63–64,118–122,340–364,509 present sufficient design conditions as necessary across protocols. The locale assumes the release and locking implications plus BFT invariants. It does not derive a mandatory syntax for bindings, per-round uniqueness, a slow path or universal threshold optimality. For the exact threshold argument distinguish the upper bound from a jointly attainable worst case and the separate requirement that honest seats can reconstruct alone.

### P1-5 · Seed exposure is a count, and a verified seed is not a verified grant

`Round_Key.thy:23–27` requires both voters still honest. `history_agrees` at :148–150 covers honest-at-send, including later corruption. `seed_out` is defined by such a non-nil precommit, without a value test. The work in :185–187 is proving its value agrees with every honest layer of the round. `round_key_rule_b` at :204–205 is a genuine locale interpretation. `losing_layers_sealed` at :263–267 bounds two sets of indices, including corrupt seats in the second. Its dealer need only have been honest when sending. It has no predicate for deriving a share or distinguishing a sealing key.

* `pqtr-tske/src/bft.rs:714–734,963–976` matches the lock/send and binding idea. But `realises` at :324–328 is an outcome predicate, also supporting a wildcard. Two different blocks can realize the same slot. CR 423–424 needs a decided block **not realizing the slot**, beyond a different value for the layer.
* `roundkey.rs:558–596,608–616` stores the dealer's incoming pads, including its own, with a spare for missing grants. At :565–570 they are wiped on drop. `bft.rs:1068–1070` erases height seeds, with no corresponding pad deletion there. A later-corrupted dealer's retained state for its own layer is outside the seed count. Restrict a layer confidentiality claim to dealers still honest at observation and account for corrupt dealers as already exposed inner shares.
* `seed_ok` at :439–450 verifies the commitment and path. The first syntactically valid grant is stored without that link. Opening checks shape, distinct seats, tags, threshold and payload (:500–543). CR 401–405 needs consistent grants and an honest well-formed layer for its fast path. Keep the fallback.
* `Round_Pad.thy:201–205` proves exact joint independence for fixed known set K of size below t, arbitrary fixed known pads a, and independent uniform remaining pads. The polynomial shift preserves corrections (:145–157). Rust :617–646 matches interpolation and subtraction. The theorem is generic over a finite field. Rust uses 13 limbs over modulus 737281 (`params.rs:17`), a master-derived schedule, Merkle roots and public tags (:34–37,331–353,630–642). None is simulated by that equality. Setup :94–100 accepts more n than `3f+1`. The identification of `2f+1` with `n−f` is specific to the latter shape.

### P1-6 · The ROM conclusion still has table-hit costs

`ROM_Release.thy:35–42,364–365,471–482,644–663` measures membership of the target pair in the **returned** query table, including prequeries for the reduction's other slots. A cross-slot coincidence can count even without a hash call by the protocol adversary. `KEM_Steps.thy:486–490` also charges missing mass in each bit world. Both use ideal-bit keys. Only the CCA term moves to seeded generation. `rom_bound0` removes the two missing masses and keeps both table hits, both expansion tests and CCA, all inside M. The cited chain gives no bound on those extra terms from ordinary KEM security alone. CR 737–739,1041–1042 and TMK 223–225 should give that accounting or explicitly refer to the qualified result. Uniform z is a choice of `zp`. The finite input and independent classical oracle are real modelling conditions.

**Termination works.** In the local AFP `afp-2026-05-29/thys/CryptHOL/GPV_Expectation.thy:214–218,238–239,595–599,924–929`, `plossless_gpv` uses expectation one with failure worth zero and an infimum over allowed responses at each pause. The sum interface fixes the **outer** reply tag. It excludes hash answers to protocol queries and vice versa. It still permits a protocol challenge answer to a step query and inconsistent replies to repeated hash calls. The quantifier includes every list of squares, even unreachable ones. A bounded total handler works. A handler that terminates only under the real oracle need not qualify. This is stronger than almost-sure termination in a particular honest run and imposes no time bound.

`Random_Function.thy:126–129,152–154,169–196,473–475` handles typed forwarding and eager/lazy equality after forgetting the table. `Coupled_ROM:139–157,167–183,217–221` preserves typed termination through the wrapper. `rom_red_lossless` additionally needs lossless encapsulation on the support of ideal keys and a lossless session-key sampler. It proves termination of that **ideal-key reduction game**, not of the seeded sampler. `ROM_Release.rom_leak_exact` at :541–543 is equality of signed differences times M. The protocol wrapper equality at `Coupled_ROM:116` is distributional.

### P1-7 · Route M counts keys and pairs, and uses a multi-key PRF

`Route_M.thy:1285–1289` pays twice two batch events plus one multi-challenge term, PRF term and digest collision term for each bit. `Route_M_CCA.thy:285–290,304` gives the single-key version. For H = N(n−|C|) and L = N(N−1)(n−|C|), write **2H·fail_delta + 2L·coll_delta**, plus for each bit H single-key terms, one **multi-key** PRF term and one digest collision term. `Route_M:1444–1452` uses ordered distinct order pairs at the same honest seat. If SR 1017–1019 means whole-batch events, identify the earlier bound explicitly. The displayed single-key theorem uses the scaled marginal probabilities.

`prf_game` at :789–805 samples H independent keys with up to two adaptive inputs per position, repeating the first ideal answer for a repeated input. No reduction here turns it into one ordinary two-query single-key advantage. Positions are total functions with off-list defaults (`Primitives:112–114`). The intended restriction to H positions matters for a standalone game reading. The derived uses at `Route_M:824–839` construct honest orders and sums at those indices. `cca1_game` at `Route_M_CCA:16–25` takes a single list of postchallenge decapsulations excluding the challenge, with no prequeries or adaptive follow-ups. Full KEM IND-CCA suffices. This is neither textbook prechallenge-only CCA1 nor a CCA oracle for orders.

### P1-8 · Route M models one common batch and ideal order randomness

`Route_M:164–192,268–305` fixes C before key generation, |C| < t. After honest keys the adversary chooses corrupt keys and pairs of vectors, sees the sealed orders and chooses one batch. An honest order counts if its **head including the masked vector and list of KEM ciphertexts** match, even if the padded shares changed. The equal-sum guard is evaluated on this chosen subset. A failed guard returns False, without renormalizing. A rejected batch with a valid guard gives `None` to stage 3. Acceptance gives all raw honest sums. This is stronger leakage than the decoded total, for this one batch.

`pqtr-sched/src/linear.rs:346–363,451–464,504–561` agrees on field addition, the digest excluding wraps' padded shares, rejecting repeated (member, ciphertext) and subtracting pads. `Linear_Release:395–407` models the duplicate check on typed orders. Canonical fields, wire lengths and context checks remain implementation work. Three boundaries matter.

1. `Linear_Release:96–97` samples the mask and coefficients independently uniformly. `linear.rs:331–344,470–478` expands **one seed per order** by domain-separated SHAKE and rejection. The two-input pad PRF does not justify this joint randomness.
2. `rm_game` samples fresh member seeds and exposes abstract public keys. `linear.rs:393–410,637–639` and `schedule.rs:99–122` use a committed roster, schedule-derived keys and seed hashes. Modelling all that in public keys needs a matching distribution and CCA premise. The ticket lemma is CPA only.
3. `linear.rs:621–649` punctures one Master after a successful release. That enforces local single use. The shared batch for **all** honest members needs the external common decision. SR 1026–1027 should say both.

### P1-9 · Tickets charge per CPA term and abstract the published labels

`Tickets.thy:490–499,522–523,864–865` replaces one labelled CPA advantage with unlabelled CPA plus two tests of the label given the public key. `Secrecy_ROM:426–433` has two bits times two tests and `Secrecy:360–364` charges a CPA term per honest leaf in each. Direct substitution gives **eight hiding terms per honest leaf occurrence**, without a further combination argument. SR 586's “two hiding terms per key” conflicts with its own 944–952. The separate ROM estimate at 997–1003 is explicitly on paper.

`Tickets:882–890` uses one `lf σ` for every table index. `pqtr-sched/src/tickets.rs:169–170,216–228,233–238,264–270` hashes the index **and** seed and carries a commitment to the seed-tree root in the published ticket key. Giving all leaf labels can be conservative if they reconstruct the public commitment. For fixed jt one can specialize the target label and compute other indexed labels from the off-path nodes. The reduction as written does not establish a common indexed Rust table for all jt. Describe the labelled table as an abstraction and supply this correspondence before claiming wire coverage.

### P1-10 · The TSKE release hint terms and dealer-view advantage are different games

`tske/TSKE_DKG.thy:219–221,373–375,400–408,424–425` gives exact conditional simulation of the specified static receiver view at ≤d nonzero points, including the published polynomials, then independent deals. `TSKE_Generation:63–64` gives a single-dealer equality against `H.adv`. `TSKE_Release:96–113,141–156,180–189` starts from fresh ideal degree-2f Shamir sharings, with at most f fixed curious seats in addition to the consensus corruptions. It has both rule (a) freshness games. The witness at :297–301 publishes x+1 for each honest x and fixes the other contribution to zero. It witnesses consistency alone. No theorem there passes the dealer transcripts, verification and later corruptions through that interface.

In particular `hint_adv` at :232–244 tests the **whole key pair** with the public component postprocessed by hs and the secret retained. Setting hs to `return_spmf` makes both added terms zero while leaving the original CCA cost intact. The hint corollaries at :249–269 are valid comparisons, without a link to the preceding public-view advantage. Also `mk_ek ps a` need not retain every publication despite :22–23, and `asec ps a` can depend on ps even for fixed a. `bias_bound` at :43–46 is a finite union over labels. It does not enforce precommitment of their contents. None of the four papers directly cites a TSKE or lattice theorem by name.

## P2 findings

### P2-1 · Availability has a model bridge, with the board supplied

`e2e/Availability.thy:29–36,69–82,90–95` uses definite description `THE p`. Uniqueness follows from root counting. Existence is supplied by a genuine Shamir sample and the error bound, shown coordinate by coordinate. Outside that radius the definition gives no useful failure semantics. `f_keygen_sharing` at :131–133 ties this to the secret in the ideal table. `board_ok` at :161–164 assumes that every currently honest sender's correct share is present and every honest nonsender is absent. A currently corrupt seat can post anything or nothing, even if honest earlier.

Let h count honest senders and w corrupted present seats. Then m=h+w and e≤w, so h>d+w implies m>d+2e. This is the work at :173–227. The general theorem doesn't even need reachability. The quorum and all-honest corollaries use reachability and d=f to derive that inequality from 2f+1 honest senders or all remaining honest senders. `tendermint_key_available` requires **every currently honest party to have decided v**. In this interpretation decision and sending coincide (`Coupled_Shared_Z:191–196`). A single decision gives neither that premise nor delivery.

The hypothesis is feasible beyond `toy_board_ok`, which only supplies a board conditionally. In `tstep` at :68–94 let all seats prevote the same value with no valid round from the unlocked initial state, then precommit it and decide it in round zero. All guards hold and the all-correct board works. This is a paper witness. The result is conditional recovery of the stored vector, with no eventuality, concrete decoder, `KeyValid` or composed-session board theorem. For f=d=1, two correct posts and two absences already suffice under the general theorem. `pqtr-mpc/src/release.rs:137–154,179–185` requires at least three agreeing posts and performs additional checks. Its all-honest case lines up numerically. The stronger availability interpretation for the API does not follow.

### P2-2 · The locked-vote toy never gets its challenge

`Coupled_ROM:468–486` instantiates two round-zero values. `toy_adv` corrupts seat 0, hashes once, asks for (0, True) and returns True regardless. There is no decision, so the challenge is refused and the advantage is zero. This witnesses termination premises only. A meaningful eligibility witness already exists in `Tendermint_Model:901–913`. From `six_final` the recorded True decision permits challenging (0, False), even though (5, True) is not itself in that key list. A bounded handler can take that path and inspect the response. No vacuity in the general game follows from the weak example.

### P2-3 · The active toy nearly always stops before release

`toy_active` is a global interpretation (`Core_Active:261–265`). It has n=4, d=1 and A₀={0}, exhausting the corruption budget, with three slots, three attempts each and K=2. Its row syndrome is `w 0`. By `Core_Protocol:180–188` this is a uniform pair from the random degree-one coefficient at a nonzero point. The zero syndrome has probability 3329⁻². Otherwise the pass bound is 3329⁻². Thus per-attempt success is below 2/3329² and, even selecting among retries, reaching release requires success somewhere in each independent slot, at most **(6/3329²)³**. This is a reading-derived bound. A zero-syndrome rule with nonzero coefficient shift and spare corruption budget would demonstrate the other path. The general locale allows it.

### P2-4 · The ticket reduction preserves one event

`Tickets:965–967` requires distinct challenge atoms across members and equates `spmf … True` for fixed jt and b. Choosing a different ticket counts as False in `adj_game`, and inclusion of jt counts False in `A2of` (:899–917). It is not conditioning on jt. Full distributions need not coincide. For instance, when the wrong ticket is chosen with invalid messages, :917 returns False, whereas `chal` at :535–543 can lose mass before running `A2of`.

The positive result is stronger in one direction. `ticket_static_secrecy` gives stage 1 **all** other ticket nodes, every cover omitting jt as a function and punctured state (`tlk` at :811–814). The later choice of S can be simulated. `rel_of` at :892–893 hands over the release and lane puncture. The static theorem still requires a lossless second stage and a bound q on distinct oracle points over both stages for all indicated inputs. `adj_leak` does not discharge those premises for the derived stages, or define and sum one unrestricted game. `resolved_forward_secure` fixes S and concerns a joint tree distribution. Reading separate excluded seeds from the function needs injective names (:433–435). The toy ticket interpretation at :1046–1055 uses unit messages and constant names. It tests consistency, not distinguishability or distinct names across tickets.

### P2-5 · The TSKE ideal view needs support conditions

`Lattice_Assumptions.thy:157–167` conditions independent projection/mask draws given s,e. This is progress over the old unconditioned game. An always-false `ok` yields zero mass in both views. Positive acceptance on supported secrets/errors is essential to a normalized redraw interpretation. Hash-derived projections and a bounded attempt schedule need their own correspondence.

`TSKE_DKG:221,259` requires a right inverse only on the image of `base`. `TSKE_Generation:48–55` sends the simulator an independent uniform u paired with a hint. `base_enc` at :37 guarantees the real pair is in the image. It need not put every ideal pair there. The visible contribution can be `base pp (pre pp p)` instead of p. For the prose claim about the visible uniform component, prove equality on ideal support and justify an efficient `pre`. The game equality itself remains exact.

`TSKE_Verify:83–87,172–177` gives a bound for a fixed commitment leaf before a uniform challenge, allowing an existential wrong answer absent collision. The “never” conclusions at :351–353,365–367,416–418 are implications to forgery or collision, additionally fork for losing and early evidence, and additionally a reference cycle for early evidence. They assume the honest release, commitment, fingerprint, certificate and parent rules at :312–318.

### P2-6 · Search privacy is exact, and the price can sit below every limit

`Function_Release.thy:546–557,767–775,843–873` gives an exact equality, including fixed coalition order and mask shares, every masked-excess post and the sign at each step. It fixes length, price, a coalition list of length below t, valid levels below 2ᵏ and total units within the bound. It requires integer injection on the signed interval, hence an appropriate characteristic, as well as distinct level coordinates and a separate supply coordinate. `Linear_Release:206–208` only needs nonzero evaluation points here. Recoverability is a different property. Adaptive *search* is genuine because `run_orders` ties the path to the price. Corruptions are static and signs are supplied directly. Equality for equal outputs allows inferences from those outputs.

CP 111 needs “a **positive** price names somebody's limit”. A seller alone at 7 yields price zero (`price_no_buyer`). Lines 69 and 407 need the positive-quantity buyer qualification already in 435. The examples at :353–357,487–491 are existential evidence about what price can leave ambiguous, not universal ambiguity for every observable output.

### P2-7 · One Gaussian parameter lacks a domain guard

`lattice/Lattice_Assumptions.thy:34–43,270–275` uses σ₁ in a reciprocal variance and as the width of `dgauss_vec`. There is no positive-width premise for σ₁. HOL division is total, so setting σ₁=0 makes its reciprocal contribution zero. The displayed lower bound on the combined width can still hold for sufficiently large positive σ₀. At zero the displayed `rho` assigns weight one to every integer, outside the intended normalizable definition. Require positive widths explicitly. This is a statement-domain issue with the G4 locale premise. G1, G4 and G5 are listed hypotheses. The MLWE and hint games define advantages. `long_accepted_bound` at :187–206 is a fixed-list union bound from a per-item premise. I did not evaluate the underlying assumptions.

## Paper sentences and citation verdicts

Each line range refers to the corresponding `main.tex`. I distinguish a theorem's literal scope from nearby implementation claims. The new `e2e/` names have no direct citation in these snapshots. The statements about what has or has not been composed are where they matter.

### CR · consensus-release

| Lines | Verdict and wording |
|---|---|
| 63–64,118–122,340–364,509 | **Overstated.** Present a sufficient rule for this exposure argument. Separate the search evidence for attainability and the availability constraint from the proved upper bound. |
| 68–76,127–132,576–589 | **Accurate** for the two ROM theorems with the hypotheses of 806–816. The revision correctly puts the entire sum inside M and states the time of issue. “Terminates” alone is shorthand. |
| 135–141,647–651,994–997,1042–1045 | **Accurate** about the full protocol and this paper's chain. **Understated** if read as repository status. Cite the passive rule (a) composition separately. CR₀ 663–664,1041 were too broad. |
| 152–168,729–731,777–780 | **Accurate** for the hash-derived revision. **Overstated** as present implementation correspondence. Identify the revision and distinguish vector size from payload. Say seat j uses point j+1 for zero-based numbering. |
| 171–179 | **Accurate** revised losing-binding scope. State explicitly when f additional corrupt seats are attained. CR₀ 168–175 used the wrong event. |
| 262–264,508,700–709 | **Accurate** together. `round_free_binding_exposes_all` is existential in safety mode at f=1. `six_runs` and `six_facts` provide the strict trace. The line-by-line pseudocode argument and larger runs are separate. |
| 292–294,309,691–693 | **Accurate.** `tm_locking` is state-local and `tm_agreement` covers recorded decisions including those by subsequently corrupted parties. |
| 319–322,332–338 | **Accurate**, slightly **understated** for `tm_exposed_binding_cannot_lose`, which takes at least 2f+1. `exposed_binding_cannot_lose` needs the full release locale. `six_w_cannot_lose` is a genuine witness with a decision already recorded. |
| 375–379,800–801 | **Overstated** if “honest” means honest at send. Write “f+1 still honest senders and f other corrupt seats” or use the union size directly. |
| 401–405,420–424 | **Overstated.** Require consistent grants and an honest layer, distinguish slot outcome from block identity, and distinguish held pads from public seeds. |
| 411–412,469–471 | **Overstated** by the citation to `honest_precommits_agree` alone. **Accurate** with `history_agrees` as cited later. Use that name at the lemma too. |
| 471–474 | **Accurate** as an abstraction. `round_key_rule_b` and `seed_exposure_is_locked_vote` concern layers in the honest-send history. |
| 474–476 | **Overstated.** Replace “shares … can be computed” by “at most 2f seats are corrupted or have released that round's seed while honest” for `losing_layers_sealed`. |
| 476–478,480–491,1003–1009 | **Accurate** about `pad_sharing_hides_secret` and the missing steps under the fixed-known-set reading. Include retained grants in a later state model. No uniqueness claim about which proof technique could cover tags follows. |
| 605–625,637–646 | **Accurate** on `release_exact`, `gf3329_release_secure`, `shamir_shares_uniform`, `mpc_pool_exact`, `mpc_release_secure` and the two terms of `seeded_keygen_step`. **Overstated** if 644–645 implies a necessary statistical condition on ρ. Small advantages of two specific tests do not imply closeness to uniform. |
| 661–671,673–682,696–698 | **Accurate** on `undecided_sealed`, `conflicting_decision_seals`, `locked_vote_exposure`, `exposed_binding_cannot_lose` and both model instances. “Unconstrained” refers to timeout evidence. Rounds still increase. |
| 711–725 | **Accurate** on `prot_game_is_release_game` and challenge timing. Qualify “no step” as “no enabled consensus step vetoed by freshness”. `PStep` can still reject disabled events. |
| 733–739 | **Accurate** on lazy sampling, forwarding and the reduction's own queries. **Overstated** for `derived_z_cca`. Say “one returned-table hit plus missing mass per bit”, with missing mass removable under the corollary. |
| 741–753,755–784 | **Accurate** for `tendermint_sealed_while_undecided` and `tendermint_sealed_once_decided_otherwise` with the finite, fixed pool and abstract algorithms. The former vetoes a decision for the target after challenge. The latter issues the challenge only after a conflicting decision. |
| 788–795,801–804,1003–1009 | **Accurate** for `tendermint_locked_vote_sealed_once_decided_otherwise`. `release_on_locked_vote_rom` fixes d=2f. `tendermint_locked_vote_rom` uses precommits for both shared and locked-vote sets. A different round with the same value does not qualify. No round-layer encryption occurs. |
| 797–799 | **Overstated.** No extra freshness veto on enabled steps. Shares *can* be read, including before decision. No forced delivery or read. Retain the ROM locale assumptions. |
| 806–816 | **Accurate** for `tendermint_sealed_lossless`, `tendermint_locked_vote_sealed_lossless` and `prot_red_lossless` with P1-6's interpretation of “whenever”. |
| 975–986 | **Overstated** if read as mechanized for quantum workspace or as distribution equality throughout. Slot guessing gives equality of signed gaps. The classical reduction's own-query observation is accurate. |
| 1011–1012 | **Accurate** on timing. CR₀ 1056 was accurate for eventuality but missed conditional reconstruction. Cite `tendermint_key_available` for the latter. |
| 1041–1042 | **Overstated.** Replace “the cryptographic assumption is that of the standard KEM” with “the ROM bound retains explicit expansion and key-recovery terms in addition to the abstract KEM advantage.” |

### TMK · threshold-mlkem

| Lines | Verdict and wording |
|---|---|
| 66–72,127–128,215–233,538–545,557–566 | **Accurate** as descriptions or measurements of the earlier construction, **overstated** as current implementation claims. In particular 223–225 needs the per-bit ROM qualification. Current acceptance requires 2f+1 agreeing votes. Keep historical measurements dated. |
| 73–76,628–633 | **Accurate** overview of separate scoped results. The words “stated hypothesis” need the stronger formulation below. |
| 644–654,676–691,695–700 | **Accurate** about independent squares, ideal pool and release. Count distinct seats in the union. Only the challenge **slot/ciphertext pair** is barred. |
| 704–717,730–734 | **Accurate** for `real_is_ideal` and `core_real_is_ideal`. Add the linear, joint-surjection and encoding premises. At 722–723 “that pair is uniform” is **overstated** conditionally on an arbitrary prior view. The fixed-set joint equality at `core_static` is the precise claim. |
| 655–659,686–688,736–750 | **Accurate** on `attempts_real_is_ideal`, `full_ext` and `full_state_real_is_ideal`. Fresh attempt tapes share the slot's public seed. “Nothing” means simulatable given the ideal interface. It does not mean independence from that public seed. |
| 660–665,752–756,794–796 | **Accurate** for `select_rows`, `select_bits_fair`, `degree_check_sound` and `degree_zero_check_sound` under the stated restrictions. Too few rows lose mass on both sides. The degree tests start from a fixed vector outside the tested subspace. |
| 666–668,758–761,1277–1279 | **Accurate** for the abstract order in `no_full_state_once_visible` and `per_party_rule_insufficient` if “visible” means an honest post strictly after the cutoff. **Overstated** as a statement about memory contents. `full_state` means time before erasure, and the live driver permits delayed parties. |
| 669–671,765–778,1267–1271 | **Accurate** arithmetic for `active_secure`, **overstated** premises and adversary. Include the distribution and observation conditions of P1-3 and one fixed rule. |
| 781–791,797–803,1273–1275 | **Accurate** for `core_active_secure` and `toy_active` as a narrow instance. Say “the same function evaluated anew on each attempt”. The target three-check error is not obtained. |
| 805–808 | **Accurate** for `abort_names_corrupt` and `abort_spares_honest` under honest views, honest-to-honest delivery and the outsider bound for exclusion. No link to the retry budget. |
| 812–815,830–831 | **Understated.** The universal denial of composition is stale. Retain the limits about concurrent pools, active checks, packed generation and the ROM. |

### SR · silent-release

| Lines | Verdict and wording |
|---|---|
| 66–67,73–77,119–122,139–141,1043–1045,1194–1196 | **Accurate** on the absence of general late selective corruption. **Understated** at 74,140 if it obscures fixed-ticket security with post-resolution state and the per-ticket reduction. Line 66 needs actual erasure and exclusion. |
| 315–317,912,964–969 | **Accurate** for `branch_secrecy` as one equal-length message challenge on a fixed losing path and a distinct realized path of the same length. `blk` at :718–719 gives the realized node and lane puncture up front, stronger than a leaf seed alone. Simultaneous protection of all branches would require composition. |
| 349–356,908–909 | **Accurate** for the ideal algebraic view and duplicate rule. **Overstated** for the whole public wire view if 355–356 is read as exact equality there. `ciphertext_once` is uniqueness of position and `member_sum_split` an algebraic decomposition, not an instrumented count of Rust calls. |
| 367–368,379–387 | **Accurate** about additive pads and repeated ciphertext rejection. Specify header, masked vector and all KEM ciphertexts in place of “whole order”. Padded shares are outside the digest. |
| 561–579,587–591,1211–1213 | **Accurate** as a sketch with a missing sum. Keep a common table and policy family across restrictions. The fixed-S statement concerns tree outputs. |
| 581–583 | **Accurate** for `cover_exact` and `off_path` on valid indices and diverging paths. **Understated** for `ticket_static_secrecy`. All admissible covers are already available before the challenge. |
| 584–586,913 | **Overstated** for `adj_leak` as game equality and for “two hiding terms per key”. State equality of True mass for a distinct-atom fixed ticket. **Accurate** for `resolved_forward_secure` with fixed S. Separate the three results in row 913. |
| 563,586,989–992,1001–1003 | **Accurate** for an abstract labelled-key game. **Overstated** at 990 as a literal description of what travels with a Rust ticket key. Distinguish indexed leaf from root commitment. |
| 914,995–1003 | **Accurate** for `labelled_cpa` alone. The hiding estimate is outside the theorem. |
| 911,1010–1019 | **Accurate** schedule and static corruption for `route_m_ind_cca` under the `Hset` reading. **Overstated** cost unless the PRF is multi-key and the two probabilities are scaled as in P1-7. `route_m_secure` is the uncited multi-challenge precursor. |
| 1022–1028,1201–1204 | **Accurate** about raw sums, one batch, lack of integrity, decoding and cross-session CCA link. **Overstated** on common batch enforcement by puncture alone. Add the ideal mask/coefficients and schedule assumptions. |
| 1030–1033 | **Accurate** for `leak_secrecy` given per-member reconstruction from the puncture, the equal-depth spine family, losslessness and query budget. |

### CP · clearing-price

| Lines | Verdict and wording |
|---|---|
| 64–69,107–112 | **Accurate** about the division between the paper proof and the checked core. **Overstated** about non-inference and the unconditional limit/highest-bid claims. Use “no additional information beyond the outputs” and the 433–436 qualifications. |
| 401 | **Accurate** for `sign_threshold`, `sign_is_threshold`, `search_finds_price` and `run_orders` under the bounded encoding. |
| 402–405 | **Accurate** for `search_view_depends_only_on_run` and `search_view_depends_only_on_price` in the paper's power-of-two, bounded prime-field setting. Give the precise conditions of P2-6 if generalizing. |
| 406–407,431–436 | **Accurate** for `equilibrium_iff_interval`, `price_equilibrium`, `price_least_equilibrium`, `order_at_price`, `price_is_highest_bid`, `price_no_buyer`, `no_trade_when_separated` and both examples with 435's buyer qualification. **Overstated** at 407 alone without it. Ties use list order. |
| 409–415,703–704 | **Accurate** exclusions. No mechanized comparison protocol, active validity, delivery, fills privacy, implementation or full simulator theorem follows. |

## Earlier reviews and remaining scope

I compared `audit.md`, `audit-3.md` and `tendermint-crosscheck.md` after forming the assessments above. The budget from the first review is now discharged by the stated coupling invariants for the corresponding freshness games. The current single-key decapsulation interface takes ek explicitly. Audit 3's termination obstruction is resolved by the sum interface. Its missing composition is partially resolved, its erasure boundary remains material, and its note on unconditioned hint sampling has been superseded by `accepted`. The cross-check's distinction between state-local locking and future exposure now has a corresponding later-state theorem. The paper explicitly excludes CometBFT's different lock rule.

The review included the priority targets and the optional statement pass, with parallel read-only Codex readers. I checked the relevant definitions, consumers, paper passages and selected Rust paths. I did not read every proof body or every other theory in ROOT, independently rederive the imported library, verify external standards or consensus pseudocode, audit entire Rust crates, rerun experiments, assess computational hardness, or inspect the external build and proof-trust machinery. I ran no build. The paper tables address the target citations and adjacent claims, without grading unrelated citations, historical build provenance or measurements. Review-status language such as TMK 1271, SR 75–77 and CP 398–399 can now mention an internal statement reading. This review supplies no external certification.

## Source quotations

Verbatim excerpts, grouped by theory. These are the local statements and selected defining clauses. They inherit the enclosing locales discussed above. Each range starts at the indicated source line. Expand a theory to see the exact text.

<details>
<summary>e2e/Shared_Z.thy</summary>

`e2e/Shared_Z.thy:57-58`

```isabelle
lemma shared_z_game:
  "kem.cca_game (keygen_g rgen) encaps (decaps_g G) kem_key_gen b \<A> = map_spmf G rgen \<bind> z_dist b \<A>"
```

`e2e/Shared_Z.thy:72-73`

```isabelle
lemma uniform_z_game:
  "kem.cca_game keygen_z encaps decaps_pair kem_key_gen b \<A> = zgen \<bind> z_dist b \<A>"
```

`e2e/Shared_Z.thy:91-94`

```isabelle
theorem shared_z_step:
  "kem.cca_adv (keygen_g rgen) encaps (decaps_g G) kem_key_gen \<A>
   \<le> kem.cca_adv keygen_z encaps decaps_pair kem_key_gen \<A>
     + dist_adv (map_spmf G rgen) zgen (z_dist True \<A>) + dist_adv (map_spmf G rgen) zgen (z_dist False \<A>)"
```

`e2e/Shared_Z.thy:151`

```isabelle
  assumes r_indep: "bits_keygen = do { (ek, s) \<leftarrow> keys0; r \<leftarrow> rgen; return_spmf (ek, vjoin (s, r)) }"
```

`e2e/Shared_Z.thy:172-175`

```isabelle
definition sz_bound :: "('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "sz_bound \<B> = kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen \<B>
     + dist_adv (map_spmf G rgen) zgen (kz.z_dist True \<B>)
     + dist_adv (map_spmf G rgen) zgen (kz.z_dist False \<B>)"
```

`e2e/Shared_Z.thy:304-311`

```isabelle
definition std_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "std_bound seed_gen expand \<B> =
     kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True \<B>)
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False \<B>)
     + dist_adv (map_spmf G rgen) zgen (sz.kz.z_dist True \<B>)
     + dist_adv (map_spmf G rgen) zgen (sz.kz.z_dist False \<B>)"
```

`e2e/Shared_Z.thy:323-324`

```isabelle
theorem mpc_shared_z_leak_secure:
  "sz.leak_adv \<A> \<le> length slot_list * std_bound seed_gen expand (sz.leak_reduction \<A>)"
```

</details>

<details>
<summary>e2e/Coupled_Shared_Z.thy</summary>

`e2e/Coupled_Shared_Z.thy:206-207`

```isabelle
theorem tendermint_sealed_while_undecided_std:
  "tm.undecided.leak_prot_adv True \<A> \<le> length slot_list * sz_bound (tm.undecided.prot_red \<A>)"
```

`e2e/Coupled_Shared_Z.thy:221-222`

```isabelle
theorem tendermint_sealed_once_decided_otherwise_std:
  "tm.otherwise.leak_prot_adv False \<A> \<le> length slot_list * sz_bound (tm.otherwise.prot_red \<A>)"
```

`e2e/Coupled_Shared_Z.thy:258-260`

```isabelle
theorem tendermint_sealed_while_undecided_seeded:
  "tsz.tm.undecided.leak_prot_adv True \<A>
   \<le> length slot_list * std_bound seed_gen expand (tsz.tm.undecided.prot_red \<A>)"
```

`e2e/Coupled_Shared_Z.thy:269-271`

```isabelle
theorem tendermint_sealed_once_decided_otherwise_seeded:
  "tsz.tm.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * std_bound seed_gen expand (tsz.tm.otherwise.prot_red \<A>)"
```

</details>

<details>
<summary>e2e/Composed_Keygen.thy</summary>

`e2e/Composed_Keygen.thy:40-43`

```isabelle
lemma prot_exec_from:
  assumes "reach st0" "C \<subseteq> {j. j < n \<and> j \<in> corrupted st0}"
  shows "map_spmf fst (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None))
       = map_spmf fst (exec_gpv (game_oracle b None False K) (couple_from True st0 \<A>) (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty))"
```

`e2e/Composed_Keygen.thy:146`

```isabelle
    and cstart_ok: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d; cstart C = Some st0 \<rbrakk> \<Longrightarrow> reach st0 \<and> C \<subseteq> corrupted st0"
```

`e2e/Composed_Keygen.thy:163-169`

```isabelle
definition comp_body2 :: "bool \<Rightarrow> bool \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2 \<Rightarrow> aidx
    \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'o list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "comp_body2 chk b \<P> \<iota> vs ops K' okb = (if okb then
      (case cstart (fst \<iota>) of
         Some st0 \<Rightarrow> map_spmf fst (exec_gpv (cp.prot_oracle chk b K') (\<P> \<iota> vs ops) (st0, {}, None))
       | None \<Rightarrow> return_pmf None)
    else return_pmf None)"
```

`e2e/Composed_Keygen.thy:177-183`

```isabelle
definition comp_game :: "bool \<Rightarrow> bool \<Rightarrow> (('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2 \<Rightarrow> bool spmf" where
  "comp_game chk b \<sigma> \<P> = do {
     zs \<leftarrow> iid M att;
     let \<iota> = corr \<sigma> zs;
     comp_body2 chk b \<P> \<iota> (pview \<iota> zs) (opns_of (pposts \<iota> zs)) (K_of (pposts \<iota> zs))
       (list_all (\<lambda>p. p \<noteq> None) (pposts \<iota> zs)) }"
```

`e2e/Composed_Keygen.thy:234`

```isabelle
theorem composed_is_ideal: "comp_game True b \<sigma> \<P> = release_game b (sim \<sigma> (wrap \<P>))"
```

`e2e/Composed_Keygen.thy:237-238`

```isabelle
theorem composed_secure:
  "comp_adv True \<sigma> \<P> \<le> M * cca_adv (release_reduction (sim \<sigma> (wrap \<P>)))"
```

`e2e/Composed_Keygen.thy:266`

```isabelle
theorem comp_unchecked_game: "comp_game False b \<sigma> \<P> = comp_game True b \<sigma> \<P>"
```

`e2e/Composed_Keygen.thy:270-271`

```isabelle
theorem composed_secure_unchecked:
  "comp_adv False \<sigma> \<P> \<le> M * cca_adv (release_reduction (sim \<sigma> (wrap \<P>)))"
```

`e2e/Composed_Keygen.thy:282-283`

```isabelle
definition tm_start :: "nat \<Rightarrow> nat set \<Rightarrow> 'v tstate option" where
  "tm_start f C = (if C \<subseteq> {..<3 * f + 1} \<and> card C \<le> f then Some (tinit\<lparr>tstate.corr := C\<rparr>) else None)"
```

`e2e/Composed_Keygen.thy:428-432`

```isabelle
sublocale tendermint_core \<subseteq> tk: tendermint_attempts bits_keygen encaps decaps kem_key_gen f d
    "shamir_share (gf_points (3 * f + 1)) d" slot_list
    rho_gen rho_of "fmu :: ('b, 'kk) frand spmf" fview fres "\<lambda>_. True"
    "\<lambda>\<pi> r'. ckp \<pi> (fst r')" "\<lambda>\<pi> r'. cssh \<pi> (fst r')" "\<lambda>\<pi> r'. copn \<pi> (fst r')" caux
    "\<lambda>C r'. csopn C (fst r')" ctr "{}" \<kappa>
```

`e2e/Composed_Keygen.thy:448-449`

```isabelle
theorem core_tendermint_is_ideal:
  "tk.und.comp_game True b \<sigma> \<P> = release_game b (fs.ext.sim \<sigma> (tk.und.wrap \<P>))"
```

`e2e/Composed_Keygen.thy:452-453`

```isabelle
theorem core_tendermint_sealed_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
```

`e2e/Composed_Keygen.thy:456-457`

```isabelle
theorem core_tendermint_sealed_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
```

`e2e/Composed_Keygen.thy:463-465`

```isabelle
lemma tm_start_total:
  assumes "d = f" "C \<subseteq> {..<3 * f + 1}" "card C \<le> d"
  shows "tm_start f C = Some ((tinit :: 'val tstate)\<lparr>tstate.corr := C\<rparr>)"
```

</details>

<details>
<summary>e2e/Composed_Shared_Z.thy</summary>

`e2e/Composed_Shared_Z.thy:41`

```isabelle
  assumes cr_indep: "bits_keygen = do { (ek, s) \<leftarrow> keys0; r \<leftarrow> rgen; return_spmf (ek, vjoin (s, r)) }"
```

`e2e/Composed_Shared_Z.thy:58-60`

```isabelle
theorem core_tendermint_shared_z_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P>
   \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
```

`e2e/Composed_Shared_Z.thy:69-71`

```isabelle
theorem core_tendermint_shared_z_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P>
   \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
```

`e2e/Composed_Shared_Z.thy:134-135`

```isabelle
lemma c4_r_indep:
  "c4.bits_keygen = do { (ek, s) \<leftarrow> c4_keys0; r \<leftarrow> c4_rgen; return_spmf (ek, vjoin (s, r)) }"
```

</details>

<details>
<summary>e2e/Availability.thy</summary>

`e2e/Availability.thy:32-36`

```isabelle
lemma rs_unique:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and dom: "dom R \<subseteq> {..<length xs}"
    and p: "rs_ok xs d R p" and q: "rs_ok xs d R q"
  shows "p = q"
```

`e2e/Availability.thy:69-70`

```isabelle
definition rs_decode :: "'f::field list \<Rightarrow> nat \<Rightarrow> (nat \<rightharpoonup> 'f) \<Rightarrow> 'f poly" where
  "rs_decode xs d R = (THE p. rs_ok xs d R p)"
```

`e2e/Availability.thy:90-95`

```isabelle
theorem shamir_robust:
  fixes xs :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes xs: "distinct xs" and sh: "sh \<in> set_spmf (shamir_share xs d s)"
    and dom: "dom R \<subseteq> {..<length xs}"
    and few: "d + 2 * card {j \<in> dom R. R j \<noteq> Some (sh ! j)} < card (dom R)"
  shows "vec_decode xs d R = s"
```

`e2e/Availability.thy:131-133`

```isabelle
lemma f_keygen_sharing:
  assumes K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots"
  shows "sh_of K s \<in> set_spmf (share (dk_of K s))"
```

`e2e/Availability.thy:161-164`

```isabelle
definition board_ok :: "'st \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) list)) \<Rightarrow> 'slot
    \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> gf3329)) \<Rightarrow> bool" where
  "board_ok st K s R \<longleftrightarrow> dom R \<subseteq> {..<3 * f + 1}
     \<and> (\<forall>j<3 * f + 1. j \<notin> corrupted st \<longrightarrow> R j = (if (j, s) \<in> shared st then Some (sh_of K s ! j) else None))"
```

`e2e/Availability.thy:173-176`

```isabelle
theorem released_key_available:
  assumes K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and enough: "d + card (dom R \<inter> corrupted st) < card (honest_shares st s)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
```

`e2e/Availability.thy:236-239`

```isabelle
corollary released_key_available_quorum:
  assumes r: "reach st" and K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and df: "d = f" and q: "2 * f + 1 \<le> card (honest_shares st s)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
```

`e2e/Availability.thy:250-254`

```isabelle
corollary released_key_available_all_honest:
  assumes r: "reach st" and K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and df: "d = f" and all: "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corrupted st \<Longrightarrow> (j, s) \<in> shared st"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
    and "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corrupted st \<Longrightarrow> s \<in> decided st j"
```

`e2e/Availability.thy:287-290`

```isabelle
theorem tendermint_key_available:
  assumes "tm.reach st" "K \<in> set_spmf f_keygen" "v \<in> set slot_list" "tm.ram.board_ok st K v R" "d = f"
    and "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corr st \<Longrightarrow> \<exists>r. dec (ps st j) = Some (r, v)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K v"
```

`e2e/Availability.thy:302-304`

```isabelle
lemma toy_board_ok:
  assumes "\<And>j. j < 4 \<Longrightarrow> \<exists>r. dec (ps st j) = Some (r, v)" "corr st = {}"
  shows "toy_tm_sz.tsz.tm.ram.board_ok st K v (\<lambda>j. if j < 4 then Some (toy_tm_sz.sz.sh_of K v ! j) else None)"
```

</details>

<details>
<summary>coupling/Consensus_Coupling.thy</summary>

`coupling/Consensus_Coupling.thy:138-140`

```isabelle
theorem undecided_sealed:
  assumes "reach st" "\<forall>j. s \<notin> decided st j"
  shows "honest_shares st s = {}" and "card (exposed st s) \<le> f"
```

`coupling/Consensus_Coupling.thy:152-154`

```isabelle
theorem conflicting_decision_seals:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'" "later st st'"
  shows "\<forall>j. s \<notin> decided st' j" and "honest_shares st' s = {}" and "card (exposed st' s) \<le> f"
```

`coupling/Consensus_Coupling.thy:179-181`

```isabelle
  assumes locking: "\<lbrakk> reach st; f < card {j. j < n \<and> j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}; s' \<in> decided st i \<rbrakk>
      \<Longrightarrow> \<not> conflict s s'"
    and rule_b: "\<lbrakk> reach st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> (j, s) \<in> lvoted st \<or> s \<in> decided st j"
```

`coupling/Consensus_Coupling.thy:187-189`

```isabelle
theorem locked_vote_exposure:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'"
  shows "card (honest_shares st s) \<le> f" and "card (exposed st s) \<le> 2 * f"
```

`coupling/Consensus_Coupling.thy:223-225`

```isabelle
theorem exposed_binding_cannot_lose:
  assumes "reach st" "2 * f < card (exposed st s)" "later st st'" "s' \<in> decided st' i"
  shows "\<not> conflict s s'"
```

</details>

<details>
<summary>coupling/Tendermint_Model.thy</summary>

`coupling/Tendermint_Model.thy:668-670`

```isabelle
theorem tm_agreement:
  assumes "reach st" "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"
```

`coupling/Tendermint_Model.thy:682-685`

```isabelle
theorem tm_locking:
  assumes "reach st" "f < card {p. p < n \<and> p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"
```

`coupling/Tendermint_Model.thy:800-806`

```isabelle
theorem tm_exposed_binding_cannot_lose:
  assumes "reach st"
    and S: "S \<subseteq> {..<n}" "2 * f + 1 \<le> card S"
    and held: "\<And>j. j \<in> S \<Longrightarrow> j \<in> corr st \<or> (j, r, Some v) \<in> precommits st \<or> (\<exists>r''. dec (ps st j) = Some (r'', v))"
    and later: "execution.later (tstep f False) st st'"
    and d: "dec (ps st' q) = Some (r', w)"
  shows "w = v"
```

`coupling/Tendermint_Model.thy:901`

```isabelle
lemma six_runs: "run 1 True (tinit :: bool tstate) six_rounds = Some six_final"
```

`coupling/Tendermint_Model.thy:904-909`

```isabelle
lemma six_facts:
  "corr six_final = {3}"
  "dec (ps six_final 0) = Some (5, True)"
  "(0, 0, Some False) \<in> precommits six_final"
  "(1, 2, Some False) \<in> precommits six_final"
  "(2, 4, Some False) \<in> precommits six_final"
```

`coupling/Tendermint_Model.thy:919-924`

```isabelle
theorem round_free_binding_exposes_all:
  "\<exists>st :: bool tstate. execution.reach tinit (tstep 1 False) st
     \<and> card (corr st) = 1
     \<and> (\<exists>i r. i < 4 \<and> i \<notin> corr st \<and> dec (ps st i) = Some (r, True))
     \<and> (\<forall>j < 4. j \<notin> corr st \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits st))
     \<and> {j. j < 4 \<and> (j \<in> corr st \<or> (\<exists>r. (j, r, Some False) \<in> precommits st))} = {..<4}"
```

`coupling/Tendermint_Model.thy:981-983`

```isabelle
corollary six_w_cannot_lose:
  assumes "execution.later (tstep 1 False) six_final st'" "dec (ps st' q) = Some (r', w)"
  shows "w = True"
```

</details>

<details>
<summary>coupling/Coupled_Release.thy</summary>

`coupling/Coupled_Release.thy:290-291`

```isabelle
theorem prot_game_is_release_game:
  "prot_game True b \<A> = release_game b (couple True \<A>)"
```

</details>

<details>
<summary>coupling/Coupled_ROM.thy</summary>

`coupling/Coupled_ROM.thy:116-117`

```isabelle
theorem rom_prot_game_is_leak_game:
  "rom_prot_game True b \<A> = rom_leak_game b (couple_rom True \<A>)"
```

`coupling/Coupled_ROM.thy:167-171`

```isabelle
theorem prot_red_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro (prot_red \<A>)))"
```

`coupling/Coupled_ROM.thy:179-183`

```isabelle
corollary coupled_rom_secure_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "rom_prot_adv True \<A> \<le> length slot_list * rom_bound0 seed_gen expand (prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:217-221`

```isabelle
corollary coupled_rom_secure_unchecked_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "rom_prot_adv False \<A> \<le> length slot_list * rom_bound0 seed_gen expand (prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:323-324`

```isabelle
theorem tendermint_sealed_while_undecided:
  "tm.undecided.rom_prot_adv True \<A> \<le> length slot_list * rom_bound seed_gen expand (tm.undecided.prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:332-333`

```isabelle
theorem tendermint_sealed_once_decided_otherwise:
  "tm.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (tm.otherwise.prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:339-344`

```isabelle
corollary tendermint_sealed_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "tm.undecided.rom_prot_adv True \<A> \<le> length slot_list * rom_bound0 seed_gen expand (tm.undecided.prot_red \<A>)"
    and "tm.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound0 seed_gen expand (tm.otherwise.prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:376-394`

```isabelle
locale release_on_locked_vote_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote cinit cstep f corrupted decided conflict shared lvoted
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and f :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared
    and lvoted
```

`coupling/Coupled_ROM.thy:396-397`

```isabelle
sublocale release_on_locked_vote_rom \<subseteq> otherwise: coupled_rom_stable rho_gen key_of nbits encaps decaps_z kem_key_gen zp
  "3 * f + 1" "2 * f" slot_list cinit cstep corrupted shared "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
```

`coupling/Coupled_ROM.thy:422-432`

```isabelle
locale tendermint_locked_vote_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" "2 * f" slot_list
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and f :: nat
    and slot_list :: "(nat \<times> 'v) list"
```

`coupling/Coupled_ROM.thy:434-437`

```isabelle
sublocale tendermint_locked_vote_rom \<subseteq> tm: release_on_locked_vote_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp f slot_list
  tinit "tstep f False" corr "\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
```

`coupling/Coupled_ROM.thy:449-450`

```isabelle
theorem tendermint_locked_vote_sealed_once_decided_otherwise:
  "tm.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (tm.otherwise.prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:456-460`

```isabelle
corollary tendermint_locked_vote_sealed_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "tm.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound0 seed_gen expand (tm.otherwise.prot_red \<A>)"
```

`coupling/Coupled_ROM.thy:477-479`

```isabelle
definition toy_adv where
  "toy_adv = (\<lambda>_. Pause (Inl (PStep (Corrupt 0)))
     (\<lambda>_. Pause (Inr (1 :: gf3329, \<lambda>_ :: unit. 0 :: gf3329)) (\<lambda>_. Pause (Inl (PChallenge (0 :: nat, True))) (\<lambda>_. Done True))))"
```

`coupling/Coupled_ROM.thy:484-486`

```isabelle
lemma toy_tm_locked_lossless:
  "toy_tm_locked.tm.otherwise.rom_prot_adv False toy_adv
   \<le> 2 * toy_tm_locked.rom_bound0 seed_gen expand (toy_tm_locked.tm.otherwise.prot_red toy_adv)"
```

</details>

<details>
<summary>threshold_mlkem/Random_Function.thy</summary>

`threshold_mlkem/Random_Function.thy:152-153`

```isabelle
lemma exec_inline_with_h:
  "exec_gpv Q (inline C (with_h h \<G>) s1) s2 = exec_gpv (plus_oracle Q (hO h)) (inline (pass C) \<G> s1) s2"
```

`threshold_mlkem/Random_Function.thy:169-171`

```isabelle
lemma plossless_full_plus:
  assumes "lossless_gpv \<I>_full gpv"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) gpv"
```

`threshold_mlkem/Random_Function.thy:187-190`

```isabelle
lemma plossless_inline_pass:
  assumes "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<G>"
    and "\<And>s q. plossless_gpv \<I>_full (C s q)"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (inline (pass C) \<G> s)"
```

`threshold_mlkem/Random_Function.thy:194-195`

```isabelle
lemma plus_oracle_typed:
  "set_spmf (plus_oracle L R s q) \<subseteq> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q \<times> UNIV"
```

`threshold_mlkem/Random_Function.thy:473-475`

```isabelle
theorem rand_fun_exec:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  shows "rand_fun T \<bind> (\<lambda>h. exec_gpv (plus_oracle Q (hO h)) \<A> s) = map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (T, s))"
```

</details>

<details>
<summary>threshold_mlkem/ROM_Release.thy</summary>

`threshold_mlkem/ROM_Release.thy:541-543`

```isabelle
theorem rom_leak_exact:
  "spmf (rom_leak_game True \<A>) True - spmf (rom_leak_game False \<A>) True
   = length slot_list * (spmf (kz.rom_cca_derived True (rom_red \<A>)) True - spmf (kz.rom_cca_derived False (rom_red \<A>)) True)"
```

`threshold_mlkem/ROM_Release.thy:644-653`

```isabelle
definition rom_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> real" where
  "rom_bound seed_gen expand R =
     kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen (kz.sim_ro R)
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True (kz.sim_ro R))
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False (kz.sim_ro R))
     + (kz.kr_adv True (kz.with_ro R)
        + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen True (kz.sim_ro R))))
     + (kz.kr_adv False (kz.with_ro R)
        + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen False (kz.sim_ro R))))"
```

`threshold_mlkem/ROM_Release.thy:657-663`

```isabelle
definition rom_bound0 :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> real" where
  "rom_bound0 seed_gen expand R =
     kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen (kz.sim_ro R)
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True (kz.sim_ro R))
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False (kz.sim_ro R))
     + kz.kr_adv True (kz.with_ro R) + kz.kr_adv False (kz.with_ro R)"
```

`threshold_mlkem/ROM_Release.thy:665-667`

```isabelle
lemma rom_bound_lossless:
  assumes "\<And>b. lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro R))"
  shows "rom_bound seed_gen expand R = rom_bound0 seed_gen expand R"
```

`threshold_mlkem/ROM_Release.thy:697-701`

```isabelle
theorem rom_red_lossless:
  assumes A: "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and enc: "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and kk: "lossless_spmf kem_key_gen"
  shows "lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro (rom_red \<A>)))"
```

`threshold_mlkem/ROM_Release.thy:745-749`

```isabelle
corollary rom_leak_secure_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "rom_leak_adv \<A> \<le> length slot_list * rom_bound0 seed_gen expand (rom_red \<A>)"
```

</details>

<details>
<summary>threshold_mlkem/KEM_Steps.thy</summary>

`threshold_mlkem/KEM_Steps.thy:92-95`

```isabelle
theorem seeded_keygen_step:
  "cca_adv \<A> \<le> kem.cca_adv (seeded_keygen seed_gen expand) encaps decaps kem_key_gen \<A>
     + prg_adv seed_gen expand (keygen_distinguisher True \<A>)
     + prg_adv seed_gen expand (keygen_distinguisher False \<A>)"
```

`threshold_mlkem/KEM_Steps.thy:486-490`

```isabelle
theorem derived_z_cca:
  "\<bar>spmf (rom_cca_derived True \<A>) True - spmf (rom_cca_derived False \<A>) True\<bar>
   \<le> kem.cca_adv keygen_z encaps decaps_pair kem_key_gen (sim_ro \<A>)
     + (rom_hit True \<A> + (1 - weight_spmf (rom_cca_uniform True \<A>)))
     + (rom_hit False \<A> + (1 - weight_spmf (rom_cca_uniform False \<A>)))"
```

</details>

<details>
<summary>threshold_mlkem/Threshold_Release.thy</summary>

`threshold_mlkem/Threshold_Release.thy:1326-1328`

```isabelle
theorem release_exact:
  "spmf (release_game True \<A>) True - spmf (release_game False \<A>) True
   = length slot_list * (spmf (cca_game True (release_reduction \<A>)) True - spmf (cca_game False (release_reduction \<A>)) True)"
```

</details>

<details>
<summary>threshold_mlkem/GF3329.thy</summary>

`threshold_mlkem/GF3329.thy:148-149`

```isabelle
theorem gf3329_release_secure:
  "release_adv \<A> \<le> length slot_list * cca_adv (release_reduction \<A>)"
```

</details>

<details>
<summary>threshold_mlkem/Shamir.thy</summary>

`threshold_mlkem/Shamir.thy:139-143`

```isabelle
theorem shamir_shares_uniform:
  fixes xs :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes xs: "distinct xs" "0 \<notin> set xs" "length xs = n" and dn: "d < n"
    and js: "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s) = iid (length js) (spmf_of_set UNIV)"
```

</details>

<details>
<summary>threshold_mlkem/MLKEM_Keygen.thy</summary>

`threshold_mlkem/MLKEM_Keygen.thy:266`

```isabelle
theorem mpc_pool_exact: "mpc_pool = pair_spmf (iid (length slot_list) sq_gen) f_keygen"
```

`threshold_mlkem/MLKEM_Keygen.thy:357-358`

```isabelle
theorem mpc_release_secure:
  "leak_adv \<A> \<le> length slot_list * cca_adv (leak_reduction \<A>)"
```

</details>

<details>
<summary>coupling/Round_Key.thy</summary>

`coupling/Round_Key.thy:23-27`

```isabelle
theorem honest_precommits_agree:
  assumes "execution.reach tinit (tstep f False) st"
    and "i < 3 * f + 1" "i \<notin> corr st" "(i, r, Some v) \<in> precommits st"
    and "j < 3 * f + 1" "j \<notin> corr st" "(j, r, Some w) \<in> precommits st"
  shows "v = w"
```

`coupling/Round_Key.thy:148-150`

```isabelle
lemma history_agrees:
  assumes "execution.reach hinit (hstep f) x" "(p, r, v) \<in> snd x" "(q, r, w) \<in> snd x"
  shows "v = w"
```

`coupling/Round_Key.thy:167-168`

```isabelle
definition seed_out :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "seed_out x j r \<longleftrightarrow> (\<exists>v'. (j, r, v') \<in> snd x)"
```

`coupling/Round_Key.thy:185-187`

```isabelle
theorem seed_exposure_is_locked_vote:
  assumes "execution.reach hinit (hstep f) x"
  shows "rk_shared x = rk_lvoted x"
```

`coupling/Round_Key.thy:204-205`

```isabelle
theorem round_key_rule_b:
  "release_on_locked_vote hinit (hstep f) f (\<lambda>x. corr (fst x)) rk_decided rk_conflict rk_shared rk_lvoted"
```

`coupling/Round_Key.thy:263-267`

```isabelle
theorem losing_layers_sealed:
  assumes "execution.reach hinit (hstep f) x" "dec (ps (fst x) q) = Some (r', w)"
    and "(i, r, v) \<in> snd x" "v \<noteq> w"
  shows "card {j. j < 3 * f + 1 \<and> j \<notin> corr (fst x) \<and> seed_out x j r} \<le> f"
    and "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<le> 2 * f"
```

</details>

<details>
<summary>Round_Pad.thy</summary>

`Round_Pad.thy:201-205`

```isabelle
theorem pad_sharing_hides_secret:
  fixes a :: "nat \<Rightarrow> 'm::finite \<Rightarrow> 'f"
  assumes K: "K \<subseteq> {..<n}" "card K < t"
  shows "map_spmf (\<lambda>us. (corrections (mrg K a us), secret (mrg K a us))) (iid n (spmf_of_set UNIV))
       = pair_spmf (map_spmf (\<lambda>us. corrections (mrg K a us)) (iid n (spmf_of_set UNIV))) (spmf_of_set UNIV)"
```

</details>

<details>
<summary>mpc_adaptive/Core_Protocol.thy</summary>

`mpc_adaptive/Core_Protocol.thy:113-122`

```isabelle
  assumes cs_distinct_slots: "distinct slot_list"
    and cs_slots_nonempty: "slot_list \<noteq> []"
    and cs_d_less_n: "d < n"
    and cs_n_le: "n \<le> 3328"
    and cs_lossless_rho: "lossless_spmf rho_gen"
    and bl: "distinct bl" "set bl = UNIV"
    and lin: "vlinear Ls" "vlinear Le" "vlinear (A \<rho>)"
    and se_surj: "surj (\<lambda>v. (Ls v, Le v))"
    and enc_rho: "rho_of (enc \<rho> t) = \<rho>"
    and enc_that: "that_of (enc \<rho> t) = t"
```

`mpc_adaptive/Core_Protocol.thy:561-566`

```isabelle
lemma core_static:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>(\<pi>, r). (\<pi>, cview C r, copn \<pi> r, ckp \<pi> r, map (cssh \<pi> r) [0..<n])) (pair_spmf rho_gen smu)
       = map_spmf (\<lambda>(r, (ek, dk, sh), x). (rho_of ek, cview C r, csopn C r ek x, (ek, dk),
              map (\<lambda>j. ctr C (cssh (rho_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf smu (pair_spmf key_and_shares caux))"
```

`mpc_adaptive/Core_Protocol.thy:751`

```isabelle
theorem core_real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
```

</details>

<details>
<summary>mpc_adaptive/Adaptive_Sim.thy</summary>

`mpc_adaptive/Adaptive_Sim.thy:356`

```isabelle
theorem real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
```

</details>

<details>
<summary>mpc_active/Attempts.thy</summary>

`mpc_active/Attempts.thy:25`

```isabelle
datatype amove = MCorrupt nat | MAbort nat
```

`mpc_active/Attempts.thy:29-32`

```isabelle
definition astep :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aidx \<Rightarrow> amove \<Rightarrow> aidx option" where
  "astep n d M \<kappa> \<iota> mv = (case mv of
       MCorrupt j \<Rightarrow> (if j < n \<and> j \<notin> fst \<iota> \<and> card (fst \<iota>) < d then Some (insert j (fst \<iota>), snd \<iota>) else None)
     | MAbort i \<Rightarrow> (if i < M \<and> snd \<iota> i < \<kappa> then Some (fst \<iota>, (snd \<iota>)(i := Suc (snd \<iota> i))) else None))"
```

`mpc_active/Attempts.thy:341-348`

```isabelle
  assumes view_res: "C \<subseteq> C' \<Longrightarrow> view C r = res C (view C' r)"
    and tr_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> tr C w g = tr C w g'"
    and lossless_mu: "lossless_spmf \<mu>"
    and C0_ok: "C0 \<subseteq> {..<n}" "card C0 \<le> d"
    and pre_open_ok: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
```

`mpc_active/Attempts.thy:464-466`

```isabelle
lemma pool_adaptive:
  "map_spmf (\<lambda>zs. let \<iota> = corr \<sigma> zs in (\<iota>, pview \<iota> zs, pposts \<iota> zs)) (iid M att)
 = map_spmf (\<lambda>ws. let \<iota> = corr' \<sigma> ws in (\<iota>, pview' \<iota> ws, pposts' \<iota> ws)) (iid M att')"
```

`mpc_active/Attempts.thy:624`

```isabelle
theorem attempts_real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
```

</details>

<details>
<summary>mpc_active/Full_State.thy</summary>

`mpc_active/Full_State.thy:460-463`

```isabelle
lemma full_ext:
  assumes "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>r'. (fview C r', Some (fst r'))) fmu
       = map_spmf (\<lambda>t. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu flk)"
```

</details>

<details>
<summary>mpc_active/Full_Wire.thy</summary>

`mpc_active/Full_Wire.thy:46`

```isabelle
theorem full_state_real_is_ideal: "fs.ext.real_game b \<sigma> \<A> = release_game b (fs.ext.sim \<sigma> \<A>)"
```

</details>

<details>
<summary>mpc_active/Active_Checks.thy</summary>

`mpc_active/Active_Checks.thy:66-73`

```isabelle
  assumes fin_pre: "finite (range pre)"
    and pre_view: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow> prev (view C (h, \<gamma>)) = pre h"
    and sh_inv: "valid \<delta> \<Longrightarrow> map_spmf (sh \<delta>) \<mu>h = \<mu>h"
    and pre_sh: "valid \<delta> \<Longrightarrow> h \<in> set_spmf \<mu>h \<Longrightarrow> pre (sh \<delta> h) = act \<delta> (pre h)"
    and act_inj: "valid \<delta> \<Longrightarrow> inj (act \<delta>)"
    and dview_res: "C \<subseteq> C' \<Longrightarrow> dview \<delta> C z = dres C (dview \<delta> C' z)"
    and sound: "\<not> valid \<delta> \<Longrightarrow> measure (measure_spmf coin) {\<gamma>. pass \<delta> h \<gamma>} \<le> \<epsilon>"
    and eps_nonneg: "0 \<le> \<epsilon>"
```

`mpc_active/Active_Checks.thy:79-81`

```isabelle
definition dv :: "'h \<times> 'g \<Rightarrow> 'dv" where "dv z = \<Delta> (pre (fst z))"

definition eff :: "'h \<times> 'g \<Rightarrow> 'h \<times> 'g" where "eff z = (sh (dv z) (fst z), snd z)"
```

`mpc_active/Active_Checks.thy:95-96`

```isabelle
definition okr :: "'h \<times> 'g \<Rightarrow> bool" where
  "okr z \<longleftrightarrow> (if valid (dv z) then ok (eff z) else pass (dv z) (fst z) (snd z))"
```

`mpc_active/Active_Checks.thy:262-264`

```isabelle
sublocale active_checks \<subseteq> rl: attempt_game keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub "pair_spmf \<mu>h coin" aview ares okr "\<lambda>\<pi> z. kp \<pi> (eff z)" "\<lambda>\<pi> z. ssh \<pi> (eff z)" "\<lambda>\<pi> z. opn \<pi> (eff z)" aux
    "\<lambda>C z. sopn C (eff z)" tr C0 \<kappa> ..
```

`mpc_active/Active_Checks.thy:356-358`

```isabelle
theorem active_secure:
  "rl.real_adv \<sigma> \<A> \<le> real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim \<sigma> \<A>))
      + 2 * (real (length slot_list) * (real (Suc \<kappa>) * \<epsilon>))"
```

</details>

<details>
<summary>mpc_active/Core_Active.thy</summary>

`mpc_active/Core_Active.thy:122-123`

```isabelle
definition apre :: "gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "apre h = (\<lambda>j. if j \<in> A0 then xsh h j else (\<lambda>_. 0))"
```

`mpc_active/Core_Active.thy:128-129`

```isabelle
definition avalid :: "('b \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) \<times> ('b \<Rightarrow> gf3329) \<Rightarrow> bool" where
  "avalid \<delta> \<longleftrightarrow> fst (snd \<delta>) = (\<lambda>_. 0) \<and> snd (snd \<delta>) = (\<lambda>_. 0)"
```

`mpc_active/Core_Active.thy:139-141`

```isabelle
definition apass :: "('b \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) \<times> ('b \<Rightarrow> gf3329)
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<Rightarrow> bool" where
  "apass \<delta> h \<gamma> \<longleftrightarrow> (\<forall>k. fst (snd \<delta>) k + (\<Sum>b\<in>UNIV. \<gamma> k b * snd (snd \<delta>) b) = 0)"
```

`mpc_active/Core_Active.thy:248-250`

```isabelle
theorem core_active_secure:
  "ac.rl.real_adv \<sigma> \<A> \<le> real (length slot_list) * cca_adv (release_reduction (ac.ex.sim \<sigma> \<A>))
      + 2 * (real (length slot_list) * (real (Suc \<kappa>) * (1 / real (CARD(gf3329) ^ CARD('kk)))))"
```

`mpc_active/Core_Active.thy:253`

```isabelle
theorem core_exact_is_ideal: "ac.ex.real_game b \<sigma> \<A> = release_game b (ac.ex.sim \<sigma> \<A>)"
```

`mpc_active/Core_Active.thy:261-264`

```isabelle
global_interpretation toy_active: core_active "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek. toy_decaps (ek ())" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]" 2
  "{0}" "\<lambda>w :: nat \<Rightarrow> bool \<Rightarrow> gf3329. ([], \<lambda>_ :: bool. 0, w 0)"
```

</details>

<details>
<summary>mpc_active/Row_Select.thy</summary>

`mpc_active/Row_Select.thy:314-324`

```isabelle
theorem select_rows:
  fixes q :: "'a spmf"
  shows "iid N (pair_spmf (spmf_of_set (UNIV :: gf3329 set)) q) \<bind> (\<lambda>rows. let nz = filter nzr rows in
       if k \<le> length nz then return_spmf (map nzr rows, take k nz, drop k nz, filter (\<lambda>r. \<not> nzr r) rows)
       else return_pmf None)
   = iid N nz_pat \<bind> (\<lambda>pat. let c = length (filter id pat) in
       if k \<le> c then iid k (unit_row q) \<bind> (\<lambda>sel :: (gf3329 \<times> 'a) list.
            iid (c - k) (unit_row q) \<bind> (\<lambda>rest :: (gf3329 \<times> 'a) list.
            iid (length (filter Not pat)) (zero_row q) \<bind> (\<lambda>fs :: (gf3329 \<times> 'a) list.
            return_spmf (pat, sel, rest, fs))))
       else return_pmf None)"
```

`mpc_active/Row_Select.thy:488-493`

```isabelle
theorem select_bits_fair:
  "iid N (spmf_of_set (UNIV :: gf3329 set)) \<bind> (\<lambda>xs. let nz = filter (\<lambda>x. x \<noteq> 0) xs in
       if k \<le> length nz then return_spmf (map (\<lambda>x. x * x) xs, map gf_bit (take k nz)) else return_pmf None)
   = (iid N (spmf_of_set (UNIV :: gf3329 set)) \<bind> (\<lambda>xs.
       if k \<le> length (filter (\<lambda>x. x \<noteq> 0) xs) then return_spmf (map (\<lambda>x. x * x) xs) else return_pmf None))
     \<bind> (\<lambda>ys :: gf3329 list. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. return_spmf (ys, bs)))"
```

</details>

<details>
<summary>mpc_active/Degree_Check.thy</summary>

`mpc_active/Degree_Check.thy:97-102`

```isabelle
theorem degree_check_sound:
  fixes E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::{field,finite}" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "E b0 \<notin> deg_evals k pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. Bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * E b i)) \<in> deg_evals k pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
```

`mpc_active/Degree_Check.thy:113-118`

```isabelle
theorem degree_zero_check_sound:
  fixes E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::{field,finite}" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "E b0 \<notin> deg_evals0 k pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. Bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * E b i)) \<in> deg_evals0 k pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
```

</details>

<details>
<summary>mpc_active/Erase_Order.thy</summary>

`mpc_active/Erase_Order.thy:28-29`

```isabelle
  assumes erase_by: "p \<in> H \<Longrightarrow> erased p \<le> T + \<Delta>"
    and post_after: "p \<in> H \<Longrightarrow> T + \<Delta> < posted p"
```

`mpc_active/Erase_Order.thy:47-49`

```isabelle
theorem no_full_state_once_visible:
  assumes "p \<in> H" "visible t"
  shows "\<not> full_state p t"
```

`mpc_active/Erase_Order.thy:69-71`

```isabelle
lemma per_party_rule_insufficient:
  "\<exists>(erased :: bool \<Rightarrow> nat) posted. (\<forall>p. T \<le> erased p \<and> erased p < posted p)
      \<and> (\<exists>p q t. posted q \<le> t \<and> t < erased p)"
```

</details>

<details>
<summary>mpc_active/Abort_Blame.thy</summary>

`mpc_active/Abort_Blame.thy:20-24`

```isabelle
theorem abort_names_corrupt:
  assumes fail: "check_fails (posts C)"
    and hon: "\<And>p. p \<in> H \<Longrightarrow> honest_view C p"
    and del: "\<And>a b. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> delivered C a b"
  shows "(\<exists>p. blamed C p \<and> p \<notin> H) \<or> (\<exists>p q. disputed C p q \<and> (p \<notin> H \<or> q \<notin> H))"
```

`mpc_active/Abort_Blame.thy:42-47`

```isabelle
theorem abort_spares_honest:
  assumes hon: "\<And>p. p \<in> H \<Longrightarrow> honest_view C p"
    and del: "\<And>a b. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> delivered C a b"
    and fin: "finite (- H)" "card (- H) \<le> t"
    and p: "p \<in> H"
  shows "\<not> blamed C p" and "\<not> (\<exists>Q. (\<forall>q\<in>Q. disputed C p q) \<and> t < card Q)"
```

</details>

<details>
<summary>Route_M.thy</summary>

`Route_M.thy:268-276`

```isabelle
definition Hset :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat set" where
  "Hset os bt = {i. i < N \<and> (\<exists>od\<in>set bt. fst od = fst (os ! i) \<and> fst (snd od) = fst (snd (os ! i)))}"

definition valid where
  "valid ch os bt \<longleftrightarrow> (\<forall>m. (\<Sum>i\<in>Hset os bt. fst (snd ch) i m) = (\<Sum>i\<in>Hset os bt. fst (snd (snd ch)) i m))"

definition fin where
  "fin A3 ch os bt s2 S = (if valid ch os bt
     then A3 s2 (if B.accepts bt then Some (map S hm) else None) else return_spmf False)"
```

`Route_M.thy:794-802`

```isabelle
definition prf_game where
  "prf_game b D1 D2 D3 = do {
     (x1, a) \<leftarrow> (D1 :: _ spmf);
     ks \<leftarrow> sampf (\<lambda>_. kem_key_gen) hp;
     v1 \<leftarrow> sampf (\<lambda>_. spmf_of_set UNIV) hp;
     v2 \<leftarrow> sampf (\<lambda>_. spmf_of_set UNIV) hp;
     (x2, a') \<leftarrow> (D2 a (F1f b ks v1 x1) :: _ spmf);
     (D3 a' (F2f b ks v1 v2 x1 x2) :: bool spmf)
   }"
```

`Route_M.thy:1285-1289`

```isabelle
theorem route_m_secure:
  "rm_adv A1 A2 A3 \<le> 2 * fail_prob + 2 * coll_prob
     + mcca_adv A1 (rB2 True A2) (rB3 A3) + mcca_adv A1 (rB2 False A2) (rB3 A3)
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"
```

`Route_M.thy:1444-1445`

```isabelle
definition tl3 :: "(nat \<times> nat \<times> nat) list" where
  "tl3 = filter (\<lambda>(i, i', j). i' \<noteq> i) (List.product [0..<N] (List.product [0..<N] hm))"
```

</details>

<details>
<summary>Route_M_CCA.thy</summary>

`Route_M_CCA.thy:16-25`

```isabelle
definition cca1_game :: "bool \<Rightarrow> ('pk \<Rightarrow> 'a spmf) \<Rightarrow> ('a \<Rightarrow> 'kc \<times> 'k \<Rightarrow> ('kc list \<times> 'b) spmf)
    \<Rightarrow> ('b \<Rightarrow> ('kc \<Rightarrow> 'k option) \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "cca1_game b D1 D2 D3 = do {
     \<sigma> \<leftarrow> seed_gen;
     a \<leftarrow> D1 (kem_pk \<sigma>);
     r \<leftarrow> coin_gen;
     k1 \<leftarrow> kem_key_gen;
     (qs, a') \<leftarrow> D2 a (fst (encaps_det (kem_pk \<sigma>) r), if b then snd (encaps_det (kem_pk \<sigma>) r) else k1);
     D3 a' (\<lambda>c. if c \<in> set qs \<and> c \<noteq> fst (encaps_det (kem_pk \<sigma>) r) then Some (decaps (kem_sk \<sigma>) c) else None)
   }"
```

`Route_M_CCA.thy:285-290`

```isabelle
theorem route_m_ind_cca:
  "rm_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (\<Sum>h<length hp. K.cca1_adv (E1 h A1) (E2 h (rB2 True A2)) (E3 h (rB3 A3)))
     + (\<Sum>h<length hp. K.cca1_adv (E1 h A1) (E2 h (rB2 False A2)) (E3 h (rB3 A3)))
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"
```

`Route_M_CCA.thy:304`

```isabelle
lemma length_hp: "length hp = N * (n - card C)"
```

</details>

<details>
<summary>Linear_Release.thy</summary>

`Linear_Release.thy:232-238`

```isabelle
theorem view_depends_only_on_sum:
  fixes xs xs' :: "('m::finite \<Rightarrow> 'f) list"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "length xs' = length xs"
    and sum: "\<And>m. (\<Sum>i<length xs. (xs ! i) m) = (\<Sum>i<length xs. (xs' ! i) m)"
  shows "map_spmf (view C xs) (iid (length xs) (order_rand (t - 1)))
       = map_spmf (view C xs') (iid (length xs') (order_rand (t - 1)))"
```

`Linear_Release.thy:426-428`

```isabelle
theorem ciphertext_once:
  assumes "accepts B" "j < n" "i < length B" "i' < length B" "ct (B ! i') j = ct (B ! i) j"
  shows "i' = i"
```

`Linear_Release.thy:469-472`

```isabelle
theorem member_sum_split:
  assumes acc: "accepts B" and j: "j < n" and H: "H \<subseteq> {..<length B}"
    and dec': "\<And>c. c \<notin> (\<lambda>i. ct (B ! i) j) ` H \<Longrightarrow> dec' c = dec c"
  shows "member_sum dec j B = (\<Sum>i\<in>H. contrib dec j (B ! i)) + (\<Sum>i\<in>{..<length B} - H. contrib dec' j (B ! i))"
```

</details>

<details>
<summary>Tickets.thy</summary>

`Tickets.thy:239-240`

```isabelle
theorem cover_exact:
  "j < 2 ^ d \<Longrightarrow> (\<exists>c\<in>set (cover d S). \<exists>r. bitsof d j = c @ r) \<longleftrightarrow> S j"
```

`Tickets.thy:361`

```isabelle
theorem off_path: "diverge q p \<Longrightarrow> descend_off q (punct s q) p = node s p"
```

`Tickets.thy:454-459`

```isabelle
theorem resolved_forward_secure:
  "\<bar>spmf (bind_spmf node_gen (\<lambda>s. C (lefts (ev (spine (p @ ob) (tshape d nm S)) s))
         (sdu (ev (tshape d nm S) (node s (p @ ob))) g))) True
    - spmf (bind_spmf (auxI (spine (p @ ob) (tshape d nm S))) (\<lambda>aux.
         bind_spmf (sampa (\<lambda>_. seed_gen) (map nm (filter (\<lambda>j. \<not> S j) [0..<2 ^ d])) g) (\<lambda>sd. C aux sd))) True\<bar>
   \<le> gb (spine (p @ ob) (tshape d nm S)) (\<lambda>zs. C (lefts zs) (sdu zs g))"
```

`Tickets.thy:522-523`

```isabelle
theorem labelled_cpa:
  "L.cpa_adv \<A> \<le> cpa_adv (unlab \<A>) + lh_adv (lh_red True \<A>) + lh_adv (lh_red False \<A>)"
```

`Tickets.thy:641-650`

```isabelle
theorem leak_secrecy:
  assumes rc: "\<And>i s. i \<in> set mems \<Longrightarrow> rc i (T.punct s (path i)) = lk i s"
    and ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>x sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 x (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "\<bar>spmf (leak_game lk True \<A>1 \<A>2) True - spmf (leak_game lk False \<A>1 \<A>2) True\<bar>
     \<le> rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal rc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2)"
```

`Tickets.thy:740-748`

```isabelle
theorem branch_secrecy:
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>x sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 x (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "\<bar>spmf (leak_game blk True \<A>1 \<A>2) True - spmf (leak_game blk False \<A>1 \<A>2) True\<bar>
     \<le> rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal brc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal brc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal brc aux)) \<A>2)"
```

`Tickets.thy:811-814`

```isabelle
definition tlk where
  "tlk i s = ((\<lambda>j. if j < 2 ^ bits \<and> j \<noteq> jt then Some (T.node s (pl @ ot @ bitsof bits j)) else None),
     (\<lambda>S. if S jt then None else Some (map (\<lambda>c. T.node s (pl @ ot @ c)) (cover bits S))),
     T.punct s pl, T.punct (T.node s pl) ot)"
```

`Tickets.thy:850-858`

```isabelle
theorem ticket_static_secrecy:
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>x sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 x (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "\<bar>spmf (leak_game tlk True \<A>1 \<A>2) True - spmf (leak_game tlk False \<A>1 \<A>2) True\<bar>
     \<le> rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal trc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal trc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal trc aux)) \<A>2)"
```

`Tickets.thy:864-865`

```isabelle
corollary ticket_cpa_term:
  "K.cpa_adv \<A> \<le> B.cpa_adv (B.unlab \<A>) + B.lh_adv (B.lh_red True \<A>) + B.lh_adv (B.lh_red False \<A>)"
```

`Tickets.thy:965-967`

```isabelle
theorem adj_leak:
  assumes dist: "distinct (map (\<lambda>i. tat i jt) mems)"
  shows "spmf (adj_game b \<A>1 \<A>2 \<A>3) True = spmf (leak_game tlk b (A1of \<A>1) (A2of \<A>2 \<A>3)) True"
```

</details>

<details>
<summary>tske/TSKE_DKG.thy</summary>

`tske/TSKE_DKG.thy:219-221`

```isabelle
  assumes pts_nonzero: "0 \<notin> set pts" and pts_le: "length pts \<le> d"
    and w_public: "dot (ww pp (base pp k) a) k = wval pp (base pp k) a"
    and pre_base: "base pp (pre pp (base pp k)) = base pp k"
```

`tske/TSKE_DKG.thy:373-375`

```isabelle
theorem deal_cong:
  assumes b: "base pp k = base pp k'"
  shows "deal pp k = deal pp k'"
```

`tske/TSKE_DKG.thy:400`

```isabelle
theorem dealer_view_simulatable: "deal pp k = sim pp (base pp k)"
```

`tske/TSKE_DKG.thy:406-408`

```isabelle
corollary dealer_view_independent:
  fixes K :: "('m \<Rightarrow> 'f) spmf"
  shows "bind_spmf K (\<lambda>k. map_spmf (Pair k) (deal pp k)) = bind_spmf K (\<lambda>k. map_spmf (Pair k) (sim pp (base pp k)))"
```

`tske/TSKE_DKG.thy:424-425`

```isabelle
theorem generation_view_simulatable:
  "deal_all xs = sim_all (map (\<lambda>x. (fst x, base (fst x) (snd x))) xs)"
```

</details>

<details>
<summary>tske/TSKE_Generation.thy</summary>

`tske/TSKE_Generation.thy:48-55`

```isabelle
definition ideal_view where
  "ideal_view = do {
     A \<leftarrow> spmf_of_set UNIV;
     s \<leftarrow> spmf_of_pmf sec;
     e \<leftarrow> spmf_of_pmf err;
     u \<leftarrow> spmf_of_set UNIV;
     (M, y) \<leftarrow> H.accepted s e;
     map_spmf (Pair (A, M)) (D.sim (A, M) (u, hint M s e y)) }"
```

`tske/TSKE_Generation.thy:63-64`

```isabelle
theorem generation_secrecy:
  "\<bar>spmf (bind_spmf real_view Dst) True - spmf (bind_spmf ideal_view Dst) True\<bar> = H.adv (view_reduction Dst)"
```

</details>

<details>
<summary>tske/TSKE_Release.thy</summary>

`tske/TSKE_Release.thy:43-46`

```isabelle
theorem bias_bound:
  assumes sel: "\<And>ps. sel ps \<in> cands" and fin: "finite cands"
  shows "measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek sel)) E
       \<le> (\<Sum>a\<in>cands. measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek (\<lambda>_. a))) E)"
```

`tske/TSKE_Release.thy:180-181`

```isabelle
theorem tske_sealed_while_undecided:
  "undecided.prot_adv True \<A> \<le> length slot_list * cca_adv (release_reduction (undecided.couple True \<A>))"
```

`tske/TSKE_Release.thy:187-188`

```isabelle
theorem tske_sealed_once_decided_otherwise:
  "otherwise.prot_adv False \<A> \<le> length slot_list * cca_adv (release_reduction (otherwise.couple True \<A>))"
```

`tske/TSKE_Release.thy:238-244`

```isabelle
definition hint_adv :: "('ek \<Rightarrow> 'ek spmf) \<Rightarrow> ('ek \<times> ('m \<Rightarrow> 'f) \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "hint_adv hs D = dist_adv (dkg_keygen contrib h hpub hsec wt asec mk_ek sel) (sim_keygen hs) D"

lemma cca_hint_split:
  "cca_adv \<B> \<le> kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen \<B>
     + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True \<B>)
     + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False \<B>)"
```

`tske/TSKE_Release.thy:249-253`

```isabelle
theorem tske_sealed_while_undecided_hints:
  "undecided.prot_adv True \<A> \<le> length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen (release_reduction (undecided.couple True \<A>))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True (release_reduction (undecided.couple True \<A>)))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False (release_reduction (undecided.couple True \<A>))))"
```

`tske/TSKE_Release.thy:265-269`

```isabelle
theorem tske_sealed_once_decided_otherwise_hints:
  "otherwise.prot_adv False \<A> \<le> length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen (release_reduction (otherwise.couple True \<A>))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True (release_reduction (otherwise.couple True \<A>)))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False (release_reduction (otherwise.couple True \<A>))))"
```

</details>

<details>
<summary>tske/TSKE_Verify.thy</summary>

`tske/TSKE_Verify.thy:83-87`

```isabelle
theorem fingerprint_coincidence:
  fixes \<sigma> \<sigma>' :: "'m::finite \<Rightarrow> 'f::{field,finite}" and \<mu> \<mu>' :: "'k::finite \<Rightarrow> 'f"
  assumes ne: "\<sigma>' \<noteq> \<sigma>"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set))) {\<rho>. fpr \<rho> \<sigma>' \<mu>' = fpr \<rho> \<sigma> \<mu>}
       = 1 / real CARD('k \<Rightarrow> 'f)"
```

`tske/TSKE_Verify.thy:172-177`

```isabelle
theorem wrong_share_detected:
  fixes \<sigma> \<sigma>c :: "'m \<Rightarrow> 'f" and \<mu> \<mu>c :: "'k \<Rightarrow> 'f"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set)))
      {\<rho>. \<exists>\<sigma>'. \<sigma>' \<noteq> \<sigma> \<and> share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> (fpr \<rho> \<sigma> \<mu>) sl j \<sigma>'
            \<and> \<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (fpr \<rho> \<sigma> \<mu>) \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)}
     \<le> 1 / real CARD('k \<Rightarrow> 'f)"
```

`tske/TSKE_Verify.thy:351-353`

```isabelle
theorem bad_release_never_names_honest:
  assumes "names (BadRelease r sg) = Some j"
  shows "forgery r sg \<or> collision_in (insert (PRel r) msgs)"
```

`tske/TSKE_Verify.thy:365-367`

```isabelle
theorem losing_release_never_names_honest:
  assumes "names (LosingRelease r sg B c) = Some j"
  shows "forgery r sg \<or> collision_in (known r B) \<or> fork c"
```

`tske/TSKE_Verify.thy:416-418`

```isabelle
theorem early_release_never_names_honest:
  assumes "names (EarlyRelease r sg B c) = Some j"
  shows "forgery r sg \<or> collision_in (known r B) \<or> fork c \<or> cycle_in (known r B)"
```

</details>

<details>
<summary>lattice/Lattice_Assumptions.thy</summary>

`lattice/Lattice_Assumptions.thy:34-35`

```isabelle
definition rho :: "real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real" where
  "rho \<sigma> c z = exp (- (of_int z - c)\<^sup>2 / (2 * \<sigma>\<^sup>2))"
```

`lattice/Lattice_Assumptions.thy:39-40`

```isabelle
definition dgauss :: "real \<Rightarrow> real \<Rightarrow> int pmf" where
  "dgauss \<sigma> c = embed_pmf (\<lambda>z. rho \<sigma> c z / (\<Sum>\<^sub>\<infinity>z. rho \<sigma> c z))"
```

`lattice/Lattice_Assumptions.thy:157-158`

```isabelle
definition accepted :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> ('M \<times> 'y) spmf" where
  "accepted s e = cond_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) {(M, y). ok (hint M s e y)}"
```

`lattice/Lattice_Assumptions.thy:206`

```isabelle
theorem long_accepted_bound: "pmf (long_accepted xs) True \<le> length xs * \<epsilon>"
```

`lattice/Lattice_Assumptions.thy:270-275`

```isabelle
  and G4_convolution:  \<comment> \<open>2026/021 Lemma 5, spherical, on \<open>Z^n\<close>\<close>
    "\<And>(\<sigma>0::real) \<sigma>1 \<epsilon>. \<lbrakk>0 < \<epsilon>; \<epsilon> \<le> 1/2; \<sigma>0 \<ge> eta_Z CARD('n) \<epsilon>;
        sqrt (1 / (1/\<sigma>0\<^sup>2 + 1/\<sigma>1\<^sup>2)) \<ge> eta_Z CARD('n) \<epsilon>\<rbrakk> \<Longrightarrow>
      close (8 * \<epsilon>)
        (spmf_of_pmf (do { x0 \<leftarrow> dgauss_vec \<sigma>0; x1 \<leftarrow> dgauss_vec \<sigma>1; return_pmf (x0 + x1) }))
        (spmf_of_pmf (dgauss_vec (sqrt (\<sigma>0\<^sup>2 + \<sigma>1\<^sup>2)) :: (int,'n) vec pmf))"
```

</details>

<details>
<summary>function_release/Function_Release.thy</summary>

`function_release/Function_Release.thy:182`

```isabelle
theorem sign_threshold: "0 < excess B p \<longleftrightarrow> p < price B"
```

`function_release/Function_Release.thy:297-298`

```isabelle
theorem equilibrium_iff_interval:
  "equilibrium B p \<longleftrightarrow> strict B p \<le> offered B \<and> offered B \<le> weak B p"
```

`function_release/Function_Release.thy:307-308`

```isabelle
theorem price_equilibrium:
  "equilibrium B (price B) \<and> sum_list (fills (price B) (offered B - strict B (price B)) B) = offered B"
```

`function_release/Function_Release.thy:324-325`

```isabelle
theorem price_least_equilibrium:
  "equilibrium B (price B) \<and> (\<forall>p. equilibrium B p \<longrightarrow> price B \<le> p)"
```

`function_release/Function_Release.thy:334-336`

```isabelle
theorem order_at_price:
  assumes "0 < price B"
  shows "0 < at_price B (price B)" and "\<exists>b\<in>set B. fst b = price B \<and> 0 < fst (snd b)"
```

`function_release/Function_Release.thy:353-357`

```isabelle
lemma no_trade_example:
  assumes "bl < sl"
  shows "price [(bl, 1, False), (sl, 1, True)] = bl"
    and "fills bl (offered [(bl, 1, False), (sl, 1, True)] - strict [(bl, 1, False), (sl, 1, True)] bl)
           [(bl, 1, False), (sl, 1, True)] = [0, 1]"
```

`function_release/Function_Release.thy:410-414`

```isabelle
theorem price_is_highest_bid:
  assumes asks: "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> h \<le> fst b"
    and bids: "\<forall>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> fst b \<le> h"
    and top: "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> fst b = h"
  shows "price B = h"
```

`function_release/Function_Release.thy:459-465`

```isabelle
theorem no_trade_when_separated:
  assumes asks: "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> h < fst b"
    and bids: "\<forall>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> fst b \<le> h"
    and top: "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> fst b = h"
  shows "price B = h"
    and "fills (price B) (offered B - strict B (price B)) B
       = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
```

`function_release/Function_Release.thy:475-477`

```isabelle
lemma price_no_buyer:
  assumes "\<forall>b\<in>set B. \<not> snd (snd b) \<longrightarrow> fst (snd b) = 0"
  shows "price B = 0"
```

`function_release/Function_Release.thy:487-491`

```isabelle
lemma tie_order_example:
  shows "price [(c, 1, False), (c, 1, True)] = c" and "price [(c, 1, True), (c, 1, False)] = c"
    and "offered [(c, 1, False), (c, 1, True)] - strict [(c, 1, False), (c, 1, True)] c = 1"
    and "fills c 1 [(c, 1, False), (c, 1, True)] = [1, 0]"
    and "fills c 1 [(c, 1, True), (c, 1, False)] = [1, 0]"
```

`function_release/Function_Release.thy:610-616`

```isabelle
theorem search_view_depends_only_on_run:
  fixes xs xs' :: "('m \<Rightarrow> 'f) list"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "length xs' = length xs"
    and same: "run xs' = run xs"
  shows "map_spmf (\<lambda>(css, \<omega>s). sview C xs css \<omega>s) (coins (length xs))
       = map_spmf (\<lambda>(css, \<omega>s). sview C xs' css \<omega>s) (coins (length xs'))"
```

`function_release/Function_Release.thy:843-845`

```isabelle
theorem sign_is_threshold:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "posi bound (S.ex (orders B) p) \<longleftrightarrow> p < price B"
```

`function_release/Function_Release.thy:849-851`

```isabelle
theorem search_finds_price:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "snd (bisect (\<lambda>p. posi bound (S.ex (orders B) p)) k 0 (2 ^ k - 1)) = price B"
```

`function_release/Function_Release.thy:858-860`

```isabelle
lemma run_orders:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "S.run (orders B) = fst (bisect (\<lambda>p. p < price B) k 0 (2 ^ k - 1))"
```

`function_release/Function_Release.thy:866-873`

```isabelle
theorem search_view_depends_only_on_price:
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and B: "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
    and B': "\<forall>b\<in>set B'. fst b < 2 ^ k" "int (units_total B') \<le> bound"
    and len: "length B' = length B"
    and pr: "price B' = price B"
  shows "map_spmf (\<lambda>(css, \<omega>s). S.sview C (orders B) css \<omega>s) (S.coins (length B))
       = map_spmf (\<lambda>(css, \<omega>s). S.sview C (orders B') css \<omega>s) (S.coins (length B'))"
```

</details>
