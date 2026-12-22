## Brief: the first check against a deviating set that grows inside an attempt (lane mpc-proof4, for the fork that proved the int-z chain; written by the parent 2026-12-22 15:10 EST)

### Why this exists (the human's words, relayed by the coordinator at about 15:00)

"ember asks that the two false statements be addressed, not accepted. [...] (1) Late corruption inside an attempt: the protocol does allow a validator to be corrupted between the check coin and the check posts, so a theorem for a set fixed before the attempt is a theorem about a weaker adversary than the code faces, and the proved union bound (reachable sets / q^13) is useless at real sizes (the number of reachable sets is a binomial). Close it one of two ways and say which: prove the bound that is actually small for the growing set (your (e + 1)/q^13 form, with the correlated-agreement step it needs, or another route), so `core_active_secure` covers adaptive growth with an explicit term; or, if that cannot be proved, specify the protocol change that makes the set effectively fixed before the challenge [...] Do not leave it as "the paper may claim less"."

The parent's decision: prove it. No protocol change is specified, because none that I can find works without a homomorphic commitment: a member corrupted after the coin lies about a share only it and a corrupt dealer know, and on a passing check nothing is opened. If the proof below turns out false at some step, stop and send me the step and a countermodel at once; that is the only case in which the protocol-change route is reopened.

### What is already there (read these first; all are in the workshop tree `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/`, uncommitted, synced by fork -dev2 today)

- `mpc_active/Wire_Active.thy`: `deg_on k H pt` (functions on H that are values of a polynomial of degree at most k), `c1_error_caught_later_sets` (the union bound: (number of candidate sets) / |F|^K, lines 278ff) and `late_corruption_second_shot` (why a factor is needed). The check in the model: for each of K = CARD('k) components c the word `λi. poly (B c) (pt i) + eb i c + (∑b. γ c b * (poly (X b) (pt i) + err b i))` must be in `deg_on k H pt`; γ :: 'k ⇒ 'b ⇒ 'f is uniform. In the code 'f is GF(3329) and K = 13: the thirteen components are the coordinates of one coefficient in GF(3329^13) = GF(3329)[X]/(X^13 − 2) (`/Users/ember/dev/pqtr/crates/pqtr-mpc/src/ext.rs`, lines 1–5 and the irreducibility test at 308ff), and the rows have entries in GF(3329).
- `mpc_active/Check_Sound.thy`, `Active_Checks.thy`, `Core_Active.thy` (`core_active_secure`: term 2·M·(κ+1)/3329^13, for a deviating set fixed before the attempt), `mpc_adaptive/Staged_Index.thy` (the staged lift: `sview_res`, `staged_coincide`, `staged_from_static`).
- Fork -dev2's report section, which says exactly where the fixed set enters: `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/mp4-dev2/report-section.md`.
- Literature, for orientation only (the proof below is self-contained and is not the proof of either paper): Ben-Sasson, Carmon, Ishai, Kopparty, Saraf, "Proximity gaps for Reed–Solomon codes", `/Users/ember/archive/IACR-eprint-mirror/2020/654.pdf`, Theorem 4.1 (unique decoding radius, error n/q for a line); Ames, Hazay, Ishai, Venkitasubramaniam, "Ligero", `/Users/ember/archive/IACR-eprint-mirror/2022/1608.pdf`, Lemma 4.2 (radius d/3 only, which is not enough here: with no corruption before the coin, e = f and the distance is 2f + 1). Local library `/Users/ember/paperbin/` (grep "proxim"); anything else through `python3 -I /Users/ember/swarm/research.py` (technical terms only in queries). Tag in your report which of these you read.

### The statement to prove, in words

Adversary: it has fixed every row (the shares all members hold, i.e. `X b` and `err b`, and the blind `B c`, `eb`) before the coin. H is the set of members honest when the coin is revealed; the adversary may corrupt at most e more of them after seeing γ, and it chooses which. Parameters: k the degree bound, 2e + k + 1 ≤ card H (at n = 3f + 1, degree f, a corrupted before the coin, e = f − a, card H = n − a, this is 3f + 1 − 2a ≤ 3f + 1 − a: true).

Bad event: there is S ⊆ H with card S ≤ e such that the check passes on H − S for all K components, and some row is not in `deg_on k (H − S) pt`.

To prove: the probability of the bad event over uniform γ is at most τ / |F|^K with τ explicit and polynomial in e, card H and the number of rows (the proof below gives τ = max(e, R·((2e + k + 1)·e + 1) + e) or close to it, R the number of rows; at n = 2000, e = 666, R = 6192 that is below 2^34, against 3329^13 > 2^152). The sharp constant e + 1 is not required. What is required is that no binomial appears.

### The proof (parent's own; check every step, it has not been machine-checked)

Work over a field 𝕂 (any field, later 𝕂 = GF(3329^13)) with the evaluation points x_j = pt j in 𝕂, distinct on H. Code C = values on H of polynomials of degree ≤ k. "u is e-close" means u agrees with a codeword outside a set of at most e positions. Since 2e + k + 1 ≤ card H, an e-close word has exactly one such codeword.

(L0) A homogeneous linear system with more unknowns than equations has a non-zero solution: for finite index sets U, M with card M < card U and a : U ⇒ M ⇒ 𝕂 there is c, not zero on U, with ∑u∈U. c u * a u m = 0 for all m ∈ M. Induction on M with one elimination step. (Or the library's `dependent_biggerset` if you find a convenient vector space; the induction is about 60 lines and needs nothing.)

(L1) Line. u0, u1 : H ⇒ 𝕂. A = {z. u0 + z·u1 is e-close}. If card A ≥ (2e + k + 1)·e + 2 then there are T ⊆ H with card T ≤ e and polynomials Q0, Q1 of degree ≤ k with u0 = Q0 ∘ pt and u1 = Q1 ∘ pt on H − T.
  1. Choose H0 ⊆ H with exactly N = 2e + k + 1 elements. For z ∈ A let P_z be the codeword polynomial and E_z the positions of H where u_z differs from it (card ≤ e).
  2. Bivariate Berlekamp–Welch by counting. Unknowns λ_{i,m} (i ≤ e, m ≤ e) and β_{i,m} (i ≤ e + k, m ≤ e + 1). Equations, one for each j ∈ H0 and m ∈ {0..e+1}: (∑i. λ_{i,m} x_j^i)·u0 j + (∑i. λ_{i,m−1} x_j^i)·u1 j = ∑i. β_{i,m} x_j^i, with λ_{i,−1} = λ_{i,e+1} = 0. Unknowns minus equations = (e+1)² + (e+k+1)(e+2) − (2e+k+1)(e+2) = 1, so by L0 a non-zero solution exists. With Λ_z(X) = ∑i (∑m λ_{i,m} z^m) X^i and B_z(X) = ∑i (∑m β_{i,m} z^m) X^i: for every z and j ∈ H0, Λ_z(x_j)·(u0 j + z·u1 j) = B_z(x_j).
  3. Not all λ are zero (else every ∑i β_{i,m} X^i, of degree ≤ e + k < N, vanishes at N points, so all β are zero too).
  4. For z ∈ A: B_z − Λ_z·P_z has degree ≤ e + k and vanishes at the ≥ N − e = e + k + 1 points of H0 − E_z, so B_z = Λ_z·P_z, and therefore Λ_z(x_j) = 0 for j ∈ E_z ∩ H0.
  5. g_j(Z) = ∑m (∑i λ_{i,m} x_j^i) Z^m, a polynomial of degree ≤ e with g_j(z) = Λ_z(x_j). S* = {j ∈ H0. g_j = 0}. Some coefficient polynomial ∑m λ_{i,m} Z^m is non-zero, so Λ_z ≠ 0 for all but ≤ e values of z; for such a z, Λ_z (degree ≤ e, non-zero) vanishes on S*, so card S* ≤ e. R = {z. ∃j ∈ H0 − S*. g_j(z) = 0} has at most N·e elements. For z ∈ A − R: E_z ∩ H0 ⊆ S*.
  6. card A ≥ N·e + 2 gives z1 ≠ z2 in A − R. Then on H0 − S*: u1 = Q1 ∘ pt with Q1 = (P_z1 − P_z2)/(z1 − z2), and u0 = Q0 ∘ pt with Q0 = P_z1 − z1·Q1.
  7. From H0 to H. For z ∈ A, P_z and Q0 + z·Q1 agree on H0 − (S* ∪ E_z), at least k + 1 points, so P_z = Q0 + z·Q1. T = {j ∈ H. u0 j ≠ Q0(x_j) ∨ u1 j ≠ Q1(x_j)}. For j ∈ T the map z ↦ (u0 j − Q0(x_j)) + z·(u1 j − Q1(x_j)) has at most one zero. For z ∈ A, all of T − E_z are zeros at z, so card T − e ≤ (number of j ∈ T that vanish at z); summing over z ∈ A: card A·(card T − e) ≤ card T. If card T ≥ e + 1 this gives card A ≤ e + 1, which is false. So card T ≤ e.

(L2) Rows with independent coefficients. w0 (coefficient 1) and w_b for b in a finite set of rows; u_γ = w0 + ∑b γ b·w_b, γ uniform over rows ⇒ 𝕂. Let τ1 = (2e + k + 1)·e + 1 (so L1's hypothesis is card A > τ1). Claim: if more than (R·τ1 + e)/|𝕂| of all γ give an e-close u_γ (R the number of rows; adjust the constant to what the induction gives), then there is T, card T ≤ e, with every w_b and w0 in agreement with a codeword on H − T. Induction on the rows, peeling one row b*: for γ' on the other rows consider the line base v_γ' = w0 + ∑b≠b* γ' b·w_b, direction w_b*. Let G = {γ'. the line has more than τ1 close points}. Counting gives G large; for γ' ∈ G, L1 gives T_γ' with v_γ' and w_b* both right off T_γ'. So v_γ' is e-close for γ' ∈ G, and by the induction hypothesis the other rows are right off a set T'; let T'' be the union of the true error positions of those rows (inside T'). Outside a set of at most e·|𝕂|^(rows−2) values of γ' the error positions of v_γ' are all of T'' (each position of T'' is the zero set of a non-zero affine form). So some γ' ∈ G has error positions exactly T'', and T'' ∪ (error positions of w_b*) ⊆ T_γ', of size ≤ e. Uniqueness of the close codeword (2e + k + 1 ≤ card H) is used throughout.

(L3) The bad event. If L2's conclusion holds with T: all rows are codeword + error with errors inside T; the check passing on H − S forces the error of u_γ (which is the γ-combination of the row errors, by uniqueness) to vanish outside S; a row not right on H − S has an error at some j ∈ T − S; the combination at that j is a non-constant affine form in γ unless only w0 is wrong there (then it never vanishes); union over j ∈ T: at most e/|𝕂|. If L2's conclusion fails: the check passes for some S only if u_γ is e-close, probability at most (R·τ1 + e)/|𝕂|. So the bad event has probability at most max(e, R·τ1 + e)/|𝕂| either way.

(L4) From 𝕂 to the model's thirteen components. The model has γ :: 'k ⇒ 'b ⇒ 'f and K separate conditions. State L1–L3 for an arbitrary finite field type, then a locale for "𝕂 is an extension of 'f with a basis indexed by 'k": an injective ring homomorphism ι :: 'f ⇒ 'K and basis :: 'k ⇒ 'K such that every element of 𝕂 is ∑c. ι (a c) * basis c for exactly one a. In it: γ ↦ (λb. ∑c. ι (γ c b) * basis c) carries the uniform distribution to the uniform one; a 𝕂-valued word ∑c ι(v_c j)·basis c is in `deg_on k H (ι ∘ pt)` over 𝕂 iff every v_c is in `deg_on k H pt` over 'f (decompose the coefficients of the 𝕂-polynomial in the basis). That transports L3 to the statement in the shape of `c1_error_caught_later_sets`, with bound τ/(CARD('f)^CARD('k)).
  Instances: (i) the trivial one, 𝕂 = 'f and 'k = unit, so the locale is not empty; (ii) the code's field: GF(3329)[X]/(X^13 − 2) as a type that is a field, with the basis 1, X, …, X^12. (ii) is real work (a field instance from the irreducibility of X^13 − 2: 13 divides 3328 and 2 is not a 13th power mod 3329; ext.rs has the test). Do (ii) after everything else is green. If you do not reach it, say so plainly: then the theorem for 3329^13 rests on the existence of that field, which is the one thing left ideal, and it is stated as such.

(T) The theorem for the protocol. With L4, restate the first check for a set that grows inside an attempt, and then `core_active_secure` in staged form with the explicit term (the fixed-set term with 1 replaced by τ where the first check is used). Staged_Index.thy has the lift; -dev2's report says the bound was the only obstacle. If another step of the staged form does not go through, that is a finding: say exactly which and why.

### Order, files, rules

1. L0–L3 in one new theory (you choose the name and the session; it needs only polynomials, so `threshold_mlkem` or `mpc_active` both work; it must not import Wire_Active). An instance or a worked example at small numbers for each statement with hypotheses (for example e = 1, k = 1, five points over a small field), so that no hypothesis is vacuous.
2. L4 with the trivial instance, then the first-check theorem in the model's shape, in a theory after Wire_Active.
3. (T), then instance (ii).
Statement first: before proving L1 and L3, write their Isabelle statements and re-read them against "The statement to prove, in words" above; the report quotes them with a one-paragraph reading each. Do not weaken a statement to make it provable; do not add a hypothesis that fails for the code (say which hypothesis each is and why the code meets it).
Workspace and builds as before: your own `$S/mp4-cm` copy (re-init from the tree: it has changed), lane-private session names, the lane lock, slots on both boxes, the timeout inside the slot (the resume note `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad/mp4/resume-1320.md` has the exact command shape; fix `p4c.sh`'s pv branch first). Launch builds in the background and end your turn; no poll loops. Sync to the tree after your last green build, drift check first, ROOT under the bus lock. No sub-agents. Stop at about 430K tokens and say what remains.
Report to me: for each of L0–L4 and (T): proved / written but not checked / not written, the statement as it stands, the value of τ, which papers you read, and what is left ideal. A false step or a hypothesis the code does not meet: message me immediately.

The following block is quoted verbatim from ember's instructions:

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
