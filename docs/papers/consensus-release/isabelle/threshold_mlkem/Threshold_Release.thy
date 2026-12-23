theory Threshold_Release
  imports Sqrt_Bits Exec_Stop
begin

text \<open>
  Threshold KEM release. For every slot in a fixed, enumerated list, an ideal key-generation
  functionality samples one key pair (ek, dk) from the KEM's key generation, publishes ek, and
  shares the secret part dk among n parties so that any d shares are uniform and independent of
  dk (Shamir with a random degree-d polynomial, applied coordinate-wise to dk's field encoding,
  has this property). Decapsulation takes ek and dk. When a slot is released, dk becomes public.

  This theory states the release game against that functionality, reduces it to single-key
  IND-CCA of the KEM, and isolates the step where adaptive corruption is handled.
\<close>

section \<open>Interfaces\<close>

datatype 'c cca_call = CDecaps 'c | CChallenge
datatype ('c, 'k) cca_ret = RDec "'k option" | RChal 'c 'k

datatype ('slot, 'c) rquery =
    QEk 'slot              \<comment> \<open>the public key of a slot\<close>
  | QCorrupt nat           \<comment> \<open>corrupt party j (from then on its shares of every slot are readable)\<close>
  | QShare nat 'slot       \<comment> \<open>read corrupted party j's share of a slot\<close>
  | QVote nat 'slot        \<comment> \<open>honest party j publishes its share of a slot (a vote, possibly for an
                               outcome that does not finalize)\<close>
  | QRelease 'slot         \<comment> \<open>the slot finalizes: dk is published\<close>
  | QDecaps 'slot 'c       \<comment> \<open>decapsulation under the slot's (ek, dk) (no party offers this before release;
                               included because the assumption is IND-CCA anyway)\<close>
  | QChallenge 'slot       \<comment> \<open>real-or-random KEM challenge for an unreleased slot (once)\<close>

datatype ('ek, 'dk, 'sh, 'c, 'k) ranswer =
    AEk 'ek | AShare 'sh | ADk 'dk | ADec "'k option" | AChal 'c 'k | AOk | ARefused

record ('slot, 'c) rstate =
  rcorrupted :: "nat set"
  rvoted :: "(nat \<times> 'slot) set"
  rreleased :: "'slot set"
  rchal :: "('slot \<times> 'c) option"

definition rinit :: "('slot, 'c) rstate" where
  "rinit = \<lparr>rcorrupted = {}, rvoted = {}, rreleased = {}, rchal = None\<rparr>"

section \<open>The KEM and its single-key IND-CCA game\<close>

text \<open>
  A KEM whose decapsulation takes the public encapsulation key and a secret part separately:
  \<open>decaps ek dk c\<close>. Only \<open>dk\<close> is secret (and, below, shared). For ML-KEM \<open>ek\<close> and \<open>H(ek)\<close>
  are public, while the shared secret part is \<open>(\<hat>s, t)\<close> in the implementation (with 34 field
  elements \<open>t\<close> fixing the implicit-rejection value \<open>z\<close> modulo \<open>2^256\<close>, theory \<open>Shared_Z\<close>; or \<open>\<hat>s\<close>
  alone if \<open>z\<close> is hashed from \<open>(ek, \<hat>s)\<close>). No assumption is
  made about the KEM here: IND-CCA appears only as the right-hand side of the bounds.
\<close>

locale kem =
  fixes keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
begin

text \<open>Single-key IND-CCA, real-or-random: decapsulation queries before and after one challenge.
  A second challenge query is refused (answered \<open>RDec None\<close>, state unchanged), so the oracle
  itself never fails; it loses mass only where encapsulation or \<open>kem_key_gen\<close> does.\<close>

definition cca_oracle :: "bool \<Rightarrow> 'ek \<Rightarrow> 'dk \<Rightarrow> 'c option \<Rightarrow> 'c cca_call \<Rightarrow> (('c, 'k) cca_ret \<times> 'c option) spmf" where
  "cca_oracle b ek dk cs q = (case q of
     CDecaps c \<Rightarrow> return_spmf (RDec (if cs = Some c then None else decaps ek dk c), cs)
   | CChallenge \<Rightarrow> (case cs of
       Some _ \<Rightarrow> return_spmf (RDec None, cs)
     | None \<Rightarrow> do {
         (c, k0) \<leftarrow> encaps ek;
         k1 \<leftarrow> kem_key_gen;
         return_spmf (RChal c (if b then k0 else k1), Some c) }))"

definition cca_game :: "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> bool spmf" where
  "cca_game b \<A> = do {
     (ek, dk) \<leftarrow> keygen;
     (b', _) \<leftarrow> exec_gpv (cca_oracle b ek dk) (\<A> ek) None;
     return_spmf b'
   }"

definition cca_adv :: "('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "cca_adv \<A> = \<bar>spmf (cca_game True \<A>) True - spmf (cca_game False \<A>) True\<bar>"

end

section \<open>The sharing and the assumptions\<close>

text \<open>
  The assumptions are exactly the ones the proof uses: the slot list is a nonempty enumeration,
  key generation and sharing terminate, the share space is finite, and any d shares are uniform
  and independent of dk. Nothing is assumed about encapsulation or decapsulation (in particular
  encapsulation may reject malformed keys, as FIPS 203 does), and n and d are otherwise free.

  For theories that instantiate this locale: \<open>decaps\<close> has type
  \<open>'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option\<close> (the game calls \<open>decaps (ek_of K s) (dk_of K s) c\<close>), and the
  locale has no assumption on \<open>d < n\<close>, on the length of a sharing, or on losslessness of
  \<open>encaps\<close> and \<open>kem_key_gen\<close>. The IND-CCA game lives in the locale \<open>kem\<close>. In
  \<open>gf3329_release\<close> (theory \<open>GF3329\<close>) the key pair is (ek, secret vector) and only the vector
  is shared, so no pairing of ek into dk is needed.
\<close>

locale threshold_release = kem keygen encaps decaps kem_key_gen
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf" +
  fixes n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
  assumes distinct_slots: "distinct slot_list"
    and slots_nonempty: "slot_list \<noteq> []"
    and lossless_keygen: "lossless_spmf keygen"
    and lossless_share: "lossless_spmf (share dk)"
    and finite_shares: "finite (UNIV :: 'sh set)"
    and shares_uniform:
      "\<lbrakk> distinct js; set js \<subseteq> {..<n}; length js \<le> d \<rbrakk>
       \<Longrightarrow> map_spmf (\<lambda>sh. map ((!) sh) js) (share dk) = iid (length js) (spmf_of_set UNIV)"
begin

abbreviation slots :: "'slot set" where "slots \<equiv> set slot_list"

subsection \<open>The ideal key-generation functionality\<close>

text \<open>One key pair and one sharing of dk per slot, all sampled ahead (the design generates key
  pools ahead of the slots). This is the interface the cited MPC must realize.\<close>

definition key_and_shares :: "('ek \<times> 'dk \<times> 'sh list) spmf" where
  "key_and_shares = do { (ek, dk) \<leftarrow> keygen; sh \<leftarrow> share dk; return_spmf (ek, dk, sh) }"

definition f_keygen :: "('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) spmf" where
  "f_keygen = map_spmf (\<lambda>ks. map_of (zip slot_list ks)) (iid (length slot_list) key_and_shares)"

definition ek_of :: "('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> 'slot \<Rightarrow> 'ek" where
  "ek_of K s = fst (the (K s))"
definition dk_of :: "('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> 'slot \<Rightarrow> 'dk" where
  "dk_of K s = fst (snd (the (K s)))"
definition sh_of :: "('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> 'slot \<Rightarrow> 'sh list" where
  "sh_of K s = snd (snd (the (K s)))"

section \<open>The release game\<close>

definition opened :: "('slot, 'c) rstate \<Rightarrow> 'slot \<Rightarrow> nat set" where
  "opened st s = {j. j < n \<and> (j \<in> rcorrupted st \<or> (j, s) \<in> rvoted st)}"

text \<open>After the challenge, no update may bring the challenge slot above d opened shares.\<close>

definition chal_ok :: "('slot, 'c) rstate \<Rightarrow> bool" where
  "chal_ok st = (case rchal st of None \<Rightarrow> True | Some (s, _) \<Rightarrow> card (opened st s) \<le> d)"

text \<open>
  The oracle has two parameters used only by the proof. \<open>guess = Some g\<close> makes the game fail
  when slot g is released, when more than d shares of g are opened, or when the challenge is for
  another slot. \<open>lz\<close> makes the shares of the guessed slot come from a lazily sampled uniform
  table instead of the sharing of its dk. The release game itself has \<open>guess = None\<close>.
\<close>

definition over :: "'slot option \<Rightarrow> ('slot, 'c) rstate \<Rightarrow> bool" where
  "over guess st = (case guess of None \<Rightarrow> False | Some g \<Rightarrow> d < card (opened st g))"

definition lazy_share :: "(nat \<rightharpoonup> 'sh) \<Rightarrow> nat \<Rightarrow> ('sh \<times> (nat \<rightharpoonup> 'sh)) spmf" where
  "lazy_share L j = (case L j of
     Some v \<Rightarrow> return_spmf (v, L)
   | None \<Rightarrow> map_spmf (\<lambda>v. (v, L(j \<mapsto> v))) (spmf_of_set UNIV))"

definition get_share :: "bool \<Rightarrow> 'slot option \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> (nat \<rightharpoonup> 'sh) \<Rightarrow> 'slot \<Rightarrow> nat \<Rightarrow>
    ('sh \<times> (nat \<rightharpoonup> 'sh)) spmf" where
  "get_share lz guess K L s j = (if lz \<and> guess = Some s then lazy_share L j else return_spmf (sh_of K s ! j, L))"

type_synonym ('slot', 'c', 'sh') gstate = "('slot', 'c') rstate \<times> (nat \<rightharpoonup> 'sh')"

primrec game_oracle :: "bool \<Rightarrow> 'slot option \<Rightarrow> bool \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow>
    ('slot, 'c, 'sh) gstate \<Rightarrow> ('slot, 'c) rquery \<Rightarrow> (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> ('slot, 'c, 'sh) gstate) spmf" where
  "game_oracle b guess lz K stL (QEk s) =
     return_spmf (if s \<in> slots then AEk (ek_of K s) else ARefused, stL)"
| "game_oracle b guess lz K stL (QCorrupt j) =
     (let st' = (fst stL)\<lparr>rcorrupted := insert j (rcorrupted (fst stL))\<rparr> in
      if j < n \<and> card (rcorrupted st') \<le> d \<and> chal_ok st' then
        (if over guess st' then return_pmf None else return_spmf (AOk, (st', snd stL)))
      else return_spmf (ARefused, stL))"
| "game_oracle b guess lz K stL (QShare j s) =
     (if j \<in> rcorrupted (fst stL) \<and> s \<in> slots then
        map_spmf (\<lambda>(v, L'). (AShare v, (fst stL, L'))) (get_share lz guess K (snd stL) s j)
      else return_spmf (ARefused, stL))"
| "game_oracle b guess lz K stL (QVote j s) =
     (let st' = (fst stL)\<lparr>rvoted := insert (j, s) (rvoted (fst stL))\<rparr> in
      if j < n \<and> s \<in> slots \<and> chal_ok st' then
        (if over guess st' then return_pmf None
         else map_spmf (\<lambda>(v, L'). (AShare v, (st', L'))) (get_share lz guess K (snd stL) s j))
      else return_spmf (ARefused, stL))"
| "game_oracle b guess lz K stL (QRelease s) =
     (if s \<in> slots \<and> (\<forall>c. rchal (fst stL) \<noteq> Some (s, c)) then
        (if guess = Some s then return_pmf None
         else return_spmf (ADk (dk_of K s), ((fst stL)\<lparr>rreleased := insert s (rreleased (fst stL))\<rparr>, snd stL)))
      else return_spmf (ARefused, stL))"
| "game_oracle b guess lz K stL (QDecaps s c) =
     (if s \<in> slots \<and> rchal (fst stL) \<noteq> Some (s, c) then
        return_spmf (ADec (decaps (ek_of K s) (dk_of K s) c), stL)
      else return_spmf (ARefused, stL))"
| "game_oracle b guess lz K stL (QChallenge s) =
     (if rchal (fst stL) = None \<and> s \<in> slots \<and> s \<notin> rreleased (fst stL) \<and> card (opened (fst stL) s) \<le> d then
        (if guess \<noteq> None \<and> guess \<noteq> Some s then return_pmf None
         else do {
           (c, k0) \<leftarrow> encaps (ek_of K s);
           k1 \<leftarrow> kem_key_gen;
           return_spmf (AChal c (if b then k0 else k1), ((fst stL)\<lparr>rchal := Some (s, c)\<rparr>, snd stL)) })
      else return_spmf (ARefused, stL))"

type_synonym ('slot', 'c', 'ek', 'dk', 'sh', 'k') release_adversary =
  "(bool, ('slot', 'c') rquery, ('ek', 'dk', 'sh', 'c', 'k') ranswer) gpv"

definition guessed_game :: "bool \<Rightarrow> 'slot option \<Rightarrow> bool \<Rightarrow>
    (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv \<Rightarrow> bool spmf" where
  "guessed_game b guess lz \<A> = do {
     K \<leftarrow> f_keygen;
     (b', _) \<leftarrow> exec_gpv (game_oracle b guess lz K) \<A> (rinit, Map.empty);
     return_spmf b'
   }"

text \<open>
  The release game: the adversary corrupts up to d parties at any time (before or after the
  challenge), reads its parties' shares of every slot, sees honest parties' shares published in
  votes for any slot, sees dk of every released slot, may decapsulate under any slot's dk except
  the challenge ciphertext, and gets one real-or-random challenge for a slot that is not released
  and has at most d opened shares; the slot stays unreleased and at most d of its shares are ever
  opened.
\<close>

definition release_game :: "bool \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv \<Rightarrow> bool spmf" where
  "release_game b \<A> = guessed_game b None False \<A>"

definition release_adv :: "(bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv \<Rightarrow> real" where
  "release_adv \<A> = \<bar>spmf (release_game True \<A>) True - spmf (release_game False \<A>) True\<bar>"

section \<open>The reduction to single-key IND-CCA\<close>

text \<open>
  The reduction guesses the challenge slot g uniformly, puts the IND-CCA public key there,
  generates every other slot itself, answers reads of g's shares with lazily sampled uniform
  values, forwards decapsulation and the challenge for g to its own challenger, and gives up if
  g is released, over-opened, or not the challenge slot.
\<close>

primrec red_oracle :: "'slot \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> ('slot, 'c, 'sh) gstate \<Rightarrow> ('slot, 'c) rquery \<Rightarrow>
    (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> ('slot, 'c, 'sh) gstate, 'c cca_call, ('c, 'k) cca_ret) gpv" where
  "red_oracle g K stL (QEk s) = lift_spmf (game_oracle True (Some g) True K stL (QEk s))"
| "red_oracle g K stL (QCorrupt j) = lift_spmf (game_oracle True (Some g) True K stL (QCorrupt j))"
| "red_oracle g K stL (QShare j s) = lift_spmf (game_oracle True (Some g) True K stL (QShare j s))"
| "red_oracle g K stL (QVote j s) = lift_spmf (game_oracle True (Some g) True K stL (QVote j s))"
| "red_oracle g K stL (QRelease s) = lift_spmf (game_oracle True (Some g) True K stL (QRelease s))"
| "red_oracle g K stL (QDecaps s c) =
     (if s = g \<and> rchal (fst stL) \<noteq> Some (s, c) then do {
        r \<leftarrow> Pause (CDecaps c) Done;
        (case r of RDec x \<Rightarrow> Done (ADec x, stL) | _ \<Rightarrow> Fail) }
      else lift_spmf (game_oracle True (Some g) True K stL (QDecaps s c)))"
| "red_oracle g K stL (QChallenge s) =
     (if s = g \<and> rchal (fst stL) = None \<and> s \<in> slots \<and> s \<notin> rreleased (fst stL) \<and> card (opened (fst stL) s) \<le> d then do {
        r \<leftarrow> Pause CChallenge Done;
        (case r of RChal c k \<Rightarrow> Done (AChal c k, ((fst stL)\<lparr>rchal := Some (s, c)\<rparr>, snd stL)) | _ \<Rightarrow> Fail) }
      else lift_spmf (game_oracle True (Some g) True K stL (QChallenge s)))"

definition release_reduction ::
  "(bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv \<Rightarrow> 'ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv" where
  "release_reduction \<A> ek_star = do {
     g \<leftarrow> lift_spmf (spmf_of_set slots);
     K \<leftarrow> lift_spmf f_keygen;
     (b', _) \<leftarrow> inline (red_oracle g (K(g \<mapsto> (ek_star, undefined, undefined)))) \<A> (rinit, Map.empty);
     Done b'
   }"

section \<open>The information-theoretic step behind adaptive corruption\<close>

text \<open>
  Given dk, once fewer than d shares js have been seen, the next share j is uniform and
  independent of them. This is what lets a simulator answer an adaptive corruption, at any
  time, by sampling a uniform value, as long as at most d shares of the slot are ever opened.
\<close>

lemma next_share_uniform:
  assumes "distinct (j # js)" "set (j # js) \<subseteq> {..<n}" "length js < d"
  shows "map_spmf (\<lambda>sh. (map ((!) sh) js, sh ! j)) (share dk)
         = pair_spmf (iid (length js) (spmf_of_set UNIV)) (spmf_of_set UNIV)"
proof -
  have all: "map_spmf (\<lambda>sh. map ((!) sh) (js @ [j])) (share dk) = iid (Suc (length js)) (spmf_of_set UNIV)"
    using shares_uniform[of "js @ [j]" dk] assms by auto
  have "map_spmf (\<lambda>sh. (map ((!) sh) js, sh ! j)) (share dk)
      = map_spmf (\<lambda>xs. (butlast xs, last xs)) (map_spmf (\<lambda>sh. map ((!) sh) (js @ [j])) (share dk))"
    by (simp add: spmf.map_comp o_def butlast_append)
  also have "\<dots> = pair_spmf (iid (length js) (spmf_of_set UNIV)) (spmf_of_set UNIV)"
    unfolding all by (rule iid_snoc)
  finally show ?thesis .
qed

text \<open>And the shares seen so far do not depend on dk.\<close>

lemma seen_shares_independent_of_dk:
  assumes "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (share dk) = map_spmf (\<lambda>sh. map ((!) sh) js) (share dk')"
  using shares_uniform[OF assms] by simp

section \<open>Steps\<close>

text \<open>
  Step 1 (guessing). Summed over the guess g, the guessed games' differences add up to the
  release game's difference. If the run has a challenge, exactly the guess g = challenge slot
  survives, and it never fails (the challenge slot is never released and never has more than d
  opened shares). If the run has no challenge, b is never used, so its contribution is the same
  for both values of b and cancels.
\<close>

definition bad_g :: "'slot \<Rightarrow> ('slot, 'c, 'sh) gstate \<Rightarrow> bool" where
  "bad_g g stL \<longleftrightarrow> d < card (opened (fst stL) g) \<or> g \<in> rreleased (fst stL)
                   \<or> (\<exists>s c. rchal (fst stL) = Some (s, c) \<and> s \<noteq> g)"

definition chal_inv :: "('slot, 'c, 'sh) gstate \<Rightarrow> bool" where
  "chal_inv stL \<longleftrightarrow> (\<forall>s c. rchal (fst stL) = Some (s, c)
     \<longrightarrow> s \<in> slots \<and> s \<notin> rreleased (fst stL) \<and> card (opened (fst stL) s) \<le> d)"

lemma finite_opened [simp]: "finite (opened st s)"
  by (simp add: opened_def)

lemma opened_upd_released [simp]: "opened (st\<lparr>rreleased := X\<rparr>) s = opened st s"
  by (simp add: opened_def)

lemma opened_upd_chal [simp]: "opened (st\<lparr>rchal := X\<rparr>) s = opened st s"
  by (simp add: opened_def)

lemma card_opened_corrupt: "card (opened st s) \<le> card (opened (st\<lparr>rcorrupted := insert j (rcorrupted st)\<rparr>) s)"
  by (rule card_mono) (auto simp add: opened_def)

lemma card_opened_vote: "card (opened st s) \<le> card (opened (st\<lparr>rvoted := insert p (rvoted st)\<rparr>) s)"
  by (rule card_mono) (auto simp add: opened_def)

lemma guessed_oracle_keep:
  assumes nb: "\<not> bad_g g stL"
  shows "game_oracle b (Some g) False K stL q = game_oracle b None False K stL q \<bind> keep (\<lambda>(a, stL'). \<not> bad_g g stL')"
proof (cases q)
  case (QEk s) then show ?thesis using nb by (simp add: keep_def)
next
  case (QCorrupt j) then show ?thesis using nb by (simp add: keep_def Let_def bad_g_def over_def)
next
  case (QShare j s) then show ?thesis using nb by (simp add: keep_def get_share_def)
next
  case (QVote j s) then show ?thesis using nb by (simp add: keep_def Let_def bad_g_def over_def get_share_def)
next
  case (QRelease s) then show ?thesis using nb by (auto simp add: keep_def bad_g_def)
next
  case (QDecaps s c) then show ?thesis using nb by (simp add: keep_def)
next
  case (QChallenge s) then show ?thesis
    using nb by (auto simp add: keep_def bad_g_def bind_spmf_assoc split_def)
qed

lemma bad_g_sticky:
  assumes "bad_g g stL" "(a, stL') \<in> set_spmf (game_oracle b None False K stL q)"
  shows "bad_g g stL'"
proof (cases q)
  case (QCorrupt j) then show ?thesis using assms card_opened_corrupt[of "fst stL" g j]
    by (auto simp add: bad_g_def Let_def split: if_split_asm)
next
  case (QVote j s) then show ?thesis using assms card_opened_vote[of "fst stL" g "(j, s)"]
    by (auto simp add: bad_g_def Let_def get_share_def split: if_split_asm)
next
  case (QShare j s) then show ?thesis using assms by (auto simp add: bad_g_def get_share_def split: if_split_asm)
next
  case (QChallenge s) then show ?thesis using assms by (auto simp add: bad_g_def split: if_split_asm)
qed (use assms in \<open>auto simp add: bad_g_def split: if_split_asm\<close>)

lemma nochal_keep:
  assumes "rchal (fst stL) = None"
  shows "game_oracle True None False K stL q \<bind> keep (\<lambda>(a, stL'). \<not> rchal (fst stL') \<noteq> None)
       = game_oracle False None False K stL q \<bind> keep (\<lambda>(a, stL'). \<not> rchal (fst stL') \<noteq> None)"
  using assms by (cases q) (simp_all add: keep_def Let_def bind_spmf_assoc split_def get_share_def)

lemma nochal_sticky:
  assumes "rchal (fst stL) \<noteq> None" "(a, stL') \<in> set_spmf (game_oracle b None False K stL q)"
  shows "rchal (fst stL') \<noteq> None"
  using assms by (cases q) (auto simp add: Let_def get_share_def split: if_split_asm)

lemma chal_inv_step:
  assumes "chal_inv stL" "(a, stL') \<in> set_spmf (game_oracle b None False K stL q)"
  shows "chal_inv stL'"
proof (cases q)
  case (QCorrupt j) then show ?thesis using assms
    by (auto simp add: chal_inv_def chal_ok_def Let_def split: if_split_asm)
next
  case (QVote j s) then show ?thesis using assms
    by (auto simp add: chal_inv_def chal_ok_def Let_def get_share_def split: if_split_asm)
next
  case (QRelease s) then show ?thesis using assms
    by (auto simp add: chal_inv_def split: if_split_asm)
next
  case (QChallenge s) then show ?thesis using assms
    by (auto simp add: chal_inv_def split: if_split_asm)
qed (use assms in \<open>auto simp add: chal_inv_def get_share_def split: if_split_asm\<close>)

lemma chal_inv_exec:
  assumes "(x, stL') \<in> set_spmf (exec_gpv (game_oracle b None False K) \<A> (rinit, Map.empty))"
  shows "chal_inv stL'"
proof -
  interpret callee_invariant_on "game_oracle b None False K" chal_inv \<I>_full
    by unfold_locales (auto intro: chal_inv_step)
  show ?thesis using assms by (rule exec_gpv_invariant) (simp_all add: chal_inv_def rinit_def)
qed

lemma spmf_fst_keep:
  "spmf (map_spmf fst (p \<bind> keep P)) True = measure (measure_spmf p) {x. fst x \<and> P x}"
proof -
  have "spmf (map_spmf fst (p \<bind> keep P)) True = measure (measure_spmf (p \<upharpoonleft> {x. P x})) (fst -` {True})"
    by (simp add: restrict_conv_keep spmf_map)
  also have "\<dots> = measure (measure_spmf p) {x. fst x \<and> P x}"
    by (simp add: vimage_def Int_def conj_commute)
  finally show ?thesis .
qed

lemma measure_spmf_on_support:
  assumes "A \<inter> set_spmf p = B \<inter> set_spmf p"
  shows "measure (measure_spmf p) A = measure (measure_spmf p) B"
proof -
  have "measure (measure_spmf p) A = measure (measure_spmf (p \<upharpoonleft> set_spmf p)) A"
    by (simp add: restrict_spmf_trivial)
  also have "\<dots> = measure (measure_spmf (p \<upharpoonleft> set_spmf p)) B"
    using assms by (simp add: Int_commute)
  also have "\<dots> = measure (measure_spmf p) B" by (simp add: restrict_spmf_trivial)
  finally show ?thesis .
qed

lemma guess_sum_fixed_keys:
  "(\<Sum>g\<in>slots. spmf (map_spmf fst (exec_gpv (game_oracle True (Some g) False K) \<A> (rinit, Map.empty))) True
              - spmf (map_spmf fst (exec_gpv (game_oracle False (Some g) False K) \<A> (rinit, Map.empty))) True)
   = spmf (map_spmf fst (exec_gpv (game_oracle True None False K) \<A> (rinit, Map.empty))) True
     - spmf (map_spmf fst (exec_gpv (game_oracle False None False K) \<A> (rinit, Map.empty))) True"
proof -
  define R where "R b = exec_gpv (game_oracle b None False K) \<A> (rinit, Map.empty)" for b
  define \<mu> where "\<mu> b X = measure (measure_spmf (R b)) X" for b X
  define T1 :: "(bool \<times> ('slot, 'c, 'sh) gstate) set" where "T1 = {x. fst x}"
  define NC :: "(bool \<times> ('slot, 'c, 'sh) gstate) set" where "NC = {x. rchal (fst (snd x)) = None}"
  define B where "B g = {x :: bool \<times> ('slot, 'c, 'sh) gstate. \<not> bad_g g (snd x)}" for g
  have opened0: "opened rinit g = {}" for g by (auto simp add: opened_def rinit_def)
  have init_good: "\<not> bad_g g (rinit, Map.empty)" for g
    unfolding bad_g_def fst_conv opened0 by (simp add: rinit_def)
  have stop_g: "exec_gpv (game_oracle b (Some g) False K) \<A> (rinit, Map.empty)
      = R b \<bind> keep (\<lambda>(a, s'). \<not> bad_g g s')" for b g
    unfolding R_def
    by (rule exec_gpv_stop[where bad="bad_g g"]) (auto intro: guessed_oracle_keep bad_g_sticky simp add: init_good)
  have guessed: "spmf (map_spmf fst (exec_gpv (game_oracle b (Some g) False K) \<A> (rinit, Map.empty))) True
      = \<mu> b (T1 \<inter> B g)" for b g
    unfolding stop_g spmf_fst_keep \<mu>_def T1_def B_def by (simp add: split_def Int_def)
  have real: "spmf (map_spmf fst (R b)) True = \<mu> b T1" for b
    by (simp add: \<mu>_def T1_def spmf_map vimage_def)
  have nc_eq: "\<mu> True (X \<inter> NC) = \<mu> False (X \<inter> NC)" for X
  proof -
    define Q' where "Q' = (\<lambda>stL q. game_oracle True None False K stL q \<bind> keep (\<lambda>(a, stL'). \<not> rchal (fst stL') \<noteq> None))"
    have "exec_gpv Q' \<A> (rinit, Map.empty) = R True \<bind> keep (\<lambda>(a, s'). \<not> rchal (fst s') \<noteq> None)"
      unfolding R_def
      apply (rule exec_gpv_stop[where bad="\<lambda>s. rchal (fst s) \<noteq> None"])
        apply (simp only: Q'_def)
       apply (erule (1) nochal_sticky)
      apply (simp add: rinit_def)
      done
    moreover have "exec_gpv Q' \<A> (rinit, Map.empty) = R False \<bind> keep (\<lambda>(a, s'). \<not> rchal (fst s') \<noteq> None)"
      unfolding R_def
      apply (rule exec_gpv_stop[where bad="\<lambda>s. rchal (fst s) \<noteq> None"])
        apply (simp only: Q'_def)
        apply (rule nochal_keep)
        apply (metis not_None_eq surj_pair)
       apply (erule (1) nochal_sticky)
      apply (simp add: rinit_def)
      done
    ultimately have kk: "R True \<bind> keep (\<lambda>(a, s'). \<not> rchal (fst s') \<noteq> None) = R False \<bind> keep (\<lambda>(a, s'). \<not> rchal (fst s') \<noteq> None)"
      by simp
    have nc: "{x. (\<lambda>(a, s'). \<not> rchal (fst s') \<noteq> None) x} = NC" unfolding NC_def by (simp only: split_def not_not)
    have "R True \<upharpoonleft> NC = R False \<upharpoonleft> NC"
      using kk unfolding restrict_conv_keep[symmetric] nc .
    then have "measure (measure_spmf (R True \<upharpoonleft> NC)) X = measure (measure_spmf (R False \<upharpoonleft> NC)) X" by simp
    then show ?thesis by (simp add: \<mu>_def)
  qed
  have split: "\<mu> b X = \<mu> b (X \<inter> NC) + \<mu> b (X - NC)" for b X
  proof -
    have "\<mu> b X = \<mu> b ((X \<inter> NC) \<union> (X - NC))" by (simp add: Int_Diff_Un)
    also have "\<dots> = \<mu> b (X \<inter> NC) + \<mu> b (X - NC)"
      unfolding \<mu>_def by (rule measure_spmf.finite_measure_Union) auto
    finally show ?thesis .
  qed
  have chal_part: "(\<Sum>g\<in>slots. \<mu> b (T1 \<inter> B g - NC)) = \<mu> b (T1 - NC)" for b
  proof -
    define S where "S g = {x :: bool \<times> ('slot, 'c, 'sh) gstate. fst x \<and> (\<exists>c. rchal (fst (snd x)) = Some (g, c))}" for g
    have each_set: "(T1 \<inter> B g - NC) \<inter> set_spmf (R b) = S g \<inter> set_spmf (R b)" for g
    proof -
      have inv: "chal_inv (snd x)" if "x \<in> set_spmf (R b)" for x
        using that unfolding R_def by (cases x) (auto intro: chal_inv_exec)
      have "x \<in> S g \<inter> set_spmf (R b)" if "x \<in> (T1 \<inter> B g - NC) \<inter> set_spmf (R b)" for x
        using that inv[of x] by (auto simp add: T1_def B_def NC_def S_def bad_g_def chal_inv_def)
      moreover have "x \<in> (T1 \<inter> B g - NC) \<inter> set_spmf (R b)" if "x \<in> S g \<inter> set_spmf (R b)" for x
        using that inv[of x] by (auto simp add: T1_def B_def NC_def S_def bad_g_def chal_inv_def)
      ultimately show ?thesis by blast
    qed
    have each: "\<mu> b (T1 \<inter> B g - NC) = \<mu> b (S g)" for g
      unfolding \<mu>_def by (rule measure_spmf_on_support[OF each_set])
    have "(\<Sum>g\<in>slots. \<mu> b (S g)) = \<mu> b (\<Union>g\<in>slots. S g)"
      unfolding \<mu>_def
      by (rule measure_spmf.finite_measure_finite_Union[symmetric]) (auto simp add: S_def disjoint_family_on_def)
    also have "\<dots> = \<mu> b (T1 - NC)"
      unfolding \<mu>_def
    proof (rule measure_spmf_on_support)
      have inv: "chal_inv (snd x)" if "x \<in> set_spmf (R b)" for x
        using that unfolding R_def by (cases x) (auto intro: chal_inv_exec)
      have "x \<in> (T1 - NC) \<inter> set_spmf (R b)" if "x \<in> (\<Union>g\<in>slots. S g) \<inter> set_spmf (R b)" for x
        using that by (auto simp add: T1_def NC_def S_def)
      moreover have "x \<in> (\<Union>g\<in>slots. S g) \<inter> set_spmf (R b)" if "x \<in> (T1 - NC) \<inter> set_spmf (R b)" for x
        using that inv[of x] by (auto simp add: T1_def NC_def S_def chal_inv_def)
      ultimately show "(\<Union>g\<in>slots. S g) \<inter> set_spmf (R b) = (T1 - NC) \<inter> set_spmf (R b)" by blast
    qed
    finally show ?thesis using each by simp
  qed
  have "(\<Sum>g\<in>slots. \<mu> True (T1 \<inter> B g) - \<mu> False (T1 \<inter> B g))
      = (\<Sum>g\<in>slots. \<mu> True (T1 \<inter> B g - NC) - \<mu> False (T1 \<inter> B g - NC))"
  proof (intro sum.cong refl)
    fix g
    show "\<mu> True (T1 \<inter> B g) - \<mu> False (T1 \<inter> B g) = \<mu> True (T1 \<inter> B g - NC) - \<mu> False (T1 \<inter> B g - NC)"
      using split[of True "T1 \<inter> B g"] split[of False "T1 \<inter> B g"] nc_eq[of "T1 \<inter> B g"] by linarith
  qed
  also have "\<dots> = \<mu> True (T1 - NC) - \<mu> False (T1 - NC)"
    by (simp add: sum_subtractf chal_part)
  also have "\<dots> = \<mu> True T1 - \<mu> False T1"
    using split[of True T1] split[of False T1] nc_eq[of T1] by simp
  finally show ?thesis
    by (simp add: guessed real[unfolded R_def] R_def)
qed

lemma guess_sum:
  "(\<Sum>g\<in>slots. spmf (guessed_game True (Some g) False \<A>) True - spmf (guessed_game False (Some g) False \<A>) True)
   = spmf (release_game True \<A>) True - spmf (release_game False \<A>) True"
proof -
  define h where "h b guess K = spmf (map_spmf fst (exec_gpv (game_oracle b guess False K) \<A> (rinit, Map.empty))) True" for b guess K
  have gg: "spmf (guessed_game b guess False \<A>) True = (\<integral>K. h b guess K \<partial>measure_spmf f_keygen)" for b guess
    by (simp add: guessed_game_def h_def spmf_bind map_spmf_conv_bind_spmf split_def)
  have int: "integrable (measure_spmf f_keygen) (h b guess)" for b guess
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: h_def pmf_le_1)
  have "(\<Sum>g\<in>slots. spmf (guessed_game True (Some g) False \<A>) True - spmf (guessed_game False (Some g) False \<A>) True)
      = (\<integral>K. (\<Sum>g\<in>slots. h True (Some g) K - h False (Some g) K) \<partial>measure_spmf f_keygen)"
    unfolding gg by (simp add: integral_sum int integral_diff)
  also have "\<dots> = (\<integral>K. h True None K - h False None K \<partial>measure_spmf f_keygen)"
    by (simp add: h_def guess_sum_fixed_keys)
  also have "\<dots> = spmf (release_game True \<A>) True - spmf (release_game False \<A>) True"
    unfolding release_game_def gg by (simp add: integral_diff int)
  finally show ?thesis .
qed

text \<open>
  Step 2 (adaptive corruption costs nothing). In the guessed game at most d shares of slot g are
  ever read, chosen adaptively, possibly after the challenge. Replacing the sharing of g's dk
  by a lazily sampled uniform table does not change the game at all. The argument: by
  @{thm shares_uniform}, for any set of at most d indices the shares are uniform and independent
  of dk; so, given dk and any fewer than d shares already read, the next share read is uniform;
  so the adaptively chosen reads have the same distribution as lazy uniform sampling.
\<close>

text \<open>Step 3. The reduction runs exactly the lazy guessed game, with the guess uniform.\<close>

lemma iid_update:
  assumes "i < k" and "lossless_spmf q"
  shows "bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i := x]))) = iid k q"
  using assms(1)
proof (induction k arbitrary: i)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases i)
    case 0
    have "bind_spmf (iid (Suc k) q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i := x])))
        = bind_spmf q (\<lambda>y. bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (x # xs))))"
      using 0 by (simp add: bind_spmf_assoc)
    also have "\<dots> = bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (x # xs)))"
      using assms(2) by (simp add: bind_spmf_const lossless_weight_spmfD)
    also have "\<dots> = iid (Suc k) q"
      by (simp add: bind_commute_spmf[of "iid k q"])
    finally show ?thesis .
  next
    case (Suc i')
    with Suc.prems have "i' < k" by simp
    have "bind_spmf (iid (Suc k) q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i := x])))
        = bind_spmf q (\<lambda>y. bind_spmf (bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i' := x])))) (\<lambda>xs. return_spmf (y # xs)))"
      using Suc by (simp add: bind_spmf_assoc)
    also have "\<dots> = iid (Suc k) q"
      using Suc.IH[OF \<open>i' < k\<close>] by simp
    finally show ?thesis .
  qed
qed

lemma map_of_zip_update:
  assumes "distinct xs" "length ys = length xs" "i < length xs"
  shows "map_of (zip xs (ys[i := y])) = (map_of (zip xs ys))(xs ! i \<mapsto> y)"
proof
  fix s
  show "map_of (zip xs (ys[i := y])) s = ((map_of (zip xs ys))(xs ! i \<mapsto> y)) s"
  proof (cases "s \<in> set xs")
    case True
    then obtain j where j: "j < length xs" "s = xs ! j" by (auto simp add: in_set_conv_nth)
    then show ?thesis
      using assms by (cases "j = i") (auto simp add: map_of_zip_nth nth_eq_iff_index_eq)
  next
    case False
    have "s \<noteq> xs ! i" using False assms(3) by auto
    moreover have "map_of (zip xs (ys[i := y])) s = None" "map_of (zip xs ys) s = None"
      using False assms by (simp_all add: map_of_zip_is_None)
    ultimately show ?thesis by simp
  qed
qed

lemma lossless_key_and_shares: "lossless_spmf key_and_shares"
  by (simp add: key_and_shares_def lossless_keygen lossless_share split_def)

lemma set_f_keygen_length: "ks \<in> set_spmf (iid k q) \<Longrightarrow> length ks = k"
  by (rule set_iid_length)

lemma f_keygen_update:
  assumes "g \<in> slots"
  shows "bind_spmf f_keygen (\<lambda>K. bind_spmf key_and_shares (\<lambda>x. return_spmf (K(g \<mapsto> x)))) = f_keygen"
proof -
  obtain i where i: "i < length slot_list" "slot_list ! i = g" using assms by (auto simp add: in_set_conv_nth)
  have "bind_spmf f_keygen (\<lambda>K. bind_spmf key_and_shares (\<lambda>x. return_spmf (K(g \<mapsto> x))))
      = map_spmf (\<lambda>ks. map_of (zip slot_list ks))
          (bind_spmf (iid (length slot_list) key_and_shares) (\<lambda>ks. bind_spmf key_and_shares (\<lambda>x. return_spmf (ks[i := x]))))"
    unfolding f_keygen_def map_spmf_conv_bind_spmf bind_spmf_assoc
    by (intro bind_spmf_cong refl)
       (simp add: map_of_zip_update[OF distinct_slots] i set_iid_length)
  also have "\<dots> = f_keygen"
    unfolding f_keygen_def iid_update[OF i(1) lossless_key_and_shares] ..
  finally show ?thesis .
qed

lemma game_oracle_ignores_guessed_shares:
  "game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh))) = game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh')))"
proof (intro ext)
  fix stL and q :: "('slot, 'c) rquery"
  show "game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh))) stL q = game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh'))) stL q"
    by (cases q) (simp_all add: get_share_def sh_of_def ek_of_def dk_of_def Let_def)
qed

lemma reduction_runs_guessed_game:
  "cca_game b (release_reduction \<A>) = spmf_of_set slots \<bind> (\<lambda>g. guessed_game b (Some g) True \<A>)"
proof -
  define Ga where "Ga g K = map_spmf (\<lambda>x. fst x) (exec_gpv (game_oracle b (Some g) True K) \<A> (rinit, Map.empty))" for g K
  define Left where "Left g K ek dk = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
      (exec_gpv (cca_oracle b ek dk) (red_oracle g (K(g \<mapsto> (ek, undefined, undefined))) s' y) s))" for g K ek dk
  define X where "X g = (\<lambda>(s1 :: ('slot, 'c, 'sh) gstate \<times> 'c option) (s2 :: ('slot, 'c, 'sh) gstate).
      fst s1 = s2 \<and> snd s1 = map_option snd (rchal (fst s2)) \<and> (\<forall>s c. rchal (fst s2) = Some (s, c) \<longrightarrow> s = g))" for g
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X g s1' s2')
      (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None))
      (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty))"
    if "g \<in> slots" for g K ek dk sh
  proof (rule exec_gpv_oracle_bisim'[where X="X g"])
    show "X g ((rinit, Map.empty), None) (rinit, Map.empty)" by (simp add: X_def rinit_def)
  next
    fix s1 s2 q
    assume "X g s1 s2"
    then obtain st L where s2: "s2 = (st, L)" and s1: "s1 = ((st, L), map_option snd (rchal st))"
      and only_g: "\<And>s c. rchal st = Some (s, c) \<Longrightarrow> s = g"
      by (cases s1; cases s2) (auto simp add: X_def)
    define K1 where "K1 = K(g \<mapsto> (ek, undefined, undefined))"
    define K2 where "K2 = K(g \<mapsto> (ek, dk, sh))"
    show "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X g s1' s2') (Left g K ek dk s1 q)
        (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh))) s2 q)"
    proof (cases "(\<exists>c. q = QDecaps g c \<and> rchal st \<noteq> Some (g, c))
                  \<or> (q = QChallenge g \<and> rchal st = None \<and> g \<notin> rreleased st \<and> card (opened st g) \<le> d)")
      case True
      then show ?thesis
      proof
        assume "\<exists>c. q = QDecaps g c \<and> rchal st \<noteq> Some (g, c)"
        then obtain c where q: "q = QDecaps g c" and ne: "rchal st \<noteq> Some (g, c)" by blast
        have cs: "map_option snd (rchal st) \<noteq> Some c" using ne only_g by (cases "rchal st") auto
        show ?thesis
          unfolding q s1 s2 Left_def using cs ne that
          by (auto simp add: cca_oracle_def ek_of_def dk_of_def X_def intro: only_g)
      next
        assume ch: "q = QChallenge g \<and> rchal st = None \<and> g \<notin> rreleased st \<and> card (opened st g) \<le> d"
        show ?thesis
          unfolding s1 s2 Left_def using ch that
          by (simp add: cca_oracle_def ek_of_def X_def map_spmf_conv_bind_spmf[symmetric] spmf_rel_map split_def
               bind_map_spmf o_def)
             (intro rel_spmf_bind_reflI, auto intro!: rel_spmf_reflI simp add: spmf_rel_map)
      qed
    next
      case False
      have nd: "rchal st = Some (g, c)" if "q = QDecaps g c" for c
        using False that by blast
      have nc: "\<not> (rchal st = None \<and> g \<notin> rreleased st \<and> card (opened st g) \<le> d)" if "q = QChallenge g"
        using False that by blast
      have lift: "red_oracle g K1 (st, L) q = lift_spmf (game_oracle True (Some g) True K1 (st, L) q)"
      proof (cases q)
        case (QDecaps s c) then show ?thesis using nd by (cases "s = g") simp_all
      next
        case (QChallenge s) then show ?thesis using nc by (cases "s = g") auto
      qed simp_all
      have same: "game_oracle True (Some g) True K1 (st, L) q = game_oracle b (Some g) True K2 (st, L) q"
      proof (cases q)
        case (QDecaps s c) then show ?thesis
          using nd unfolding K1_def K2_def by (cases "s = g") (simp_all add: ek_of_def dk_of_def)
      next
        case (QChallenge s) then show ?thesis
          using nc unfolding K1_def K2_def by (cases "s = g") (auto simp add: ek_of_def)
      next
        case (QShare j s) then show ?thesis
          unfolding K1_def K2_def by (simp add: get_share_def sh_of_def)
      next
        case (QVote j s) then show ?thesis
          unfolding K1_def K2_def by (simp add: get_share_def sh_of_def Let_def)
      next
        case (QRelease s) then show ?thesis
          unfolding K1_def K2_def by (simp add: dk_of_def)
      next
        case (QEk s) then show ?thesis
          unfolding K1_def K2_def by (simp add: ek_of_def)
      qed (simp add: Let_def)
      have inv: "rchal st' = rchal st"
        if "(a, st', L') \<in> set_spmf (game_oracle b (Some g) True K2 (st, L) q)" for a st' L'
      proof (cases q)
        case (QChallenge s) then show ?thesis
          using that nc by (cases "s = g") (auto split: if_split_asm)
      qed (use that in \<open>auto simp add: get_share_def lazy_share_def Let_def split: if_split_asm option.split_asm\<close>)
      show ?thesis
        unfolding s1 s2 Left_def K1_def[symmetric] K2_def[symmetric]
        apply (simp only: prod.case)
        apply (simp only: lift same exec_gpv_lift_spmf)
        apply (simp add: spmf_rel_map map_spmf_conv_bind_spmf[symmetric] split_def)
        apply (rule rel_spmf_reflI)
        apply (auto simp add: X_def)
         apply (metis inv)
        apply (metis inv only_g)
        done
    qed
  qed
  have eq: "map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None))
      = Ga g (K(g \<mapsto> (ek, dk, sh)))" if "g \<in> slots" for g K ek dk sh
  proof -
    have "rel_spmf (=) (map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None)))
        (Ga g (K(g \<mapsto> (ek, dk, sh))))"
      unfolding Ga_def spmf_rel_map by (rule rel_spmf_mono[OF bisim[OF that]]) auto
    then show ?thesis by (simp add: spmf_rel_eq)
  qed
  have "cca_game b (release_reduction \<A>)
      = keygen \<bind> (\<lambda>(ek, dk). spmf_of_set slots \<bind> (\<lambda>g. f_keygen \<bind> (\<lambda>K.
          map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None)))))"
    unfolding cca_game_def release_reduction_def Left_def
    by (simp add: exec_gpv_bind exec_gpv_inline map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  also have "\<dots> = keygen \<bind> (\<lambda>(ek, dk). spmf_of_set slots \<bind> (\<lambda>g. f_keygen \<bind> (\<lambda>K.
          share dk \<bind> (\<lambda>sh. Ga g (K(g \<mapsto> (ek, dk, sh)))))))"
  proof -
    have inner: "spmf_of_set slots \<bind> (\<lambda>g. f_keygen \<bind> (\<lambda>K.
          map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None))))
        = spmf_of_set slots \<bind> (\<lambda>g. f_keygen \<bind> (\<lambda>K.
          share dk \<bind> (\<lambda>sh. Ga g (K(g \<mapsto> (ek, dk, sh))))))" for ek dk
    proof (intro bind_spmf_cong refl)
      fix g K assume "g \<in> set_spmf (spmf_of_set slots)"
      then have g: "g \<in> slots" by simp
      have "share dk \<bind> (\<lambda>sh. Ga g (K(g \<mapsto> (ek, dk, sh))))
          = bind_spmf (share dk) (\<lambda>sh. map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None)))"
        by (intro bind_spmf_cong refl) (rule eq[OF g, symmetric])
      also have "\<dots> = map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None))"
        by (simp only: bind_spmf_const lossless_share lossless_weight_spmfD scale_spmf_1)
      finally show "map_spmf (\<lambda>x. fst x) (exec_gpv (Left g K ek dk) \<A> ((rinit, Map.empty), None))
          = share dk \<bind> (\<lambda>sh. Ga g (K(g \<mapsto> (ek, dk, sh))))" by (rule sym)
    qed
    show ?thesis by (simp only: inner)
  qed
  also have "\<dots> = spmf_of_set slots \<bind> (\<lambda>g. f_keygen \<bind> (\<lambda>K.
          key_and_shares \<bind> (\<lambda>x. Ga g (K(g \<mapsto> x)))))"
    unfolding key_and_shares_def
    by (simp add: bind_spmf_assoc split_def bind_commute_spmf[of keygen] bind_commute_spmf[of keygen "f_keygen"])
  also have "\<dots> = spmf_of_set slots \<bind> (\<lambda>g. guessed_game b (Some g) True \<A>)"
  proof (intro bind_spmf_cong refl)
    fix g assume "g \<in> set_spmf (spmf_of_set slots)"
    then have g: "g \<in> slots" by simp
    have "f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. Ga g (K(g \<mapsto> x))))
        = (f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. return_spmf (K(g \<mapsto> x))))) \<bind> Ga g"
      by (simp add: bind_spmf_assoc)
    also have "\<dots> = f_keygen \<bind> Ga g" by (simp only: f_keygen_update[OF g])
    also have "\<dots> = guessed_game b (Some g) True \<A>"
      by (simp add: guessed_game_def Ga_def[abs_def] map_spmf_conv_bind_spmf split_def)
    finally show "f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. Ga g (K(g \<mapsto> x)))) = guessed_game b (Some g) True \<A>" .
  qed
  finally show ?thesis .
qed

definition full :: "'sh list \<Rightarrow> (nat \<rightharpoonup> 'sh)" where
  "full sh = (\<lambda>j. if j < n then Some (sh ! j) else None)"

definition agrees :: "(nat \<rightharpoonup> 'sh) \<Rightarrow> 'sh list \<Rightarrow> bool" where
  "agrees L sh \<longleftrightarrow> (\<forall>j \<in> dom L. L j = Some (sh ! j))"

definition condL :: "'dk \<Rightarrow> (nat \<rightharpoonup> 'sh) \<Rightarrow> 'sh list spmf" where
  "condL dk L = cond_spmf (share dk) {sh. agrees L sh}"

definition small :: "(nat \<rightharpoonup> 'sh) \<Rightarrow> bool" where
  "small L \<longleftrightarrow> dom L \<subseteq> {..<n} \<and> card (dom L) \<le> d"

lemma NS_pos: "0 < real CARD('sh)"
  using finite_shares by (simp add: card_gt_0_iff)

lemma spmf_iid_uniform:
  "length xs = k \<Longrightarrow> spmf (iid k (spmf_of_set (UNIV :: 'sh set))) xs = (1 / real CARD('sh)) ^ k"
proof (induction k arbitrary: xs)
  case 0 then show ?case by simp
next
  case (Suc k)
  then obtain x xs' where xs: "xs = x # xs'" "length xs' = k" by (cases xs) auto
  have "iid (Suc k) (spmf_of_set UNIV) = map_spmf (\<lambda>(x, xs). x # xs) (pair_spmf (spmf_of_set (UNIV :: 'sh set)) (iid k (spmf_of_set UNIV)))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  moreover have "inj (\<lambda>(x :: 'sh, xs). x # xs)" by (auto simp add: inj_on_def)
  ultimately have "spmf (iid (Suc k) (spmf_of_set UNIV)) (x # xs') = spmf (spmf_of_set (UNIV :: 'sh set)) x * spmf (iid k (spmf_of_set UNIV)) xs'"
    by (metis (no_types, lifting) case_prod_conv spmf_map_inj' spmf_pair)
  then show ?case using Suc.IH[OF xs(2)] finite_shares unfolding xs(1) by (simp add: spmf_of_set)
qed

lemma measure_agrees:
  assumes "small L"
  shows "measure (measure_spmf (share dk)) {sh. agrees L sh} = (1 / real CARD('sh)) ^ card (dom L)"
proof -
  define js where "js = sorted_list_of_set (dom L)"
  have fin: "finite (dom L)" using assms by (auto simp add: small_def intro: finite_subset)
  have js: "distinct js" "set js = dom L" "length js = card (dom L)" using fin by (simp_all add: js_def)
  have eq: "{sh. agrees L sh} = (\<lambda>sh. map ((!) sh) js) -` {map (\<lambda>j. the (L j)) js}"
    using js(2) by (auto simp add: agrees_def map_eq_conv domIff)
  have "measure (measure_spmf (share dk)) {sh. agrees L sh}
      = spmf (map_spmf (\<lambda>sh. map ((!) sh) js) (share dk)) (map (\<lambda>j. the (L j)) js)"
    by (simp add: spmf_map eq)
  also have "\<dots> = spmf (iid (length js) (spmf_of_set UNIV)) (map (\<lambda>j. the (L j)) js)"
    using shares_uniform[of js dk] js assms by (auto simp add: small_def)
  also have "\<dots> = (1 / real CARD('sh)) ^ card (dom L)" by (simp add: spmf_iid_uniform js(3))
  finally show ?thesis .
qed

lemma agrees_nonempty:
  assumes "small L"
  shows "set_spmf (share dk) \<inter> {sh. agrees L sh} \<noteq> {}"
proof -
  have "0 < measure (measure_spmf (share dk)) {sh. agrees L sh}"
    using measure_agrees[OF assms] NS_pos by simp
  then have "measure (measure_spmf (share dk)) {sh. agrees L sh} \<noteq> 0" by simp
  then show ?thesis by (simp add: measure_spmf_zero_iff)
qed

lemma lossless_condL:
  assumes "small L"
  shows "lossless_spmf (condL dk L)"
proof -
  obtain sh where sh: "sh \<in> set_spmf (share dk)" "agrees L sh" using agrees_nonempty[OF assms, of dk] by blast
  then have ne: "set_pmf (share dk) \<inter> Some ` {sh. agrees L sh} \<noteq> {}"
    by (auto simp add: in_set_spmf)
  then have "None \<notin> set_pmf (cond_pmf (share dk) (Some ` {sh. agrees L sh}))"
    by (simp add: set_cond_pmf)
  moreover have "condL dk L = cond_pmf (share dk) (Some ` {sh. agrees L sh})"
    using agrees_nonempty[OF assms] by (simp add: condL_def cond_spmf_def)
  ultimately show ?thesis by (simp add: lossless_iff_set_pmf_None)
qed

lemma condL_empty: "condL dk Map.empty = share dk"
proof (rule spmf_eqI)
  fix sh
  show "spmf (condL dk Map.empty) sh = spmf (share dk) sh"
    using lossless_weight_spmfD[OF lossless_share[of dk]] by (simp add: condL_def agrees_def weight_spmf_def)
qed

text \<open>Disintegration: conditioned on the shares seen so far, the sharing is a uniform next share
  followed by the sharing conditioned on that share as well.\<close>

lemma condL_next:
  assumes L: "small L" and lt: "card (dom L) < d" and j: "j < n" "j \<notin> dom L"
  shows "condL dk L = spmf_of_set UNIV \<bind> (\<lambda>u. condL dk (L(j \<mapsto> u)))"
proof (rule spmf_eqI)
  fix sh
  define w where "w = measure (measure_spmf (share dk)) {sh. agrees L sh}"
  have fin: "finite (dom L)" using L by (auto simp add: small_def intro: finite_subset)
  have Lu: "small (L(j \<mapsto> u))" for u
  proof -
    have "card (dom (L(j \<mapsto> u))) = Suc (card (dom L))" using j(2) fin by simp
    then show ?thesis using L lt j(1) by (auto simp add: small_def)
  qed
  have wu: "measure (measure_spmf (share dk)) {sh. agrees (L(j \<mapsto> u)) sh} = w / real CARD('sh)" for u
  proof -
    have "measure (measure_spmf (share dk)) {sh. agrees (L(j \<mapsto> u)) sh} = (1 / real CARD('sh)) ^ Suc (card (dom L))"
      using measure_agrees[OF Lu] j fin by simp
    then show ?thesis using measure_agrees[OF L] by (simp add: w_def field_simps)
  qed
  have agr: "agrees (L(j \<mapsto> u)) sh \<longleftrightarrow> agrees L sh \<and> sh ! j = u" for u
    using j by (auto simp add: agrees_def)
  have w_pos: "0 < w" using measure_agrees[OF L] NS_pos by (simp add: w_def)
  have "spmf (spmf_of_set UNIV \<bind> (\<lambda>u. condL dk (L(j \<mapsto> u)))) sh
      = (\<Sum>u\<in>UNIV. spmf (condL dk (L(j \<mapsto> u))) sh) / real CARD('sh)"
    by (simp add: spmf_bind integral_spmf_of_set)
  also have "\<dots> = (\<Sum>u\<in>UNIV. if sh ! j = u then (if agrees L sh then spmf (share dk) sh / (w / real CARD('sh)) else 0) else 0) / real CARD('sh)"
    by (intro arg_cong[where f="\<lambda>x. x / real CARD('sh)"] sum.cong refl) (auto simp add: condL_def wu agr)
  also have "\<dots> = (if agrees L sh then spmf (share dk) sh / w else 0)"
    using NS_pos w_pos finite_shares by (simp add: sum.delta)
  also have "\<dots> = spmf (condL dk L) sh" by (simp add: condL_def w_def)
  finally show "spmf (condL dk L) sh = spmf (spmf_of_set UNIV \<bind> (\<lambda>u. condL dk (L(j \<mapsto> u)))) sh" by simp
qed

definition good :: "'slot \<Rightarrow> ('slot, 'c) rstate \<Rightarrow> (nat \<rightharpoonup> 'sh) \<Rightarrow> bool" where
  "good g st L \<longleftrightarrow> dom L \<subseteq> opened st g \<and> card (opened st g) \<le> d \<and> rcorrupted st \<subseteq> {..<n}"

lemma opened_sub: "opened st s \<subseteq> {..<n}" by (auto simp add: opened_def)

lemma good_small:
  assumes "good g st L"
  shows "small L"
proof -
  have sub: "dom L \<subseteq> opened st g" and c: "card (opened st g) \<le> d" using assms by (auto simp add: good_def)
  have "dom L \<subseteq> {..<n}" using sub opened_sub by blast
  moreover have "card (dom L) \<le> card (opened st g)" by (rule card_mono[OF finite_opened sub])
  ultimately show ?thesis using c by (simp add: small_def)
qed

lemma good_step:
  assumes "good g st L" "((a, st', L') :: ('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> _) \<in> set_spmf (game_oracle b (Some g) True K (st, L) q)"
  shows "good g st' L'"
proof -
  have g1: "dom L \<subseteq> opened st g" "card (opened st g) \<le> d" "rcorrupted st \<subseteq> {..<n}"
    using assms(1) by (auto simp add: good_def)
  show ?thesis
  proof (cases q)
    case (QShare j s)
    have res: "st' = st \<and> (L' = L \<or> (\<exists>v. L' = L(j \<mapsto> v) \<and> j \<in> rcorrupted st))"
      using assms(2) QShare by (auto simp add: get_share_def lazy_share_def split: if_split_asm option.split_asm)
    have jo: "j \<in> rcorrupted st \<Longrightarrow> j \<in> opened st g" using g1(3) by (auto simp add: opened_def)
    from res show ?thesis
    proof (elim conjE disjE exE)
      assume "st' = st" "L' = L" then show ?thesis using g1 by (simp add: good_def)
    next
      fix v assume "st' = st" "L' = L(j \<mapsto> v)" "j \<in> rcorrupted st"
      then show ?thesis using g1 jo by (simp add: good_def)
    qed
  next
    case (QVote j s)
    define sv where "sv = st\<lparr>rvoted := insert (j, s) (rvoted st)\<rparr>"
    have res: "(st' = st \<and> L' = L) \<or> (st' = sv \<and> card (opened sv g) \<le> d \<and> (L' = L \<or> (\<exists>v. L' = L(j \<mapsto> v) \<and> j < n \<and> s = g)))"
      using assms(2) QVote
      by (auto simp add: Let_def sv_def[symmetric] over_def get_share_def lazy_share_def split: if_split_asm option.split_asm)
    have mono: "opened st g \<subseteq> opened sv g" by (auto simp add: sv_def opened_def)
    have jin: "j < n \<Longrightarrow> s = g \<Longrightarrow> j \<in> opened sv g" by (auto simp add: sv_def opened_def)
    have rc: "rcorrupted sv = rcorrupted st" by (simp add: sv_def)
    from res show ?thesis
    proof (elim conjE disjE exE)
      assume "st' = st" "L' = L" then show ?thesis using g1 by (simp add: good_def)
    next
      assume "st' = sv" "card (opened sv g) \<le> d" "L' = L"
      then show ?thesis using g1 mono rc by (auto simp add: good_def)
    next
      fix v assume "st' = sv" "card (opened sv g) \<le> d" "L' = L(j \<mapsto> v)" "j < n" "s = g"
      then show ?thesis using g1 mono jin rc by (simp add: good_def subset_trans[OF g1(1) mono])
    qed
  next
    case (QCorrupt j)
    define sc where "sc = st\<lparr>rcorrupted := insert j (rcorrupted st)\<rparr>"
    have res: "(st' = st \<and> L' = L) \<or> (st' = sc \<and> L' = L \<and> j < n \<and> card (opened sc g) \<le> d)"
      using assms(2) QCorrupt by (auto simp add: Let_def sc_def[symmetric] over_def split: if_split_asm)
    have mono: "opened st g \<subseteq> opened sc g" by (auto simp add: sc_def opened_def)
    show ?thesis using res g1 mono by (auto simp add: good_def sc_def)
  next
    case (QChallenge s)
    have "L' = L \<and> opened st' g = opened st g \<and> rcorrupted st' = rcorrupted st"
      using assms(2) QChallenge by (auto split: if_split_asm)
    then show ?thesis using g1 by (simp add: good_def)
  next
    case (QRelease s)
    have "L' = L \<and> opened st' g = opened st g \<and> rcorrupted st' = rcorrupted st"
      using assms(2) QRelease by (auto split: if_split_asm)
    then show ?thesis using g1 by (simp add: good_def)
  qed (use assms g1 in \<open>auto simp add: good_def split: if_split_asm\<close>)
qed

text \<open>One step of the game: drawing the full sharing (conditioned on what was read) and
  answering eagerly from it is the same as answering lazily and drawing afterwards.\<close>

lemma lazy_step:
  assumes gd: "good g st L" and g: "g \<in> slots"
  shows "condL dk L \<bind> (\<lambda>sh. game_oracle b (Some g) True K (st, full sh) q \<bind> k)
       = game_oracle b (Some g) True K (st, L) q \<bind> (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. k (a, st', full sh)))"
proof -
  have sm: "small L" using gd by (rule good_small)
  have ll: "lossless_spmf (condL dk L)" using sm by (rule lossless_condL)
  have read: "condL dk L \<bind> (\<lambda>sh. k (AShare (sh ! j), st', full sh))
      = lazy_share L j \<bind> (\<lambda>(v, L'). condL dk L' \<bind> (\<lambda>sh. k (AShare v, st', full sh)))"
    if j: "j < n" and room: "insert j (dom L) \<subseteq> opened st' g" "card (opened st' g) \<le> d" for j st'
  proof (cases "L j")
    case (Some v)
    have "condL dk L \<bind> (\<lambda>sh. k (AShare (sh ! j), st', full sh)) = condL dk L \<bind> (\<lambda>sh. k (AShare v, st', full sh))"
    proof (rule bind_spmf_cong[OF refl])
      fix sh assume "sh \<in> set_spmf (condL dk L)"
      then have "agrees L sh" by (simp add: condL_def)
      then have "sh ! j = v" using Some by (auto simp add: agrees_def dest: bspec[where x=j])
      then show "k (AShare (sh ! j), st', full sh) = k (AShare v, st', full sh)" by simp
    qed
    then show ?thesis using Some by (simp add: lazy_share_def)
  next
    case None
    have lt: "card (dom L) < d"
    proof -
      have fin: "finite (dom L)" using sm by (auto simp add: small_def intro: finite_subset)
      have "card (dom L) < card (insert j (dom L))"
        using None fin by (simp add: domIff)
      also have "\<dots> \<le> card (opened st' g)" using room(1) by (rule card_mono[OF finite_opened])
      finally show ?thesis using room(2) by simp
    qed
    have "condL dk L \<bind> (\<lambda>sh. k (AShare (sh ! j), st', full sh))
        = spmf_of_set UNIV \<bind> (\<lambda>u. condL dk (L(j \<mapsto> u)) \<bind> (\<lambda>sh. k (AShare (sh ! j), st', full sh)))"
      using condL_next[OF sm lt j, of dk] None by (simp add: bind_spmf_assoc domIff)
    also have "\<dots> = spmf_of_set UNIV \<bind> (\<lambda>u. condL dk (L(j \<mapsto> u)) \<bind> (\<lambda>sh. k (AShare u, st', full sh)))"
      by (intro bind_spmf_cong refl) (auto simp add: condL_def agrees_def)
    finally show ?thesis using None by (simp add: lazy_share_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  qed
  have full_read: "lazy_share (full sh) j = return_spmf (sh ! j, full sh)" if "j < n" for sh j
    using that by (simp add: lazy_share_def full_def)
  have commute: "condL dk L \<bind> (\<lambda>sh. p \<bind> f sh) = p \<bind> (\<lambda>x. condL dk L \<bind> (\<lambda>sh. f sh x))" for p :: "'z spmf" and f :: "'sh list \<Rightarrow> 'z \<Rightarrow> 'w spmf"
    by (rule bind_commute_spmf)
  have const: "bind_spmf (condL dk L) (\<lambda>_. r) = r" for r :: "'z spmf"
    using ll by (simp add: bind_spmf_const lossless_weight_spmfD)
  show ?thesis
  proof (cases q)
    case (QShare j s)
    show ?thesis
    proof (cases "j \<in> rcorrupted st \<and> s \<in> slots \<and> s = g")
      case True
      have "j < n" using True gd by (auto simp add: good_def)
      moreover have "insert j (dom L) \<subseteq> opened st g" using True gd by (auto simp add: good_def opened_def)
      ultimately show ?thesis
        using True gd read[of j st] by (simp add: QShare get_share_def full_read good_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    next
      case False then show ?thesis
        by (auto simp add: QShare get_share_def const commute map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    qed
  next
    case (QVote j s)
    define st' where "st' = st\<lparr>rvoted := insert (j, s) (rvoted st)\<rparr>"
    show ?thesis
    proof (cases "j < n \<and> s \<in> slots \<and> chal_ok st' \<and> \<not> over (Some g) st' \<and> s = g")
      case True
      have "insert j (dom L) \<subseteq> opened st' g" using True gd by (auto simp add: good_def opened_def st'_def)
      moreover have "card (opened st' g) \<le> d" using True by (simp add: over_def)
      ultimately show ?thesis
        using True read[of j st'] by (simp add: QVote Let_def st'_def get_share_def full_read map_spmf_conv_bind_spmf bind_spmf_assoc split_def True[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
    next
      case False then show ?thesis
        by (auto simp add: QVote Let_def st'_def get_share_def const commute map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    qed
  next
    case (QChallenge s)
    show ?thesis
    proof (cases "rchal st = None \<and> s \<in> slots \<and> s \<notin> rreleased st \<and> card (opened st s) \<le> d")
      case True then show ?thesis
        by (cases "s = g") (simp_all add: QChallenge const commute bind_spmf_assoc split_def)
    next
      case False then show ?thesis
        by (auto simp add: QChallenge const split: if_split)
    qed
  qed (auto simp add: const Let_def split: if_split)
qed

definition drop_table :: "'a \<times> ('slot, 'c, 'sh) gstate \<Rightarrow> 'a \<times> ('slot, 'c) rstate" where
  "drop_table = (\<lambda>(a, st', L'). (a, st'))"

lemma eager_round:
  assumes gd: "good g st L" and g: "g \<in> slots"
  shows "condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, full sh))
           (\<lambda>out c. game_oracle b (Some g) True K (st, full sh) out \<bind> (\<lambda>(x, y). h (c x) y))))
       = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (h (c a) (st', full sh)))))"
proof -
  have ll: "lossless_spmf (condL dk L)" using good_small[OF gd] by (rule lossless_condL)
  have "condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, full sh))
           (\<lambda>out c. game_oracle b (Some g) True K (st, full sh) out \<bind> (\<lambda>(x, y). h (c x) y))))
      = the_gpv \<A> \<bind> (\<lambda>gn. condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (case_generat (\<lambda>x. return_spmf (x, st, full sh))
           (\<lambda>out c. game_oracle b (Some g) True K (st, full sh) out \<bind> (\<lambda>(x, y). h (c x) y)) gn)))"
    by (simp add: map_bind_spmf o_def bind_commute_spmf[of "condL dk L"])
  also have "\<dots> = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (h (c a) (st', full sh)))))"
  proof (intro bind_spmf_cong refl)
    fix gn
    show "condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (case_generat (\<lambda>x. return_spmf (x, st, full sh))
           (\<lambda>out c. game_oracle b (Some g) True K (st, full sh) out \<bind> (\<lambda>(x, y). h (c x) y)) gn))
        = case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (h (c a) (st', full sh))))) gn"
    proof (cases gn)
      case (Pure x) then show ?thesis using ll by (simp add: bind_spmf_const lossless_weight_spmfD drop_table_def)
    next
      case (IO out c)
      have "condL dk L \<bind> (\<lambda>sh. game_oracle b (Some g) True K (st, full sh) out \<bind> (\<lambda>(x, y). map_spmf drop_table (h (c x) y)))
          = game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (h (c a) (st', full sh))))"
        using lazy_step[OF gd g, of dk b K out "\<lambda>(x, y). map_spmf drop_table (h (c x) y)"] by (simp add: split_def)
      then show ?thesis using IO by (simp add: map_bind_spmf o_def split_def)
    qed
  qed
  finally show ?thesis .
qed

lemma unfold_lazy:
  "map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) \<A> (st, L))
   = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
       (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) (c a) (st', L'))))"
  by (subst exec_gpv.simps)
     (auto simp add: map_bind_spmf o_def split_def drop_table_def intro!: bind_spmf_cong split: generat.split)

lemma lazy_le1:
  fixes b :: bool and g :: 'slot and K :: "'slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)" and E2
  defines [simp]: "E2 \<equiv> exec_gpv (game_oracle b (Some g) True K)"
  assumes g: "g \<in> slots"
  shows "good g st L \<longrightarrow> ord_spmf (=)
           (condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) \<A> (st, full sh))))
           (map_spmf drop_table (E2 \<A> (st, L)))"
proof (induction arbitrary: \<A> st L rule: exec_gpv_fixp_induct)
  case adm show ?case by simp
next
  case bottom show ?case by simp
next
  case (step f)
  show ?case
  proof
    assume gd: "good g st L"
    show "ord_spmf (=) (condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, full sh))
           (\<lambda>out c. game_oracle b (Some g) True K (st, full sh) out \<bind> (\<lambda>(x, y). f (c x) y)))))
         (map_spmf drop_table (E2 \<A> (st, L)))"
      unfolding eager_round[OF gd g] E2_def unfold_lazy[where \<A>=\<A> and st=st and L=L and b=b and g=g and K=K]
    proof (rule ord_spmf_bind_reflI)
      fix gn
      show "ord_spmf (=)
          (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (f (c a) (st', full sh))))) gn)
          (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) (c a) (st', L')))) gn)"
      proof (cases gn)
        case (Pure x) then show ?thesis by simp
      next
        case (IO out c)
        have "ord_spmf (=) (game_oracle b (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (f (c a) (st', full sh)))))
            (game_oracle b (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) (c a) (st', L'))))"
        proof (rule ord_spmf_bind_reflI, clarify)
          fix a st' L' assume "(a, st', L') \<in> set_spmf (game_oracle b (Some g) True K (st, L) out)"
          then have "good g st' L'" by (rule good_step[OF gd])
          then show "ord_spmf (=) (condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (f (c a) (st', full sh))))
              (map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) (c a) (st', L')))"
            using step.IH by simp
        qed
        then show ?thesis using IO by simp
      qed
    qed
  qed
qed

lemma lazy_le2:
  fixes b :: bool and g :: 'slot and K :: "'slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)" and E1
  defines [simp]: "E1 \<equiv> exec_gpv (game_oracle b (Some g) True K)"
  assumes g: "g \<in> slots"
  shows "good g st L \<longrightarrow> ord_spmf (=)
           (map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) \<A> (st, L)))
           (condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (E1 \<A> (st, full sh))))"
proof (induction arbitrary: \<A> st L rule: exec_gpv_fixp_induct)
  case adm show ?case by simp
next
  case bottom show ?case by simp
next
  case (step f)
  show ?case
  proof
    assume gd: "good g st L"
    show "ord_spmf (=) (map_spmf drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, L))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(x, y). f (c x) y))))
         (condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (E1 \<A> (st, full sh))))"
    proof -
      have lhs: "map_spmf drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, L))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(x, y). f (c x) y)))
          = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). map_spmf drop_table (f (c a) (st', L'))))"
        by (auto simp add: map_bind_spmf o_def split_def drop_table_def intro!: bind_spmf_cong split: generat.split)
      have rhs: "condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (E1 \<A> (st, full sh)))
          = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (E1 (c a) (st', full sh)))))"
        unfolding E1_def by (subst exec_gpv.simps) (rule eager_round[OF gd g])
      show ?thesis unfolding lhs rhs
      proof (rule ord_spmf_bind_reflI)
        fix gn
        show "ord_spmf (=)
            (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind>
               (\<lambda>(a, st', L'). map_spmf drop_table (f (c a) (st', L')))) gn)
            (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. game_oracle b (Some g) True K (st, L) out \<bind>
               (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (E1 (c a) (st', full sh))))) gn)"
        proof (cases gn)
          case (Pure x) then show ?thesis by simp
        next
          case (IO out c)
          have "ord_spmf (=) (game_oracle b (Some g) True K (st, L) out \<bind>
               (\<lambda>(a, st', L'). map_spmf drop_table (f (c a) (st', L'))))
              (game_oracle b (Some g) True K (st, L) out \<bind>
               (\<lambda>(a, st', L'). condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (E1 (c a) (st', full sh)))))"
          proof (rule ord_spmf_bind_reflI, clarify)
            fix a st' L' assume "(a, st', L') \<in> set_spmf (game_oracle b (Some g) True K (st, L) out)"
            then have "good g st' L'" by (rule good_step[OF gd])
            then show "ord_spmf (=) (map_spmf drop_table (f (c a) (st', L')))
                (condL dk L' \<bind> (\<lambda>sh. map_spmf drop_table (E1 (c a) (st', full sh))))"
              using step.IH by simp
          qed
          then show ?thesis using IO by simp
        qed
      qed
    qed
  qed
qed

lemma lazy_exec:
  assumes g: "g \<in> slots" and gd: "good g st L"
  shows "condL dk L \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) \<A> (st, full sh)))
         = map_spmf drop_table (exec_gpv (game_oracle b (Some g) True K) \<A> (st, L))"
  using lazy_le1[OF g, where st=st and L=L and dk=dk and \<A>=\<A> and b=b and K=K]
        lazy_le2[OF g, where st=st and L=L and dk=dk and \<A>=\<A> and b=b and K=K] gd
  by (auto intro: spmf.leq_antisym)

text \<open>The eager game reads g's shares from the sharing; this is the lazy oracle started with the
  full table of that sharing.\<close>

lemma eager_is_full_table:
  "map_spmf (\<lambda>(a, st', L'). (a, st')) (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty))
   = map_spmf (\<lambda>(a, st', L'). (a, st')) (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, full sh))"
proof -
  define X where "X = (\<lambda>(s1 :: ('slot, 'c, 'sh) gstate) (s2 :: ('slot, 'c, 'sh) gstate).
      fst s1 = fst s2 \<and> snd s2 = full sh \<and> rcorrupted (fst s1) \<subseteq> {..<n})"
  have "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2')
      (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty))
      (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, full sh))"
  proof (rule exec_gpv_oracle_bisim'[where X=X])
    show "X (rinit, Map.empty) (rinit, full sh)" by (simp add: X_def rinit_def)
  next
    fix s1 s2 q assume x: "X s1 s2"
    then obtain st L where s1: "s1 = (st, L)" and s2: "s2 = (st, full sh)" and cor: "rcorrupted st \<subseteq> {..<n}"
      by (cases s1; cases s2) (auto simp add: X_def)
    show "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2')
        (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh))) s1 q) (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh))) s2 q)"
    proof (cases q)
      case (QShare j s) then show ?thesis using cor unfolding s1 s2
        by (auto simp add: X_def get_share_def lazy_share_def full_def sh_of_def intro!: rel_spmf_reflI)
    next
      case (QVote j s) then show ?thesis using cor unfolding s1 s2
        by (auto simp add: X_def Let_def get_share_def lazy_share_def full_def sh_of_def intro!: rel_spmf_reflI)
    next
      case (QCorrupt j) then show ?thesis using cor unfolding s1 s2
        by (auto simp add: X_def Let_def intro!: rel_spmf_reflI)
    next
      case (QChallenge s) then show ?thesis using cor unfolding s1 s2
        by (auto simp add: X_def spmf_rel_map split_def map_spmf_conv_bind_spmf[symmetric] intro!: rel_spmf_reflI rel_spmf_bind_reflI)
    qed (use cor in \<open>auto simp add: s1 s2 X_def intro!: rel_spmf_reflI\<close>)
  qed
  then have "rel_spmf (=) (map_spmf (\<lambda>(a, st', L'). (a, st')) (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))
      (map_spmf (\<lambda>(a, st', L'). (a, st')) (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, full sh)))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) (auto simp add: X_def)
  then show ?thesis by (simp add: spmf_rel_eq)
qed

lemma adaptive_shares_free:
  assumes g: "g \<in> slots"
  shows "guessed_game b (Some g) False \<A> = guessed_game b (Some g) True \<A>"
proof -
  have gg: "guessed_game b (Some g) lz \<A> = f_keygen \<bind> (\<lambda>K. map_spmf fst (map_spmf drop_table (exec_gpv (game_oracle b (Some g) lz K) \<A> (rinit, Map.empty))))" for lz
    by (simp add: guessed_game_def map_spmf_conv_bind_spmf split_def drop_table_def bind_spmf_assoc)
  have inner: "share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))
      = share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))" for K ek dk
  proof -
    have g0: "good g rinit Map.empty" by (simp add: good_def rinit_def opened_def)
    have "share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))
        = share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, undefined)))) \<A> (rinit, full sh)))"
    proof (intro bind_spmf_cong refl)
      fix sh
      show "map_spmf drop_table (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty))
          = map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, undefined)))) \<A> (rinit, full sh))"
        unfolding drop_table_def eager_is_full_table game_oracle_ignores_guessed_shares[of b g K ek dk sh undefined] ..
    qed
    also have "\<dots> = map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, undefined)))) \<A> (rinit, Map.empty))"
      using lazy_exec[OF g g0, of dk b "K(g \<mapsto> (ek, dk, undefined))" \<A>]
      by (simp add: condL_empty)
    also have "\<dots> = share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))"
    proof -
      have "share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))
          = bind_spmf (share dk) (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, undefined)))) \<A> (rinit, Map.empty)))"
      proof (intro bind_spmf_cong refl)
        fix sh
        show "map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty))
            = map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> (ek, dk, undefined)))) \<A> (rinit, Map.empty))"
          unfolding game_oracle_ignores_guessed_shares[of b g K ek dk sh undefined] ..
      qed
      then show ?thesis by (simp add: bind_spmf_const lossless_share lossless_weight_spmfD)
    qed
    finally show ?thesis .
  qed
  have kk: "f_keygen \<bind> G = f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. G (K(g \<mapsto> x))))" for G :: "_ \<Rightarrow> bool spmf"
  proof -
    have "f_keygen \<bind> G = (f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. return_spmf (K(g \<mapsto> x))))) \<bind> G"
      by (simp only: f_keygen_update[OF g])
    also have "\<dots> = f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. G (K(g \<mapsto> x))))" by (simp add: bind_spmf_assoc)
    finally show ?thesis .
  qed
  have inner2: "key_and_shares \<bind> (\<lambda>x. map_spmf fst (map_spmf drop_table (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> x))) \<A> (rinit, Map.empty))))
      = key_and_shares \<bind> (\<lambda>x. map_spmf fst (map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> x))) \<A> (rinit, Map.empty))))" for K
  proof -
    have "key_and_shares \<bind> (\<lambda>x. map_spmf fst (map_spmf drop_table (exec_gpv (game_oracle b (Some g) lz (K(g \<mapsto> x))) \<A> (rinit, Map.empty))))
        = keygen \<bind> (\<lambda>(ek, dk). map_spmf fst (share dk \<bind> (\<lambda>sh. map_spmf drop_table (exec_gpv (game_oracle b (Some g) lz (K(g \<mapsto> (ek, dk, sh)))) \<A> (rinit, Map.empty)))))" for lz
      by (simp add: key_and_shares_def bind_spmf_assoc split_def map_bind_spmf o_def)
    then show ?thesis using inner by simp
  qed
  have "guessed_game b (Some g) False \<A>
      = f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. map_spmf fst (map_spmf drop_table (exec_gpv (game_oracle b (Some g) False (K(g \<mapsto> x))) \<A> (rinit, Map.empty)))))"
    unfolding gg by (rule kk)
  also have "\<dots> = f_keygen \<bind> (\<lambda>K. key_and_shares \<bind> (\<lambda>x. map_spmf fst (map_spmf drop_table (exec_gpv (game_oracle b (Some g) True (K(g \<mapsto> x))) \<A> (rinit, Map.empty)))))"
    by (simp only: inner2)
  also have "\<dots> = guessed_game b (Some g) True \<A>"
    unfolding gg by (rule kk[symmetric])
  finally show ?thesis .
qed


section \<open>Release theorem\<close>

text \<open>The exact statement: the release game's signed difference is M times the IND-CCA game's
  signed difference for the explicit reduction.\<close>

theorem release_exact:
  "spmf (release_game True \<A>) True - spmf (release_game False \<A>) True
   = length slot_list * (spmf (cca_game True (release_reduction \<A>)) True - spmf (cca_game False (release_reduction \<A>)) True)"
proof -
  define M where "M = length slot_list"
  have M: "card slots = M" "0 < M"
    using distinct_slots slots_nonempty by (simp_all add: M_def distinct_card)
  define G where "G b g = spmf (guessed_game b (Some g) True \<A>) True" for b g
  have cca: "spmf (cca_game b (release_reduction \<A>)) True = (\<Sum>g\<in>slots. G b g) / M" for b
    unfolding reduction_runs_guessed_game G_def
    using M by (simp add: spmf_bind integral_spmf_of_set)
  have "spmf (release_game True \<A>) True - spmf (release_game False \<A>) True = (\<Sum>g\<in>slots. G True g - G False g)"
    unfolding guess_sum[symmetric] G_def by (intro sum.cong refl) (simp add: adaptive_shares_free)
  also have "\<dots> = M * (spmf (cca_game True (release_reduction \<A>)) True - spmf (cca_game False (release_reduction \<A>)) True)"
    unfolding cca using M by (simp add: sum_subtractf field_simps)
  finally show ?thesis by (simp only: M_def)
qed

theorem release_secure:
  "release_adv \<A> \<le> length slot_list * cca_adv (release_reduction \<A>)"
  unfolding release_adv_def cca_adv_def release_exact by (simp add: abs_mult)

end


section \<open>The assumptions are satisfiable with a real threshold\<close>

text \<open>Two parties, privacy against one: the bit dk is shared as (r, dk xor r). Each single share
  is a fair coin whatever dk is. Together with a trivial KEM this satisfies every assumption of
  the locale, so the release theorem is not vacuous.\<close>

lemma xor_shares_uniform:
  assumes "distinct js" "set js \<subseteq> {..<2}" "length js \<le> 1"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (map_spmf (\<lambda>r. [r, dk \<noteq> r]) coin_spmf) = iid (length js) (spmf_of_set UNIV)"
proof -
  consider "js = []" | j where "js = [j]" "j < 2" using assms by (cases js) auto
  then show ?thesis
  proof cases
    case 1 then show ?thesis
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_const lossless_weight_spmfD)
  next
    case 2
    then consider "j = 0" | "j = 1" by linarith
    then show ?thesis
    proof cases
      case 1 with 2 show ?thesis by (simp add: spmf.map_comp o_def map_spmf_conv_bind_spmf)
    next
      case j1: 2
      have flip: "(\<lambda>r. dk \<noteq> r) = (=) (\<not> dk)" by auto
      have cflip: "map_spmf (\<lambda>r. dk \<noteq> r) coin_spmf = coin_spmf"
        unfolding flip by (rule map_eq_const_coin_spmf)
      have "map_spmf (\<lambda>sh. map ((!) sh) js) (map_spmf (\<lambda>r. [r, dk \<noteq> r]) coin_spmf)
          = map_spmf (\<lambda>x. [x]) (map_spmf (\<lambda>r. dk \<noteq> r) coin_spmf)"
        using 2 j1 by (simp add: spmf.map_comp o_def)
      also have "\<dots> = map_spmf (\<lambda>x. [x]) coin_spmf" by (simp only: cflip)
      also have "\<dots> = iid (length js) (spmf_of_set UNIV)" using 2 by (simp add: map_spmf_conv_bind_spmf)
      finally show ?thesis .
    qed
  qed
qed

interpretation xor_example: threshold_release "return_spmf ((), True)" "\<lambda>_. return_spmf ((), ())"
  "\<lambda>_ _ _. Some ()" "return_spmf ()" 2 1 "\<lambda>dk. map_spmf (\<lambda>r. [r, dk \<noteq> r]) coin_spmf" "[()]"
proof
  fix js :: "nat list" and dk :: bool
  assume "distinct js" "set js \<subseteq> {..<2}" "length js \<le> 1"
  then show "map_spmf (\<lambda>sh. map ((!) sh) js) (map_spmf (\<lambda>r. [r, dk \<noteq> r]) coin_spmf) = iid (length js) (spmf_of_set UNIV)"
    by (rule xor_shares_uniform)
qed auto

end
