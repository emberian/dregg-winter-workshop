theory FO_Transform
  imports FO_Tools
begin

text \<open>
  The Fujisaki-Okamoto transformation with explicit rejection, in the classical random-oracle
  model, for a public-key encryption scheme with decryption failures.

  The construction (the one of pqtr-tske's kem.rs): one hash G maps (digest of the public key,
  message) to (session key, coins). Encapsulation draws a message m, encrypts it under the
  coins of G and takes the key of G. Decapsulation decrypts, encrypts the result again under
  its coins of G, and rejects (returns no key) unless the ciphertext is reproduced. The session
  key does not depend on the ciphertext. In the notation of Hofheinz, Hoevelmanns and Kiltz
  (TCC 2017, "A modular analysis of the Fujisaki-Okamoto transformation", ePrint 2017/604,
  HHK17 below) this is the transformation T (Section 3.1) followed by U with explicit rejection
  and key H(m) (Section 3.2.3), with the two hashes G and H of that paper read off one
  function: a query returns both values, so one count q_G bounds the queries to either. The
  proof here is direct (one game sequence, not through the intermediate notions of HHK17);
  the bound has the terms of HHK17 Theorem 3.2: q_G \<delta>, q_V 2^-\<gamma>, q_G / |M| and the IND-CPA
  advantage. Advantages here are differences of the two worlds, not distances from 1/2.

  The theorem (\<open>fo_correct.fo_cca\<close>): for an adversary with at most q_G hash queries and q_D
  decapsulation queries that ends with probability 1,

     IND-CCA advantage  \<le>  2 * (IND-CPA advantage of \<open>fo_reduction\<close>)
                           + 2 * q_G / (number of messages)
                           + 2 * q_G * \<delta> + 2 * \<epsilon>k
                           + 2 * q_D * \<gamma>.

  Only classical queries: the adversary's hash queries are oracle calls of a probabilistic
  program. Nothing here says anything about an adversary that queries G in superposition.
\<close>

declare map_spmf_of_pmf [simp del]

type_synonym ('pk, 'msg, 'c, 'st) cpa_adversary =
  "('pk \<Rightarrow> (('msg \<times> 'msg) \<times> 'st) spmf) \<times> ('st \<Rightarrow> 'c \<Rightarrow> bool spmf)"

type_synonym ('dg, 'msg, 'key, 'coins) hlist = "(('dg \<times> 'msg) \<times> ('key \<times> 'coins)) list"
type_synonym ('c, 'dg, 'msg) fo_query = "'c cca_call + 'dg \<times> 'msg"
type_synonym ('c, 'key, 'coins) fo_answer = "('c, 'key) cca_ret + 'key \<times> 'coins"

type_synonym ('dg, 'msg, 'key, 'coins) bstate =
  "('key \<times> 'coins) option \<times> ('dg, 'msg, 'key, 'coins) hlist \<times> nat \<times> ('dg, 'msg, 'key, 'coins) hlist \<times> bool"

type_synonym ('pk, 'dg, 'msg, 'c, 'key, 'coins) fo_adversary =
  "'pk \<Rightarrow> (bool, ('c, 'dg, 'msg) fo_query, ('c, 'key, 'coins) fo_answer) gpv"

lemmas [oracle_splits] = cca_call.split
lemmas [oracle_splits_asm] = cca_call.split_asm

text \<open>Counting an adversary's queries.\<close>

definition is_hash :: "'a + 'b \<Rightarrow> bool" where "is_hash q = (\<not> isl q)"
definition is_dec :: "'c cca_call + 'b \<Rightarrow> bool" where "is_dec q = (\<exists>c. q = Inl (CDecaps c))"

text \<open>Instrumentation: count the decapsulation queries and record the number of the first one
  at which the condition \<open>bc\<close> holds.\<close>

definition insf :: "('s \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> 'c cca_call + 'x \<Rightarrow> 'r \<times> 's)
    \<Rightarrow> 's \<times> nat \<times> nat option \<Rightarrow> 'c cca_call + 'x \<Rightarrow> 'r \<times> 's \<times> nat \<times> nat option" where
  "insf bc f = (\<lambda>(s, n, fb) q. (fst (f s q), snd (f s q),
      (case q of Inl (CDecaps c) \<Rightarrow> (Suc n, if fb = None \<and> bc s c then Some n else fb) | _ \<Rightarrow> (n, fb))))"

lemma exec_insf:
  "map_spmf (apsnd fst) (exec_gpv (dfun (insf bc f)) \<A> (s, aux)) = exec_gpv (dfun f) \<A> s"
  using exec_det_proj[where \<pi>=fst and f="insf bc f" and g=f and t="(s, aux)" and \<A>=\<A>]
  by (simp add: insf_def split_def)

lemma insf_first_below:
  assumes bound: "interaction_bounded_by' is_dec \<A> n"
    and mem: "(a, s', m, Some i) \<in> set_spmf (exec_gpv (dfun (insf bc f)) \<A> (s, 0, None))"
  shows "i < n"
proof -
  let ?count = "\<lambda>(s :: 's, m :: nat, fb :: nat option). case fb of None \<Rightarrow> m | Some i \<Rightarrow> Suc i"
  have "?count (s', m, Some i) \<le> n"
    by (rule exec_gpv_count_le0[where cnt="?count", OF bound mem])
       (oracle_cases defs: dfun_def insf_def is_dec_def)+
  then show ?thesis by simp
qed

section \<open>The scheme, the construction and the games\<close>

locale fo_scheme =
  fixes keygen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'msg::finite \<Rightarrow> 'coins \<Rightarrow> 'c"
    and dec :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'msg"
    and dg :: "'pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and cgen :: "'coins pmf"
begin

abbreviation (input) zp :: "('key \<times> 'coins) pmf" where "zp \<equiv> pair_pmf kgen cgen"

definition encaps :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> ('c \<times> 'key) spmf" where
  "encaps G pk = map_spmf (\<lambda>m. (enc pk m (snd (G (dg pk, m))), fst (G (dg pk, m)))) (spmf_of_set UNIV)"

definition decaps :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'key option" where
  "decaps G pk sk c = (let m = dec pk sk c in
     if enc pk m (snd (G (dg pk, m))) = c then Some (fst (G (dg pk, m))) else None)"

text \<open>IND-CCA of the KEM in the random-oracle model: the single-key real-or-random game of
  \<open>Threshold_Release.kem\<close> (decapsulation queries before and after one challenge), with G a
  random function that the adversary may query.\<close>

definition rom_cca :: "bool \<Rightarrow> ('pk, 'dg, 'msg, 'c, 'key, 'coins) fo_adversary \<Rightarrow> bool spmf" where
  "rom_cca b \<A> = bind_spmf (rand_fun zp Map.empty)
     (\<lambda>G. kem.cca_game keygen (encaps G) (decaps G) (spmf_of_pmf kgen) b (\<lambda>pk. with_h G (\<A> pk)))"

definition rom_cca_adv :: "('pk, 'dg, 'msg, 'c, 'key, 'coins) fo_adversary \<Rightarrow> real" where
  "rom_cca_adv \<A> = \<bar>spmf (rom_cca True \<A>) True - spmf (rom_cca False \<A>) True\<bar>"

text \<open>IND-CPA of the encryption scheme: the adversary names two messages and gets the
  encryption of one. (The coins are drawn before the first stage, which does not see them.)\<close>

definition cpa :: "bool \<Rightarrow> ('pk, 'msg, 'c, 'st) cpa_adversary \<Rightarrow> bool spmf" where
  "cpa b \<A> = do {
     (pk, sk) \<leftarrow> keygen;
     r \<leftarrow> spmf_of_pmf cgen;
     ((m0, m1), \<sigma>) \<leftarrow> fst \<A> pk;
     snd \<A> \<sigma> (enc pk (if b then m1 else m0) r) }"

definition cpa_adv :: "('pk, 'msg, 'c, 'st) cpa_adversary \<Rightarrow> real" where
  "cpa_adv \<A> = \<bar>spmf (cpa True \<A>) True - spmf (cpa False \<A>) True\<bar>"

subsection \<open>The reduction\<close>

definition pt :: "'pk \<Rightarrow> 'msg \<Rightarrow> 'dg \<times> 'msg" where "pt pk m = (dg pk, m)"
definition ct :: "'pk \<Rightarrow> 'msg \<Rightarrow> 'key \<times> 'coins \<Rightarrow> 'c" where "ct pk m v = enc pk m (snd v)"

text \<open>Decapsulation without the secret key: look for a hash query whose message encrypts to
  the ciphertext under the coins that the query returned.\<close>

definition dsim :: "'pk \<Rightarrow> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> 'c \<Rightarrow> 'key option" where
  "dsim pk L c = map_option (\<lambda>xv. fst (snd xv)) (find (\<lambda>xv. fst (fst xv) = dg pk \<and> ct pk (snd (fst xv)) (snd xv) = c) L)"

text \<open>The simulated oracles: the hash is sampled on demand and its queries are recorded; the
  challenge is the given ciphertext \<open>cst\<close> with the given key k.\<close>

definition sim :: "'pk \<Rightarrow> 'c \<Rightarrow> 'key \<Rightarrow> bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> ('c, 'dg, 'msg) fo_query
    \<Rightarrow> (('c, 'key, 'coins) fo_answer \<times> bool \<times> ('dg, 'msg, 'key, 'coins) hlist) spmf" where
  "sim pk cst k = (\<lambda>(iss, L) q. case q of
       Inr x \<Rightarrow> (case map_of L x of Some v \<Rightarrow> return_spmf (Inr v, (iss, (x, v) # L))
                 | None \<Rightarrow> bind_spmf (spmf_of_pmf zp) (\<lambda>v. return_spmf (Inr v, (iss, (x, v) # L))))
     | Inl (CDecaps c) \<Rightarrow> return_spmf (Inl (RDec (if iss \<and> c = cst then None else dsim pk L c)), (iss, L))
     | Inl CChallenge \<Rightarrow> return_spmf (if iss then (Inl (RDec None), (iss, L)) else (Inl (RChal cst k), (True, L))))"

definition simrun where "simrun pk cst k A = exec_gpv (sim pk cst k) A (False, [])"

text \<open>The IND-CPA adversary. It names two random messages, and then runs the IND-CCA
  adversary on the simulated oracles with the ciphertext it was given as the challenge. It
  answers whether its second message was a hash query.\<close>

definition fo_reduction :: "('pk, 'dg, 'msg, 'c, 'key, 'coins) fo_adversary \<Rightarrow> ('pk, 'msg, 'c, 'pk \<times> 'msg) cpa_adversary" where
  "fo_reduction \<A> = (\<lambda>pk. bind_spmf (spmf_of_set UNIV) (\<lambda>m0. bind_spmf (spmf_of_set UNIV) (\<lambda>m1. return_spmf ((m0, m1), (pk, m1)))),
     \<lambda>(pk, m1) c. bind_spmf (spmf_of_pmf kgen)
        (\<lambda>k. map_spmf (\<lambda>ys. pt pk m1 \<in> fst ` set (snd (snd ys))) (simrun pk c k (\<A> pk))))"

subsection \<open>The games of the proof\<close>

text \<open>With the function G, the challenge message ms and the alternative key fixed, the
  oracles are deterministic. State: has the challenge been issued, and the list of hash
  queries with their answers. \<open>D\<close> is the decapsulation rule.\<close>

definition ef :: "(('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> 'c \<Rightarrow> 'key option) \<Rightarrow> ('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'c \<Rightarrow> 'key
    \<Rightarrow> bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> ('c, 'dg, 'msg) fo_query
    \<Rightarrow> ('c, 'key, 'coins) fo_answer \<times> bool \<times> ('dg, 'msg, 'key, 'coins) hlist" where
  "ef D G cst k = (\<lambda>(iss, L) q. case q of
       Inr x \<Rightarrow> (Inr (G x), (iss, (x, G x) # L))
     | Inl (CDecaps c) \<Rightarrow> (Inl (RDec (if iss \<and> c = cst then None else D L c)), (iss, L))
     | Inl CChallenge \<Rightarrow> (if iss then (Inl (RDec None), (iss, L)) else (Inl (RChal cst k), (True, L))))"

text \<open>Decapsulation as it is, and decapsulation that rejects unless the decrypted message was
  a hash query of the adversary.\<close>

definition dreal :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> 'c \<Rightarrow> 'key option" where
  "dreal G pk sk L c = decaps G pk sk c"

definition drej :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> 'c \<Rightarrow> 'key option" where
  "drej G pk sk L c = (if pt pk (dec pk sk c) \<in> fst ` set L \<and> ct pk (dec pk sk c) (G (pt pk (dec pk sk c))) = c
     then Some (fst (G (pt pk (dec pk sk c)))) else None)"

text \<open>The first bad event: a ciphertext that is the encryption of its own decryption under
  coins the adversary never asked for.\<close>

definition bc1 :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> 'c \<Rightarrow> bool" where
  "bc1 G pk sk cst = (\<lambda>(iss, L) c. \<not> (iss \<and> c = cst) \<and> pt pk (dec pk sk c) \<notin> fst ` set L
      \<and> ct pk (dec pk sk c) (G (pt pk (dec pk sk c))) = c)"

text \<open>The second: a hash query whose message is not decrypted from its own encryption. The
  third: the challenge message was a hash query.\<close>

definition fail :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins \<Rightarrow> bool" where
  "fail pk sk x v = (fst x = dg pk \<and> dec pk sk (ct pk (snd x) v) \<noteq> snd x)"

definition failed :: "'pk \<Rightarrow> 'sk \<Rightarrow> bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> bool" where
  "failed pk sk s = (\<exists>xv\<in>set (snd s). fail pk sk (fst xv) (snd xv))"

definition asked :: "'pk \<Rightarrow> 'msg \<Rightarrow> bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> bool" where
  "asked pk ms s = (pt pk ms \<in> fst ` set (snd s))"

definition mkp :: "('msg \<times> 'key) pmf" where "mkp = pair_pmf (pmf_of_set UNIV) kgen"
definition cst :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'msg \<Rightarrow> 'c" where "cst G pk ms = ct pk ms (G (pt pk ms))"
definition kch :: "bool \<Rightarrow> ('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'msg \<Rightarrow> 'key \<Rightarrow> 'key" where
  "kch b G pk ms k1 = (if b then fst (G (pt pk ms)) else k1)"

text \<open>Game 0 is the real game for one key pair, game 1 rejects ciphertexts of messages that
  were not asked, game 3 is the simulation.\<close>

definition game0 where
  "game0 b A pk sk = bind_spmf (spmf_of_pmf mkp) (\<lambda>(ms, k1). bind_spmf (rand_fun zp Map.empty) (\<lambda>G.
     map_spmf fst (exec_gpv (dfun (ef (dreal G pk sk) G (cst G pk ms) (kch b G pk ms k1))) A (False, []))))"

definition game1 where
  "game1 b A pk sk = bind_spmf (spmf_of_pmf mkp) (\<lambda>(ms, k1). bind_spmf (rand_fun zp Map.empty) (\<lambda>G.
     map_spmf fst (exec_gpv (dfun (ef (drej G pk sk) G (cst G pk ms) (kch b G pk ms k1))) A (False, []))))"

definition bad1g where
  "bad1g b A pk sk = bind_spmf (spmf_of_pmf mkp) (\<lambda>(ms, k1). bind_spmf (rand_fun zp Map.empty) (\<lambda>G.
     map_spmf (\<lambda>ys. snd (snd (snd ys)) \<noteq> None)
       (exec_gpv (dfun (insf (bc1 G pk sk (cst G pk ms)) (ef (drej G pk sk) G (cst G pk ms) (kch b G pk ms k1)))) A ((False, []), 0, None))))"

definition game3 where
  "game3 A pk = bind_spmf (spmf_of_set UNIV) (\<lambda>ms. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_pmf kgen) (\<lambda>k.
     map_spmf fst (simrun pk (enc pk ms r) k A))))"

definition askg where
  "askg A pk = bind_spmf (spmf_of_set UNIV) (\<lambda>ms. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_pmf kgen) (\<lambda>k.
     map_spmf (\<lambda>ys. asked pk ms (snd ys)) (simrun pk (enc pk ms r) k A))))"

definition failg where
  "failg A pk sk = bind_spmf (spmf_of_set UNIV) (\<lambda>ms. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_pmf kgen) (\<lambda>k.
     map_spmf (\<lambda>ys. failed pk sk (snd ys)) (simrun pk (enc pk ms r) k A))))"

subsection \<open>The real game is game 0\<close>

text \<open>The real oracle for a fixed function G, as a construction that asks for the challenge
  message and the alternative key when the challenge is issued.\<close>

definition cons0 :: "bool \<Rightarrow> ('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> 'c option \<Rightarrow> ('c, 'dg, 'msg) fo_query
    \<Rightarrow> (('c, 'key, 'coins) fo_answer \<times> 'c option, unit, 'msg \<times> 'key) gpv" where
  "cons0 b G pk sk cs q = (case q of
       Inr x \<Rightarrow> Done (Inr (G x), cs)
     | Inl (CDecaps c) \<Rightarrow> Done (Inl (RDec (if cs = Some c then None else decaps G pk sk c)), cs)
     | Inl CChallenge \<Rightarrow> (case cs of Some _ \<Rightarrow> Done (Inl (RDec None), cs)
          | None \<Rightarrow> Pause () (\<lambda>mk. Done (Inl (RChal (cst G pk (fst mk)) (kch b G pk (fst mk) (snd mk))), Some (cst G pk (fst mk))))))"

lemma eager_cons0:
  "eager_of (cons0 b G pk sk) (\<lambda>_. (ms, k1)) cs q = return_spmf (case q of
       Inr x \<Rightarrow> (Inr (G x), cs)
     | Inl (CDecaps c) \<Rightarrow> (Inl (RDec (if cs = Some c then None else decaps G pk sk c)), cs)
     | Inl CChallenge \<Rightarrow> (case cs of Some _ \<Rightarrow> (Inl (RDec None), cs)
          | None \<Rightarrow> (Inl (RChal (cst G pk ms) (kch b G pk ms k1)), Some (cst G pk ms))))"
  by (simp add: eager_of_def cons0_def hO_def split: sum.split cca_call.split option.split)

lemma rel_fst_eq:
  assumes "rel_spmf (\<lambda>x y. fst x = fst y) p q"
  shows "map_spmf fst p = map_spmf fst q"
  using assms by (rule rel_spmf_fst_eqD)

lemma real_presampled:
  "map_spmf fst (exec_gpv (plus_oracle (kem.cca_oracle (encaps G) (decaps G) (spmf_of_pmf kgen) b pk sk) (hO G)) A None)
   = bind_spmf (spmf_of_pmf mkp) (\<lambda>(ms, k1).
       map_spmf fst (exec_gpv (dfun (ef (dreal G pk sk) G (cst G pk ms) (kch b G pk ms k1))) A (False, [])))"
proof -
  let ?orig = "plus_oracle (kem.cca_oracle (encaps G) (decaps G) (spmf_of_pmf kgen) b pk sk) (hO G)"
  let ?C = "cons0 b G pk sk"
  let ?chal = "\<lambda>m k1. (Inl (RChal (cst G pk m) (kch b G pk m k1)) :: ('c, 'key, 'coins) fo_answer, Some (cst G pk m))"
  have lazy: "rel_spmf (\<lambda>(a, cs1) (a', st). a = a' \<and> (case st of (cs', T) \<Rightarrow> cs' = cs1 \<and> (cs1 = None \<longrightarrow> T () = None)))
      (exec_gpv ?orig A None) (exec_gpv (lazy_of mkp ?C) A (None, Map.empty))"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>cs1 st. case st of (cs', T) \<Rightarrow> cs' = cs1 \<and> (cs1 = None \<longrightarrow> T () = None)"])
    show "case (None, Map.empty) of (cs', T) \<Rightarrow> cs' = None \<and> (None = None \<longrightarrow> T () = None)" by simp
  next
    fix cs1 :: "'c option" and st :: "'c option \<times> (unit \<rightharpoonup> 'msg \<times> 'key)" and q :: "('c, 'dg, 'msg) fo_query"
    assume "case st of (cs', T) \<Rightarrow> cs' = cs1 \<and> (cs1 = None \<longrightarrow> T () = None)"
    then obtain T where st: "st = (cs1, T)" and T: "cs1 = None \<Longrightarrow> T () = None" by (cases st) auto
    let ?R = "\<lambda>(a, cs1) (a', st). a = a' \<and> (case st of (cs', T) \<Rightarrow> cs' = cs1 \<and> (cs1 = None \<longrightarrow> T () = None))"
    show "rel_spmf ?R (?orig cs1 q) (lazy_of mkp ?C st q)"
    proof (cases "q = Inl CChallenge \<and> cs1 = None")
      case True
      then have q: "q = Inl CChallenge" and c: "cs1 = None" by simp_all
      have l: "?orig None (Inl CChallenge)
          = bind_spmf (spmf_of_set UNIV) (\<lambda>m. bind_spmf (spmf_of_pmf kgen) (\<lambda>k1. return_spmf (?chal m k1)))"
        by (simp add: kem.cca_oracle_def encaps_def cst_def kch_def ct_def pt_def bind_map_spmf map_bind_spmf o_def
            map_spmf_conv_bind_spmf bind_spmf_assoc cong del: if_weak_cong)
      have r: "lazy_of mkp ?C (None, T) (Inl CChallenge)
          = bind_spmf (spmf_of_set UNIV) (\<lambda>m. bind_spmf (spmf_of_pmf kgen) (\<lambda>k1.
              return_spmf (fst (?chal m k1), snd (?chal m k1), T(() \<mapsto> (m, k1)))))"
        using T[OF c]
        by (simp add: lazy_of_def cons0_def ro_def mkp_def map_spmf_conv_bind_spmf bind_spmf_assoc bind_pair_pmf)
      show ?thesis unfolding st q c l r by (intro rel_spmf_bind_reflI) simp
    next
      case False
      show ?thesis
      proof (cases q)
        case (Inr x)
        then show ?thesis using T by (auto simp add: st lazy_of_def cons0_def hO_def)
      next
        case (Inl cq)
        then show ?thesis using T False
          by (cases cq) (auto simp add: st kem.cca_oracle_def lazy_of_def cons0_def split: option.split)
      qed
    qed
  qed
  have 1: "map_spmf fst (exec_gpv ?orig A None) = map_spmf fst (exec_gpv (lazy_of mkp ?C) A (None, Map.empty))"
    by (rule rel_fst_eq) (rule rel_spmf_mono[OF lazy], auto)
  have 2: "map_spmf fst (exec_gpv (lazy_of mkp ?C) A (None, Map.empty))
      = bind_spmf (spmf_of_pmf mkp) (\<lambda>v. map_spmf fst (exec_gpv (eager_of ?C (\<lambda>_. v)) A None))"
    unfolding map_bind_spmf[unfolded o_def, symmetric] presample
    by (simp add: spmf.map_comp o_def split_def)
  have 3: "map_spmf fst (exec_gpv (eager_of ?C (\<lambda>_. (ms, k1))) A None)
      = map_spmf fst (exec_gpv (dfun (ef (dreal G pk sk) G (cst G pk ms) (kch b G pk ms k1))) A (False, []))" for ms k1
  proof (rule rel_fst_eq, rule rel_spmf_mono)
    show "rel_spmf (\<lambda>(a, cs) (a', s). a = a' \<and> cs = (if fst s then Some (cst G pk ms) else None))
        (exec_gpv (eager_of ?C (\<lambda>_. (ms, k1))) A None)
        (exec_gpv (dfun (ef (dreal G pk sk) G (cst G pk ms) (kch b G pk ms k1))) A (False, []))"
      by (rule exec_gpv_oracle_bisim'[where X="\<lambda>cs s. cs = (if fst s then Some (cst G pk ms) else None)"])
         (auto simp add: eager_cons0 dfun_def ef_def dreal_def split: sum.split cca_call.split)
  qed auto
  show ?thesis unfolding 1 2 by (simp add: split_def 3[symmetric])
qed

lemma rom_cca_game0: "rom_cca b \<A> = bind_spmf keygen (\<lambda>(pk, sk). game0 b (\<A> pk) pk sk)"
  unfolding rom_cca_def kem.cca_game_def exec_with_h game0_def
  by (monad_simp add: split_def map_spmf_conv_bind_spmf[symmetric] real_presampled)

subsection \<open>Game 0 to game 1: reject what was not asked\<close>

lemma ef_typed: "isl (fst (ef D G c k s q)) = isl q"
  by (cases s) (simp add: ef_def split: sum.split cca_call.split)

lemma insf_typed: "isl (fst (insf bc (ef D G c k) t q)) = isl q"
  by (cases t) (simp add: insf_def ef_typed)

lemma hop01:
  assumes ll: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) A"
  shows "\<bar>spmf (game0 b A pk sk) True - spmf (game1 b A pk sk) True\<bar> \<le> spmf (bad1g b A pk sk) True"
  unfolding game0_def game1_def bad1g_def split_def
proof (intro abs_bind_le)
  fix mk G
  let ?c = "cst G pk (fst mk)" and ?k = "kch b G pk (fst mk) (snd mk)"
  let ?f0 = "insf (bc1 G pk sk ?c) (ef (dreal G pk sk) G ?c ?k)"
  let ?f1 = "insf (bc1 G pk sk ?c) (ef (drej G pk sk) G ?c ?k)"
  let ?bad = "\<lambda>t :: (bool \<times> ('dg, 'msg, 'key, 'coins) hlist) \<times> nat \<times> nat option. snd (snd t) \<noteq> None"
  have agree: "ef (dreal G pk sk) G ?c ?k s q = ef (drej G pk sk) G ?c ?k s q"
    if "\<And>c. q = Inl (CDecaps c) \<Longrightarrow> \<not> bc1 G pk sk ?c s c" for s q
    using that
    by (cases s) (auto simp add: ef_def dreal_def drej_def decaps_def bc1_def ct_def pt_def Let_def split: sum.split cca_call.split)
  have "\<bar>spmf (map_spmf fst (exec_gpv (dfun ?f0) A ((False, []), 0, None))) True
        - spmf (map_spmf fst (exec_gpv (dfun ?f1) A ((False, []), 0, None))) True\<bar>
      \<le> spmf (map_spmf (\<lambda>ys. ?bad (snd ys)) (exec_gpv (dfun ?f1) A ((False, []), 0, None))) True"
  proof (rule det_until_bad[where I="\<lambda>_. True" and bad="?bad", OF _ _ _ ll])
    fix t :: "(bool \<times> ('dg, 'msg, 'key, 'coins) hlist) \<times> nat \<times> nat option" and q :: "('c, 'dg, 'msg) fo_query"
    obtain s n fb where t: "t = (s, n, fb)" by (cases t)
    show "(?f0 t q = ?f1 t q \<and> True) \<or> (?bad (snd (?f0 t q)) \<and> ?bad (snd (?f1 t q)))" if "\<not> ?bad t"
    proof (cases "\<exists>c. q = Inl (CDecaps c) \<and> bc1 G pk sk ?c s c")
      case True
      then show ?thesis using that by (auto simp add: t insf_def)
    next
      case False
      then have "ef (dreal G pk sk) G ?c ?k s q = ef (drej G pk sk) G ?c ?k s q" by (intro agree) auto
      then show ?thesis by (simp add: t insf_def)
    qed
    show "?bad (snd (?f0 t q)) \<and> ?bad (snd (?f1 t q))" if "?bad t"
      using that by (auto simp add: t insf_def split: sum.split cca_call.split)
    show "isl (fst (?f0 t q)) = isl q \<and> isl (fst (?f1 t q)) = isl q" by (simp add: insf_typed)
  qed simp_all
  moreover have "map_spmf fst (exec_gpv (dfun (insf bc f)) A (s, aux)) = map_spmf fst (exec_gpv (dfun f) A s)"
    for bc and f :: "bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> ('c, 'dg, 'msg) fo_query \<Rightarrow> ('c, 'key, 'coins) fo_answer \<times> bool \<times> ('dg, 'msg, 'key, 'coins) hlist"
      and s aux
    unfolding exec_insf[symmetric, of f A s bc aux] by (simp add: spmf.map_comp o_def)
  ultimately show "\<bar>spmf (map_spmf fst (exec_gpv (dfun (ef (dreal G pk sk) G ?c ?k)) A (False, []))) True
        - spmf (map_spmf fst (exec_gpv (dfun (ef (drej G pk sk) G ?c ?k)) A (False, []))) True\<bar>
      \<le> spmf (map_spmf (\<lambda>ys. snd (snd (snd ys)) \<noteq> None) (exec_gpv (dfun ?f1) A ((False, []), 0, None))) True"
    by simp
qed

subsection \<open>Game 1 to game 3: the simulation\<close>

text \<open>The simulation as a construction over the hash oracle: it only records the adversary's
  own queries.\<close>

definition cons3 :: "'pk \<Rightarrow> 'c \<Rightarrow> 'key \<Rightarrow> bool \<times> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> ('c, 'dg, 'msg) fo_query
    \<Rightarrow> (('c, 'key, 'coins) fo_answer \<times> bool \<times> ('dg, 'msg, 'key, 'coins) hlist, 'dg \<times> 'msg, 'key \<times> 'coins) gpv" where
  "cons3 pk c k = (\<lambda>(iss, L) q. case q of
       Inr x \<Rightarrow> Pause x (\<lambda>v. Done (Inr v, (iss, (x, v) # L)))
     | Inl (CDecaps c') \<Rightarrow> Done (Inl (RDec (if iss \<and> c' = c then None else dsim pk L c')), (iss, L))
     | Inl CChallenge \<Rightarrow> Done (if iss then (Inl (RDec None), (iss, L)) else (Inl (RChal c k), (True, L))))"

lemma eager_cons3: "eager_of (cons3 pk c k) G = dfun (ef (dsim pk) G c k)"
  by (rule ext, rule ext)
     (auto simp add: eager_of_def cons3_def dfun_def ef_def hO_def split: sum.split cca_call.split)

lemma low_cons3: "low zp (\<lambda>t. map_of (snd t)) (cons3 pk c k) = sim pk c k"
  by (rule ext, rule ext)
     (auto simp add: low_def cons3_def sim_def ro_def map_spmf_conv_bind_spmf bind_spmf_assoc
        split: sum.split cca_call.split option.split)

lemma cons3_table:
  assumes "((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp)) (cons3 pk c k t q) (map_of (snd t)))"
  shows "T' = map_of (snd t')"
  using assms
  by (cases t)
     (auto simp add: cons3_def ro_def map_upd_triv split: sum.split_asm cca_call.split_asm option.split_asm if_split_asm)

lemma sim_is_lazy:
  "bind_spmf (rand_fun zp Map.empty) (\<lambda>G. exec_gpv (dfun (ef (dsim pk) G c k)) A (False, [])) = simrun pk c k A"
  using construction_low[where zp=zp and tab="\<lambda>t. map_of (snd t)" and C="cons3 pk c k" and t="(False, [])" and \<A>=A, OF cons3_table]
  by (simp add: eager_cons3 low_cons3 simrun_def)

text \<open>If no recorded hash query is a decryption failure, searching the record decapsulates
  as the secret key does on the recorded messages.\<close>

lemma drej_dsim:
  assumes vals: "\<forall>xv\<in>set L. snd xv = G (fst xv)"
    and nofail: "\<forall>xv\<in>set L. \<not> fail pk sk (fst xv) (snd xv)"
  shows "drej G pk sk L c = dsim pk L c"
proof (cases "find (\<lambda>xv. fst (fst xv) = dg pk \<and> ct pk (snd (fst xv)) (snd xv) = c) L")
  case None
  then have "\<not> (\<exists>x. x \<in> set L \<and> (fst (fst x) = dg pk \<and> ct pk (snd (fst x)) (snd x) = c))"
    by (simp add: find_None_iff)
  then have no: "\<not> (fst (fst xv) = dg pk \<and> ct pk (snd (fst xv)) (snd xv) = c)" if "xv \<in> set L" for xv
    using that by blast
  have "\<not> (pt pk (dec pk sk c) \<in> fst ` set L \<and> ct pk (dec pk sk c) (G (pt pk (dec pk sk c))) = c)"
  proof
    assume a: "pt pk (dec pk sk c) \<in> fst ` set L \<and> ct pk (dec pk sk c) (G (pt pk (dec pk sk c))) = c"
    then obtain xv where xv: "xv \<in> set L" "fst xv = pt pk (dec pk sk c)" by auto
    with vals have "snd xv = G (pt pk (dec pk sk c))" by auto
    with a xv no[OF xv(1)] show False by (simp add: pt_def)
  qed
  then show ?thesis using None by (simp add: drej_def dsim_def)
next
  case (Some xv)
  then have xv: "xv \<in> set L" "fst (fst xv) = dg pk" "ct pk (snd (fst xv)) (snd xv) = c"
    by (auto simp add: find_Some_iff)
  from nofail xv have d: "dec pk sk c = snd (fst xv)" by (auto simp add: fail_def)
  have p: "pt pk (snd (fst xv)) = fst xv" using xv(2) by (simp add: pt_def prod_eq_iff)
  have v: "G (fst xv) = snd xv" using vals xv(1) by auto
  have "fst xv \<in> fst ` set L" using xv(1) by (rule imageI)
  then show ?thesis using Some xv(3) by (simp add: drej_def dsim_def d p v)
qed

lemma key_swap:
  "bind_spmf (spmf_of_pmf mkp) (\<lambda>mk. bind_spmf (spmf_of_pmf zp) (\<lambda>vs. F (fst mk) (ct pk (fst mk) vs) (if b then fst vs else snd mk)))
   = bind_spmf (spmf_of_set UNIV) (\<lambda>ms. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_pmf kgen) (\<lambda>k. F ms (enc pk ms r) k)))"
  by (cases b) (monad_simp add: mkp_def bind_pair_pmf ct_def)+

lemma hop13:
  assumes ll: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) A"
  shows "\<bar>spmf (game1 b A pk sk) True - spmf (game3 A pk) True\<bar> \<le> spmf (askg A pk) True + spmf (failg A pk sk) True"
proof -
  define kk where "kk mk vs = (if b then fst vs else snd mk)" for mk :: "'msg \<times> 'key" and vs :: "'key \<times> 'coins"
  define bad where "bad ms s = (asked pk ms s \<or> failed pk sk s)" for ms and s :: "bool \<times> ('dg, 'msg, 'key, 'coins) hlist"
  define E1 where "E1 mk vs G' = map_spmf fst (exec_gpv (dfun (ef (drej (G'(pt pk (fst mk) := vs)) pk sk) (G'(pt pk (fst mk) := vs))
      (ct pk (fst mk) vs) (kk mk vs))) A (False, []))" for mk vs G'
  define E3 where "E3 mk vs G' = map_spmf fst (exec_gpv (dfun (ef (dsim pk) G' (ct pk (fst mk) vs) (kk mk vs))) A (False, []))" for mk vs G'
  define B3 where "B3 mk vs G' = map_spmf (\<lambda>ys. bad (fst mk) (snd ys)) (exec_gpv (dfun (ef (dsim pk) G' (ct pk (fst mk) vs) (kk mk vs))) A (False, []))" for mk vs G'
  have step: "\<bar>spmf (E1 mk vs G') True - spmf (E3 mk vs G') True\<bar> \<le> spmf (B3 mk vs G') True" for mk vs G'
    unfolding E1_def E3_def B3_def
  proof (rule det_until_bad[where I="\<lambda>s. \<forall>xv\<in>set (snd s). snd xv = G' (fst xv)" and bad="bad (fst mk)", OF _ _ _ ll])
    fix s :: "bool \<times> ('dg, 'msg, 'key, 'coins) hlist" and q :: "('c, 'dg, 'msg) fo_query"
    let ?ms = "fst mk"
    let ?G = "G'(pt pk ?ms := vs)"
    let ?f1 = "ef (drej ?G pk sk) ?G (ct pk ?ms vs) (kk mk vs)" and ?f2 = "ef (dsim pk) G' (ct pk ?ms vs) (kk mk vs)"
    obtain iss L where s: "s = (iss, L)" by (cases s)
    show "(?f1 s q = ?f2 s q \<and> (\<forall>xv\<in>set (snd (snd (?f2 s q))). snd xv = G' (fst xv))) \<or> (bad ?ms (snd (?f1 s q)) \<and> bad ?ms (snd (?f2 s q)))"
      if inv: "\<forall>xv\<in>set (snd s). snd xv = G' (fst xv)" and nb: "\<not> bad ?ms s"
    proof (cases q)
      case (Inr x)
      show ?thesis
      proof (cases "x = pt pk ?ms")
        case True then show ?thesis by (simp add: s Inr ef_def bad_def asked_def)
      next
        case False then show ?thesis using inv by (simp add: s Inr ef_def)
      qed
    next
      case (Inl cq)
      have nx: "pt pk ?ms \<notin> fst ` set L" and nf: "\<forall>xv\<in>set L. \<not> fail pk sk (fst xv) (snd xv)"
        using nb by (auto simp add: bad_def asked_def failed_def s)
      have vals: "\<forall>xv\<in>set L. snd xv = ?G (fst xv)"
      proof
        fix xv assume m: "xv \<in> set L"
        then have "fst xv \<noteq> pt pk ?ms" using nx by force
        then show "snd xv = ?G (fst xv)" using inv m by (simp add: s)
      qed
      have "drej ?G pk sk L c = dsim pk L c" for c by (rule drej_dsim[OF vals nf])
      then show ?thesis using inv by (cases cq) (simp_all add: s Inl ef_def)
    qed
    show "bad ?ms (snd (?f1 s q)) \<and> bad ?ms (snd (?f2 s q))" if "bad ?ms s"
      using that by (auto simp add: s ef_def bad_def asked_def failed_def split: sum.split cca_call.split)
    show "isl (fst (?f1 s q)) = isl q \<and> isl (fst (?f2 s q)) = isl q" by (simp add: ef_typed)
  qed (simp_all add: bad_def asked_def failed_def)
  have g1: "game1 b A pk sk = bind_spmf (spmf_of_pmf mkp) (\<lambda>mk. bind_spmf (spmf_of_pmf zp) (\<lambda>vs. bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. E1 mk vs G')))"
  proof -
    have "bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf fst (exec_gpv (dfun (ef (drej G pk sk) G (cst G pk (fst mk)) (kch b G pk (fst mk) (snd mk)))) A (False, [])))
        = bind_spmf (spmf_of_pmf zp) (\<lambda>vs. bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. E1 mk vs G'))" for mk
      by (subst rand_fun_point[where x="pt pk (fst mk)"])
         (simp add: E1_def[abs_def] cst_def kch_def kk_def cong del: if_weak_cong)
    then show ?thesis by (simp add: game1_def split_def)
  qed
  have e3: "bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. E3 mk vs G') = map_spmf fst (simrun pk (ct pk (fst mk) vs) (kk mk vs) A)" for mk vs
    unfolding E3_def sim_is_lazy[symmetric] by (simp add: map_bind_spmf o_def)
  have b3: "bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. B3 mk vs G') = map_spmf (\<lambda>ys. bad (fst mk) (snd ys)) (simrun pk (ct pk (fst mk) vs) (kk mk vs) A)" for mk vs
    unfolding B3_def sim_is_lazy[symmetric] by (simp add: map_bind_spmf o_def)
  have "\<bar>spmf (game1 b A pk sk) True
        - spmf (bind_spmf (spmf_of_pmf mkp) (\<lambda>mk. bind_spmf (spmf_of_pmf zp) (\<lambda>vs. bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. E3 mk vs G')))) True\<bar>
      \<le> spmf (bind_spmf (spmf_of_pmf mkp) (\<lambda>mk. bind_spmf (spmf_of_pmf zp) (\<lambda>vs. bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. B3 mk vs G')))) True"
    unfolding g1 by (intro abs_bind_le step)
  also have "bind_spmf (spmf_of_pmf mkp) (\<lambda>mk. bind_spmf (spmf_of_pmf zp) (\<lambda>vs. bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. E3 mk vs G'))) = game3 A pk"
    unfolding e3 kk_def game3_def by (rule key_swap[where F="\<lambda>ms c k. map_spmf fst (simrun pk c k A)"])
  also have "bind_spmf (spmf_of_pmf mkp) (\<lambda>mk. bind_spmf (spmf_of_pmf zp) (\<lambda>vs. bind_spmf (rand_fun zp Map.empty) (\<lambda>G'. B3 mk vs G')))
      = bind_spmf (spmf_of_set UNIV) (\<lambda>ms. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_pmf kgen) (\<lambda>k.
          map_spmf (\<lambda>ys. bad ms (snd ys)) (simrun pk (enc pk ms r) k A))))"
    unfolding b3 kk_def by (rule key_swap[where F="\<lambda>ms c k. map_spmf (\<lambda>ys. bad ms (snd ys)) (simrun pk c k A)"])
  also have "spmf \<dots> True \<le> spmf (askg A pk) True + spmf (failg A pk sk) True"
    unfolding askg_def failg_def bad_def by (intro spmf_bind_le_add spmf_map_pred_or)
  finally show ?thesis .
qed

subsection \<open>The challenge message in the simulation, and IND-CPA\<close>

lemma sim_count:
  assumes bound: "interaction_bounded_by' is_hash A n"
    and mem: "(a, s') \<in> set_spmf (simrun pk c k A)"
  shows "length (snd s') \<le> n"
  by (rule exec_gpv_count_le0[where cnt="\<lambda>s. length (snd s)", OF bound mem[unfolded simrun_def]])
     (oracle_cases defs: sim_def is_hash_def)+

lemma cpa_true_askg: "cpa True (fo_reduction \<A>) = bind_spmf keygen (\<lambda>(pk, sk). askg (\<A> pk) pk)"
  by (monad_simp add: cpa_def fo_reduction_def askg_def asked_def split_def)

lemma indep_last:
  "bind_spmf p (\<lambda>m. bind_spmf q (\<lambda>k. map_spmf (\<lambda>ys. P m ys) (R k)))
   = bind_spmf q (\<lambda>k. bind_spmf (R k) (\<lambda>ys. map_spmf (\<lambda>m. P m ys) p))"
  by (monad_simp add: map_spmf_conv_bind_spmf)

text \<open>A message that is independent of the run is among at most q hash queries with
  probability at most q over the number of messages.\<close>

lemma cpa_false_le:
  assumes qG: "\<And>pk. interaction_bounded_by' is_hash (\<A> pk) qG"
  shows "spmf (cpa False (fo_reduction \<A>)) True \<le> qG / CARD('msg)"
proof -
  have guess: "spmf (map_spmf (\<lambda>m. asked pk m s) (spmf_of_set (UNIV :: 'msg set))) True \<le> qG / CARD('msg)"
    if "length (snd s) \<le> qG" for pk and s :: "bool \<times> ('dg, 'msg, 'key, 'coins) hlist"
  proof -
    have "{m. asked pk m s} \<subseteq> snd ` fst ` set (snd s)" by (force simp add: asked_def pt_def)
    then have "card {m. asked pk m s} \<le> card (snd ` fst ` set (snd s))" by (rule card_mono[rotated]) simp
    also have "\<dots> \<le> length (snd s)" by (intro order_trans[OF card_image_le] card_length) simp_all
    finally have "card {m. asked pk m s} \<le> qG" using that by simp
    then show ?thesis by (simp add: spmf_map_pred measure_spmf_of_set divide_right_mono)
  qed
  have "cpa False (fo_reduction \<A>) = bind_spmf keygen (\<lambda>ks. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_set UNIV) (\<lambda>m0.
      bind_spmf (spmf_of_set UNIV) (\<lambda>m1. bind_spmf (spmf_of_pmf kgen)
        (\<lambda>k. map_spmf (\<lambda>ys. asked (fst ks) m1 (snd ys)) (simrun (fst ks) (enc (fst ks) m0 r) k (\<A> (fst ks))))))))"
    by (simp add: cpa_def fo_reduction_def asked_def split_def)
  also have "\<dots> = bind_spmf keygen (\<lambda>ks. bind_spmf (spmf_of_pmf cgen) (\<lambda>r. bind_spmf (spmf_of_set UNIV) (\<lambda>m0.
      bind_spmf (spmf_of_pmf kgen) (\<lambda>k. bind_spmf (simrun (fst ks) (enc (fst ks) m0 r) k (\<A> (fst ks)))
        (\<lambda>ys. map_spmf (\<lambda>m1. asked (fst ks) m1 (snd ys)) (spmf_of_set UNIV))))))"
    by (simp only: indep_last)
  also have "spmf \<dots> True \<le> qG / CARD('msg)"
    by (intro spmf_bind_le_const guess) (auto dest: sim_count[OF qG])
  finally show ?thesis .
qed

end

section \<open>Correctness, spread, and the theorem\<close>

text \<open>
  What the proof needs of the encryption scheme.

  \<open>correct\<close>, \<open>key_good\<close>: correctness in the per-message form. \<open>good pk sk\<close> is a set of key
  pairs (for the slot encryption: the key is within the norm bound); under a good key every
  message is decrypted from its encryption except with probability \<delta> over the coins, and a key
  pair is good except with probability \<epsilon>k. HHK17 Section 2.1 defines \<delta>-correctness as
  E[max_m Pr[Dec(sk, Enc(pk, m)) \<noteq> m]] \<le> \<delta> over the key pairs; the two assumptions here give
  that with \<delta> + \<epsilon>k, and are the form in which \<open>slot_pke.decryption_failure\<close> is stated. The
  proof uses them through a union bound over the hash queries.

  \<open>spread\<close>: no ciphertext is hit by the encryption of a message with probability more than \<gamma>
  over the coins. HHK17 Section 2.1, \<gamma>-spread, with \<gamma> there the min-entropy in bits: the \<gamma>
  here is 2 to the minus that.
\<close>

locale fo_correct = fo_scheme keygen enc dec dg kgen cgen
  for keygen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'msg::finite \<Rightarrow> 'coins \<Rightarrow> 'c"
    and dec :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'msg"
    and dg :: "'pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and cgen :: "'coins pmf" +
  fixes good :: "'pk \<Rightarrow> 'sk \<Rightarrow> bool"
    and \<delta> \<gamma> \<epsilon>k :: real
  assumes correct: "good pk sk \<Longrightarrow> measure_pmf.prob cgen {r. dec pk sk (enc pk m r) \<noteq> m} \<le> \<delta>"
    and \<delta>_nonneg: "0 \<le> \<delta>"
    and spread: "measure_pmf.prob cgen {r. enc pk m r = c} \<le> \<gamma>"
    and key_good: "measure (measure_spmf keygen) {ks. \<not> good (fst ks) (snd ks)} \<le> \<epsilon>k"
begin

lemma \<gamma>_nonneg: "0 \<le> \<gamma>"
  by (rule order_trans[OF measure_nonneg spread])

lemma \<epsilon>k_nonneg: "0 \<le> \<epsilon>k"
  by (rule order_trans[OF measure_nonneg key_good])

lemma hit_le: "spmf (map_spmf (\<lambda>v. ct pk m v = c) (spmf_of_pmf zp)) True \<le> min \<gamma> 1"
proof -
  have "measure_pmf.prob zp {v. ct pk m v = c} = measure_pmf.prob cgen {r. enc pk m r = c}"
    unfolding ct_def by (rule prob_pair_snd[where Q="\<lambda>r. enc pk m r = c"])
  then show ?thesis unfolding spmf_pred_of_pmf using spread[of pk m c] by simp
qed

lemma fail_le:
  assumes "good pk sk"
  shows "spmf (map_spmf (\<lambda>v. fail pk sk x v) (spmf_of_pmf zp)) True \<le> \<delta>"
proof -
  have "spmf (map_spmf (\<lambda>v. fail pk sk x v) (spmf_of_pmf zp)) True
      \<le> spmf (map_spmf (\<lambda>v. dec pk sk (enc pk (snd x) (snd v)) \<noteq> snd x) (spmf_of_pmf zp)) True"
    by (rule spmf_map_pred_mono) (simp add: fail_def ct_def)
  also have "\<dots> \<le> \<delta>"
    unfolding spmf_pred_of_pmf prob_pair_snd[where Q="\<lambda>r. dec pk sk (enc pk (snd x) r) \<noteq> snd x"] by (rule correct[OF assms])
  finally show ?thesis .
qed

subsection \<open>A decryption failure among the hash queries\<close>

lemma failg_le:
  assumes good: "good pk sk" and bound: "interaction_bounded_by' is_hash A qG"
  shows "spmf (failg A pk sk) True \<le> qG * \<delta>"
proof -
  have run: "spmf (map_spmf (failed pk sk \<circ> snd) (exec_gpv (sim pk c k) A (False, []))) True \<le> \<delta> * qG" for c k
  proof (rule callee_invariant_on.interaction_bounded_by'_exec_gpv_bad_count[where I="\<lambda>_. True" and \<I>=\<I>_full and count="\<lambda>_. 0", OF _ bound])
    show "callee_invariant_on (sim pk c k) (\<lambda>_. True) \<I>_full" by simp
    show "\<not> failed pk sk (False, [])" by (simp add: failed_def)
    show "spmf (map_spmf (failed pk sk \<circ> snd) (sim pk c k s' x)) True \<le> \<delta>" if nf: "\<not> failed pk sk s'" and h: "is_hash x" for s' x
    proof -
      obtain iss L where s': "s' = (iss, L)" by (cases s')
      from h obtain xx where x: "x = Inr xx" by (cases x) (simp_all add: is_hash_def)
      show ?thesis
      proof (cases "map_of L xx")
        case None
        have "map_spmf (failed pk sk \<circ> snd) (sim pk c k s' x) = map_spmf (\<lambda>v. fail pk sk xx v) (spmf_of_pmf zp)"
          using nf by (simp add: s' x sim_def None map_spmf_conv_bind_spmf bind_spmf_assoc failed_def)
        then show ?thesis by (simp add: fail_le[OF good])
      next
        case (Some v)
        then have "(xx, v) \<in> set L" by (rule map_of_SomeD)
        then have "\<not> fail pk sk xx v" using nf by (auto simp add: failed_def s')
        then show ?thesis using nf by (simp add: s' x sim_def Some failed_def \<delta>_nonneg)
      qed
    qed
    show "is_hash x" if "(y, s') \<in> set_spmf (sim pk c k s x)" "\<not> failed pk sk s" "failed pk sk s'" for s x y s'
      using that
      by (cases s; cases x)
         (auto simp add: sim_def failed_def is_hash_def split: cca_call.split_asm if_split_asm)
    show "0 \<le> \<delta>" by (rule \<delta>_nonneg)
  qed simp_all
  show ?thesis
    unfolding failg_def simrun_def
    by (intro spmf_bind_le_const) (use run in \<open>simp_all add: o_def mult.commute \<delta>_nonneg\<close>)
qed

subsection \<open>A ciphertext that was not asked for\<close>

text \<open>
  The bound on the first bad event. For each i, a construction that looks at the hash value of
  the decrypted message at the i-th decapsulation query only (and rejects without looking
  everywhere else): the first bad query is the i-th only if this construction raises its flag.
  It asks the oracle at a fresh point, so it raises the flag with probability at most \<gamma>.
\<close>

definition grd :: "'pk \<Rightarrow> 'msg \<Rightarrow> ('key \<times> 'coins) option \<Rightarrow> 'c \<Rightarrow> bool" where
  "grd pk ms ch c = (\<exists>v. ch = Some v \<and> c = ct pk ms v)"

definition dlst :: "'pk \<Rightarrow> 'sk \<Rightarrow> ('dg, 'msg, 'key, 'coins) hlist \<Rightarrow> 'c \<Rightarrow> 'key option" where
  "dlst pk sk L c = (case map_of L (pt pk (dec pk sk c)) of
       Some v \<Rightarrow> (if ct pk (dec pk sk c) v = c then Some (fst v) else None) | None \<Rightarrow> None)"

lemma dlst_drej:
  assumes "\<forall>xv\<in>set L. snd xv = G (fst xv)"
  shows "dlst pk sk L c = drej G pk sk L c"
proof (cases "map_of L (pt pk (dec pk sk c))")
  case None
  then have "pt pk (dec pk sk c) \<notin> fst ` set L" by (simp add: map_of_eq_None_iff)
  then show ?thesis using None by (simp add: dlst_def drej_def)
next
  case (Some v)
  then have m: "(pt pk (dec pk sk c), v) \<in> set L" by (rule map_of_SomeD)
  then have "v = G (pt pk (dec pk sk c))" using assms by force
  moreover have "pt pk (dec pk sk c) \<in> fst ` set L" using m by force
  ultimately show ?thesis using Some by (simp add: dlst_def drej_def)
qed

definition consB :: "nat \<Rightarrow> bool \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> 'msg \<Rightarrow> 'key \<Rightarrow> ('dg, 'msg, 'key, 'coins) bstate \<Rightarrow> ('c, 'dg, 'msg) fo_query
    \<Rightarrow> (('c, 'key, 'coins) fo_answer \<times> ('dg, 'msg, 'key, 'coins) bstate, 'dg \<times> 'msg, 'key \<times> 'coins) gpv" where
  "consB i b pk sk ms k1 = (\<lambda>(ch, L, n, Hd, flag) q. case q of
       Inr x \<Rightarrow> Pause x (\<lambda>v. Done (Inr v, (ch, (x, v) # L, n, Hd, flag)))
     | Inl CChallenge \<Rightarrow> (case ch of Some _ \<Rightarrow> Done (Inl (RDec None), (ch, L, n, Hd, flag))
          | None \<Rightarrow> Pause (pt pk ms) (\<lambda>v. Done (Inl (RChal (ct pk ms v) (if b then fst v else k1)), (Some v, L, n, Hd, flag))))
     | Inl (CDecaps c) \<Rightarrow>
         (if n = i \<and> \<not> grd pk ms ch c \<and> pt pk (dec pk sk c) \<notin> fst ` set L
          then Pause (pt pk (dec pk sk c)) (\<lambda>v. Done (Inl (RDec None),
                 (ch, L, Suc n, (pt pk (dec pk sk c), v) # Hd, flag \<or> ct pk (dec pk sk c) v = c)))
          else Done (Inl (RDec (if grd pk ms ch c then None else dlst pk sk L c)), (ch, L, Suc n, Hd, flag))))"

definition tabB :: "'pk \<Rightarrow> 'msg \<Rightarrow> ('dg, 'msg, 'key, 'coins) bstate \<Rightarrow> ('dg \<times> 'msg \<rightharpoonup> 'key \<times> 'coins)" where
  "tabB pk ms = (\<lambda>(ch, L, n, Hd, flag). ((case ch of None \<Rightarrow> Map.empty | Some v \<Rightarrow> [pt pk ms \<mapsto> v]) ++ map_of Hd) ++ map_of L)"

lemma tab_hit: "(m1 ++ m2) x = Some v \<Longrightarrow> ([x \<mapsto> v] ++ m1) ++ m2 = m1 ++ m2"
  by (auto simp add: fun_eq_iff map_add_def split: option.split option.split_asm)

lemma tab_miss: "(m1 ++ m2) x = None \<Longrightarrow> ([x \<mapsto> v] ++ m1) ++ m2 = (m1 ++ m2)(x \<mapsto> v)"
  by (auto simp add: fun_eq_iff map_add_def split: option.split option.split_asm)

lemma tab_ins: "(m1 ++ m2) x = None \<or> (m1 ++ m2) x = Some v \<Longrightarrow> ([x \<mapsto> v] ++ m1) ++ m2 = (m1 ++ m2)(x \<mapsto> v)"
  by (auto simp add: fun_eq_iff map_add_def split: option.split option.split_asm)

lemma tab_mid: "m2 x = None \<Longrightarrow> m1(x \<mapsto> v) ++ m2 = (m1 ++ m2)(x \<mapsto> v)"
  by (auto simp add: fun_eq_iff map_add_def split: option.split option.split_asm)

lemma consB_table:
  assumes "((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp)) (consB i b pk sk ms k1 t q) (tabB pk ms t))"
  shows "T' = tabB pk ms t'"
proof -
  obtain ch L n Hd flag where t: "t = (ch, L, n, Hd, flag)" by (cases t)
  show ?thesis
  proof (cases q)
    case (Inr x)
    from assms have "((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp))
        (Pause x (\<lambda>v. Done (Inr v, (ch, (x, v) # L, n, Hd, flag)))) (tabB pk ms t))"
      by (simp add: consB_def t Inr)
    from in_exec_pause[OF this] obtain v where "T' = (tabB pk ms t)(x \<mapsto> v)" "t' = (ch, (x, v) # L, n, Hd, flag)" by auto
    then show ?thesis by (simp add: tabB_def t)
  next
    case (Inl cq)
    show ?thesis
    proof (cases cq)
      case CChallenge
      show ?thesis
      proof (cases ch)
        case (Some v0)
        then show ?thesis using assms by (simp add: consB_def tabB_def t Inl CChallenge)
      next
        case None
        from assms have "((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp))
            (Pause (pt pk ms) (\<lambda>v. Done (Inl (RChal (ct pk ms v) (if b then fst v else k1)), (Some v, L, n, Hd, flag)))) (tabB pk ms t))"
          by (simp add: consB_def t Inl CChallenge None)
        from in_exec_pause[OF this] obtain v where T': "T' = (tabB pk ms t)(pt pk ms \<mapsto> v)"
          and hm: "tabB pk ms t (pt pk ms) = None \<or> tabB pk ms t (pt pk ms) = Some v"
          and t': "t' = (Some v, L, n, Hd, flag)" by auto
        from hm have "(map_of Hd ++ map_of L) (pt pk ms) = None \<or> (map_of Hd ++ map_of L) (pt pk ms) = Some v"
          by (simp add: tabB_def t None)
        then have "([pt pk ms \<mapsto> v] ++ map_of Hd) ++ map_of L = (map_of Hd ++ map_of L)(pt pk ms \<mapsto> v)"
          by (rule tab_ins)
        then show ?thesis unfolding T' t' by (simp add: tabB_def t None)
      qed
    next
      case (CDecaps c)
      show ?thesis
      proof (cases "n = i \<and> \<not> grd pk ms ch c \<and> pt pk (dec pk sk c) \<notin> fst ` set L")
        case False
        from assms have "((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp))
            (Done (Inl (RDec (if grd pk ms ch c then None else dlst pk sk L c)), (ch, L, Suc n, Hd, flag))) (tabB pk ms t))"
          by (simp only: consB_def t Inl CDecaps prod.case sum.case cca_call.case if_not_P[OF False])
        then show ?thesis by (simp add: tabB_def t)
      next
        case True
        then have mL: "map_of L (pt pk (dec pk sk c)) = None" by (simp add: map_of_eq_None_iff)
        from assms have "((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp))
            (Pause (pt pk (dec pk sk c)) (\<lambda>v. Done (Inl (RDec None),
                 (ch, L, Suc n, (pt pk (dec pk sk c), v) # Hd, flag \<or> ct pk (dec pk sk c) v = c)))) (tabB pk ms t))"
          by (simp only: consB_def t Inl CDecaps prod.case sum.case cca_call.case if_P[OF True])
        from in_exec_pause[OF this] obtain v where "T' = (tabB pk ms t)(pt pk (dec pk sk c) \<mapsto> v)"
          "t' = (ch, L, Suc n, (pt pk (dec pk sk c), v) # Hd, flag \<or> ct pk (dec pk sk c) v = c)" by auto
        then show ?thesis by (simp add: tabB_def t tab_mid mL)
      qed
    qed
  qed
qed

definition WB :: "nat \<Rightarrow> ('dg, 'msg, 'key, 'coins) bstate \<Rightarrow> bool spmf" where
  "WB i = (\<lambda>(ch, L, n, Hd, flag). if flag then return_spmf True else if i < n then return_spmf False
      else if Hd = [] then spmf_of_pmf (bernoulli_pmf (min \<gamma> 1)) else return_spmf True)"

lemma WB_val:
  "spmf (WB i (ch, L, n, Hd, flag)) True = (if flag then 1 else if i < n then 0 else if Hd = [] then min \<gamma> 1 else 1)"
  by (simp add: WB_def \<gamma>_nonneg)

lemma if_return_bool: "(if P then return_spmf True else return_spmf False) = return_spmf P"
  by simp

lemma lowB_step:
  "spmf (bind_spmf (low zp (tabB pk ms) (consB i b pk sk ms k1) t q) (\<lambda>ys. WB i (snd ys))) True \<le> spmf (WB i t) True"
proof -
  obtain ch L n Hd flag where t: "t = (ch, L, n, Hd, flag)" by (cases t)
  let ?low = "low zp (tabB pk ms) (consB i b pk sk ms k1) t q"
  show ?thesis
  proof (cases "\<exists>c. q = Inl (CDecaps c) \<and> n = i \<and> \<not> grd pk ms ch c \<and> pt pk (dec pk sk c) \<notin> fst ` set L")
    case False
    have mono: "spmf (WB i (snd ys)) True \<le> spmf (WB i t) True" if "ys \<in> set_spmf ?low" for ys
    proof -
      from that False obtain ch' L' n' where "snd ys = (ch', L', n', Hd, flag)" "n \<le> n'"
        by (cases q; (cases "projl q")?)
           (auto simp add: low_def consB_def t ro_def split: option.split_asm if_split_asm)
      then show ?thesis by (auto simp add: t WB_val \<gamma>_nonneg)
    qed
    show ?thesis by (rule spmf_bind_le_const) (simp_all add: mono)
  next
    case True
    then obtain c where q: "q = Inl (CDecaps c)" and n: "n = i" and g: "\<not> grd pk ms ch c"
      and x: "pt pk (dec pk sk c) \<notin> fst ` set L" by blast
    let ?x = "pt pk (dec pk sk c)"
    let ?Z = "case tabB pk ms t ?x of Some v \<Rightarrow> return_spmf v | None \<Rightarrow> spmf_of_pmf zp"
    have l: "bind_spmf ?low (\<lambda>ys. WB i (snd ys)) = map_spmf (\<lambda>v. flag \<or> ct pk (dec pk sk c) v = c) ?Z"
      using x g
      by (simp add: low_def consB_def t q n ro_def WB_def if_return_bool map_spmf_conv_bind_spmf bind_spmf_assoc
          split: option.split cong del: if_weak_cong)
    show ?thesis
    proof (cases "flag \<or> Hd \<noteq> []")
      case True
      then show ?thesis by (auto simp add: t n WB_val pmf_le_1)
    next
      case False
      then have nf: "\<not> flag" and hd: "Hd = []" by simp_all
      have rhs: "spmf (WB i t) True = min \<gamma> 1" by (simp add: t n WB_val nf hd)
      show ?thesis
      proof (cases "tabB pk ms t ?x")
        case None
        then show ?thesis unfolding l rhs using hit_le[of pk "dec pk sk c" c] by (simp add: nf)
      next
        case (Some v)
        have mL: "map_of L ?x = None" using x by (simp add: map_of_eq_None_iff)
        from Some have "ch = Some v \<and> ?x = pt pk ms"
          by (cases ch) (simp_all add: tabB_def t hd map_add_def mL split: if_split_asm)
        then have chv: "ch = Some v" and x': "?x = pt pk ms" by simp_all
        have dm: "dec pk sk c = ms" using x' by (simp add: pt_def)
        have ne: "ct pk (dec pk sk c) v \<noteq> c" using g chv dm by (auto simp add: grd_def)
        have "map_spmf (\<lambda>v. flag \<or> ct pk (dec pk sk c) v = c) ?Z = return_spmf False" using Some nf ne by simp
        then show ?thesis unfolding l rhs by (simp add: \<gamma>_nonneg)
      qed
    qed
  qed
qed

lemma bad1_index_le:
  "spmf (map_spmf (\<lambda>ys. snd (snd (snd ys)) = Some i)
      (exec_gpv (dfun (insf (bc1 G pk sk (cst G pk ms)) (ef (drej G pk sk) G (cst G pk ms) (kch b G pk ms k1)))) A ((False, []), 0, None))) True
   \<le> spmf (map_spmf (\<lambda>ys. snd (snd (snd (snd (snd ys)))))
      (exec_gpv (eager_of (consB i b pk sk ms k1) G) A (None, [], 0, [], False))) True"
proof -
  let ?X = "\<lambda>(t1 :: (bool \<times> ('dg, 'msg, 'key, 'coins) hlist) \<times> nat \<times> nat option) (t2 :: ('dg, 'msg, 'key, 'coins) bstate).
      fst (snd t2) = snd (fst t1) \<and> fst (snd (snd t2)) = fst (snd t1)
      \<and> fst t2 = (if fst (fst t1) then Some (G (pt pk ms)) else None)
      \<and> (\<forall>xv\<in>set (snd (fst t1)). snd xv = G (fst xv))
      \<and> (snd (snd t1) = Some i \<longrightarrow> snd (snd (snd (snd t2))))"
  let ?p = "exec_gpv (dfun (insf (bc1 G pk sk (cst G pk ms)) (ef (drej G pk sk) G (cst G pk ms) (kch b G pk ms k1)))) A ((False, []), 0, None)"
  let ?q = "exec_gpv (eager_of (consB i b pk sk ms k1) G) A (None, [], 0, [], False)"
  have rel: "rel_spmf (\<lambda>(a, t1) (a', t2). a = a' \<and> ?X t1 t2) ?p ?q"
  proof (rule exec_gpv_oracle_bisim'[where X="?X"])
    show "?X ((False, []), 0, None) (None, [], 0, [], False)" by simp
  next
    fix t1 :: "(bool \<times> ('dg, 'msg, 'key, 'coins) hlist) \<times> nat \<times> nat option" and t2 :: "('dg, 'msg, 'key, 'coins) bstate"
      and q :: "('c, 'dg, 'msg) fo_query"
    assume X: "?X t1 t2"
    obtain iss L n fb where t1: "t1 = ((iss, L), n, fb)" by (cases t1) auto
    obtain ch L' n' Hd flag where t2: "t2 = (ch, L', n', Hd, flag)" by (cases t2)
    from X have L': "L' = L" and n': "n' = n" and ch: "ch = (if iss then Some (G (pt pk ms)) else None)"
      and vals: "\<forall>xv\<in>set L. snd xv = G (fst xv)" and fl: "fb = Some i \<Longrightarrow> flag"
      by (simp_all add: t1 t2)
    have d: "dlst pk sk L c = drej G pk sk L c" for c by (rule dlst_drej[OF vals])
    have gr: "grd pk ms ch c \<longleftrightarrow> iss \<and> c = cst G pk ms" for c by (cases iss) (simp_all add: grd_def ch cst_def)
    let ?R = "\<lambda>(a, t1) (a', t2). a = a' \<and> ?X t1 t2"
    let ?l = "dfun (insf (bc1 G pk sk (cst G pk ms)) (ef (drej G pk sk) G (cst G pk ms) (kch b G pk ms k1))) t1 q"
    let ?r = "eager_of (consB i b pk sk ms k1) G t2 q"
    show "rel_spmf ?R ?l ?r"
    proof (cases q)
      case (Inr x)
      then show ?thesis using vals fl
        by (simp add: t1 t2 L' n' ch dfun_def insf_def ef_def eager_of_def consB_def hO_def)
    next
      case (Inl cq)
      show ?thesis
      proof (cases cq)
        case CChallenge
        then show ?thesis using vals fl
          by (simp add: t1 t2 L' n' ch Inl dfun_def insf_def ef_def eager_of_def consB_def hO_def cst_def kch_def)
      next
        case (CDecaps c)
        show ?thesis
        proof (cases "n = i \<and> \<not> grd pk ms ch c \<and> pt pk (dec pk sk c) \<notin> fst ` set L")
          case True
          then show ?thesis using vals fl gr[of c] ch
            by (auto simp add: t1 t2 L' n' Inl CDecaps dfun_def insf_def ef_def eager_of_def consB_def hO_def bc1_def drej_def)
        next
          case False
          then show ?thesis using vals fl gr[of c] ch
            by (auto simp add: t1 t2 L' n' Inl CDecaps dfun_def insf_def ef_def eager_of_def consB_def hO_def bc1_def d)
        qed
      qed
    qed
  qed
  have "measure (measure_spmf ?p) {ys. snd (snd (snd ys)) = Some i}
      \<le> measure (measure_spmf ?q) {y. \<exists>x\<in>{ys. snd (snd (snd ys)) = Some i}. (case x of (a, t1) \<Rightarrow> \<lambda>(a', t2). a = a' \<and> ?X t1 t2) y}"
    by (rule rel_spmf_measureD[OF rel])
  also have "\<dots> \<le> measure (measure_spmf ?q) {ys. snd (snd (snd (snd (snd ys))))}"
    by (rule measure_spmf.finite_measure_mono) auto
  finally show ?thesis by (simp add: spmf_map_pred)
qed

lemma bad1g_le:
  assumes bound: "interaction_bounded_by' is_dec A qD"
  shows "spmf (bad1g b A pk sk) True \<le> qD * \<gamma>"
  unfolding bad1g_def split_def
proof (rule spmf_bind_le_const)
  fix mk :: "'msg \<times> 'key"
  let ?E = "\<lambda>G. exec_gpv (dfun (insf (bc1 G pk sk (cst G pk (fst mk))) (ef (drej G pk sk) G (cst G pk (fst mk)) (kch b G pk (fst mk) (snd mk))))) A ((False, []), 0, None)"
  define p where "p = bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf (\<lambda>ys. snd (snd (snd ys))) (?E G))"
  have e: "bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf (\<lambda>ys. snd (snd (snd ys)) \<noteq> None) (?E G)) = map_spmf (\<lambda>y. y \<noteq> None) p"
    by (simp add: p_def map_bind_spmf o_def spmf.map_comp)
  have supp: "\<exists>j<qD. y = Some j" if y: "y \<in> set_spmf p" and nn: "y \<noteq> None" for y
  proof -
    from y obtain G ys where ys: "ys \<in> set_spmf (?E G)" "y = snd (snd (snd ys))" by (auto simp add: p_def)
    from nn obtain j where j: "y = Some j" by auto
    from ys j have "(fst ys, fst (snd ys), fst (snd (snd ys)), Some j) \<in> set_spmf (?E G)" by (metis prod.collapse)
    from insf_first_below[OF bound this] show ?thesis using j by blast
  qed
  have "term": "spmf (map_spmf (\<lambda>y. y = Some j) p) True \<le> \<gamma>" for j
  proof -
    let ?t0 = "(None, [], 0, [], False) :: ('dg, 'msg, 'key, 'coins) bstate"
    let ?C = "consB j b pk sk (fst mk) (snd mk)"
    let ?fl = "\<lambda>ys :: _ \<times> ('dg, 'msg, 'key, 'coins) bstate. snd (snd (snd (snd (snd ys))))"
    have lz: "bind_spmf (rand_fun zp Map.empty) (\<lambda>G. exec_gpv (eager_of ?C G) A ?t0) = exec_gpv (low zp (tabB pk (fst mk)) ?C) A ?t0"
      using construction_low[where zp=zp and tab="tabB pk (fst mk)" and C="?C" and t="?t0" and \<A>=A, OF consB_table]
      by (simp add: tabB_def)
    have "spmf (map_spmf (\<lambda>y. y = Some j) p) True
        = spmf (bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf (\<lambda>ys. snd (snd (snd ys)) = Some j) (?E G))) True"
      by (simp add: p_def map_bind_spmf o_def spmf.map_comp)
    also have "\<dots> \<le> spmf (bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf ?fl (exec_gpv (eager_of ?C G) A ?t0))) True"
      by (rule spmf_bind_mono) (rule bad1_index_le)
    also have "bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf ?fl (exec_gpv (eager_of ?C G) A ?t0))
        = map_spmf ?fl (exec_gpv (low zp (tabB pk (fst mk)) ?C) A ?t0)"
      unfolding lz[symmetric] by (simp add: map_bind_spmf o_def)
    also have "spmf \<dots> True \<le> spmf (bind_spmf (exec_gpv (low zp (tabB pk (fst mk)) ?C) A ?t0) (\<lambda>ys. WB j (snd ys))) True"
      unfolding map_spmf_conv_bind_spmf by (rule spmf_bind_mono) (auto simp add: WB_def)
    also have "\<dots> \<le> spmf (WB j ?t0) True" by (rule exec_gpv_potential) (rule lowB_step)
    also have "\<dots> \<le> \<gamma>" by (simp add: WB_val)
    finally show ?thesis .
  qed
  have "spmf (map_spmf (\<lambda>y. y \<noteq> None) p) True \<le> (\<Sum>j<qD. spmf (map_spmf (\<lambda>y. y = Some j) p) True)"
    by (rule spmf_some_union) (use supp in blast)
  also have "\<dots> \<le> (\<Sum>j<qD. \<gamma>)" by (rule sum_mono) (rule "term")
  finally show "spmf (bind_spmf (rand_fun zp Map.empty) (\<lambda>G. map_spmf (\<lambda>ys. snd (snd (snd ys)) \<noteq> None) (?E G))) True \<le> real qD * \<gamma>"
    unfolding e by simp
qed (simp add: \<gamma>_nonneg)

subsection \<open>The theorem\<close>

text \<open>
  IND-CCA of the KEM in the classical random-oracle model. \<open>\<A>\<close> gets the public key, makes at
  most qG hash queries and qD decapsulation queries, and ends with probability 1.

  The terms: twice the IND-CPA advantage of the explicit reduction (it asks whether the
  challenge message was a hash query); 2 qG / |M| for guessing an independent message;
  2 qG \<delta> + 2 \<epsilon>k for a decryption failure among the hash queries under a good key, or a key
  that is not good; 2 qD \<gamma> for a decapsulation query that is a valid ciphertext of a message
  whose coins were never asked for (the term that explicit rejection costs).
\<close>

theorem fo_cca:
  assumes ll: "\<And>pk. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> pk)"
    and qG: "\<And>pk. interaction_bounded_by' is_hash (\<A> pk) qG"
    and qD: "\<And>pk. interaction_bounded_by' is_dec (\<A> pk) qD"
  shows "rom_cca_adv \<A> \<le> 2 * cpa_adv (fo_reduction \<A>) + 2 * qG / CARD('msg) + 2 * qG * \<delta> + 2 * \<epsilon>k + 2 * qD * \<gamma>"
proof -
  have key: "\<bar>spmf (game0 True (\<A> pk) pk sk) True - spmf (game0 False (\<A> pk) pk sk) True\<bar>
      \<le> 2 * spmf (askg (\<A> pk) pk) True + 2 * spmf (failg (\<A> pk) pk sk) True + 2 * qD * \<gamma>" for pk sk
    using hop01[OF ll, of True pk pk sk] hop01[OF ll, of False pk pk sk]
      hop13[OF ll, of True pk pk sk] hop13[OF ll, of False pk pk sk]
      bad1g_le[OF qD, of True pk pk sk] bad1g_le[OF qD, of False pk pk sk]
    by linarith
  have "rom_cca_adv \<A> \<le> 2 * spmf (bind_spmf keygen (\<lambda>ks. askg (\<A> (fst ks)) (fst ks))) True
      + 2 * spmf (bind_spmf keygen (\<lambda>ks. failg (\<A> (fst ks)) (fst ks) (snd ks))) True + 2 * qD * \<gamma>"
    unfolding rom_cca_adv_def rom_cca_game0 split_def
    by (rule abs_bind_le_lin) (rule key, simp add: \<gamma>_nonneg)
  moreover have "spmf (bind_spmf keygen (\<lambda>ks. askg (\<A> (fst ks)) (fst ks))) True \<le> cpa_adv (fo_reduction \<A>) + qG / CARD('msg)"
  proof -
    have e: "bind_spmf keygen (\<lambda>ks. askg (\<A> (fst ks)) (fst ks)) = cpa True (fo_reduction \<A>)"
      by (simp add: cpa_true_askg split_def)
    have f: "spmf (cpa False (fo_reduction \<A>)) True \<le> qG / CARD('msg)" by (rule cpa_false_le) (rule qG)
    show ?thesis unfolding e cpa_adv_def using f by linarith
  qed
  moreover have "spmf (bind_spmf keygen (\<lambda>ks. failg (\<A> (fst ks)) (fst ks) (snd ks))) True \<le> qG * \<delta> + \<epsilon>k"
  proof -
    have pw: "spmf (failg (\<A> (fst ks)) (fst ks) (snd ks)) True
        \<le> spmf (return_spmf (\<not> good (fst ks) (snd ks))) True + 0 * spmf (return_pmf None :: bool spmf) True
          + 0 * spmf (return_pmf None :: bool spmf) True + qG * \<delta>" for ks
    proof (cases "good (fst ks) (snd ks)")
      case True
      then show ?thesis using failg_le[where A="\<A> (fst ks)", OF True qG] by simp
    next
      case False
      have "spmf (failg (\<A> (fst ks)) (fst ks) (snd ks)) True \<le> 1" by (rule pmf_le_1)
      moreover have "0 \<le> real qG * \<delta>" by (simp add: \<delta>_nonneg)
      ultimately show ?thesis using False by simp
    qed
    have "spmf (bind_spmf keygen (\<lambda>ks. failg (\<A> (fst ks)) (fst ks) (snd ks))) True
        \<le> spmf (bind_spmf keygen (\<lambda>ks. return_spmf (\<not> good (fst ks) (snd ks)))) True
          + 0 * spmf (bind_spmf keygen (\<lambda>_. return_pmf None :: bool spmf)) True
          + 0 * spmf (bind_spmf keygen (\<lambda>_. return_pmf None :: bool spmf)) True + qG * \<delta>"
      by (rule spmf_bind_le_lin) (rule pw, simp add: \<delta>_nonneg)
    also have "spmf (bind_spmf keygen (\<lambda>ks. return_spmf (\<not> good (fst ks) (snd ks)))) True \<le> \<epsilon>k"
      unfolding map_spmf_conv_bind_spmf[symmetric] spmf_map_pred by (rule key_good)
    finally show ?thesis by simp
  qed
  ultimately show ?thesis by simp
qed

end

section \<open>The assumptions have an instance\<close>

text \<open>A one-bit message sent in the clear next to a random bit: decryption never fails
  (\<delta> = 0), every ciphertext is hit with probability at most 1/2, every key is good.\<close>

interpretation toy_fo: fo_correct "return_spmf ((), ())" "\<lambda>_ (m :: bool) (r :: bool). (m, r)" "\<lambda>_ _ c. fst c" "\<lambda>_. ()"
  "pmf_of_set (UNIV :: bool set)" "pmf_of_set (UNIV :: bool set)" "\<lambda>_ _. True" 0 "1 / 2" 0
proof (unfold_locales, goal_cases)
  case (3 pk m c)
  have "{r. (m, r) = c} \<subseteq> {snd c}" by auto
  then have "card {r. (m, r) = c} \<le> card {snd c}" by (rule card_mono[rotated]) simp
  then have "real (card {r. (m, r) = c}) \<le> 1" by simp
  then show ?case by (simp add: measure_pmf_of_set)
qed simp_all

end
