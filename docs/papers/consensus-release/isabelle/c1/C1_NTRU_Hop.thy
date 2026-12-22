theory C1_NTRU_Hop
  imports C1_Hint_Hop
begin

text \<open>
  The NTRU hop of the secrecy theorem of C1 (pqtr docs/c1/v2/theorem.md, Hyb3; 2026/021
  Theorem 2, the hybrid that programs the identity blocks as NTRU public keys). In the scheme
  the identity block of a release is a random-oracle output, uniform, and nobody holds a
  trapdoor for it; \<open>rel_real\<close> of theory \<open>C1_Hybrid\<close> takes it from the trapdoor generator and
  does not use the trapdoor. Replacing the uniform blocks by generated ones, one release at a
  time, costs one \<open>trapdoor_ntru_adv\<close> of theory \<open>Lattice_Sampling\<close> per release.
\<close>

section \<open>A hybrid over the rounds\<close>

lemma rounds_Suc_right:
  "bind_spmf (rounds ask upd orc (Suc j) \<sigma>) K
     = bind_spmf (rounds ask upd orc j \<sigma>) (\<lambda>\<sigma>'. bind_spmf (ask \<sigma>') (\<lambda>q. bind_spmf (orc q) (\<lambda>r. K (upd \<sigma>' q r))))"
proof (induction j arbitrary: \<sigma>)
  case 0
  show ?case by (simp only: rounds.simps bind_spmf_assoc return_bind_spmf)
next
  case (Suc j)
  have "bind_spmf (rounds ask upd orc (Suc (Suc j)) \<sigma>) K
      = bind_spmf (ask \<sigma>) (\<lambda>q. bind_spmf (orc q) (\<lambda>r. bind_spmf (rounds ask upd orc (Suc j) (upd \<sigma> q r)) K))"
    by (simp only: rounds.simps(2)[of ask upd orc "Suc j"] bind_spmf_assoc)
  also have "\<dots> = bind_spmf (ask \<sigma>) (\<lambda>q. bind_spmf (orc q) (\<lambda>r. bind_spmf (rounds ask upd orc j (upd \<sigma> q r))
        (\<lambda>\<sigma>'. bind_spmf (ask \<sigma>') (\<lambda>q. bind_spmf (orc q) (\<lambda>r. K (upd \<sigma>' q r))))))"
    by (simp only: Suc.IH)
  also have "\<dots> = bind_spmf (rounds ask upd orc (Suc j) \<sigma>)
        (\<lambda>\<sigma>'. bind_spmf (ask \<sigma>') (\<lambda>q. bind_spmf (orc q) (\<lambda>r. K (upd \<sigma>' q r))))"
    by (simp only: rounds.simps(2)[of ask upd orc j] bind_spmf_assoc)
  finally show ?case .
qed

lemma telescope_abs:
  fixes f :: "nat \<Rightarrow> real"
  shows "\<bar>f n - f 0\<bar> \<le> (\<Sum>i<n. \<bar>f (Suc i) - f i\<bar>)"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "\<bar>f (Suc n) - f 0\<bar> \<le> \<bar>f (Suc n) - f n\<bar> + \<bar>f n - f 0\<bar>" by linarith
  with Suc show ?case by simp
qed

text \<open>
  Two oracles that draw a value h, from \<open>PA\<close> or from \<open>PB\<close>, and answer \<open>R q h\<close>. Hybrid i answers
  the first i queries from \<open>PA\<close> and the others from \<open>PB\<close>. \<open>pos_red\<close> is the distinguisher for
  position i: given h, it answers the queries before position i from \<open>PA\<close>, query i from h,
  and the later ones from \<open>PB\<close>.
\<close>

definition pos_red :: "('s \<Rightarrow> 'q spmf) \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> 'r \<Rightarrow> 's) \<Rightarrow> 'h spmf \<Rightarrow> 'h spmf \<Rightarrow> ('q \<Rightarrow> 'h \<Rightarrow> 'r spmf)
    \<Rightarrow> ('s \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 'h \<Rightarrow> bool spmf" where
  "pos_red ask upd PA PB R D n i \<sigma> h =
     bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R q)) i \<sigma>) (\<lambda>\<sigma>'. bind_spmf (ask \<sigma>') (\<lambda>q. bind_spmf (R q h) (\<lambda>r.
       bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R q)) (n - Suc i) (upd \<sigma>' q r)) D)))"

definition hyb_at :: "('s \<Rightarrow> 'q spmf) \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> 'r \<Rightarrow> 's) \<Rightarrow> 'h spmf \<Rightarrow> 'h spmf \<Rightarrow> ('q \<Rightarrow> 'h \<Rightarrow> 'r spmf)
    \<Rightarrow> ('s \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> bool spmf" where
  "hyb_at ask upd PA PB R D n i \<sigma> =
     bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R q)) i \<sigma>)
       (\<lambda>\<sigma>'. bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R q)) (n - i) \<sigma>') D)"

lemma pos_red_A:
  "bind_spmf PA (pos_red ask upd PA PB R D n i \<sigma>) = hyb_at ask upd PA PB R D n (Suc i) \<sigma>"
proof -
  let ?X = "bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R q)) i \<sigma>) (\<lambda>\<sigma>'. bind_spmf (ask \<sigma>') (\<lambda>q.
      bind_spmf PA (\<lambda>h. bind_spmf (R q h) (\<lambda>r.
        bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R q)) (n - Suc i) (upd \<sigma>' q r)) D))))"
  have "bind_spmf PA (pos_red ask upd PA PB R D n i \<sigma>) = ?X"
    unfolding pos_red_def[abs_def] by (simp only: bind_commute_spmf[where p = PA])
  moreover have "hyb_at ask upd PA PB R D n (Suc i) \<sigma> = ?X"
    unfolding hyb_at_def by (simp only: rounds_Suc_right bind_spmf_assoc)
  ultimately show ?thesis by simp
qed

lemma pos_red_B:
  assumes "i < n"
  shows "bind_spmf PB (pos_red ask upd PA PB R D n i \<sigma>) = hyb_at ask upd PA PB R D n i \<sigma>"
proof -
  let ?X = "bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R q)) i \<sigma>) (\<lambda>\<sigma>'. bind_spmf (ask \<sigma>') (\<lambda>q.
      bind_spmf PB (\<lambda>h. bind_spmf (R q h) (\<lambda>r.
        bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R q)) (n - Suc i) (upd \<sigma>' q r)) D))))"
  have e: "n - i = Suc (n - Suc i)" using assms by simp
  have "bind_spmf PB (pos_red ask upd PA PB R D n i \<sigma>) = ?X"
    unfolding pos_red_def[abs_def] by (simp only: bind_commute_spmf[where p = PB])
  moreover have "hyb_at ask upd PA PB R D n i \<sigma> = ?X"
    unfolding hyb_at_def e
    by (simp only: rounds.simps(2)[of ask upd "\<lambda>q. bind_spmf PB (R q)" "n - Suc i"] bind_spmf_assoc)
  ultimately show ?thesis by simp
qed

text \<open>The same with a common prefix: a value x is drawn first, and the oracle answers, the
  initial state and the final predicate depend on it.\<close>

definition pre_red :: "'x spmf \<Rightarrow> ('s \<Rightarrow> 'q spmf) \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> 'r \<Rightarrow> 's) \<Rightarrow> 'h spmf \<Rightarrow> 'h spmf
    \<Rightarrow> ('x \<Rightarrow> 'q \<Rightarrow> 'h \<Rightarrow> 'r spmf) \<Rightarrow> ('x \<Rightarrow> 's \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> ('x \<Rightarrow> 's) \<Rightarrow> nat \<Rightarrow> 'h \<Rightarrow> bool spmf" where
  "pre_red pre ask upd PA PB R D n init i h =
     bind_spmf pre (\<lambda>x. pos_red ask upd PA PB (R x) (D x) n i (init x) h)"

theorem rounds_hybrid:
  fixes pre :: "'x spmf" and R :: "'x \<Rightarrow> 'q \<Rightarrow> 'h \<Rightarrow> 'r spmf" and init :: "'x \<Rightarrow> 's"
    and D :: "'x \<Rightarrow> 's \<Rightarrow> bool spmf"
  shows "\<bar>spmf (bind_spmf pre (\<lambda>x. bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R x q)) n (init x)) (D x))) True
      - spmf (bind_spmf pre (\<lambda>x. bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R x q)) n (init x)) (D x))) True\<bar>
    \<le> (\<Sum>i<n. \<bar>spmf (bind_spmf PA (pre_red pre ask upd PA PB R D n init i)) True
              - spmf (bind_spmf PB (pre_red pre ask upd PA PB R D n init i)) True\<bar>)"
proof -
  define f where "f = (\<lambda>i. spmf (bind_spmf pre (\<lambda>x. hyb_at ask upd PA PB (R x) (D x) n i (init x))) True)"
  have A: "bind_spmf PA (pre_red pre ask upd PA PB R D n init i)
      = bind_spmf pre (\<lambda>x. hyb_at ask upd PA PB (R x) (D x) n (Suc i) (init x))" for i
  proof -
    have "bind_spmf PA (pre_red pre ask upd PA PB R D n init i)
        = bind_spmf pre (\<lambda>x. bind_spmf PA (pos_red ask upd PA PB (R x) (D x) n i (init x)))"
      unfolding pre_red_def[abs_def] by (rule bind_commute_spmf)
    then show ?thesis by (simp only: pos_red_A)
  qed
  have B: "bind_spmf PB (pre_red pre ask upd PA PB R D n init i)
      = bind_spmf pre (\<lambda>x. hyb_at ask upd PA PB (R x) (D x) n i (init x))" if "i < n" for i
  proof -
    have "bind_spmf PB (pre_red pre ask upd PA PB R D n init i)
        = bind_spmf pre (\<lambda>x. bind_spmf PB (pos_red ask upd PA PB (R x) (D x) n i (init x)))"
      unfolding pre_red_def[abs_def] by (rule bind_commute_spmf)
    then show ?thesis by (simp only: pos_red_B[OF that])
  qed
  have fn: "f n = spmf (bind_spmf pre (\<lambda>x. bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R x q)) n (init x)) (D x))) True"
    unfolding f_def hyb_at_def by (simp only: diff_self_eq_0 rounds.simps(1) return_bind_spmf)
  have f0: "f 0 = spmf (bind_spmf pre (\<lambda>x. bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R x q)) n (init x)) (D x))) True"
    unfolding f_def hyb_at_def by (simp only: diff_zero rounds.simps(1) return_bind_spmf)
  have step: "\<bar>f (Suc i) - f i\<bar> = \<bar>spmf (bind_spmf PA (pre_red pre ask upd PA PB R D n init i)) True
      - spmf (bind_spmf PB (pre_red pre ask upd PA PB R D n init i)) True\<bar>" if "i < n" for i
    by (simp only: f_def A B[OF that])
  have "\<bar>f n - f 0\<bar> \<le> (\<Sum>i<n. \<bar>f (Suc i) - f i\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>i<n. \<bar>spmf (bind_spmf PA (pre_red pre ask upd PA PB R D n init i)) True
      - spmf (bind_spmf PB (pre_red pre ask upd PA PB R D n init i)) True\<bar>)"
    by (rule sum.cong[OF refl]) (simp add: step)
  finally show ?thesis by (simp only: fn f0)
qed

corollary rounds_hybrid_plain:
  "\<bar>spmf (bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PA (R q)) n \<sigma>) D) True
      - spmf (bind_spmf (rounds ask upd (\<lambda>q. bind_spmf PB (R q)) n \<sigma>) D) True\<bar>
    \<le> (\<Sum>i<n. \<bar>spmf (bind_spmf PA (pos_red ask upd PA PB R D n i \<sigma>)) True
              - spmf (bind_spmf PB (pos_red ask upd PA PB R D n i \<sigma>)) True\<bar>)"
  using rounds_hybrid[where pre = "return_spmf ()" and R = "\<lambda>_. R" and init = "\<lambda>_. \<sigma>" and D = "\<lambda>_. D"
      and ask = ask and upd = upd and PA = PA and PB = PB and n = n]
  by (simp only: pre_red_def[abs_def] return_bind_spmf)

section \<open>The identity blocks of the releases\<close>

context c1_core
begin

text \<open>A release in the real order for the identity block h; no trapdoor is used.\<close>

definition rel_at :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "rel_at a t S S' q h = map_spmf (release t S S' q h) (masks_real a h (known a h q))"

text \<open>The release of the scheme: the identity block is uniform.\<close>

definition rel_ro :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "rel_ro a t S S' q = spmf_of_set UNIV \<bind> rel_at a t S S' q"

lemma rel_real_at: "rel_real a t S S' q = map_spmf fst gen \<bind> rel_at a t S S' q"
  unfolding rel_real_def rel_at_def[abs_def]
  by (simp add: bind_map_spmf o_def split_def)

lemma trapdoor_ntru_adv_fst:
  "trapdoor_ntru_adv gen \<A> = \<bar>spmf (map_spmf fst gen \<bind> \<A>) True - spmf (spmf_of_set UNIV \<bind> \<A>) True\<bar>"
  by (simp add: trapdoor_ntru_adv_def ntru_rand_def bind_map_spmf o_def split_def)

text \<open>The distinguisher for position i, for the n releases alone.\<close>

definition ntru_red :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> nat
    \<Rightarrow> 'r \<Rightarrow> bool spmf" where
  "ntru_red a t S S' ask upd D n \<sigma> i =
     pos_red ask upd (map_spmf fst gen) (spmf_of_set UNIV) (rel_at a t S S') D n i \<sigma>"

theorem rounds_ntru:
  "\<bar>spmf (rounds ask upd (rel_real a t S S') n \<sigma> \<bind> D) True
    - spmf (rounds ask upd (rel_ro a t S S') n \<sigma> \<bind> D) True\<bar>
   \<le> (\<Sum>i<n. trapdoor_ntru_adv gen (ntru_red a t S S' ask upd D n \<sigma> i))"
proof -
  have rr: "rel_real a t S S' = (\<lambda>q. map_spmf fst gen \<bind> rel_at a t S S' q)"
    by (rule ext) (rule rel_real_at)
  have ro: "rel_ro a t S S' = (\<lambda>q. spmf_of_set UNIV \<bind> rel_at a t S S' q)"
    by (rule ext) (simp only: rel_ro_def)
  show ?thesis
    using rounds_hybrid_plain[where PA = "map_spmf fst gen" and PB = "spmf_of_set UNIV"
        and R = "rel_at a t S S'" and ask = ask and upd = upd and n = n and \<sigma> = \<sigma> and D = D]
    by (simp only: rr ro trapdoor_ntru_adv_fst ntru_red_def)
qed

text \<open>
  The same inside the game: \<open>wide_game\<close> with the scheme's releases against \<open>wide_game\<close> with
  \<open>rel_real\<close>, for every law of the challenge identity block. The distinguisher for position i
  runs the game up to the challenge itself.
\<close>

definition wide_pre :: "'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 's \<times> 'w) spmf" where
  "wide_pre Hs A1 chal absorb =
     spmf_of_set UNIV \<bind> (\<lambda>a. spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar.
     A1 a t hstar \<bind> (\<lambda>k. spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'.
     chal a (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) hstar t \<bind> (\<lambda>mc.
       return_spmf (a, t, fst (fst k) + s, snd (fst k) + s',
         absorb (snd k) (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) (snd mc), fst mc))))))))"

lemma wide_game_pre:
  "wide_game rel Hs A1 chal absorb ask upd fin n
     = wide_pre Hs A1 chal absorb \<bind> (\<lambda>x.
         rounds ask upd (rel (fst x) (fst (snd x)) (fst (snd (snd x))) (fst (snd (snd (snd x))))) n
           (fst (snd (snd (snd (snd x))))) \<bind> (\<lambda>\<sigma>. fin \<sigma> (snd (snd (snd (snd (snd x)))))))"
  unfolding wide_game_def wide_pre_def
  by (simp only: bind_spmf_assoc return_bind_spmf fst_conv snd_conv)

definition wide_ntru_red :: "'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> 'r \<Rightarrow> bool spmf" where
  "wide_ntru_red Hs A1 chal absorb ask upd fin n i =
     pre_red (wide_pre Hs A1 chal absorb) ask upd (map_spmf fst gen) (spmf_of_set UNIV)
       (\<lambda>x. rel_at (fst x) (fst (snd x)) (fst (snd (snd x))) (fst (snd (snd (snd x)))))
       (\<lambda>x \<sigma>. fin \<sigma> (snd (snd (snd (snd (snd x)))))) n
       (\<lambda>x. fst (snd (snd (snd (snd x))))) i"

theorem wide_ntru:
  "\<bar>spmf (wide_game rel_real Hs A1 chal absorb ask upd fin n) True
    - spmf (wide_game rel_ro Hs A1 chal absorb ask upd fin n) True\<bar>
   \<le> (\<Sum>i<n. trapdoor_ntru_adv gen (wide_ntru_red Hs A1 chal absorb ask upd fin n i))"
proof -
  have rr: "rel_real a t S S' = (\<lambda>q. map_spmf fst gen \<bind> rel_at a t S S' q)" for a t S S'
    by (rule ext) (rule rel_real_at)
  have ro: "rel_ro a t S S' = (\<lambda>q. spmf_of_set UNIV \<bind> rel_at a t S S' q)" for a t S S'
    by (rule ext) (simp only: rel_ro_def)
  show ?thesis
    using rounds_hybrid[where pre = "wide_pre Hs A1 chal absorb" and PA = "map_spmf fst gen"
        and PB = "spmf_of_set UNIV" and ask = ask and upd = upd and n = n
        and R = "\<lambda>x. rel_at (fst x) (fst (snd x)) (fst (snd (snd x))) (fst (snd (snd (snd x))))"
        and D = "\<lambda>x \<sigma>. fin \<sigma> (snd (snd (snd (snd (snd x)))))"
        and init = "\<lambda>x. fst (snd (snd (snd (snd x))))"]
    by (simp only: wide_game_pre rr ro trapdoor_ntru_adv_fst wide_ntru_red_def)
qed

section \<open>The challenge identity block\<close>

text \<open>
  The game as a function of the challenge identity block. So the block being a generated key
  or uniform differs by one \<open>trapdoor_ntru_adv\<close>, whose distinguisher is the rest of the game.
  The paper proof makes the challenge identity block a generated key with the others, and
  returns it to a uniform element after the Hint-RLWE hop.
\<close>

lemma wide_game_hstar:
  "wide_game rel Hs A1 chal absorb ask upd fin n
     = Hs \<bind> (\<lambda>h. wide_game rel (return_spmf h) A1 chal absorb ask upd fin n)"
  unfolding wide_game_def
  by (simp only: return_bind_spmf bind_commute_spmf[where q = Hs])

lemma g5_hstar:
  "g5 rl Hs A1 chal absorb ask upd fin n
     = Hs \<bind> (\<lambda>h. g5 rl (return_spmf h) A1 chal absorb ask upd fin n)"
  unfolding g5_def
  by (simp only: return_bind_spmf bind_commute_spmf[where q = Hs])

theorem wide_hstar_ntru:
  "\<bar>spmf (wide_game rel (map_spmf fst gen) A1 chal absorb ask upd fin n) True
    - spmf (wide_game rel (spmf_of_set UNIV) A1 chal absorb ask upd fin n) True\<bar>
   = trapdoor_ntru_adv gen (\<lambda>h. wide_game rel (return_spmf h) A1 chal absorb ask upd fin n)"
  by (simp only: wide_game_hstar[of rel "map_spmf fst gen"] wide_game_hstar[of rel "spmf_of_set UNIV"]
      trapdoor_ntru_adv_fst)

theorem g5_hstar_ntru:
  "\<bar>spmf (g5 rl (map_spmf fst gen) A1 chal absorb ask upd fin n) True
    - spmf (g5 rl (spmf_of_set UNIV) A1 chal absorb ask upd fin n) True\<bar>
   = trapdoor_ntru_adv gen (\<lambda>h. g5 rl (return_spmf h) A1 chal absorb ask upd fin n)"
  by (simp only: g5_hstar[of rl "map_spmf fst gen"] g5_hstar[of rl "spmf_of_set UNIV"]
      trapdoor_ntru_adv_fst)

end

end
