theory Recipient_Multi
  imports Recipient_CCA
begin

text \<open>
  Several challenge ciphertexts to one recipient key (pqtr-sched, src/envelope.rs,
  \<open>encrypt_to\<close> and \<open>decrypt_as\<close>). The recipient's key is long-lived and every sender uses it,
  so the statement of theory Recipient_CCA is wanted for many ciphertexts under one key.

  The game. The recipient's key pair comes from a fresh seed. Stage 1 sees the public key and
  has the decryption oracle. Then n rounds follow, one per challenge: the sender encapsulates
  with fresh coins; the adversary sees the recipient ciphertext and names x, the associated
  data and two messages (as in the single game: in the code x holds the digest, which covers
  the recipient ciphertext); it gets the body and then has the decryption oracle again, which
  refuses every challenge made so far and answers everything else, and it ends the round with
  a state for the next. One hidden bit selects the first or the second message in every round.

  Theorem \<open>recipient_multi\<close>: the advantage is at most the sum, over the n rsteps, of the
  single-challenge advantage of an explicit adversary. The adversary for round k plays the
  rounds before k itself with the first messages and the rounds after k with the second,
  sealing with the public key, and passes the decryption queries on, refusing the challenges
  it made. No guess is drawn and nothing is divided. Corollary \<open>recipient_multi_cca\<close> puts
  theorem \<open>recipient_cca_secrecy\<close> into every term.
\<close>

section \<open>Running a composed program against a deterministic oracle\<close>

lemma exec_bind_unit:
  "map_spmf fst (exec_gpv (detO g) (bind_gpv A F) ())
   = bind_spmf (map_spmf fst (exec_gpv (detO g) A ())) (\<lambda>a. map_spmf fst (exec_gpv (detO g) (F a) ()))"
  by (simp add: exec_gpv_bind map_bind_spmf bind_map_spmf o_def split_def)

lemma exec_lift_unit:
  "map_spmf fst (exec_gpv (detO g) (bind_gpv (lift_spmf p) F) ())
   = bind_spmf p (\<lambda>a. map_spmf fst (exec_gpv (detO g) (F a) ()))"
  by (simp add: exec_gpv_bind_lift_spmf map_bind_spmf o_def)

lemma exec_lift_only:
  "map_spmf fst (exec_gpv (detO g) (lift_spmf p) ()) = p"
  by (simp add: exec_gpv_lift_spmf map_bind_spmf o_def)

context recipient_cca
begin

section \<open>The game\<close>

type_synonym ('x', 'aad', 'kc', 'body') rq = "'x' \<times> 'aad' \<times> 'kc' \<times> 'body'"

text \<open>The challenge of a round as a decryption query: x, the associated data, the recipient
  ciphertext and the body.\<close>

definition chq :: "bool \<Rightarrow> 'pk \<Rightarrow> 'coin \<Rightarrow> 'x \<times> 'aad \<times> 'msg \<times> 'msg \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body" where
  "chq b pk r y = (fst y, fst (snd y), fst (encaps_det pk r),
     aead_enc (combine (fst y) (snd (encaps_det pk r))) (fst (snd y)) (if b then fst (snd (snd y)) else snd (snd (snd y))))"

text \<open>The decryption oracle that refuses the listed queries.\<close>

definition decL :: "'sk \<Rightarrow> ('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res option" where
  "decL sk L q = (if q \<in> set L then None else Some (dec sk q))"

text \<open>One round with bit b, then K on the new list and state.\<close>

definition rstep ::
  "bool \<Rightarrow> ('s \<Rightarrow> 'kc \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 't) spmf)
    \<Rightarrow> ('t \<Rightarrow> 'body \<Rightarrow> ('s, 'x \<times> 'aad \<times> 'kc \<times> 'body, 'res option) gpv)
    \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> (('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 's \<Rightarrow> 'a spmf)
    \<Rightarrow> ('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 's \<Rightarrow> 'a spmf" where
  "rstep b \<A>2 \<A>3 pk sk K L s = bind_spmf coin_gen (\<lambda>r.
     bind_spmf (\<A>2 s (fst (encaps_det pk r))) (\<lambda>y.
       if valid_msgs (fst (snd (snd (fst y)))) (snd (snd (snd (fst y)))) then
         bind_spmf (map_spmf fst (exec_gpv (detO (decL sk (chq b pk r (fst y) # L)))
               (\<A>3 (snd y) (snd (snd (snd (chq b pk r (fst y)))))) ()))
           (K (chq b pk r (fst y) # L))
       else return_pmf None))"

primrec rsteps ::
  "bool \<Rightarrow> ('s \<Rightarrow> 'kc \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 't) spmf)
    \<Rightarrow> ('t \<Rightarrow> 'body \<Rightarrow> ('s, 'x \<times> 'aad \<times> 'kc \<times> 'body, 'res option) gpv)
    \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> (('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 's \<Rightarrow> 'a spmf)
    \<Rightarrow> nat \<Rightarrow> ('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 's \<Rightarrow> 'a spmf" where
  "rsteps b \<A>2 \<A>3 pk sk K 0 = K"
| "rsteps b \<A>2 \<A>3 pk sk K (Suc m) = rstep b \<A>2 \<A>3 pk sk (rsteps b \<A>2 \<A>3 pk sk K m)"

text \<open>Key generation and stage 1, then W.\<close>

definition kstart where
  "kstart \<A>1 W = bind_spmf seed_gen (\<lambda>\<sigma>.
     bind_spmf (map_spmf fst (exec_gpv (detO (dec (K.kem_sk \<sigma>))) (\<A>1 (K.kem_pk \<sigma>)) ()))
       (W (K.kem_pk \<sigma>) (K.kem_sk \<sigma>)))"

text \<open>The game with n challenges: every round takes the first message if b, the second
  otherwise; stage 4 turns the last state into the guess.\<close>

definition mrcca_game where
  "mrcca_game b n \<A>1 \<A>2 \<A>3 \<A>4 = kstart \<A>1 (\<lambda>pk sk. rsteps b \<A>2 \<A>3 pk sk (\<lambda>L. \<A>4) n [])"

definition mrcca_adv where
  "mrcca_adv n \<A>1 \<A>2 \<A>3 \<A>4
     = \<bar>spmf (mrcca_game True n \<A>1 \<A>2 \<A>3 \<A>4) True - spmf (mrcca_game False n \<A>1 \<A>2 \<A>3 \<A>4) True\<bar>"

section \<open>The hybrids\<close>

text \<open>k rounds with the first messages, then m rounds with the second.\<close>

definition twoph where
  "twoph k m \<A>1 \<A>2 \<A>3 \<A>4 = kstart \<A>1 (\<lambda>pk sk.
     rsteps True \<A>2 \<A>3 pk sk (rsteps False \<A>2 \<A>3 pk sk (\<lambda>L. \<A>4) m) k [])"

text \<open>k rounds with the first messages, one round with bit b, m rounds with the second.\<close>

definition hybk where
  "hybk b k m \<A>1 \<A>2 \<A>3 \<A>4 = kstart \<A>1 (\<lambda>pk sk.
     rsteps True \<A>2 \<A>3 pk sk (rstep b \<A>2 \<A>3 pk sk (rsteps False \<A>2 \<A>3 pk sk (\<lambda>L. \<A>4) m)) k [])"

lemma rsteps_snoc:
  "rsteps b \<A>2 \<A>3 pk sk K (Suc m) = rsteps b \<A>2 \<A>3 pk sk (rstep b \<A>2 \<A>3 pk sk K) m"
  by (induction m) simp_all

lemma twoph_ends:
  "twoph 0 n \<A>1 \<A>2 \<A>3 \<A>4 = mrcca_game False n \<A>1 \<A>2 \<A>3 \<A>4"
  "twoph n 0 \<A>1 \<A>2 \<A>3 \<A>4 = mrcca_game True n \<A>1 \<A>2 \<A>3 \<A>4"
  by (simp_all add: twoph_def mrcca_game_def)

lemma hybk_True: "hybk True k m \<A>1 \<A>2 \<A>3 \<A>4 = twoph (Suc k) m \<A>1 \<A>2 \<A>3 \<A>4"
  unfolding hybk_def twoph_def rsteps_snoc ..

lemma hybk_False: "hybk False k m \<A>1 \<A>2 \<A>3 \<A>4 = twoph k (Suc m) \<A>1 \<A>2 \<A>3 \<A>4"
  unfolding hybk_def twoph_def by simp

lemma rstep_bind:
  "bind_spmf (rstep b \<A>2 \<A>3 pk sk K L s) F = rstep b \<A>2 \<A>3 pk sk (\<lambda>L s. bind_spmf (K L s) F) L s"
  unfolding rstep_def bind_spmf_assoc
  by (intro bind_spmf_cong refl) (simp add: bind_spmf_assoc)

lemma rsteps_bind:
  "bind_spmf (rsteps b \<A>2 \<A>3 pk sk K m L s) F = rsteps b \<A>2 \<A>3 pk sk (\<lambda>L s. bind_spmf (K L s) F) m L s"
proof (induction m arbitrary: L s)
  case 0
  show ?case by simp
next
  case (Suc m)
  have "(\<lambda>L s. bind_spmf (rsteps b \<A>2 \<A>3 pk sk K m L s) F) = rsteps b \<A>2 \<A>3 pk sk (\<lambda>L s. bind_spmf (K L s) F) m"
    by (intro ext) (rule Suc.IH)
  then show ?case by (simp add: rstep_bind)
qed

section \<open>The rsteps as a program against a decryption oracle\<close>

text \<open>A filter in front of an oracle: the listed queries are refused, the others are passed
  on and the answer is mapped by w.\<close>

definition flt :: "('r \<Rightarrow> 'res option) \<Rightarrow> ('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body
    \<Rightarrow> 'res option + ('x \<times> 'aad \<times> 'kc \<times> 'body) \<times> ('r \<Rightarrow> 'res option)" where
  "flt w L q = (if q \<in> set L then Inl None else Inr (q, w))"

primrec gsteps ::
  "('r \<Rightarrow> 'res option) \<Rightarrow> bool \<Rightarrow> ('s \<Rightarrow> 'kc \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 't) spmf)
    \<Rightarrow> ('t \<Rightarrow> 'body \<Rightarrow> ('s, 'x \<times> 'aad \<times> 'kc \<times> 'body, 'res option) gpv)
    \<Rightarrow> 'pk \<Rightarrow> (('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 's \<Rightarrow> ('a, 'x \<times> 'aad \<times> 'kc \<times> 'body, 'r) gpv)
    \<Rightarrow> nat \<Rightarrow> ('x \<times> 'aad \<times> 'kc \<times> 'body) list \<Rightarrow> 's \<Rightarrow> ('a, 'x \<times> 'aad \<times> 'kc \<times> 'body, 'r) gpv" where
  "gsteps w b \<A>2 \<A>3 pk fk 0 = fk"
| "gsteps w b \<A>2 \<A>3 pk fk (Suc m) = (\<lambda>L s. bind_gpv (lift_spmf coin_gen) (\<lambda>r.
     bind_gpv (lift_spmf (\<A>2 s (fst (encaps_det pk r)))) (\<lambda>y.
       if valid_msgs (fst (snd (snd (fst y)))) (snd (snd (snd (fst y)))) then
         bind_gpv (via (flt w (chq b pk r (fst y) # L)) (\<A>3 (snd y) (snd (snd (snd (chq b pk r (fst y)))))))
           (gsteps w b \<A>2 \<A>3 pk fk m (chq b pk r (fst y) # L))
       else Fail)))"

lemma exec_grounds:
  assumes g: "\<And>L. set L0 \<subseteq> set L \<Longrightarrow> ans (flt w L) g = decL sk L"
    and L: "set L0 \<subseteq> set L"
  shows "map_spmf fst (exec_gpv (detO g) (gsteps w b \<A>2 \<A>3 pk fk m L s) ())
     = rsteps b \<A>2 \<A>3 pk sk (\<lambda>L s. map_spmf fst (exec_gpv (detO g) (fk L s) ())) m L s"
  using L
proof (induction m arbitrary: L s)
  case 0
  show ?case by simp
next
  case (Suc m)
  have sub: "set L0 \<subseteq> set (q # L)" for q using Suc.prems by auto
  show ?case
    unfolding gsteps.simps rsteps.simps rstep_def exec_lift_unit
    apply (intro bind_spmf_cong refl)
    apply (simp add: exec_bind_unit exec_via g[OF sub] Suc.IH[OF sub])
    done
qed

section \<open>The adversary for rstep k\<close>

text \<open>Stage 1 runs the given stage 1 and the k rounds before the challenge, with the first
  messages. Its oracle answers every query, so the filter refuses the challenges it made.\<close>

definition R1 where
  "R1 k \<A>1 \<A>2 \<A>3 pk = bind_gpv (\<A>1 pk) (\<lambda>s.
     gsteps Some True \<A>2 \<A>3 pk (\<lambda>L s. Done (s, L, pk)) k [] s)"

definition R2 where
  "R2 \<A>2 s c = map_spmf (\<lambda>y. (fst y, (snd y, fst (snd s), snd (snd s), c, fst y))) (\<A>2 (fst s) c)"

text \<open>Stage 3 finishes round k and plays the m rounds after it with the second messages. The
  game's oracle refuses the challenge of round k.\<close>

definition R3 where
  "R3 m \<A>2 \<A>3 \<A>4 s body =
     bind_gpv (via (flt (\<lambda>r. r) (fst (snd s))) (\<A>3 (fst s) body))
       (gsteps (\<lambda>r. r) False \<A>2 \<A>3 (fst (snd (snd s))) (\<lambda>L s. lift_spmf (\<A>4 s)) m
          ((fst (snd (snd (snd (snd s)))), fst (snd (snd (snd (snd (snd s))))), fst (snd (snd (snd s))), body) # fst (snd s)))"

lemma ans_pre: "ans (flt Some L) (dec sk) = decL sk L"
  by (rule ext) (simp add: ans_def flt_def decL_def)

lemma ans_post:
  "qc \<in> set L \<Longrightarrow> ans (flt (\<lambda>r. r) L) (\<lambda>q. if q = qc then None else Some (dec sk q)) = decL sk L"
  by (rule ext) (auto simp add: ans_def flt_def decL_def)

lemma ans_post0:
  "ans (flt (\<lambda>r. r) L) (\<lambda>q. if q = qc then None else Some (dec sk q)) = decL sk (qc # L)"
  by (rule ext) (auto simp add: ans_def flt_def decL_def)

lemma exec_R1:
  "map_spmf fst (exec_gpv (detO (dec sk)) (R1 k \<A>1 \<A>2 \<A>3 pk) ())
   = bind_spmf (map_spmf fst (exec_gpv (detO (dec sk)) (\<A>1 pk) ()))
       (rsteps True \<A>2 \<A>3 pk sk (\<lambda>L s. return_spmf (s, L, pk)) k [])"
  unfolding R1_def exec_bind_unit
  by (rule bind_spmf_cong[OF refl]) (simp add: exec_grounds[where ?L0.0 = "[]" and sk = sk, OF ans_pre])

lemma exec_R3:
  "map_spmf fst (exec_gpv (detO (\<lambda>q. if q = chq b pk r yv then None else Some (dec sk q)))
       (R3 m \<A>2 \<A>3 \<A>4 (t, L, pk, fst (encaps_det pk r), yv) (snd (snd (snd (chq b pk r yv))))) ())
   = bind_spmf (map_spmf fst (exec_gpv (detO (decL sk (chq b pk r yv # L))) (\<A>3 t (snd (snd (snd (chq b pk r yv))))) ()))
       (rsteps False \<A>2 \<A>3 pk sk (\<lambda>L. \<A>4) m (chq b pk r yv # L))"
proof -
  have q: "(fst yv, fst (snd yv), fst (encaps_det pk r), snd (snd (snd (chq b pk r yv)))) = chq b pk r yv"
    by (simp add: chq_def)
  have G: "map_spmf fst (exec_gpv (detO (\<lambda>q. if q = chq b pk r yv then None else Some (dec sk q)))
        (gsteps (\<lambda>r. r) False \<A>2 \<A>3 pk (\<lambda>L s. lift_spmf (\<A>4 s)) m (chq b pk r yv # L) s') ())
      = rsteps False \<A>2 \<A>3 pk sk (\<lambda>L. \<A>4) m (chq b pk r yv # L) s'" for s'
    by (subst exec_grounds[where ?L0.0 = "[chq b pk r yv]" and sk = sk])
       (simp_all add: ans_post exec_gpv_lift_spmf map_bind_spmf o_def)
  show ?thesis
    unfolding R3_def fst_conv snd_conv q exec_bind_unit exec_via ans_post0 G ..
qed

lemma fin0_R3:
  "fin0 b (R3 m \<A>2 \<A>3 \<A>4) (\<sigma>, r, (yv, (t, L, K.kem_pk \<sigma>, fst (encaps_det (K.kem_pk \<sigma>) r), yv)))
   = (if valid_msgs (fst (snd (snd yv))) (snd (snd (snd yv))) then
        bind_spmf (map_spmf fst (exec_gpv (detO (decL (K.kem_sk \<sigma>) (chq b (K.kem_pk \<sigma>) r yv # L)))
              (\<A>3 t (snd (snd (snd (chq b (K.kem_pk \<sigma>) r yv))))) ()))
          (rsteps False \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) (\<lambda>L. \<A>4) m (chq b (K.kem_pk \<sigma>) r yv # L))
      else return_pmf None)"
proof -
  have e1: "(fst yv, fst (snd yv), fst (encaps_det (K.kem_pk \<sigma>) r),
       aead_enc (combine (fst yv) (snd (encaps_det (K.kem_pk \<sigma>) r))) (fst (snd yv))
         (if b then fst (snd (snd yv)) else snd (snd (snd yv)))) = chq b (K.kem_pk \<sigma>) r yv"
    by (simp add: chq_def)
  have e2: "aead_enc (combine (fst yv) (snd (encaps_det (K.kem_pk \<sigma>) r))) (fst (snd yv))
         (if b then fst (snd (snd yv)) else snd (snd (snd yv))) = snd (snd (snd (chq b (K.kem_pk \<sigma>) r yv)))"
    by (simp add: chq_def)
  show ?thesis
    unfolding fin0_def prod.case fst_conv snd_conv
    unfolding e1
    unfolding e2
    unfolding exec_R3 ..
qed

lemma red_hyb:
  "rcca_game b (R1 k \<A>1 \<A>2 \<A>3) (R2 \<A>2) (R3 m \<A>2 \<A>3 \<A>4) = hybk b k m \<A>1 \<A>2 \<A>3 \<A>4"
proof -
  have tail: "bind_spmf coin_gen (\<lambda>r. bind_spmf (R2 \<A>2 (s, L, K.kem_pk \<sigma>) (fst (encaps_det (K.kem_pk \<sigma>) r)))
        (\<lambda>y. fin0 b (R3 m \<A>2 \<A>3 \<A>4) (\<sigma>, r, y)))
      = rstep b \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) (rsteps False \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) (\<lambda>L. \<A>4) m) L s"
    for \<sigma> s L
    unfolding rstep_def R2_def bind_map_spmf o_def fst_conv snd_conv fin0_R3 ..
  show ?thesis
    unfolding rcca_game_def pre_def hybk_def kstart_def bind_spmf_assoc return_bind_spmf exec_R1 rsteps_bind
    apply (intro bind_spmf_cong refl)
    apply (simp add: tail)
    done
qed

section \<open>The theorem\<close>

lemma twoph_step:
  "\<bar>spmf (twoph k (Suc m) \<A>1 \<A>2 \<A>3 \<A>4) True - spmf (twoph (Suc k) m \<A>1 \<A>2 \<A>3 \<A>4) True\<bar>
     = rcca_adv (R1 k \<A>1 \<A>2 \<A>3) (R2 \<A>2) (R3 m \<A>2 \<A>3 \<A>4)"
  unfolding rcca_adv_def red_hyb hybk_True hybk_False by (simp add: abs_minus_commute)

text \<open>
  With n challenge ciphertexts under one recipient key, all holding the first or all the second
  message, and the recipient's decryption of everything else throughout, the adversary's
  advantage is at most the sum of n single-challenge advantages.
\<close>

theorem recipient_multi:
  "mrcca_adv n \<A>1 \<A>2 \<A>3 \<A>4 \<le> (\<Sum>k<n. rcca_adv (R1 k \<A>1 \<A>2 \<A>3) (R2 \<A>2) (R3 (n - Suc k) \<A>2 \<A>3 \<A>4))"
proof -
  let ?f = "\<lambda>j. spmf (twoph j (n - j) \<A>1 \<A>2 \<A>3 \<A>4) True"
  have "mrcca_adv n \<A>1 \<A>2 \<A>3 \<A>4 = \<bar>?f 0 - ?f n\<bar>"
    by (simp add: mrcca_adv_def twoph_ends abs_minus_commute)
  also have "\<dots> \<le> (\<Sum>k<n. \<bar>?f k - ?f (Suc k)\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>k<n. rcca_adv (R1 k \<A>1 \<A>2 \<A>3) (R2 \<A>2) (R3 (n - Suc k) \<A>2 \<A>3 \<A>4))"
  proof (rule sum.cong[OF refl])
    fix k assume "k \<in> {..<n}"
    then have e: "n - k = Suc (n - Suc k)" by auto
    show "\<bar>?f k - ?f (Suc k)\<bar> = rcca_adv (R1 k \<A>1 \<A>2 \<A>3) (R2 \<A>2) (R3 (n - Suc k) \<A>2 \<A>3 \<A>4)"
      unfolding e by (rule twoph_step)
  qed
  finally show ?thesis .
qed

text \<open>The term of \<open>recipient_cca_secrecy\<close> for the adversary of round k.\<close>

definition rterm where
  "rterm \<B>1 \<B>2 \<B>3 = 2 * K.fail_prob
     + K.cca_adv (kB1 \<B>1) (kB2 True \<B>2 \<B>3) + K.cca_adv (kB1 \<B>1) (kB2 False \<B>2 \<B>3)
     + prf_adv (pD True \<B>1 \<B>2 \<B>3) + prf_adv (pD False \<B>1 \<B>2 \<B>3)
     + dem_adv (dE1 \<B>1 \<B>2) (dE2 \<B>3)"

corollary recipient_multi_cca:
  "mrcca_adv n \<A>1 \<A>2 \<A>3 \<A>4 \<le> (\<Sum>k<n. rterm (R1 k \<A>1 \<A>2 \<A>3) (R2 \<A>2) (R3 (n - Suc k) \<A>2 \<A>3 \<A>4))"
  by (rule order_trans[OF recipient_multi], rule sum_mono) (simp add: rterm_def recipient_cca_secrecy)

text \<open>The single game is the game with one challenge, for the stage 3 that ends with a state
  and the stage 4 that reads the guess from it.\<close>

lemma single_is_multi:
  "mrcca_game b (Suc 0) \<A>1 \<A>2 \<A>3 return_spmf = rcca_game b \<A>1 \<A>2 \<A>3"
  unfolding mrcca_game_def kstart_def rcca_game_def pre_def bind_spmf_assoc return_bind_spmf
  apply (intro bind_spmf_cong refl)
  apply (simp add: rstep_def fin0_def chq_def decL_def[abs_def] cong: if_cong)
  done

end

end
