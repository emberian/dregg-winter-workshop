theory TSKE_Release
  imports Consensus_Coupling.Coupled_Release Threshold_MLKEM_Release.KEM_Steps TSKE_Verify
begin

text \<open>
  Release security of threshold slot-key encryption against an ideal key generation: one key
  pair per slot whose distribution is that of the linear generation, shared by a trusted Shamir
  dealer at degree 2f among 3f+1 validators, with shares sent only after local decision.

  Not end to end. No theorem here says that the dealing of \<open>TSKE_DKG\<close> realises this
  functionality, and \<open>generation_view_simulatable\<close> and \<open>generation_secrecy\<close> are not used
  below: generation privacy is for a coalition fixed in advance, the game here corrupts
  adaptively. The composed statement, for the generation as changed since, is in
  \<open>TSKE_Compose\<close> (any KEM) and \<open>TSKE_E2E\<close> (the slot KEM over a random oracle, against
  Module-LWE and Hint-MLWE). The release rule is
  release after decision only: with per-round keys on, the code also sends shares in a layer on
  the precommit (bft.rs), and that path is not covered by these theorems.
\<close>

section \<open>Keys from the linear generation\<close>

text \<open>
  The ideal form of one slot's key generation. \<open>h\<close> honest dealers each draw a contribution from
  \<open>contrib\<close>; \<open>hpub\<close> is what a dealer publishes about it (in the code: t = A s + e and the 256
  projection values v), \<open>hsec\<close> is its part of the slot secret. The corrupt dealers' contributions
  are committed before any honest dealer publishes, and what the adversary still chooses after
  seeing the honest publications is which of them count: \<open>sel\<close> picks a candidate a, and
  \<open>asec ps a\<close> is the adversary's part of the secret for that choice. The slot secret is a
  linear combination of all contributions that count: honest dealer j enters with the
  coefficient \<open>wt ps a j\<close>. In the code the coefficients are signs (since commit 8d88df8; the
  choice of the sign vector is theory \<open>TSKE_Signs\<close>); they may depend on the publications and
  on the choice. The public key holds every honest publication, not only
  their combination.
\<close>

definition dkg_keygen :: "'x spmf \<Rightarrow> nat \<Rightarrow> ('x \<Rightarrow> 'p) \<Rightarrow> ('x \<Rightarrow> 'm \<Rightarrow> 'f::comm_semiring_1)
    \<Rightarrow> ('p list \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> 'f) \<Rightarrow> ('p list \<Rightarrow> 'a \<Rightarrow> 'm \<Rightarrow> 'f)
    \<Rightarrow> ('p list \<Rightarrow> 'a \<Rightarrow> 'ek) \<Rightarrow> ('p list \<Rightarrow> 'a) \<Rightarrow> ('ek \<times> ('m \<Rightarrow> 'f)) spmf" where
  "dkg_keygen contrib h hpub hsec wt asec mk_ek sel = do {
     xs \<leftarrow> iid h contrib;
     let ps = map hpub xs;
     let a = sel ps;
     return_spmf (mk_ek ps a, (\<lambda>m. (\<Sum>j<h. wt ps a j * hsec (xs ! j) m) + asec ps a m)) }"

lemma lossless_dkg_keygen:
  "lossless_spmf contrib \<Longrightarrow> lossless_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek sel)"
  by (simp add: dkg_keygen_def Let_def lossless_iid)

text \<open>The bias. Whatever the adversary's rule for choosing among its candidates, any event on the
  key pair is at most as likely as the sum, over the candidates, of its probability when that
  candidate is fixed in advance.\<close>

theorem bias_bound:
  assumes sel: "\<And>ps. sel ps \<in> cands" and fin: "finite cands"
  shows "measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek sel)) E
       \<le> (\<Sum>a\<in>cands. measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek (\<lambda>_. a))) E)"
proof -
  define F where "F = (\<lambda>a xs. (mk_ek (map hpub xs) a,
    (\<lambda>m. (\<Sum>j<h. wt (map hpub xs) a j * hsec (xs ! j) m) + asec (map hpub xs) a m)))"
  have kg: "dkg_keygen contrib h hpub hsec wt asec mk_ek s = map_spmf (\<lambda>xs. F (s (map hpub xs)) xs) (iid h contrib)" for s
    by (simp add: dkg_keygen_def F_def map_spmf_conv_bind_spmf Let_def)
  have "measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek sel)) E
      = measure (measure_spmf (iid h contrib)) {xs. F (sel (map hpub xs)) xs \<in> E}"
    by (simp add: kg measure_map_spmf vimage_def)
  also have "\<dots> \<le> measure (measure_spmf (iid h contrib)) (\<Union>a\<in>cands. {xs. F a xs \<in> E})"
    by (rule measure_spmf.finite_measure_mono) (use sel in auto)
  also have "\<dots> \<le> (\<Sum>a\<in>cands. measure (measure_spmf (iid h contrib)) {xs. F a xs \<in> E})"
    by (rule measure_UNION_le) (use fin in auto)
  also have "\<dots> = (\<Sum>a\<in>cands. measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek (\<lambda>_. a))) E)"
    by (simp add: kg measure_map_spmf vimage_def)
  finally show ?thesis .
qed

text \<open>With b corrupt dealers the candidates are the subsets of their committed contributions,
  at most \<open>2^b\<close> of them.\<close>

corollary bias_bound_card:
  fixes \<epsilon> :: real
  assumes sel: "\<And>ps. sel ps \<in> cands" and fin: "finite cands"
    and each: "\<And>a. a \<in> cands \<Longrightarrow> measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek (\<lambda>_. a))) E \<le> \<epsilon>"
  shows "measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek sel)) E \<le> card cands * \<epsilon>"
proof -
  have "measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek sel)) E
      \<le> (\<Sum>a\<in>cands. measure (measure_spmf (dkg_keygen contrib h hpub hsec wt asec mk_ek (\<lambda>_. a))) E)"
    by (rule bias_bound[OF sel fin])
  also have "\<dots> \<le> (\<Sum>a\<in>cands. \<epsilon>)"
    by (rule sum_mono) (rule each)
  also have "\<dots> = card cands * \<epsilon>" by simp
  finally show ?thesis .
qed

section \<open>Release after decision, with 2f colluders\<close>

text \<open>
  n = 3f + 1 validators, Shamir degree d = 2f over any finite field, evaluation points \<open>xs\<close>.
  The consensus is any system with at most f Byzantine validators (corrupted adaptively), in
  which decisions taken while honest agree, and an honest validator sends its share of a slot
  only after deciding it. \<open>curious\<close> is a fixed set of at most f further validators that follow
  the protocol but hand all their shares to the adversary. So the adversary reads the shares
  of up to 2f validators, of every slot, at any time.

  Key generation is the ideal functionality of \<open>Threshold_Release\<close>: one key pair from \<open>keygen\<close>
  per slot and a fresh Shamir sharing of its secret part.
\<close>

locale tske_release_after_decision =
  shamir_release keygen encaps decaps kem_key_gen "3 * f + 1" "2 * f" xs slot_list +
  release_after_decision cinit cstep f corrupted decided conflict shared
  for keygen :: "('ek \<times> ('m::finite \<Rightarrow> 'f::{field,finite})) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and xs :: "'f list"
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared +
  fixes curious :: "nat set"
  assumes curious_le: "card curious \<le> f" and curious_fin: "finite curious"
begin

lemma colluders_le:
  assumes "reach st"
  shows "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st \<union> curious} \<le> 2 * f"
proof -
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st \<union> curious} \<le> card (corrupted st \<union> curious)"
    by (rule card_mono) (use finite_corrupted[OF assms] curious_fin in auto)
  also have "\<dots> \<le> card (corrupted st) + card curious" by (rule card_Un_le)
  also have "\<dots> \<le> 2 * f" using corrupted_bound[OF assms] curious_le by linarith
  finally show ?thesis .
qed

lemma exposure_le:
  assumes "card (exposed st s) \<le> f"
  shows "card {j. j < 3 * f + 1 \<and> (j \<in> corrupted st \<union> curious \<or> (j, s) \<in> shared st)} \<le> 2 * f"
proof -
  have fin: "finite (exposed st s \<union> curious)" using curious_fin by (simp add: exposed_def)
  have "card {j. j < 3 * f + 1 \<and> (j \<in> corrupted st \<union> curious \<or> (j, s) \<in> shared st)} \<le> card (exposed st s \<union> curious)"
    by (rule card_mono[OF fin]) (auto simp add: exposed_def)
  also have "\<dots> \<le> card (exposed st s) + card curious" by (rule card_Un_le)
  also have "\<dots> \<le> 2 * f" using assms curious_le by linarith
  finally show ?thesis .
qed

end

sublocale tske_release_after_decision \<subseteq> undecided: coupled_release keygen encaps decaps kem_key_gen
  "3 * f + 1" "2 * f" "shamir_share xs (2 * f)" slot_list cinit cstep "\<lambda>st. corrupted st \<union> curious" shared
  "\<lambda>st s. \<forall>j. s \<notin> decided st j"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case using corrupted_mono[of st e st'] by blast
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st) then show ?case by (rule colluders_le)
next
  case (4 st s) then show ?case using exposure_le[OF undecided_sealed(2)[of st s]] by simp
qed

sublocale tske_release_after_decision \<subseteq> otherwise: coupled_release_stable keygen encaps decaps kem_key_gen
  "3 * f + 1" "2 * f" "shamir_share xs (2 * f)" slot_list cinit cstep "\<lambda>st. corrupted st \<union> curious" shared
  "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case using corrupted_mono[of st e st'] by blast
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st) then show ?case by (rule colluders_le)
next
  case (4 st s)
  then obtain i s' where d: "s' \<in> decided st i" "conflict s s'" by blast
  show ?case by (rule exposure_le[OF conflicting_decision_seals(3)[OF 4(1) d later_refl]])
next
  case (5 st s e st')
  then show ?case using decided_stable[of st e st'] by blast
qed

context tske_release_after_decision
begin

text \<open>While no validator has decided the challenge slot. The adversary schedules the consensus,
  corrupts up to f validators adaptively, reads every share of its up to 2f validators and every
  share an honest validator has sent, and gets the secret key of every other slot. The game
  refuses a consensus step in which a validator decides the challenge slot.\<close>

theorem tske_sealed_while_undecided:
  "undecided.prot_adv True \<A> \<le> length slot_list * cca_adv (release_reduction (undecided.couple True \<A>))"
  by (rule undecided.coupled_secure)

text \<open>Once a conflicting slot is decided (the losing outcomes of a height), with no restriction
  on the schedule afterwards. This rests on agreement.\<close>

theorem tske_sealed_once_decided_otherwise:
  "otherwise.prot_adv False \<A> \<le> length slot_list * cca_adv (release_reduction (otherwise.couple True \<A>))"
  by (rule otherwise.coupled_secure_unchecked)

end

section \<open>With keys from the linear generation, and the hints named\<close>

text \<open>
  The same, with \<open>keygen\<close> the key generation above. The IND-CCA advantage on the right is then
  against a KEM whose public key holds each honest dealer's publication and whose secret key
  includes the adversary's chosen contributions.

  \<open>hint_adv\<close> is not a Hint-MLWE advantage: its distinguisher holds the decapsulation key, and
  the two theorems below are a triangle inequality that holds for every \<open>hs\<close>. The step to the
  Hint-MLWE game is at the level of IND-CPA, \<open>TSKE_KEM.cpa_hint_mlwe\<close>; the step from IND-CPA
  to IND-CCA (Fujisaki-Okamoto) is not formalized.

  \<open>hint_adv hs D\<close> is the advantage of D in telling a key pair of that generation from the same
  pair with the public key resampled by \<open>hs\<close> (a simulator of the dealers' publications that is
  given what it is applied to; the intended one keeps the slot's t and replaces the rest). In
  the theorems D is the IND-CCA experiment itself, run with bit b against the reduction.
\<close>

locale tske_dkg_release =
  tske_release_after_decision "dkg_keygen contrib h hpub hsec wt asec mk_ek sel" encaps decaps kem_key_gen f xs slot_list
    cinit cstep corrupted decided conflict shared curious
  for contrib :: "'x spmf"
    and h :: nat
    and hpub :: "'x \<Rightarrow> 'p"
    and hsec :: "'x \<Rightarrow> 'm::finite \<Rightarrow> 'f::{field,finite}"
    and wt :: "'p list \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> 'f"
    and asec :: "'p list \<Rightarrow> 'a \<Rightarrow> 'm \<Rightarrow> 'f"
    and mk_ek :: "'p list \<Rightarrow> 'a \<Rightarrow> 'ek"
    and sel :: "'p list \<Rightarrow> 'a"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and xs :: "'f list"
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared
    and curious
begin

definition sim_keygen :: "('ek \<Rightarrow> 'ek spmf) \<Rightarrow> ('ek \<times> ('m \<Rightarrow> 'f)) spmf" where
  "sim_keygen hs = do {
     (ek, dk) \<leftarrow> dkg_keygen contrib h hpub hsec wt asec mk_ek sel;
     ek' \<leftarrow> hs ek;
     return_spmf (ek', dk) }"

definition hint_adv :: "('ek \<Rightarrow> 'ek spmf) \<Rightarrow> ('ek \<times> ('m \<Rightarrow> 'f) \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "hint_adv hs D = dist_adv (dkg_keygen contrib h hpub hsec wt asec mk_ek sel) (sim_keygen hs) D"

lemma cca_hint_split:
  "cca_adv \<B> \<le> kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen \<B>
     + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True \<B>)
     + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False \<B>)"
  using cca_adv_randomness[where kg="\<lambda>x. x" and p="dkg_keygen contrib h hpub hsec wt asec mk_ek sel"
      and q="sim_keygen hs" and encaps=encaps and decaps=decaps and kem_key_gen=kem_key_gen and \<A>=\<B>]
  by (simp add: hint_adv_def)

theorem tske_sealed_while_undecided_hints:
  "undecided.prot_adv True \<A> \<le> length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen (release_reduction (undecided.couple True \<A>))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True (release_reduction (undecided.couple True \<A>)))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False (release_reduction (undecided.couple True \<A>))))"
proof -
  have "undecided.prot_adv True \<A> \<le> length slot_list * cca_adv (release_reduction (undecided.couple True \<A>))"
    by (rule tske_sealed_while_undecided)
  also have "\<dots> \<le> length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen (release_reduction (undecided.couple True \<A>))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True (release_reduction (undecided.couple True \<A>)))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False (release_reduction (undecided.couple True \<A>))))"
    by (rule mult_left_mono[OF cca_hint_split]) simp
  finally show ?thesis .
qed

theorem tske_sealed_once_decided_otherwise_hints:
  "otherwise.prot_adv False \<A> \<le> length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen (release_reduction (otherwise.couple True \<A>))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True (release_reduction (otherwise.couple True \<A>)))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False (release_reduction (otherwise.couple True \<A>))))"
proof -
  have "otherwise.prot_adv False \<A> \<le> length slot_list * cca_adv (release_reduction (otherwise.couple True \<A>))"
    by (rule tske_sealed_once_decided_otherwise)
  also have "\<dots> \<le> length slot_list *
     (kem.cca_adv (sim_keygen hs) encaps decaps kem_key_gen (release_reduction (otherwise.couple True \<A>))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen True (release_reduction (otherwise.couple True \<A>)))
      + hint_adv hs (cca_run (\<lambda>x. x) encaps decaps kem_key_gen False (release_reduction (otherwise.couple True \<A>))))"
    by (rule mult_left_mono[OF cca_hint_split]) simp
  finally show ?thesis .
qed

end

section \<open>The locales have instances\<close>

text \<open>The Tendermint model with f = 1 (four validators), degree 2, evaluation points 1 to 4 of
  GF(3329), two slots (the two values), and validator 0 curious. First with a trivial key, then
  with keys from the generation above: two honest dealers, each contributing one uniform field
  element x and publishing x + 1, and an adversary whose contribution is fixed.\<close>

lemma tske_release_after_decision_instance:
  "tske_release_after_decision (return_spmf ((), \<lambda>_ :: unit. 0 :: gf3329)) 1 (gf_points 4) [False, True]
     tinit (tstep 1 False) corr (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}) {0}"
  by (intro tske_release_after_decision.intro tske_release_after_decision_axioms.intro shamir_release.intro
      tm_release_after_decision) (simp_all add: gf_points)

lemma tske_dkg_release_instance:
  "tske_dkg_release (spmf_of_set (UNIV :: gf3329 set)) 2 (\<lambda>x. x + 1) (\<lambda>x (_ :: unit). x) (\<lambda>ps a j. 1)
     (\<lambda>ps (a :: gf3329) _. a) (\<lambda>ps a. (ps, a)) (\<lambda>ps. 0) 1 (gf_points 4) [False, True]
     tinit (tstep 1 False) corr (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}) {0}"
  by (intro tske_dkg_release.intro tske_release_after_decision.intro tske_release_after_decision_axioms.intro
      shamir_release.intro tm_release_after_decision) (simp_all add: gf_points lossless_dkg_keygen)

end
