theory Round_Joint_Release
  imports Round_Joint_Sim
begin

text \<open>
  The layer step of theory \<open>Round_Joint\<close>, part 3: the bound of one step by the one-layer
  theorem of theory \<open>Round_Layer\<close>, and the release theorem of the round-key construction with
  every term explicit.

  The statements are for \<open>spent\<close>: a dealer's granted pads of a round are gone once it has sent
  its layer of that round. Without it a dealer corrupted between its precommit and its decision
  hands over the pads of a layer it has sent, the reduction of the previous theory cannot
  answer (it does not have the layer game's pads), and the hybrids differ visibly because the
  sealing is committing.
\<close>

context round_joint
begin

section \<open>The world of the joint game, with one layer's draws made again\<close>

lemma wgen_redraw:
  fixes F :: "('sd::finite, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg::finite, 'kk) rworld \<Rightarrow> 'r spmf"
  assumes i0: "i0 < nn" and r0: "r0 < Rn"
  shows "bind_spmf wgen (\<lambda>W'. lwb nn (\<lambda>\<sigma> fp ft fk. F (mkw i0 r0 W' \<sigma> fp ft fk))) = bind_spmf wgen F"
proof -
  note One_nat_def [simp del]
  let ?Us = "iid nn (spmf_of_set (UNIV :: 'sd set))"
  let ?Ug = "iid nn (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) set))"
  let ?Up = "iid nn (spmf_of_set (UNIV :: ('sd \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Ut = "iid nn (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set))"
  let ?Uk = "spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'kk) set)"
  let ?S = "iid Rn ?Us" and ?G = "iid Rn ?Ug" and ?T = "iid Rn (iid nn ?Ut)" and ?K = "iid Rn (iid nn ?Uk)"
  let ?P = "\<lambda>j. j \<notin> Kz i0 r0"
  let ?g = "\<lambda>F :: 'sd \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f). padin (dl i0) \<circ> F"
  have re_s: "bind_spmf ?Us (\<lambda>row. bind_spmf ?Us (\<lambda>\<sigma>. return_spmf (pick ?P nn \<sigma> row))) = ?Us"
    by (simp add: iid_pick[where F = return_spmf])
  have re_g: "bind_spmf ?Ug (\<lambda>row. bind_spmf ?Up (\<lambda>fp. return_spmf (pick ?P nn (map ?g fp) row))) = ?Ug"
  proof -
    have "bind_spmf ?Ug (\<lambda>row. bind_spmf ?Up (\<lambda>fp. return_spmf (pick ?P nn (map ?g fp) row)))
        = bind_spmf ?Ug (\<lambda>row. bind_spmf ?Ug (\<lambda>fp'. return_spmf (pick ?P nn fp' row)))"
      by (rule bind_spmf_cong[OF refl]) (rule iid_padin)
    also have "\<dots> = ?Ug" by (simp add: iid_pick[where F = return_spmf])
    finally show ?thesis .
  qed
  have re_t: "bind_spmf (iid nn ?Ut) (\<lambda>row. bind_spmf ?Ut (\<lambda>ft. return_spmf (row[i0 := ft]))) = iid nn ?Ut"
    using iid_update_gen[OF i0, where q = ?Ut and q' = ?Ut and u = "\<lambda>x y. y"]
    by (simp add: bind_spmf_const lossless_weight_spmfD)
  have re_k: "bind_spmf (iid nn ?Uk) (\<lambda>row. bind_spmf ?Uk (\<lambda>fk. return_spmf (row[i0 := fk]))) = iid nn ?Uk"
    using iid_update_gen[OF i0, where q = ?Uk and q' = ?Uk and u = "\<lambda>x y. y"]
    by (simp add: bind_spmf_const lossless_weight_spmfD)
  have "bind_spmf wgen (\<lambda>W'. lwb nn (\<lambda>\<sigma> fp ft fk. F (mkw i0 r0 W' \<sigma> fp ft fk)))
      = bind_spmf ?S (\<lambda>sds. bind_spmf ?G (\<lambda>G. bind_spmf ?T (\<lambda>T. bind_spmf ?K (\<lambda>Kf.
          bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uk (\<lambda>fk.
            F (sds[r0 := pick ?P nn \<sigma> (sds ! r0)], G[r0 := pick ?P nn (map ?g fp) (G ! r0)],
               T[r0 := (T ! r0)[i0 := ft]], Kf[r0 := (Kf ! r0)[i0 := fk]])))))))))"
    by (simp add: wgen_def lwb_def bind_spmf_assoc mkw_def)
  also have "\<dots> = bind_spmf ?S (\<lambda>sds. bind_spmf ?G (\<lambda>G. bind_spmf ?T (\<lambda>T. bind_spmf ?K (\<lambda>Kf.
          bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft.
            F (sds[r0 := pick ?P nn \<sigma> (sds ! r0)], G[r0 := pick ?P nn (map ?g fp) (G ! r0)],
               T[r0 := (T ! r0)[i0 := ft]], Kf))))))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl],
        rule iid_update_bind3[OF r0 re_k])
  also have "\<dots> = bind_spmf ?S (\<lambda>sds. bind_spmf ?G (\<lambda>G. bind_spmf ?T (\<lambda>T. bind_spmf ?K (\<lambda>Kf.
          bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Up (\<lambda>fp.
            F (sds[r0 := pick ?P nn \<sigma> (sds ! r0)], G[r0 := pick ?P nn (map ?g fp) (G ! r0)], T, Kf)))))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule iid_update_bind3[OF r0 re_t])
  also have "\<dots> = bind_spmf ?S (\<lambda>sds. bind_spmf ?G (\<lambda>G. bind_spmf ?T (\<lambda>T. bind_spmf ?K (\<lambda>Kf.
          bind_spmf ?Us (\<lambda>\<sigma>. F (sds[r0 := pick ?P nn \<sigma> (sds ! r0)], G, T, Kf))))))"
    by (rule bind_spmf_cong[OF refl], rule iid_update_bind3[OF r0 re_g])
  also have "\<dots> = bind_spmf ?S (\<lambda>sds. bind_spmf ?G (\<lambda>G. bind_spmf ?T (\<lambda>T. bind_spmf ?K (\<lambda>Kf. F (sds, G, T, Kf)))))"
    by (rule iid_update_bind3[OF r0 re_s])
  also have "\<dots> = bind_spmf wgen F" by (simp add: wgen_def bind_spmf_assoc)
  finally show ?thesis .
qed

section \<open>The one-time game of the sealing\<close>

text \<open>The adversary names two payloads, then sees one of them sealed under a fresh uniform
  key, and guesses which.\<close>

definition sot_game :: "bool \<Rightarrow> ('sh option \<times> 'sh option \<times> 'st) spmf \<times> ('st \<Rightarrow> 'ct \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "sot_game bb B = bind_spmf (fst B) (\<lambda>(m0, m1, st).
     bind_spmf (spmf_of_set (UNIV :: 'kk set)) (\<lambda>ky. snd B st (seal ky (if bb then m1 else m0))))"

definition sot_adv :: "('sh option \<times> 'sh option \<times> 'st) spmf \<times> ('st \<Rightarrow> 'ct \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "sot_adv B = \<bar>spmf (sot_game True B) True - spmf (sot_game False B) True\<bar>"

text \<open>The one-time adversary for the layer numbered k (dealer \<open>k mod (3f+1)\<close>, round
  \<open>k div (3f+1)\<close>): it draws the slot keys and a world, names the dealer's share of \<open>vs\<close> and
  the constant, and runs the one-time reduction of theory \<open>Round_Layer\<close> for the adversary \<open>Rk\<close>
  of theory \<open>Round_Joint_Sim\<close> on the sealed payload.\<close>

definition seal_adv where
  "seal_adv k b A = (bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. return_spmf (Some (sh_of K vs ! (k mod nn)), None, (K, W')))),
      \<lambda>(K, W' :: ('sd::finite, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg::finite, 'kk) rworld) ct.
         otR TYPE('sd::finite) TYPE('tg::finite) (k mod nn) (k div nn) K W' b A ct)"

lemma f_keygen_ek:
  assumes K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots"
  shows "\<exists>dk. (ek_of K s, dk) \<in> set_spmf keygen"
proof -
  from K obtain ks where ks: "ks \<in> set_spmf (iid (length slot_list) key_and_shares)" and Kd: "K = map_of (zip slot_list ks)"
    by (auto simp add: f_keygen_def)
  have len: "length slot_list = length ks" using set_iid_length[OF ks] by simp
  from s obtain y where y: "K s = Some y" unfolding Kd using map_of_zip_is_Some[OF len, of s] by blast
  have "(s, y) \<in> set (zip slot_list ks)" using y unfolding Kd by (rule map_of_SomeD)
  then have "y \<in> set ks" by (rule set_zip_rightD)
  then have "y \<in> set_spmf key_and_shares" by (rule set_iid_nth[OF ks])
  then obtain ek dk sh where "y = (ek, dk, sh)" "(ek, dk) \<in> set_spmf keygen"
    by (auto simp add: key_and_shares_def)
  then show ?thesis using y by (auto simp add: ek_of_def)
qed

section \<open>The layer step\<close>

text \<open>
  For the layer numbered k, with \<open>spent\<close>, for a lossless adversary, a KEM whose encapsulation
  under a generated key and whose key generator terminate: the two hybrids that differ in the
  payload of that layer differ by at most the one-time advantage of \<open>seal_adv k b A\<close> against
  the sealing plus twice the guessing bound of \<open>layer_secrecy\<close>. The counts are of the queries
  that name this layer's hashes: pad-hash queries of the layer's round, tag-hash and key-hash
  queries of the layer's round and dealer. They may be made at any time, before or after the
  layer is sent.
\<close>

theorem layer_step_bound:
  fixes A :: "(bool, ('v event, 'v, 'c, 'sd::finite, 'm \<Rightarrow> 'f) jquery,
        (('ek, 'dk, 'sh, 'c, 'k) ranswer, 'sd, 'm \<Rightarrow> 'f, 'tg::finite, 'kk, 'lf, 'ct, 'lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) janswer) gpv"
  assumes k: "k < nn * Rn" and sp: spent and ll: "lossless_gpv \<I>_full A"
    and le: "\<And>ek dk. (ek, dk) \<in> set_spmf keygen \<Longrightarrow> lossless_spmf (encaps ek)" and lg: "lossless_spmf kem_key_gen"
    and qp: "interaction_bounded_by' (\<lambda>q. \<exists>j x. q = JPad (k div nn) j x) A qp"
    and qt: "interaction_bounded_by' (\<lambda>q. \<exists>j w. q = JTag (k div nn) (k mod nn) j w) A qt"
    and qk: "interaction_bounded_by' (\<lambda>q. \<exists>w. q = JKey (k div nn) (k mod nn) w) A qk"
  shows "layer_step k b A \<le> sot_adv (seal_adv k b A)
     + 2 * (real qk / real CARD('m \<Rightarrow> 'f) + (real nn * (real qt / real CARD('m \<Rightarrow> 'f)) + real nn * (real qp / real CARD('sd))))"
proof -
  define i0 where "i0 = k mod nn"
  define r0 where "r0 = k div nn"
  have i0: "i0 < nn" by (simp add: i0_def)
  have r0: "r0 < Rn" unfolding r0_def by (rule less_mult_imp_div_less) (use k in \<open>simp add: mult.commute\<close>)
  have kk: "k = r0 * nn + i0" unfolding i0_def r0_def by (rule div_mult_mod_eq[symmetric])
  have qp': "interaction_bounded_by' (\<lambda>q. \<exists>j x. q = JPad r0 j x) A qp" using qp by (simp add: r0_def)
  have qt': "interaction_bounded_by' (\<lambda>q. \<exists>j w. q = JTag r0 i0 j w) A qt" using qt by (simp add: r0_def i0_def)
  have qk': "interaction_bounded_by' (\<lambda>q. \<exists>w. q = JKey r0 i0 w) A qk" using qk by (simp add: r0_def i0_def)
  define Bq where "Bq = real qk / real CARD('m \<Rightarrow> 'f) + (real nn * (real qt / real CARD('m \<Rightarrow> 'f)) + real nn * (real qp / real CARD('sd)))"
  have B0: "0 \<le> Bq" unfolding Bq_def
    by (intro add_nonneg_nonneg mult_nonneg_nonneg divide_nonneg_nonneg) simp_all
  define mdx where "mdx bb = (\<lambda>p r. if p = i0 \<and> r = r0 then \<not> bb else hyb (r0 * nn + i0) p r)" for bb :: bool
  define S where "S bb = spmf (map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) (jrun (mdx bb) b A)) True" for bb
  have h1: "jgame (hyb k) True b A = jgame (mdx False) True b A"
    by (rule jgame_cong) (simp add: mdx_def hyb_def kk)
  have h2: "jgame (hyb (Suc k)) True b A = jgame (mdx True) True b A"
  proof (rule jgame_cong)
    fix p r assume p: "p < nn" and r: "r < Rn"
    show "hyb (Suc k) p r = mdx True p r"
    proof (cases "p = i0 \<and> r = r0")
      case True
      then show ?thesis by (simp add: mdx_def hyb_def kk)
    next
      case False
      have "r * nn + p \<noteq> r0 * nn + i0" using divmod_unique_nat[OF p i0, of r r0] False by auto
      then show ?thesis using False by (auto simp add: mdx_def hyb_def kk)
    qed
  qed
  have ag: "mdx False p r = mdx True p r" if "(p, r) \<noteq> (i0, r0)" for p r using that by (auto simp add: mdx_def)
  have "spmf (jgame (mdx False) True b A) True - spmf (jgame (mdx True) True b A) True = S False - S True"
    unfolding S_def by (rule step_snt) (rule ag)
  then have st: "layer_step k b A = \<bar>S False - S True\<bar>" by (simp add: layer_step_def h1 h2)
  have sa: "0 \<le> sot_adv (seal_adv k b A)" by (simp add: sot_adv_def)
  show ?thesis
  proof (cases "fullS i0 r0 x0")
    case True
    have g0: "gux i0 r0 x0" using True by (simp add: gux_def)
    have z: "S bb = 0" for bb
      unfolding S_def jrun_def map_bind_spmf o_def by (simp add: spmf_bind snt_zero[OF i0 g0])
    have "layer_step k b A = 0" using st z[of True] z[of False] by simp
    then show ?thesis using sa B0 unfolding Bq_def[symmetric] by linarith
  next
    case False
    have leK: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" if "K \<in> set_spmf f_keygen" for K
      using f_keygen_ek[OF that] le by blast
    have T: "\<bar>S bb - spmf (sot_game bb (seal_adv k b A)) True\<bar> \<le> Bq" for bb
    proof -
      let ?X = "\<lambda>K W. map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z)))
          (exec_gpv (jorc (mdx bb) True b K W) A (c0, (x0, {}, None)))"
      let ?OT = "\<lambda>K W'. bind_spmf (spmf_of_set UNIV) (\<lambda>ky. otR TYPE('sd) TYPE('tg) i0 r0 K W' b A (seal ky (if bb then None else Some (sh_of K vs ! i0))))"
      have e1: "bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W. ?X K W))
          = bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb))"
      proof (rule bind_spmf_cong[OF refl])
        fix K assume K: "K \<in> set_spmf f_keygen"
        have "bind_spmf wgen (\<lambda>W'. lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb)
            = bind_spmf wgen (\<lambda>W'. lwb nn (\<lambda>\<sigma> fp ft fk. ?X K (mkw i0 r0 W' \<sigma> fp ft fk)))"
        proof (rule bind_spmf_cong[OF refl])
          fix W' :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld"
          assume "W' \<in> set_spmf wgen"
          then have wf: "wfw W'" by (rule wgen_wfw)
          show "lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb = lwb nn (\<lambda>\<sigma> fp ft fk. ?X K (mkw i0 r0 W' \<sigma> fp ft fk))"
            unfolding mdx_def by (rule lgR_joint[OF i0 r0 False wf sp ll _ lg]) (rule leK[OF K])
        qed
        also have "\<dots> = bind_spmf wgen (\<lambda>W. ?X K W)" by (rule wgen_redraw[OF i0 r0])
        finally show "bind_spmf wgen (\<lambda>W. ?X K W) = bind_spmf wgen (\<lambda>W'. lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb)" by simp
      qed
      have 1: "S bb = spmf (bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb))) True"
        unfolding e1[symmetric] by (simp add: S_def jrun_def map_bind_spmf o_def)
      have 2: "\<bar>spmf (bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb))) True
            - spmf (bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. ?OT K W'))) True\<bar>
          \<le> spmf (bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. bdR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb))) True"
      proof (rule abs_bind_le)
        fix K assume K: "K \<in> set_spmf f_keygen"
        show "\<bar>spmf (bind_spmf wgen (\<lambda>W'. lgR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb)) True - spmf (bind_spmf wgen (\<lambda>W'. ?OT K W')) True\<bar>
            \<le> spmf (bind_spmf wgen (\<lambda>W'. bdR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb)) True"
          by (rule abs_bind_le) (rule lgR_bound(1)[OF i0 r0 False ll leK[OF K] lg qp' qt' qk'])
      qed
      have 3: "spmf (bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. bdR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb))) True \<le> Bq"
      proof (rule spmf_bind_le_const)
        fix K assume K: "K \<in> set_spmf f_keygen"
        show "spmf (bind_spmf wgen (\<lambda>W'. bdR TYPE('sd) TYPE('tg) i0 r0 K W' b A bb)) True \<le> Bq"
          unfolding Bq_def
          by (rule spmf_bind_le_const[OF _ B0[unfolded Bq_def]]) (rule lgR_bound(2)[OF i0 r0 False ll leK[OF K] lg qp' qt' qk'])
      qed (rule B0)
      have 4: "sot_game bb (seal_adv k b A) = bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W'. ?OT K W'))"
        unfolding i0_def r0_def by (simp add: sot_game_def seal_adv_def bind_spmf_assoc cong: if_cong)
      show ?thesis unfolding 1 4 using 2 3 by linarith
    qed
    show ?thesis unfolding st sot_adv_def Bq_def[symmetric] using T[of True] T[of False] by linarith
  qed
qed

section \<open>The release theorem of the round-key construction\<close>

text \<open>
  With \<open>spent\<close>. The adversary schedules the consensus, sees every honest layer of every round,
  queries the three hashes from the first step on, corrupts adaptively (up to f seats, any
  time), reads the seeds and shares its corruptions give, and is challenged on the key of the
  slot of \<open>vs\<close> once another value is decided. Its advantage is at most: for each of the
  (3f+1) Rn layers, the one-time advantages of two explicit adversaries against the sealing;
  (3f+1) Rn times four times the guessing bound of one layer; and the bound of the slot keys
  alone, the number of slots times the IND-CCA advantage of an explicit adversary against the
  KEM. \<open>qp\<close> bounds the pad-hash queries of any one round, \<open>qt\<close> the tag-hash queries of any one
  round and dealer, \<open>qk\<close> the key-hash queries of any one round and dealer.
\<close>

theorem round_key_release_bound:
  fixes A :: "(bool, ('v event, 'v, 'c, 'sd::finite, 'm \<Rightarrow> 'f) jquery,
        (('ek, 'dk, 'sh, 'c, 'k) ranswer, 'sd, 'm \<Rightarrow> 'f, 'tg::finite, 'kk, 'lf, 'ct, 'lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) janswer) gpv"
  assumes sp: spent and ll: "lossless_gpv \<I>_full A"
    and le: "\<And>ek dk. (ek, dk) \<in> set_spmf keygen \<Longrightarrow> lossless_spmf (encaps ek)" and lg: "lossless_spmf kem_key_gen"
    and qp: "\<And>k. k < nn * Rn \<Longrightarrow> interaction_bounded_by' (\<lambda>q. \<exists>j x. q = JPad (k div nn) j x) A qp"
    and qt: "\<And>k. k < nn * Rn \<Longrightarrow> interaction_bounded_by' (\<lambda>q. \<exists>j w. q = JTag (k div nn) (k mod nn) j w) A qt"
    and qk: "\<And>k. k < nn * Rn \<Longrightarrow> interaction_bounded_by' (\<lambda>q. \<exists>w. q = JKey (k div nn) (k mod nn) w) A qk"
  shows "rk_adv A \<le> (\<Sum>k<nn * Rn. sot_adv (seal_adv k True A) + sot_adv (seal_adv k False A))
     + real (nn * Rn) * (4 * (real qk / real CARD('m \<Rightarrow> 'f) + (real nn * (real qt / real CARD('m \<Rightarrow> 'f)) + real nn * (real qp / real CARD('sd)))))
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
proof -
  define Bq where "Bq = real qk / real CARD('m \<Rightarrow> 'f) + (real nn * (real qt / real CARD('m \<Rightarrow> 'f)) + real nn * (real qp / real CARD('sd)))"
  define N where "N = real (nn * Rn)"
  have s: "(\<Sum>k<nn * Rn. layer_step k bb A) \<le> (\<Sum>k<nn * Rn. sot_adv (seal_adv k bb A) + 2 * Bq)" for bb
    unfolding Bq_def by (rule sum_mono) (rule layer_step_bound[OF _ sp ll le lg qp qt qk], simp_all)
  have c: "(\<Sum>k<nn * Rn. sot_adv (seal_adv k bb A) + 2 * Bq) = (\<Sum>k<nn * Rn. sot_adv (seal_adv k bb A)) + N * (2 * Bq)" for bb
    by (simp add: sum.distrib N_def)
  have d: "(\<Sum>k<nn * Rn. sot_adv (seal_adv k True A) + sot_adv (seal_adv k False A))
      = (\<Sum>k<nn * Rn. sot_adv (seal_adv k True A)) + (\<Sum>k<nn * Rn. sot_adv (seal_adv k False A))"
    by (simp add: sum.distrib)
  have e: "N * (2 * Bq) + N * (2 * Bq) = N * (4 * Bq)" by (simp add: algebra_simps)
  show ?thesis unfolding Bq_def[symmetric] N_def[symmetric] d
    using round_key_release_steps[of A] s[of True] s[of False] c[of True] c[of False] e by linarith
qed

end

end
