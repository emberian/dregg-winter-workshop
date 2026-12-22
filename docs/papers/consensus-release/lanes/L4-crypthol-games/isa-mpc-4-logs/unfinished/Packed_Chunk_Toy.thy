theory Packed_Chunk_Toy
  imports Packed_Chunk
begin

text \<open>
  An instance of \<open>packed_session\<close> and of \<open>packed_chunk\<close> at toy numbers, on the toy core
  session: four members, degree 1, three slot points (the fifth, sixth and seventh points of
  the field's point list, so that none is a member's point), privacy \<open>\<tau> = 1\<close>, one stored
  block per key, three keys in one session.

  The squaring step here is not the code's: the bit candidates are the bit vectors themselves
  (\<open>bsh\<close> is the identity on the share and there is no public data). It shows that the
  assumptions of the two locales can be met together, with three keys on one sharing.
\<close>

definition tbs :: "gf3329 list" where "tbs = drop 4 (gf_points 7)"

lemma tbs_len: "length tbs = 3"
  by (simp add: tbs_def gf_points_def)

lemma tbs_points: "distinct (tbs @ gf_points 4)"
proof -
  have g: "distinct (gf_points 7)" by (rule gf_points(1)) simp
  have t4: "gf_points 4 = take 4 (gf_points 7)" by (simp add: gf_points_def take_map)
  have dj: "set (take 4 (gf_points 7)) \<inter> set (drop 4 (gf_points 7)) = {}"
    by (rule set_take_disj_set_drop_if_distinct[OF g]) simp
  show ?thesis unfolding tbs_def t4 using g dj by (simp add: Int_commute)
qed

lemma toy_split:
  "map_spmf (\<lambda>s. ((), map ((!) s) [0..<k])) (iid k B) = pair_spmf (return_spmf ()) (iid k B)"
proof -
  have "map_spmf (\<lambda>s. ((), map ((!) s) [0..<k])) (iid k B) = map_spmf (\<lambda>s. ((), s)) (iid k B)"
  proof (rule map_spmf_cong[OF refl])
    fix s assume "s \<in> set_spmf (iid k B)"
    then have "length s = k" by (rule set_iid_length)
    then show "((), map ((!) s) [0..<k]) = ((), s)" using map_nth[of s] by simp
  qed
  also have "\<dots> = pair_spmf (return_spmf ()) (iid k B)"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
  finally show ?thesis .
qed

global_interpretation toy_packed: packed_chunk "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]"
  1 tbs 1 "\<lambda>s :: unit \<Rightarrow> gf3329. [s]"
  "iid (length tbs) (iid (length [False, True]) coin_spmf)"
  "\<lambda>sec. map (\<lambda>u. core_session.bvec [False, True] (sec ! u)) [0..<length tbs]"
  "\<lambda>_. ()" "\<lambda>sec u. sec ! u" "\<lambda>(y :: unit) (x :: gf3329) xv. xv" "return_spmf ()" "Suc 0"
  apply unfold_locales
             apply (simp_all add: tbs_points tbs_len lossless_iid toy_split numeral_3_eq_3)
  apply (rule pdeg_mono[OF pdeg_pev])
  apply simp
  done

theorem toy_packed_real_is_ideal:
  "toy_packed.ch.real_game b \<sigma> \<A> = toy_packed.pr.release_game b (toy_packed.ch.sim \<sigma> \<A>)"
  by (rule toy_packed.packed_chunk_real_is_ideal)

end
