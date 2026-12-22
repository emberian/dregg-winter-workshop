theory Packed_Storage
  imports Packed_Sharing
begin

text \<open>
  The storage step of the packed key generation (\<open>packed.rs\<close>: rounds \<open>TSend\<close>, \<open>TReturn\<close> and the
  first part of \<open>Commit\<close>), for one tile, as one distribution.

  A tile has \<open>l_s\<close> rows; a row is a packed sharing with one slot per key. In this theory the rows
  of a tile are one polynomial \<open>S\<close> whose values are vectors over the rows (\<open>'r\<close>), with slot points
  \<open>beta u\<close> for the keys \<open>u\<close>. The dealt triple of the tile (family \<open>FTILE\<close>) has three components:
  \<^item> \<open>Mc\<close>: one polynomial with as many coefficients as \<open>S\<close> (degree \<open>D_c\<close>), free;
  \<^item> the polynomial of degree D with the slot values of \<open>Mc\<close> and the values \<open>Df\<close> at the points
    \<open>ps\<close> of its free members (\<open>bcomp\<close>);
  \<^item> per key the polynomial of degree \<open>D_s\<close> whose slot \<open>r\<close> (at \<open>betas r\<close>) is slot \<open>u\<close> of row \<open>r\<close> of
    \<open>Mc\<close>, with the values \<open>Ef\<close> at the points \<open>qs\<close> of its free members (\<open>ccomp\<close>, one polynomial
    with values that are vectors over the keys).
  \<open>tile_gen\<close> draws \<open>Mc\<close>, \<open>Df\<close>, \<open>Ef\<close> uniformly: the triple as an honest dealing gives it.

  \<open>TSend\<close>: \<open>D_c + 1\<close> members send their share of \<open>S + Mc\<close> to the king, which so reads the whole
  polynomial \<open>padd S Mc\<close>. \<open>TReturn\<close>: the king sends member x the interpolant of the slot values of
  each row at x and the interpolant of each key's column at x. \<open>Commit\<close>: the member subtracts
  its shares of the second and third component (\<open>red\<close>: the reduced rows, \<open>sto\<close>: the stored
  blocks).

  \<^item> \<open>storage_step_law\<close>: what the king reads, the reduced rows and the stored blocks are
    independent: a uniform polynomial, the fresh sharing of degree D of the slot values of the
    rows, and the fresh sharing of degree \<open>D_s\<close> of the columns.
  \<^item> \<open>storage_values_uniform\<close>: what the king reads together with the reduced rows of any
    \<open>length ps\<close> members and the stored blocks of any \<open>length qs\<close> members is uniform, whatever
    \<open>S\<close> is.
  \<^item> \<open>view_sim\<close>, \<open>storage_sim\<close>: the view of a set of members that contains the king (what the
    king reads and those members' shares of all three components of the triple) is a function
    of what the king reads, of their own shares of \<open>S\<close> and of their own reduced rows and stored
    blocks; so the real step is the ideal one (fresh sharings of the slot values) with that view
    computed from it.
  \<^item> \<open>storage_view_law\<close>, \<open>storage_view_private\<close>: for a set of at most \<open>length ps\<close> and at most
    \<open>length qs\<close> members, that view has the same distribution for any two \<open>S\<close> of which the set
    holds the same shares.
\<close>

definition padd :: "('m \<Rightarrow> 'f::field) list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "padd S Mc = map2 (\<lambda>s c. \<lambda>m. s m + c m) S Mc"

lemma pev_padd: "length S = length Mc \<Longrightarrow> pev (padd S Mc) x = (\<lambda>m. pev S x m + pev Mc x m)"
  unfolding padd_def by (rule pev_add)

locale storage =
  fixes \<beta> :: "'u::finite \<Rightarrow> 'f::{field,finite}" and ul :: "'u list"
    and \<beta>s :: "'r::finite \<Rightarrow> 'f" and rl :: "'r list"
    and ps qs :: "'f list"
  assumes rows_pts: "distinct (map \<beta> ul @ ps)"
    and cols_pts: "distinct (map \<beta>s rl @ qs)"
begin

abbreviation bs :: "'f list" where "bs \<equiv> map \<beta> ul"
abbreviation cs :: "'f list" where "cs \<equiv> map \<beta>s rl"

sublocale rp: ppts bs ps by unfold_locales (rule rows_pts)
sublocale cp: ppts cs qs by unfold_locales (rule cols_pts)

lemma distinct_bs: "distinct bs" using rows_pts by (simp only: distinct_append)
lemma distinct_cs: "distinct cs" using cols_pts by (simp only: distinct_append)

text \<open>The slot values of the columns of a polynomial of rows: slot r of the columns' polynomial
  is, per key u, slot u of row r.\<close>

definition cslots :: "('f \<Rightarrow> 'r \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'f) list" where
  "cslots F = map (\<lambda>r. \<lambda>u. F (\<beta> u) r) rl"

lemma length_cslots: "length (cslots F) = length cs" by (simp add: cslots_def)

definition bcomp :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list" where
  "bcomp Mc Df = fsh bs ps (map (pev Mc) bs) Df"

definition ccomp :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list" where
  "ccomp Mc Ef = fsh cs qs (cslots (pev Mc)) Ef"

definition red :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> 'f \<Rightarrow> 'r \<Rightarrow> 'f" where
  "red S Mc Df = (\<lambda>x. \<lambda>r. lint bs (map (pev (padd S Mc)) bs) x r - pev (bcomp Mc Df) x r)"

definition sto :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list \<Rightarrow> 'f \<Rightarrow> 'u \<Rightarrow> 'f" where
  "sto S Mc Ef = (\<lambda>x. \<lambda>u. lint cs (cslots (pev (padd S Mc))) x u - pev (ccomp Mc Ef) x u)"

text \<open>The triple, and what the step gives: what the king reads, the reduced rows, the stored
  blocks (as functions of a member's point).\<close>

definition tile_gen :: "nat \<Rightarrow> (('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list) spmf" where
  "tile_gen N = pair_spmf (iid N (spmf_of_set UNIV))
     (pair_spmf (iid (length ps) (spmf_of_set UNIV)) (iid (length qs) (spmf_of_set UNIV)))"

definition outs :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list
    \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('f \<Rightarrow> 'r \<Rightarrow> 'f) \<times> ('f \<Rightarrow> 'u \<Rightarrow> 'f)" where
  "outs S z = (case z of (Mc, Df, Ef) \<Rightarrow> (padd S Mc, red S Mc Df, sto S Mc Ef))"

definition fresh_rows :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('f \<Rightarrow> 'r \<Rightarrow> 'f) spmf" where
  "fresh_rows S = map_spmf (\<lambda>vs. pev (fsh bs ps (map (pev S) bs) vs)) (iid (length ps) (spmf_of_set UNIV))"

definition fresh_cols :: "('r \<Rightarrow> 'f) list \<Rightarrow> ('f \<Rightarrow> 'u \<Rightarrow> 'f) spmf" where
  "fresh_cols S = map_spmf (\<lambda>ws. pev (fsh cs qs (cslots (pev S)) ws)) (iid (length qs) (spmf_of_set UNIV))"

lemma row_diff:
  fixes S Mc :: "('r \<Rightarrow> 'f) list"
  assumes "length S = length Mc"
  shows "map2 (\<lambda>w c. \<lambda>m. w m - c m) (map (pev (padd S Mc)) bs) (map (pev Mc) bs) = map (pev S) bs"
proof (rule nth_equalityI)
  show "length (map2 (\<lambda>w c. \<lambda>m. w m - c m) (map (pev (padd S Mc)) bs) (map (pev Mc) bs)) = length (map (pev S) bs)"
    by simp
  fix i assume "i < length (map2 (\<lambda>w c. \<lambda>m. w m - c m) (map (pev (padd S Mc)) bs) (map (pev Mc) bs))"
  then have i: "i < length ul" by simp
  show "map2 (\<lambda>w c. \<lambda>m. w m - c m) (map (pev (padd S Mc)) bs) (map (pev Mc) bs) ! i = map (pev S) bs ! i"
    using i by (simp add: pev_padd[OF assms])
qed

lemma col_diff:
  fixes S Mc :: "('r \<Rightarrow> 'f) list"
  assumes "length S = length Mc"
  shows "map2 (\<lambda>w c. \<lambda>m. w m - c m) (cslots (pev (padd S Mc))) (cslots (pev Mc)) = cslots (pev S)"
proof (rule nth_equalityI)
  show "length (map2 (\<lambda>w c. \<lambda>m. w m - c m) (cslots (pev (padd S Mc))) (cslots (pev Mc))) = length (cslots (pev S))"
    by (simp add: cslots_def)
  fix i assume "i < length (map2 (\<lambda>w c. \<lambda>m. w m - c m) (cslots (pev (padd S Mc))) (cslots (pev Mc)))"
  then have i: "i < length rl" by (simp add: cslots_def)
  show "map2 (\<lambda>w c. \<lambda>m. w m - c m) (cslots (pev (padd S Mc))) (cslots (pev Mc)) ! i = cslots (pev S) ! i"
    using i by (simp add: cslots_def pev_padd[OF assms])
qed

lemma red_law:
  fixes S Mc :: "('r \<Rightarrow> 'f) list"
  assumes "length S = length Mc"
  shows "map_spmf (red S Mc) (iid (length ps) (spmf_of_set UNIV)) = fresh_rows S"
proof -
  have "map_spmf (\<lambda>Df. \<lambda>x. \<lambda>m. lint bs (map (pev (padd S Mc)) bs) x m - pev (fsh bs ps (map (pev Mc) bs) Df) x m)
          (iid (length ps) (spmf_of_set UNIV))
      = map_spmf (\<lambda>vs. pev (fsh bs ps (map2 (\<lambda>w c. \<lambda>m. w m - c m) (map (pev (padd S Mc)) bs) (map (pev Mc) bs)) vs))
          (iid (length ps) (spmf_of_set UNIV))"
    by (rule rp.fresh_from_masked[OF _ _ distinct_bs]) simp_all
  then show ?thesis by (simp only: row_diff[OF assms] red_def[abs_def] bcomp_def fresh_rows_def)
qed

lemma sto_law:
  fixes S Mc :: "('r \<Rightarrow> 'f) list"
  assumes "length S = length Mc"
  shows "map_spmf (sto S Mc) (iid (length qs) (spmf_of_set UNIV)) = fresh_cols S"
proof -
  have "map_spmf (\<lambda>Ef. \<lambda>x. \<lambda>m. lint cs (cslots (pev (padd S Mc))) x m - pev (fsh cs qs (cslots (pev Mc)) Ef) x m)
          (iid (length qs) (spmf_of_set UNIV))
      = map_spmf (\<lambda>vs. pev (fsh cs qs (map2 (\<lambda>w c. \<lambda>m. w m - c m) (cslots (pev (padd S Mc))) (cslots (pev Mc))) vs))
          (iid (length qs) (spmf_of_set UNIV))"
    by (rule cp.fresh_from_masked[OF length_cslots length_cslots distinct_cs])
  then show ?thesis by (simp only: col_diff[OF assms] sto_def[abs_def] ccomp_def fresh_cols_def)
qed

lemma tile_gen_length:
  assumes "z \<in> set_spmf (tile_gen N)"
  shows "length (fst z) = N"
proof -
  obtain Mc Df Ef where e: "z = (Mc, Df, Ef)" by (cases z)
  have "Mc \<in> set_spmf (iid N (spmf_of_set UNIV))" using assms e by (simp add: tile_gen_def)
  then have "length Mc = N" by (rule set_iid_length)
  then show ?thesis using e by simp
qed

subsection \<open>The law of the step\<close>

theorem storage_step_law:
  fixes S :: "('r \<Rightarrow> 'f) list"
  shows "map_spmf (outs S) (tile_gen (length S))
       = pair_spmf (iid (length S) (spmf_of_set UNIV)) (pair_spmf (fresh_rows S) (fresh_cols S))"
proof -
  let ?IN = "iid (length S) (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set))"
  let ?Ip = "iid (length ps) (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set))"
  let ?Iq = "iid (length qs) (spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set))"
  let ?FR = "fresh_rows S" and ?FS = "fresh_cols S"
  have kr: "map_spmf (padd S) ?IN = ?IN"
    unfolding padd_def[abs_def] by (rule king_reads_uniform[OF refl])
  have "map_spmf (outs S) (tile_gen (length S))
      = bind_spmf ?IN (\<lambda>Mc. bind_spmf ?Ip (\<lambda>Df. bind_spmf ?Iq (\<lambda>Ef. return_spmf (padd S Mc, red S Mc Df, sto S Mc Ef))))"
    by (simp add: tile_gen_def outs_def pair_spmf_alt_def map_bind_spmf o_def)
  also have "\<dots> = bind_spmf ?IN (\<lambda>Mc. bind_spmf ?FR (\<lambda>R. bind_spmf ?FS (\<lambda>St. return_spmf (padd S Mc, R, St))))"
  proof (rule bind_spmf_cong[OF refl])
    fix Mc assume "Mc \<in> set_spmf ?IN"
    then have "length Mc = length S" by (rule set_iid_length)
    then have l: "length S = length Mc" by simp
    have "bind_spmf ?Ip (\<lambda>Df. bind_spmf ?Iq (\<lambda>Ef. return_spmf (padd S Mc, red S Mc Df, sto S Mc Ef)))
        = bind_spmf (map_spmf (red S Mc) ?Ip) (\<lambda>R. bind_spmf (map_spmf (sto S Mc) ?Iq) (\<lambda>St. return_spmf (padd S Mc, R, St)))"
      by (simp add: bind_map_spmf o_def)
    then show "bind_spmf ?Ip (\<lambda>Df. bind_spmf ?Iq (\<lambda>Ef. return_spmf (padd S Mc, red S Mc Df, sto S Mc Ef)))
        = bind_spmf ?FR (\<lambda>R. bind_spmf ?FS (\<lambda>St. return_spmf (padd S Mc, R, St)))"
      by (simp only: red_law[OF l] sto_law[OF l])
  qed
  also have "\<dots> = bind_spmf (map_spmf (padd S) ?IN) (\<lambda>M. bind_spmf ?FR (\<lambda>R. bind_spmf ?FS (\<lambda>St. return_spmf (M, R, St))))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?IN (\<lambda>M. bind_spmf ?FR (\<lambda>R. bind_spmf ?FS (\<lambda>St. return_spmf (M, R, St))))"
    by (simp only: kr)
  also have "\<dots> = pair_spmf ?IN (pair_spmf ?FR ?FS)"
    by (simp add: pair_spmf_alt_def)
  finally show ?thesis .
qed

text \<open>What any \<open>length ps\<close> members hold of the reduced rows and any \<open>length qs\<close> members of the
  stored blocks, with all the king reads: uniform, whatever the rows are.\<close>

theorem storage_values_uniform:
  fixes S :: "('r \<Rightarrow> 'f) list"
  assumes xr: "distinct (bs @ xr)" "length xr = length ps" and xq: "distinct (cs @ xq)" "length xq = length qs"
  shows "map_spmf (\<lambda>z. case outs S z of (M, R, St) \<Rightarrow> (M, map R xr, map St xq)) (tile_gen (length S))
       = tile_gen (length S)"
proof -
  let ?g = "map_prod (\<lambda>R :: 'f \<Rightarrow> 'r \<Rightarrow> 'f. map R xr) (\<lambda>St :: 'f \<Rightarrow> 'u \<Rightarrow> 'f. map St xq)"
  have a: "map_spmf (\<lambda>R. map R xr) (fresh_rows S) = iid (length ps) (spmf_of_set UNIV)"
    unfolding fresh_rows_def spmf.map_comp o_def by (rule rp.fsh_at_uniform[OF xr]) simp
  have b: "map_spmf (\<lambda>St. map St xq) (fresh_cols S) = iid (length qs) (spmf_of_set UNIV)"
    unfolding fresh_cols_def spmf.map_comp o_def by (rule cp.fsh_at_uniform[OF xq length_cslots])
  have f: "(\<lambda>z. case outs S z of (M, R, St) \<Rightarrow> (M, map R xr, map St xq)) = (\<lambda>z. apsnd ?g (outs S z))"
    by (rule ext) (simp split: prod.split)
  have "map_spmf (\<lambda>z. apsnd ?g (outs S z)) (tile_gen (length S)) = map_spmf (apsnd ?g) (map_spmf (outs S) (tile_gen (length S)))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = pair_spmf (iid (length S) (spmf_of_set UNIV)) (map_spmf ?g (pair_spmf (fresh_rows S) (fresh_cols S)))"
    by (simp only: storage_step_law pair_map_spmf2)
  also have "\<dots> = pair_spmf (iid (length S) (spmf_of_set UNIV))
        (pair_spmf (map_spmf (\<lambda>R. map R xr) (fresh_rows S)) (map_spmf (\<lambda>St. map St xq) (fresh_cols S)))"
    by (simp only: pair_map_spmf)
  also have "\<dots> = tile_gen (length S)" by (simp only: a b tile_gen_def)
  finally show ?thesis by (simp only: f)
qed

subsection \<open>The view of a set of members that contains the king\<close>

text \<open>
  \<open>rview S xc\<close>: what the king reads, and the shares of the three components of the triple held
  by the members at the points \<open>xc\<close>. (What those members receive in \<open>TReturn\<close> is a function of
  what the king reads; their shares of \<open>S\<close> they had before.) \<open>sview\<close> computes the same from what
  the king reads, their shares \<open>sc\<close> of \<open>S\<close>, and their own reduced rows \<open>rv\<close> and stored blocks
  \<open>sv\<close>.
\<close>

definition rview :: "('r \<Rightarrow> 'f) list \<Rightarrow> 'f list \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list
    \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list" where
  "rview S xc z = (case z of (Mc, Df, Ef) \<Rightarrow>
     (padd S Mc, map (pev Mc) xc, map (pev (bcomp Mc Df)) xc, map (pev (ccomp Mc Ef)) xc))"

definition sview :: "'f list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list
    \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list" where
  "sview xc sc M rv sv =
     (M,
      map (\<lambda>i. \<lambda>r. pev M (xc ! i) r - (sc ! i) r) [0..<length xc],
      map (\<lambda>i. \<lambda>r. lint bs (map (pev M) bs) (xc ! i) r - (rv ! i) r) [0..<length xc],
      map (\<lambda>i. \<lambda>u. lint cs (cslots (pev M)) (xc ! i) u - (sv ! i) u) [0..<length xc])"

lemma view_sim:
  fixes S Mc :: "('r \<Rightarrow> 'f) list"
  assumes l: "length S = length Mc"
  shows "rview S xc (Mc, Df, Ef)
       = sview xc (map (pev S) xc) (padd S Mc) (map (red S Mc Df) xc) (map (sto S Mc Ef) xc)"
proof -
  have 1: "map (pev Mc) xc = map (\<lambda>i. \<lambda>r. pev (padd S Mc) (xc ! i) r - (map (pev S) xc ! i) r) [0..<length xc]"
  proof (rule nth_equalityI)
    show "length (map (pev Mc) xc) = length (map (\<lambda>i. \<lambda>r. pev (padd S Mc) (xc ! i) r - (map (pev S) xc ! i) r) [0..<length xc])"
      by simp
    fix i assume "i < length (map (pev Mc) xc)"
    then have i: "i < length xc" by simp
    show "map (pev Mc) xc ! i = map (\<lambda>i. \<lambda>r. pev (padd S Mc) (xc ! i) r - (map (pev S) xc ! i) r) [0..<length xc] ! i"
      using i by (simp add: pev_padd[OF l] fun_eq_iff)
  qed
  have 2: "map (pev (bcomp Mc Df)) xc
      = map (\<lambda>i. \<lambda>r. lint bs (map (pev (padd S Mc)) bs) (xc ! i) r - (map (red S Mc Df) xc ! i) r) [0..<length xc]"
  proof (rule nth_equalityI)
    show "length (map (pev (bcomp Mc Df)) xc)
        = length (map (\<lambda>i. \<lambda>r. lint bs (map (pev (padd S Mc)) bs) (xc ! i) r - (map (red S Mc Df) xc ! i) r) [0..<length xc])"
      by simp
    fix i assume "i < length (map (pev (bcomp Mc Df)) xc)"
    then have i: "i < length xc" by simp
    show "map (pev (bcomp Mc Df)) xc ! i
        = map (\<lambda>i. \<lambda>r. lint bs (map (pev (padd S Mc)) bs) (xc ! i) r - (map (red S Mc Df) xc ! i) r) [0..<length xc] ! i"
      using i by (simp add: red_def fun_eq_iff)
  qed
  have 3: "map (pev (ccomp Mc Ef)) xc
      = map (\<lambda>i. \<lambda>u. lint cs (cslots (pev (padd S Mc))) (xc ! i) u - (map (sto S Mc Ef) xc ! i) u) [0..<length xc]"
  proof (rule nth_equalityI)
    show "length (map (pev (ccomp Mc Ef)) xc)
        = length (map (\<lambda>i. \<lambda>u. lint cs (cslots (pev (padd S Mc))) (xc ! i) u - (map (sto S Mc Ef) xc ! i) u) [0..<length xc])"
      by simp
    fix i assume "i < length (map (pev (ccomp Mc Ef)) xc)"
    then have i: "i < length xc" by simp
    show "map (pev (ccomp Mc Ef)) xc ! i
        = map (\<lambda>i. \<lambda>u. lint cs (cslots (pev (padd S Mc))) (xc ! i) u - (map (sto S Mc Ef) xc ! i) u) [0..<length xc] ! i"
      using i by (simp add: sto_def fun_eq_iff)
  qed
  show ?thesis unfolding rview_def sview_def prod.case by (simp only: 1 2 3)
qed

text \<open>The real step is the ideal one with the view computed from it: fresh sharings of the slot
  values for everyone, a uniform polynomial for the king, and the triple shares of the members
  at \<open>xc\<close> determined by those and by their shares of \<open>S\<close>.\<close>

theorem storage_sim:
  fixes S :: "('r \<Rightarrow> 'f) list"
  shows "map_spmf (\<lambda>z. (rview S xc z, snd (outs S z))) (tile_gen (length S))
       = map_spmf (\<lambda>y. case y of (M, R, St) \<Rightarrow> (sview xc (map (pev S) xc) M (map R xc) (map St xc), R, St))
           (pair_spmf (iid (length S) (spmf_of_set UNIV)) (pair_spmf (fresh_rows S) (fresh_cols S)))"
proof -
  let ?h = "\<lambda>y :: ('r \<Rightarrow> 'f) list \<times> ('f \<Rightarrow> 'r \<Rightarrow> 'f) \<times> ('f \<Rightarrow> 'u \<Rightarrow> 'f).
      case y of (M, R, St) \<Rightarrow> (sview xc (map (pev S) xc) M (map R xc) (map St xc), R, St)"
  have "map_spmf (\<lambda>z. (rview S xc z, snd (outs S z))) (tile_gen (length S))
      = map_spmf (\<lambda>z. ?h (outs S z)) (tile_gen (length S))"
  proof (rule map_spmf_cong[OF refl])
    fix z assume z: "z \<in> set_spmf (tile_gen (length S))"
    obtain Mc Df Ef where e: "z = (Mc, Df, Ef)" by (cases z)
    have l: "length S = length Mc" using tile_gen_length[OF z] e by simp
    show "(rview S xc z, snd (outs S z)) = ?h (outs S z)"
      unfolding e by (simp add: view_sim[OF l] outs_def)
  qed
  also have "\<dots> = map_spmf ?h (map_spmf (outs S) (tile_gen (length S)))"
    by (simp add: spmf.map_comp o_def)
  finally show ?thesis by (simp only: storage_step_law)
qed

text \<open>
  The view alone, for members at the points \<open>xc\<close> that are among \<open>length ps\<close> points off the row
  slots and among \<open>length qs\<close> points off the column slots (in the code: at most \<open>tau\<close> and at most
  f members): it is computed from uniform values and their shares of \<open>S\<close>.
\<close>

theorem storage_view_law:
  fixes S :: "('r \<Rightarrow> 'f) list"
  assumes xr: "distinct (bs @ xc @ xr')" "length (xc @ xr') = length ps"
    and xq: "distinct (cs @ xc @ xq')" "length (xc @ xq') = length qs"
  shows "map_spmf (rview S xc) (tile_gen (length S))
       = map_spmf (\<lambda>y. case y of (M, vr, vq) \<Rightarrow> sview xc (map (pev S) xc) M (take (length xc) vr) (take (length xc) vq))
           (tile_gen (length S))"
proof -
  let ?k = "\<lambda>y :: ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list.
      case y of (M, vr, vq) \<Rightarrow> sview xc (map (pev S) xc) M (take (length xc) vr) (take (length xc) vq)"
  let ?p = "\<lambda>z. case outs S z of (M, R, St) \<Rightarrow> (M, map R (xc @ xr'), map St (xc @ xq'))"
  have "map_spmf (rview S xc) (tile_gen (length S)) = map_spmf (\<lambda>z. ?k (?p z)) (tile_gen (length S))"
  proof (rule map_spmf_cong[OF refl])
    fix z assume z: "z \<in> set_spmf (tile_gen (length S))"
    obtain Mc Df Ef where e: "z = (Mc, Df, Ef)" by (cases z)
    have l: "length S = length Mc" using tile_gen_length[OF z] e by simp
    show "rview S xc z = ?k (?p z)"
      unfolding e by (simp add: view_sim[OF l] outs_def)
  qed
  also have "\<dots> = map_spmf ?k (map_spmf ?p (tile_gen (length S)))"
    by (simp add: spmf.map_comp o_def)
  finally show ?thesis by (simp only: storage_values_uniform[OF xr xq])
qed

corollary storage_view_private:
  fixes S S' :: "('r \<Rightarrow> 'f) list"
  assumes xr: "distinct (bs @ xc @ xr')" "length (xc @ xr') = length ps"
    and xq: "distinct (cs @ xc @ xq')" "length (xc @ xq') = length qs"
    and len: "length S = length S'"
    and same: "map (pev S) xc = map (pev S') xc"
  shows "map_spmf (rview S xc) (tile_gen (length S)) = map_spmf (rview S' xc) (tile_gen (length S'))"
proof -
  have "map_spmf (rview S xc) (tile_gen (length S))
      = map_spmf (\<lambda>y. case y of (M, vr, vq) \<Rightarrow> sview xc (map (pev S) xc) M (take (length xc) vr) (take (length xc) vq))
          (tile_gen (length S))"
    by (rule storage_view_law[OF xr xq])
  also have "\<dots> = map_spmf (\<lambda>y. case y of (M, vr, vq) \<Rightarrow> sview xc (map (pev S') xc) M (take (length xc) vr) (take (length xc) vq))
          (tile_gen (length S'))"
    by (simp only: len same)
  also have "\<dots> = map_spmf (rview S' xc) (tile_gen (length S'))"
    by (rule storage_view_law[OF xr xq, symmetric])
  finally show ?thesis .
qed

end

section \<open>The three check values of the storage step\<close>

text \<open>
  Values 2, 3 and 4 of a member's check post (\<open>phi_in\<close>, \<open>phi_red\<close>, \<open>phi_out\<close> in \<open>Round::Check\<close>):
  the combination, with the tile weights of coin 0, of the member's shares of the rows as sent,
  of the reduced rows and of the stored blocks, each with the weights \<open>theta\<close> or \<open>psi\<close> inside a
  tile, plus the same combination of its shares of one more dealt triple that nothing else uses
  (the blind tile; in the code it has entries in the challenge field, as do the weights, and
  this section is over that field).

  In a run in which the kings did what the step prescribes, the three weighted sums over the
  tiles are the three components of a triple \<open>x\<close> of the same linked shape (\<open>btriple x\<close>: the rows
  \<open>X\<close>, a polynomial of degree D with their slot values, a polynomial of degree \<open>D_s\<close> with their
  columns), because the shape is linear. All three posted values are functions of that triple
  plus the blind triple.

  \<^item> \<open>blinded_triple_law\<close>: the sum of \<open>x\<close> and the blind triple is distributed as the blind
    triple, whatever \<open>x\<close> is.
  \<^item> \<open>blinded_view\<close>, \<open>blinded_view_private\<close>: with it, the shares of the blind triple that the
    members at \<open>xc\<close> hold are its values there minus those of \<open>x\<close>; so everything the posts
    show, together with those shares, has the same distribution for any two \<open>x\<close> of which those
    members hold the same shares.
\<close>

definition padd3 :: "('a \<Rightarrow> 'f::field) list \<times> ('b \<Rightarrow> 'f) list \<times> ('c \<Rightarrow> 'f) list
    \<Rightarrow> ('a \<Rightarrow> 'f) list \<times> ('b \<Rightarrow> 'f) list \<times> ('c \<Rightarrow> 'f) list \<Rightarrow> ('a \<Rightarrow> 'f) list \<times> ('b \<Rightarrow> 'f) list \<times> ('c \<Rightarrow> 'f) list" where
  "padd3 a b = (padd (fst a) (fst b), padd (fst (snd a)) (fst (snd b)), padd (snd (snd a)) (snd (snd b)))"

lemma length_padd: "length (padd a b) = min (length a) (length b)" by (simp add: padd_def)

lemma padd_nth: "i < length a \<Longrightarrow> i < length b \<Longrightarrow> padd a b ! i = (\<lambda>m. (a ! i) m + (b ! i) m)"
  by (simp add: padd_def)

lemma (in ppts) fsh_padd:
  fixes sl sl' vs vs' :: "('m::finite \<Rightarrow> 'f) list"
  assumes ls: "length sl = length bs" "length sl' = length bs" and lv: "length vs = length ps" "length vs' = length ps"
  shows "padd (fsh bs ps sl vs) (fsh bs ps sl' vs') = fsh bs ps (padd sl sl') (padd vs vs')"
proof -
  let ?a = "fsh bs ps sl vs" and ?b = "fsh bs ps sl' vs'"
  have la: "length ?a = length bs + length ps" by (rule length_fsh[OF ls(1) lv(1)])
  have lb: "length ?b = length bs + length ps" by (rule length_fsh[OF ls(2) lv(2)])
  have lab: "length ?a = length ?b" by (simp add: la lb)
  have lc: "length (padd ?a ?b) = length bs + length ps" by (simp add: length_padd la lb)
  have s: "map (pev (padd ?a ?b)) bs = padd sl sl'"
  proof (rule nth_equalityI)
    show "length (map (pev (padd ?a ?b)) bs) = length (padd sl sl')" by (simp add: length_padd ls)
    fix u assume "u < length (map (pev (padd ?a ?b)) bs)"
    then have u: "u < length bs" by simp
    show "map (pev (padd ?a ?b)) bs ! u = padd sl sl' ! u"
      using u by (simp add: pev_padd[OF lab] fsh_slot_nth[OF ls(1) lv(1) u] fsh_slot_nth[OF ls(2) lv(2) u] padd_nth ls)
  qed
  have v: "map (pev (padd ?a ?b)) ps = padd vs vs'"
  proof (rule nth_equalityI)
    show "length (map (pev (padd ?a ?b)) ps) = length (padd vs vs')" by (simp add: length_padd lv)
    fix i assume "i < length (map (pev (padd ?a ?b)) ps)"
    then have i: "i < length ps" by simp
    show "map (pev (padd ?a ?b)) ps ! i = padd vs vs' ! i"
      using i by (simp add: pev_padd[OF lab] fsh_val_nth[OF ls(1) lv(1) i] fsh_val_nth[OF ls(2) lv(2) i] padd_nth lv)
  qed
  have "fsh bs ps (map (pev (padd ?a ?b)) bs) (map (pev (padd ?a ?b)) ps) = padd ?a ?b" by (rule fsh_unique[OF lc])
  then show ?thesis by (simp only: s v)
qed

context storage
begin

text \<open>A triple of the linked shape from its defining values: the first polynomial, the free
  values of the second and of the third.\<close>

definition btriple :: "('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list
    \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list" where
  "btriple z = (case z of (Mc, Df, Ef) \<Rightarrow> (Mc, bcomp Mc Df, ccomp Mc Ef))"

text \<open>The shares that the members at the points \<open>xc\<close> hold of a triple.\<close>

definition shares :: "'f list \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list
    \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list" where
  "shares xc w = (map (pev (fst w)) xc, map (pev (fst (snd w))) xc, map (pev (snd (snd w))) xc)"

definition psub :: "('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "psub a b = map2 (\<lambda>s c. \<lambda>m. s m - c m) a b"

definition psub3 :: "('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list
    \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list \<Rightarrow> ('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list" where
  "psub3 a b = (psub (fst a) (fst b), psub (fst (snd a)) (fst (snd b)), psub (snd (snd a)) (snd (snd b)))"

lemma slots_padd:
  fixes X Mc :: "('r \<Rightarrow> 'f) list"
  assumes "length X = length Mc"
  shows "map (pev (padd X Mc)) bs = padd (map (pev X) bs) (map (pev Mc) bs)"
proof (rule nth_equalityI)
  show "length (map (pev (padd X Mc)) bs) = length (padd (map (pev X) bs) (map (pev Mc) bs))" by (simp add: length_padd)
  fix i assume "i < length (map (pev (padd X Mc)) bs)"
  then have i: "i < length ul" by simp
  show "map (pev (padd X Mc)) bs ! i = padd (map (pev X) bs) (map (pev Mc) bs) ! i"
    using i by (simp add: pev_padd[OF assms] padd_nth)
qed

lemma cslots_padd:
  fixes X Mc :: "('r \<Rightarrow> 'f) list"
  assumes "length X = length Mc"
  shows "cslots (pev (padd X Mc)) = padd (cslots (pev X)) (cslots (pev Mc))"
proof (rule nth_equalityI)
  show "length (cslots (pev (padd X Mc))) = length (padd (cslots (pev X)) (cslots (pev Mc)))"
    by (simp add: length_padd cslots_def)
  fix i assume "i < length (cslots (pev (padd X Mc)))"
  then have i: "i < length rl" by (simp add: cslots_def)
  show "cslots (pev (padd X Mc)) ! i = padd (cslots (pev X)) (cslots (pev Mc)) ! i"
    using i by (simp add: cslots_def pev_padd[OF assms] padd_nth)
qed

lemma btriple_add:
  fixes X Mc :: "('r \<Rightarrow> 'f) list"
  assumes lX: "length X = length Mc"
    and ld: "length dfr = length ps" "length Df = length ps"
    and le: "length efr = length qs" "length Ef = length qs"
  shows "btriple (padd3 (X, dfr, efr) (Mc, Df, Ef)) = padd3 (btriple (X, dfr, efr)) (btriple (Mc, Df, Ef))"
proof -
  have b: "bcomp (padd X Mc) (padd dfr Df) = padd (bcomp X dfr) (bcomp Mc Df)"
    unfolding bcomp_def slots_padd[OF lX] by (rule rp.fsh_padd[symmetric]) (simp_all add: ld)
  have c: "ccomp (padd X Mc) (padd efr Ef) = padd (ccomp X efr) (ccomp Mc Ef)"
    unfolding ccomp_def cslots_padd[OF lX] by (rule cp.fsh_padd[symmetric]) (simp_all add: le length_cslots)
  show ?thesis by (simp add: btriple_def padd3_def b c)
qed

lemma shares_one:
  fixes p q :: "('m \<Rightarrow> 'f) list"
  assumes "length p = length q"
  shows "map (pev q) xc = psub (map (pev (padd p q)) xc) (map (pev p) xc)"
proof (rule nth_equalityI)
  show "length (map (pev q) xc) = length (psub (map (pev (padd p q)) xc) (map (pev p) xc))" by (simp add: psub_def)
  fix i assume "i < length (map (pev q) xc)"
  then have i: "i < length xc" by simp
  show "map (pev q) xc ! i = psub (map (pev (padd p q)) xc) (map (pev p) xc) ! i"
    using i by (simp add: psub_def pev_padd[OF assms] fun_eq_iff)
qed

lemma shares_add:
  assumes "length (fst a) = length (fst b)" "length (fst (snd a)) = length (fst (snd b))"
    "length (snd (snd a)) = length (snd (snd b))"
  shows "shares xc b = psub3 (shares xc (padd3 a b)) (shares xc a)"
  unfolding shares_def psub3_def padd3_def fst_conv snd_conv
  by (simp only: shares_one[OF assms(1), symmetric] shares_one[OF assms(2), symmetric] shares_one[OF assms(3), symmetric])

lemma tile_gen_translate:
  fixes X :: "('r \<Rightarrow> 'f) list"
  assumes "length dfr = length ps" "length efr = length qs"
  shows "map_spmf (padd3 (X, dfr, efr)) (tile_gen (length X)) = tile_gen (length X)"
proof -
  have f: "padd3 (X, dfr, efr) = map_prod (padd X) (map_prod (padd dfr) (padd efr))"
  proof (rule ext)
    fix z :: "('r \<Rightarrow> 'f) list \<times> ('r \<Rightarrow> 'f) list \<times> ('u \<Rightarrow> 'f) list"
    show "padd3 (X, dfr, efr) z = map_prod (padd X) (map_prod (padd dfr) (padd efr)) z"
      by (cases z rule: prod_cases3) (simp add: padd3_def)
  qed
  have 1: "map_spmf (padd X) (iid (length X) (spmf_of_set UNIV)) = iid (length X) (spmf_of_set UNIV)"
    unfolding padd_def[abs_def] by (rule king_reads_uniform[OF refl])
  have 2: "map_spmf (padd dfr) (iid (length ps) (spmf_of_set UNIV)) = iid (length ps) (spmf_of_set UNIV)"
    unfolding padd_def[abs_def] by (rule king_reads_uniform[OF assms(1)])
  have 3: "map_spmf (padd efr) (iid (length qs) (spmf_of_set UNIV)) = iid (length qs) (spmf_of_set UNIV)"
    unfolding padd_def[abs_def] by (rule king_reads_uniform[OF assms(2)])
  show ?thesis unfolding f tile_gen_def by (simp only: pair_map_spmf[symmetric] 1 2 3)
qed

lemma tile_gen_lengths:
  assumes "z \<in> set_spmf (tile_gen N)"
  shows "length (fst z) = N" "length (fst (snd z)) = length ps" "length (snd (snd z)) = length qs"
proof -
  obtain Mc Df Ef where e: "z = (Mc, Df, Ef)" by (cases z)
  have m: "Mc \<in> set_spmf (iid N (spmf_of_set UNIV))" "Df \<in> set_spmf (iid (length ps) (spmf_of_set UNIV))"
      "Ef \<in> set_spmf (iid (length qs) (spmf_of_set UNIV))"
    using assms e by (simp_all add: tile_gen_def)
  show "length (fst z) = N" using set_iid_length[OF m(1)] e by simp
  show "length (fst (snd z)) = length ps" using set_iid_length[OF m(2)] e by simp
  show "length (snd (snd z)) = length qs" using set_iid_length[OF m(3)] e by simp
qed

theorem blinded_triple_law:
  fixes X :: "('r \<Rightarrow> 'f) list"
  assumes ld: "length dfr = length ps" and le: "length efr = length qs"
  shows "map_spmf (\<lambda>z. padd3 (btriple (X, dfr, efr)) (btriple z)) (tile_gen (length X))
       = map_spmf btriple (tile_gen (length X))"
proof -
  have "map_spmf (\<lambda>z. padd3 (btriple (X, dfr, efr)) (btriple z)) (tile_gen (length X))
      = map_spmf (\<lambda>z. btriple (padd3 (X, dfr, efr) z)) (tile_gen (length X))"
  proof (rule map_spmf_cong[OF refl])
    fix z assume z: "z \<in> set_spmf (tile_gen (length X))"
    obtain Mc Df Ef where e: "z = (Mc, Df, Ef)" by (cases z)
    have l: "length X = length Mc" "length Df = length ps" "length Ef = length qs"
      using tile_gen_lengths[OF z] e by simp_all
    show "padd3 (btriple (X, dfr, efr)) (btriple z) = btriple (padd3 (X, dfr, efr) z)"
      unfolding e by (rule btriple_add[OF l(1) ld l(2) le l(3), symmetric])
  qed
  also have "\<dots> = map_spmf btriple (map_spmf (padd3 (X, dfr, efr)) (tile_gen (length X)))"
    by (simp add: spmf.map_comp o_def)
  finally show ?thesis by (simp only: tile_gen_translate[OF ld le])
qed

theorem blinded_view:
  fixes X :: "('r \<Rightarrow> 'f) list"
  assumes ld: "length dfr = length ps" and le: "length efr = length qs"
  shows "map_spmf (\<lambda>z. (padd3 (btriple (X, dfr, efr)) (btriple z), shares xc (btriple z))) (tile_gen (length X))
       = map_spmf (\<lambda>w. (btriple w, psub3 (shares xc (btriple w)) (shares xc (btriple (X, dfr, efr))))) (tile_gen (length X))"
proof -
  let ?x = "(X, dfr, efr)"
  let ?h = "\<lambda>w. (btriple w, psub3 (shares xc (btriple w)) (shares xc (btriple ?x)))"
  have "map_spmf (\<lambda>z. (padd3 (btriple ?x) (btriple z), shares xc (btriple z))) (tile_gen (length X))
      = map_spmf (\<lambda>z. ?h (padd3 ?x z)) (tile_gen (length X))"
  proof (rule map_spmf_cong[OF refl])
    fix z assume z: "z \<in> set_spmf (tile_gen (length X))"
    obtain Mc Df Ef where e: "z = (Mc, Df, Ef)" by (cases z)
    have l: "length X = length Mc" "length Df = length ps" "length Ef = length qs"
      using tile_gen_lengths[OF z] e by simp_all
    have a: "btriple (padd3 ?x z) = padd3 (btriple ?x) (btriple z)"
      unfolding e by (rule btriple_add[OF l(1) ld l(2) le l(3)])
    have s: "shares xc (btriple z) = psub3 (shares xc (padd3 (btriple ?x) (btriple z))) (shares xc (btriple ?x))"
      by (rule shares_add)
        (simp_all add: e btriple_def bcomp_def ccomp_def l rp.length_fsh cp.length_fsh ld le length_cslots)
    show "(padd3 (btriple ?x) (btriple z), shares xc (btriple z)) = ?h (padd3 ?x z)"
      by (simp only: a s[symmetric])
  qed
  also have "\<dots> = map_spmf ?h (map_spmf (padd3 ?x) (tile_gen (length X)))"
    by (simp add: spmf.map_comp o_def)
  finally show ?thesis by (simp only: tile_gen_translate[OF ld le])
qed

corollary blinded_view_private:
  fixes X X' :: "('r \<Rightarrow> 'f) list"
  assumes ld: "length dfr = length ps" "length dfr' = length ps" and le: "length efr = length qs" "length efr' = length qs"
    and len: "length X = length X'"
    and same: "shares xc (btriple (X, dfr, efr)) = shares xc (btriple (X', dfr', efr'))"
  shows "map_spmf (\<lambda>z. (padd3 (btriple (X, dfr, efr)) (btriple z), shares xc (btriple z))) (tile_gen (length X))
       = map_spmf (\<lambda>z. (padd3 (btriple (X', dfr', efr')) (btriple z), shares xc (btriple z))) (tile_gen (length X'))"
proof -
  have "map_spmf (\<lambda>z. (padd3 (btriple (X, dfr, efr)) (btriple z), shares xc (btriple z))) (tile_gen (length X))
      = map_spmf (\<lambda>w. (btriple w, psub3 (shares xc (btriple w)) (shares xc (btriple (X, dfr, efr))))) (tile_gen (length X))"
    by (rule blinded_view[OF ld(1) le(1)])
  also have "\<dots> = map_spmf (\<lambda>w. (btriple w, psub3 (shares xc (btriple w)) (shares xc (btriple (X', dfr', efr'))))) (tile_gen (length X'))"
    by (simp only: len same)
  also have "\<dots> = map_spmf (\<lambda>z. (padd3 (btriple (X', dfr', efr')) (btriple z), shares xc (btriple z))) (tile_gen (length X'))"
    by (rule blinded_view[OF ld(2) le(2), symmetric])
  finally show ?thesis .
qed

text \<open>The posted values as functions of the sum: for the first component, and in the same way
  for the other two.\<close>

lemma phi_of_sum:
  fixes P Q :: "('m::finite \<Rightarrow> 'f) list"
  assumes "length P = length Q"
  shows "(\<Sum>r\<in>UNIV. \<theta> r * pev P x r) + (\<Sum>r\<in>UNIV. \<theta> r * pev Q x r) = (\<Sum>r\<in>UNIV. \<theta> r * pev (padd P Q) x r)"
  by (simp add: pev_padd[OF assms] distrib_left sum.distrib)

end

section \<open>An instance\<close>

text \<open>Two keys with the slot points 0 and -1, two rows with the same two points for the
  columns, one free member at the point 1 in each of the two linked components.\<close>

lemma gf_one_ne_neg_one: "(1 :: gf3329) \<noteq> - 1"
proof
  assume "(1 :: gf3329) = - 1"
  then have "(1 :: gf3329) + 1 = 0" by (simp only: eq_neg_iff_add_eq_0)
  then show False using gf_two_nz by simp
qed

interpretation toy_storage: storage "\<lambda>u :: bool. if u then - 1 else 0 :: gf3329" "[False, True]"
    "\<lambda>r :: bool. if r then - 1 else 0 :: gf3329" "[False, True]" "[1]" "[1]"
  by unfold_locales (use gf_one_ne_neg_one gf_one_ne_neg_one[symmetric] in simp_all)

end
