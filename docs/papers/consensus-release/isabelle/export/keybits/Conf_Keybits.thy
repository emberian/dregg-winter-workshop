theory Conf_Keybits
  imports
    "Threshold_MLKEM_Release.MLKEM_Keygen"
    "Threshold_MLKEM_Release.KEM_Steps"
    "Conformance_Threshold.Conf_GF3329"
begin

text \<open>
  The square-root bits of @{theory Threshold_MLKEM_Release.Sqrt_Bits} at the modulus 3329, the
  bit and the residue of @{theory Threshold_MLKEM_Release.MLKEM_Keygen}, the centred binomial
  coefficients, and the key of the release game as a function of the bit candidates.

  The constants of the locale \<open>odd_prime\<close> are used through its interpretation \<open>mlkem_field\<close>.
  Each gets a name here that is equal to it by definition, and the code equation of that name
  is proved from the locale's definition.
\<close>

section \<open>Residues: square, bit, canonical root\<close>

definition res_sq :: "nat \<Rightarrow> nat" where "res_sq = mlkem_field.sq"
definition res_bit :: "nat \<Rightarrow> bool" where "res_bit = mlkem_field.bit"
definition res_half :: nat where "res_half = mlkem_field.half"

lemma res_sq_code [code]: "res_sq x = x * x mod 3329"
  by (simp add: res_sq_def mlkem_field.sq_def)

lemma res_bit_code [code]: "res_bit x \<longleftrightarrow> x \<le> 1664"
  by (simp add: res_bit_def mlkem_field.bit_def mlkem_half)

lemma res_half_code [code]: "res_half = 1664"
  by (simp add: res_half_def mlkem_half)

text \<open>The canonical root is a definite description. It is the model's value exactly on the
  nonzero squares; elsewhere the description denotes nothing, and the exported function
  returns \<open>None\<close>.\<close>

definition res_croot :: "nat \<Rightarrow> nat option" where
  "res_croot y = (if y \<in> mlkem_field.squares then Some (mlkem_field.croot y) else None)"

lemma res_croot_code [code]:
  "res_croot y = List.find (\<lambda>c. c * c mod 3329 = y) [1..<1665]"
proof (cases "List.find (\<lambda>c. c * c mod 3329 = y) [1..<1665]")
  case None
  then have no: "mlkem_field.sq c \<noteq> y" if "1 \<le> c" "c \<le> 1664" for c
    using that by (auto simp add: find_None_iff mlkem_field.sq_def)
  have "y \<notin> mlkem_field.squares"
  proof
    assume "y \<in> mlkem_field.squares"
    then obtain x where x: "1 \<le> x" "x < 3329" "mlkem_field.sq x = y"
      by (auto simp add: mlkem_field.squares_def mlkem_field.units_def)
    show False
    proof (cases "x \<le> 1664")
      case True
      then show False using no[of x] x by simp
    next
      case False
      have "mlkem_field.sq (3329 - x) = y" using mlkem_field.sq_neg[of x] x by simp
      then show False using no[of "3329 - x"] x False by simp
    qed
  qed
  then show ?thesis using None by (simp add: res_croot_def)
next
  case (Some c)
  then have "c \<in> set [1..<1665]" "c * c mod 3329 = y"
    by (auto simp add: find_Some_iff)
  then have c: "c \<in> {1..mlkem_field.half}" "mlkem_field.sq c = y"
    by (auto simp add: mlkem_field.sq_def mlkem_half)
  have "c \<in> mlkem_field.units" using c(1) by (simp add: mlkem_field.units_def mlkem_half)
  then have sq: "y \<in> mlkem_field.squares" using c(2) by (auto simp add: mlkem_field.squares_def)
  have "mlkem_field.croot y = c"
    unfolding mlkem_field.croot_def
  proof (rule the_equality)
    show "c \<in> {1..mlkem_field.half} \<and> mlkem_field.sq c = y" using c by simp
  next
    fix c' assume "c' \<in> {1..mlkem_field.half} \<and> mlkem_field.sq c' = y"
    then show "c' = c" using mlkem_field.croot_unique[of c' c] c by simp
  qed
  then show ?thesis using Some sq by (simp add: res_croot_def)
qed

definition conf_sq :: "integer \<Rightarrow> integer" where
  "conf_sq x = integer_of_nat (res_sq (nat_of_integer x))"

definition conf_bit :: "integer \<Rightarrow> bool" where
  "conf_bit x = res_bit (nat_of_integer x)"

definition conf_half :: integer where "conf_half = integer_of_nat res_half"

definition conf_croot :: "integer \<Rightarrow> integer option" where
  "conf_croot y = map_option integer_of_nat (res_croot (nat_of_integer y))"

section \<open>The field type: residue, bit\<close>

definition conf_gf_res :: "integer \<Rightarrow> integer" where
  "conf_gf_res x = integer_of_nat (gf_res (gfi x))"

definition conf_gf_bit :: "integer \<Rightarrow> bool" where
  "conf_gf_bit x = gf_bit (gfi x)"

section \<open>Centred binomial coefficients\<close>

definition conf_cbd_coeffs :: "bool list \<Rightarrow> integer list" where
  "conf_cbd_coeffs bs = map integer_of_int (cbd_coeffs bs)"

text \<open>The distribution @{const cbd2} is one coefficient of @{const cbd_coeffs} on four uniform
  bits. (For m coefficients this is @{thm [source] iid_cbd} of the model.)\<close>

lemma cbd2_of_uniform_bits:
  "cbd2 = map_spmf (\<lambda>(a, b, c, d). hd (cbd_coeffs [a, b, c, d]))
     (spmf_of_set (UNIV :: (bool \<times> bool \<times> bool \<times> bool) set))"
proof -
  have "spmf_of_set (UNIV :: (bool \<times> bool \<times> bool \<times> bool) set)
      = pair_spmf coin_spmf (pair_spmf coin_spmf (pair_spmf coin_spmf coin_spmf))"
    by (simp add: pair_spmf_of_set)
  then show ?thesis
    by (simp add: cbd2_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
qed

section \<open>The key as a function of the bit candidates\<close>

text \<open>\<open>mpc_key_fn key_of \<rho> xs\<close> is what the MPC produces from the seed \<open>\<rho>\<close> and the nonzero
  field elements xs: the opened squares, and the key of the bits.\<close>

definition mpc_key_fn :: "('rho \<Rightarrow> bool list \<Rightarrow> 'key) \<Rightarrow> 'rho \<Rightarrow> gf3329 list \<Rightarrow> gf3329 list \<times> 'key" where
  "mpc_key_fn key_of \<rho> xs = (map (\<lambda>x. x * x) xs, key_of \<rho> (map gf_bit xs))"

context mpc_release
begin

text \<open>The three distributions of one key are functions of a seed and of independent uniform
  inputs: nonzero field elements for what the MPC produces, fair coins for the ideal key.\<close>

lemma mpc_key_of_uniform:
  "mpc_key = map_spmf (\<lambda>(\<rho>, xs). mpc_key_fn key_of \<rho> xs)
     (pair_spmf rho_gen (iid nbits (spmf_of_set gf_units)))"
  by (simp add: mpc_key_def mpc_key_fn_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)

lemma sq_gen_of_uniform:
  "sq_gen = map_spmf (map (\<lambda>x. x * x)) (iid nbits (spmf_of_set gf_units))"
proof -
  have "map_spmf (map (\<lambda>x. x * x)) (iid nbits (spmf_of_set gf_units))
      = map_spmf fst (map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, ())) (iid nbits (spmf_of_set gf_units)))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf fst (pair_spmf (iid nbits (spmf_of_set gf_squares))
      (map_spmf (\<lambda>_. ()) (iid nbits coin_spmf)))"
    using gf_mpc_keygen_exact[of "\<lambda>_. ()" nbits] by simp
  also have "\<dots> = iid nbits (spmf_of_set gf_squares)"
    by (simp add: map_fst_pair_spmf lossless_iid lossless_weight_spmfD)
  finally show ?thesis by (simp add: sq_gen_def)
qed

lemma bits_keygen_of_uniform:
  "bits_keygen = map_spmf (\<lambda>(\<rho>, bs). key_of \<rho> bs) (pair_spmf rho_gen (iid nbits coin_spmf))"
  using bits_keygen_ideal by (simp add: ideal_rand_def)

end

text \<open>For ML-KEM-768 the key map is \<open>mk \<rho> (cbd_coeffs bits)\<close> with \<open>mk\<close> a parameter of the model
  (the rest of K-PKE key generation). What the model fixes is the function up to \<open>mk\<close>, which is
  what is exported: the squares and the 1536 coefficients of s and e.\<close>

lemma mpc_key_fn_mlkem768:
  "mpc_key_fn (\<lambda>\<rho> bs. mk \<rho> (cbd_coeffs bs)) \<rho> xs = apsnd (mk \<rho>) (mpc_key_fn (\<lambda>_ bs. cbd_coeffs bs) \<rho> xs)"
  by (simp add: mpc_key_fn_def)

definition conf_mpc_key :: "integer list \<Rightarrow> integer list \<times> integer list" where
  "conf_mpc_key xs = (case mpc_key_fn (\<lambda>(_ :: unit) bs. cbd_coeffs bs) () (map gfi xs) of
     (sqs, se) \<Rightarrow> (map gfo sqs, map integer_of_int se))"

export_code conf_sq conf_bit conf_half conf_croot conf_gf_res conf_gf_bit conf_cbd_coeffs conf_mpc_key
  in SML module_name Conf_Keybits file_prefix conf_keybits

end
