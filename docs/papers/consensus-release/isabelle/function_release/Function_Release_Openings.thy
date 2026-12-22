theory Function_Release_Openings
  imports Function_Release_Clearing
begin

text \<open>
  The openings of the clearing as an executable list: which row's opening comes when, which
  table lookups need no product, and every sign. Its inputs are numbers: the price, and for
  every tested level the opened masked excess. \<open>simout_opens\<close> says that the values the clearing
  opens in the theorem \<open>clearing_view\<close> are this list with every masked opening replaced by its
  uniform value. The conformance tests run the Rust port against it.
\<close>

text \<open>An entry is the masked opening that belongs to a row, or the sign at a level.\<close>

definition othr :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "othr P b c i = (if i = 0 then nat ((int c - 1) mod int P) + 1 else nat ((int c - b) mod int P))"

definition obel :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (row + nat \<times> bool) list" where
  "obel P LL i p a = (if a = 0 \<or> P \<le> a \<or> a mod LL = 0 then [] else [Inl (TA p i), Inl (TB p i)])"

definition ocmp :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (row + nat \<times> bool) list" where
  "ocmp P LL b cn p s = Inl (RM p) # obel P LL 0 p (othr P b (cn p) 0) @ obel P LL 1 p (othr P b (cn p) 1) @ [Inr (p, s)]"

fun odig :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (row + nat \<times> bool) list" where
  "odig P LL b cn p0 lv [] lo = []"
| "odig P LL b cn p0 lv (s # ss) lo = concat (map (\<lambda>h. ocmp P LL b cn (lv h) (lv h < p0)) (tests s (2 ^ sum_list ss) lo))
     @ odig P LL b cn p0 lv ss (snd (kstep (\<lambda>h. lv h < p0) s (2 ^ sum_list ss) lo))"

fun osearch :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (row + nat \<times> bool) list" where
  "osearch P LL b stp unit B cn p0 [] j pre = []"
| "osearch P LL b stp unit B cn p0 (w # ws) j pre = (if 0 < j \<or> \<not> unit then map (\<lambda>o1. Inl (RA o1 j)) [0..<B] else [])
     @ odig P LL b cn p0 (level (sum_list ws) w pre) (stp w) 0
     @ osearch P LL b stp unit B cn p0 ws (Suc j) (pre * 2 ^ w + snd (dsearch (\<lambda>h. level (sum_list ws) w pre h < p0) (stp w) 0))"

definition opens :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat
    \<Rightarrow> (row + nat \<times> bool) list" where
  "opens P LL b wz stp unit B cn p0 = osearch P LL b stp unit B cn p0 wz 0 0
     @ map (\<lambda>o1. Inl (FA o1)) [0..<B] @ map (\<lambda>o1. Inl (FB o1)) [0..<B] @ map (\<lambda>o1. Inl (RPad o1)) [0..<B]"

context clearing
begin

definition opened :: "(row \<Rightarrow> 'f) \<Rightarrow> row + nat \<times> bool \<Rightarrow> 'f" where
  "opened um e = (case e of Inl r \<Rightarrow> um r | Inr ps \<Rightarrow> (if snd ps then 1 else 0))"

lemma opened_simps [simp]: "opened um (Inl r) = um r" "opened um (Inr (p, s)) = (if s then 1 else 0)"
  by (simp_all add: opened_def)

lemma thr_othr: "thr c i = othr P bound (num c) i"
proof -
  have c: "c = of_int (int (num c))" by (simp add: num_id)
  have a: "c - 1 = of_int (int (num c) - 1)" and b: "c - of_int bound = of_int (int (num c) - bound)"
    by (simp_all add: num_id)
  have "num (c - 1) = nat ((int (num c) - 1) mod int P)" by (subst a) (simp only: num_of_int[symmetric] nat_int)
  moreover have "num (c - of_int bound) = nat ((int (num c) - bound) mod int P)"
    by (subst b) (simp only: num_of_int[symmetric] nat_int)
  ultimately show ?thesis by (simp add: thr_def othr_def)
qed

lemma scmp_ocmp: "scmp um p s = map (opened um) (ocmp P LL bound (\<lambda>p. num (um (RM p))) p s)"
  by (simp add: scmp_def ocmp_def sbel_def obel_def thr_othr)

lemma sdig_odig: "sdig um pr lv ss lo = map (opened um) (odig P LL bound (\<lambda>p. num (um (RM p))) pr lv ss lo)"
  by (induction ss arbitrary: lo) (simp_all add: scmp_ocmp map_concat o_def)

lemma ssearch_osearch:
  "ssearch um pr ws j pre = map (opened um) (osearch P LL bound stp unit B (\<lambda>p. num (um (RM p))) pr ws j pre)"
  by (induction ws arbitrary: j pre) (simp_all add: sdig_odig scaled_def o_def)

theorem simout_opens:
  "simout {} XA Y pr um = map (opened um) (opens P LL bound wz stp unit B (\<lambda>p. num (um (RM p))) pr)"
proof -
  have "arows {} = []" by (simp add: arows_def)
  then show ?thesis by (simp add: simout_def opens_def ssearch_osearch o_def)
qed

end

end
