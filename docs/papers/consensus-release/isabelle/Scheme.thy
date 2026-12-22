theory Scheme
  imports Secrecy_ROM
begin

text \<open>
  One scheme. Theory Construction_A defines sealing and opening as the code does and proves
  agreement; theory Secrecy_ROM proves secrecy for the ciphertext \<open>enc_with\<close> that its game
  builds from the oracle's answer at (K, h). This theory proves that the two are the same
  function: the challenge ciphertext of the secrecy game is the wire form of
  \<open>construction_a.seal\<close> for any derivation functions whose values at (K, h) are the oracle's
  answer, and the opener of Construction_A opens it.
\<close>

section \<open>Reconstruction and opening read the wraps only at the leaves\<close>

context formula_sharing
begin

lemma recon_cong:
  assumes "\<And>p. p \<in> set (leaf_paths f) \<Longrightarrow> sh p = sh' p"
  shows "recon A f sh = recon A f sh'"
  using assms
proof (induction f arbitrary: sh sh')
  case (Atom a)
  then show ?case using Atom.prems[of "[]"] by simp
next
  case (Gate k fs)
  let ?js = "take k (filter (\<lambda>i. sat A (fs ! i)) [0..<length fs])"
  have "map (\<lambda>i. (pt i, (map (recon A) fs ! i) (\<lambda>q. sh (i # q)))) ?js
      = map (\<lambda>i. (pt i, (map (recon A) fs ! i) (\<lambda>q. sh' (i # q)))) ?js"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set ?js"
    then have i: "i < length fs" by (auto dest: in_set_takeD)
    have leafeq: "sh (i # q) = sh' (i # q)" if "q \<in> set (leaf_paths (fs ! i))" for q
      by (rule Gate.prems) (use i that in \<open>simp add: leaf_paths_Gate\<close>)
    have "recon A (fs ! i) (\<lambda>q. sh (i # q)) = recon A (fs ! i) (\<lambda>q. sh' (i # q))"
      by (rule Gate.IH) (use i leafeq in simp_all)
    then show "(pt i, (map (recon A) fs ! i) (\<lambda>q. sh (i # q))) = (pt i, (map (recon A) fs ! i) (\<lambda>q. sh' (i # q)))"
      using i by simp
  qed
  then show ?case by (simp only: recon.simps)
qed

end

context construction_a
begin

lemma open_ct_cong:
  assumes "\<And>l. l \<in> set (leaf_paths (fst pol)) \<Longrightarrow> w l = w' l"
  shows "open_ct pol ctx ks (hdr, w, body) = open_ct pol ctx ks (hdr, w', body)"
proof -
  have m: "map w (leaf_paths (fst pol)) = map w' (leaf_paths (fst pol))" using assms by simp
  have k: "opened_key pol h ks w = opened_key pol h ks w'" for h
    unfolding opened_key_def
  proof (rule FS.recon_cong)
    fix p assume "p \<in> set (leaf_paths (fst pol))"
    then have "w p = w' p" by (rule assms)
    then show "unwrap pol h ks w p = unwrap pol h ks w' p"
      by (auto simp add: unwrap_def split: option.split)
  qed
  show ?thesis by (simp only: open_ct_def prod.case Let_def k m)
qed

text \<open>The wire form lists the wraps in leaf order (the code's byte string: header, wraps in
  leaf order, body). Reading a wire ciphertext back gives a function on leaf paths; a list of
  the wrong length is rejected by the code before anything else and is not modelled.\<close>

definition wire :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body" where
  "wire pol ct = (case ct of (hdr, w, body) \<Rightarrow> (hdr, map w (leaf_paths (fst pol)), body))"

definition unwire :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body" where
  "unwire pol ct = (case ct of (hdr, ws, body) \<Rightarrow> (hdr, (\<lambda>l. the (map_of (zip (leaf_paths (fst pol)) ws) l)), body))"

definition open_wire :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> ('err, 'msg) outcome" where
  "open_wire pol ctx ks ct = open_ct pol ctx ks (unwire pol ct)"

lemma open_wire_wire: "open_wire pol ctx ks (wire pol ct) = open_ct pol ctx ks ct"
proof -
  obtain hdr w body where ct: "ct = (hdr, w, body)" by (cases ct)
  show ?thesis
    unfolding open_wire_def ct wire_def unwire_def prod.case
    by (rule open_ct_cong) (simp add: map_of_zip_map)
qed

text \<open>Sealing reads the derivation functions only at (K, h).\<close>

lemma canon_wrap_fun:
  "canon_wrap pol h K = (\<lambda>l. case encaps_det (snd pol (atom_at (fst pol) l)) (coins K h l) of
     (c, k) \<Rightarrow> (c, mask k h l (FS.dist (fst pol) K (coeffs K h) l)))"
  by (rule ext) (simp add: canon_wrap_def)

end

section \<open>The secrecy game encrypts with Construction_A's seal\<close>

locale scheme =
  S: secrecy_rom pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs +
  CA: construction_a pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen header digest
    coeffs coins body_key mask unmask aead_enc aead_dec
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and coeffs :: "('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m \<Rightarrow> 'f) list"
    and coins :: "('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> 'coin"
    and body_key :: "('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'bk"
    and unmask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> 'w \<Rightarrow> ('m \<Rightarrow> 'f)"
    and aead_dec :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'body \<Rightarrow> 'err + 'msg"
begin

text \<open>
  The derivation functions \<open>coeffs\<close>, \<open>coins\<close>, \<open>body_key\<close> are arbitrary here (the locale assumes
  nothing about them), so the statement holds for every function, in particular for every
  sample of a random oracle. P is any key function; the game uses \<open>S.ek (S.pkf sd) ctx\<close>.
\<close>

theorem enc_with_is_seal:
  "S.enc_with P ctx K (coeffs K (digest (header (formula, P) ctx)), coins K (digest (header (formula, P) ctx)),
       body_key K (digest (header (formula, P) ctx))) m
   = CA.wire (formula, P) (CA.seal (formula, P) ctx K m)"
  by (simp add: S.enc_with_explicit CA.wire_def CA.seal_def Let_def CA.canon_wrap_fun)

text \<open>The same with the oracle's answer \<open>\<rho>\<close> named: the game's ciphertext \<open>enc_with P ctx K \<rho> m\<close> is
  the seal of every instance of the scheme whose derivation takes the value \<open>\<rho>\<close> at (K, h).\<close>

corollary enc_with_oracle_value:
  assumes "(coeffs K (digest (header (formula, P) ctx)), coins K (digest (header (formula, P) ctx)),
       body_key K (digest (header (formula, P) ctx))) = \<rho>"
  shows "S.enc_with P ctx K \<rho> m = CA.wire (formula, P) (CA.seal (formula, P) ctx K m)"
  unfolding assms[symmetric] by (rule enc_with_is_seal)

text \<open>Hence the opener of Construction_A opens the secrecy game's challenge: every authorized
  set of admitted seeds without a failing leaf gets the challenge message.\<close>

theorem challenge_opens:
  assumes auth: "CA.authorized (formula, P) ks"
    and nofail: "\<And>l. l \<in> set (leaf_paths formula) \<Longrightarrow> \<not> CA.leaf_fails (formula, P) (digest (header (formula, P) ctx)) K ks l"
    and body: "\<And>bk aad m. aead_dec bk aad (aead_enc bk aad m) = Inr m"
  shows "CA.open_wire (formula, P) ctx ks
           (S.enc_with P ctx K (coeffs K (digest (header (formula, P) ctx)), coins K (digest (header (formula, P) ctx)),
              body_key K (digest (header (formula, P) ctx))) m) = Opened m"
proof -
  have "CA.open_ct (formula, P) ctx ks (CA.seal (formula, P) ctx K m) = Opened m"
    by (rule CA.seal_opens) (use S.wf_formula auth nofail body in simp_all)
  then show ?thesis by (simp only: enc_with_is_seal CA.open_wire_wire)
qed

end

end
