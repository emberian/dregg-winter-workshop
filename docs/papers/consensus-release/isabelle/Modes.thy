theory Modes
  imports Primitives
begin

text \<open>
  Two further modes of pqtr-sched (src/envelope.rs).

  Release to a recipient (\<open>encrypt_to\<close>, \<open>decrypt_as\<close>): the header carries one more KEM
  ciphertext, to the recipient's key with fresh coins, and the body key is derived from the
  message key and the recipient's shared secret together.

  Branch sealing (\<open>seal_branches\<close>): one ciphertext per outcome of a lane, every payload framed
  and padded to the same length.
\<close>

section \<open>Release to a recipient: the body needs the recipient's secret\<close>

text \<open>
  The adversary here holds everything except the recipient's secret key: it chooses the
  message key and the whole policy layer (x stands for the message key and the header digest,
  \<open>aad\<close> for the header and wraps), after it has seen the recipient's public key and the
  recipient ciphertext. So it models every member corrupted and every seed released. The
  sender is honest in one step only: the recipient ciphertext is made with fresh coins.

  Assumptions, as games: IND-CPA of the recipient's KEM; \<open>combine\<close> keyed by a uniform KEM
  secret gives a body key that looks fresh, for one input chosen without seeing that secret;
  one-time indistinguishability of the body under a fresh key.

  The other direction (the recipient without a qualified set of releases) is the secrecy of
  the policy layer with a body key that also depends on a secret the adversary knows; it is
  not proved here.

  The adversary of this theory never has the recipient decrypt anything. Theory Recipient_CCA
  gives it the recipient's decryption of every other ciphertext, before and after the
  challenge, and proves the statement from IND-CCA of the KEM; theory Mixer_CCA does the same
  for a mixer's key.
\<close>

locale recipient =
  K: kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
  +
  fixes combine :: "'x \<Rightarrow> 'k \<Rightarrow> 'bk"
    and aead_enc :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
  assumes lossless_kem_key_gen: "lossless_spmf kem_key_gen"
    and lossless_bk_gen: "lossless_spmf bk_gen"
begin

text \<open>Stage 1 outputs y = ((x, aad, m0, m1), state). \<open>fin\<close> encrypts the chosen message under a
  body key and runs stage 2.\<close>

definition fin :: "bool \<Rightarrow> ('st \<Rightarrow> 'body \<Rightarrow> bool spmf) \<Rightarrow> ('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 'st \<Rightarrow> 'bk \<Rightarrow> bool spmf" where
  "fin b \<A>2 y bk = (if valid_msgs (fst (snd (snd (fst y)))) (snd (snd (snd (fst y))))
     then \<A>2 (snd y) (aead_enc bk (fst (snd (fst y))) (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y)))))
     else return_pmf None)"

definition rcp_game :: "bool \<Rightarrow> ('pk \<Rightarrow> 'kc \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'body \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "rcp_game b \<A>1 \<A>2 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (K.encaps (K.kem_pk \<sigma>)) (\<lambda>ck.
     bind_spmf (\<A>1 (K.kem_pk \<sigma>) (fst ck)) (\<lambda>y. fin b \<A>2 y (combine (fst (fst y)) (snd ck)))))"

definition rcp_adv where
  "rcp_adv \<A>1 \<A>2 = \<bar>spmf (rcp_game True \<A>1 \<A>2) True - spmf (rcp_game False \<A>1 \<A>2) True\<bar>"

definition rcp_cpa :: "bool \<Rightarrow> ('pk \<Rightarrow> 'kc \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'body \<Rightarrow> bool spmf)
    \<Rightarrow> 'pk \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf" where
  "rcp_cpa b \<A>1 \<A>2 pk c k = bind_spmf (\<A>1 pk c) (\<lambda>y. fin b \<A>2 y (combine (fst (fst y)) k))"

definition kdf_game :: "bool \<Rightarrow> ('x \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'bk \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "kdf_game b \<B>1 \<B>2 = bind_spmf \<B>1 (\<lambda>xs. bind_spmf kem_key_gen (\<lambda>k. bind_spmf bk_gen (\<lambda>bk.
     \<B>2 (snd xs) (if b then combine (fst xs) k else bk))))"

definition kdf_adv where
  "kdf_adv \<B>1 \<B>2 = \<bar>spmf (kdf_game True \<B>1 \<B>2) True - spmf (kdf_game False \<B>1 \<B>2) True\<bar>"

definition body_game :: "bool \<Rightarrow> (('aad \<times> 'msg \<times> 'msg) \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'body \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "body_game b \<B>1 \<B>2 = bind_spmf \<B>1 (\<lambda>z. bind_spmf bk_gen (\<lambda>bk.
     if valid_msgs (fst (snd (fst z))) (snd (snd (fst z)))
     then \<B>2 (snd z) (aead_enc bk (fst (fst z)) (if b then fst (snd (fst z)) else snd (snd (fst z))))
     else return_pmf None))"

definition body_adv where
  "body_adv \<B>1 \<B>2 = \<bar>spmf (body_game True \<B>1 \<B>2) True - spmf (body_game False \<B>1 \<B>2) True\<bar>"

definition run1 :: "('pk \<Rightarrow> 'kc \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 'st) spmf) \<Rightarrow> (('x \<times> 'aad \<times> 'msg \<times> 'msg) \<times> 'st) spmf" where
  "run1 \<A>1 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (K.encaps (K.kem_pk \<sigma>)) (\<lambda>ck. \<A>1 (K.kem_pk \<sigma>) (fst ck)))"

definition kdf_red1 where "kdf_red1 \<A>1 = map_spmf (\<lambda>y. (fst (fst y), y)) (run1 \<A>1)"

definition body_red1 where "body_red1 \<A>1 = map_spmf (\<lambda>y. (snd (fst y), snd y)) (run1 \<A>1)"

lemma hop_cpa_real: "rcp_game b \<A>1 \<A>2 = K.cpa_game True (rcp_cpa b \<A>1 \<A>2)"
  by (simp add: rcp_game_def K.cpa_game_def rcp_cpa_def split_def bind_spmf_const
      lossless_weight_spmfD[OF lossless_kem_key_gen])

lemma hop_cpa_kdf: "K.cpa_game False (rcp_cpa b \<A>1 \<A>2) = kdf_game True (kdf_red1 \<A>1) (fin b \<A>2)"
proof -
  have "K.cpa_game False (rcp_cpa b \<A>1 \<A>2)
      = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (K.encaps (K.kem_pk \<sigma>)) (\<lambda>ck. bind_spmf kem_key_gen (\<lambda>k.
          bind_spmf (\<A>1 (K.kem_pk \<sigma>) (fst ck)) (\<lambda>y. fin b \<A>2 y (combine (fst (fst y)) k)))))"
    by (simp add: K.cpa_game_def rcp_cpa_def split_def)
  also have "\<dots> = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (K.encaps (K.kem_pk \<sigma>)) (\<lambda>ck.
          bind_spmf (\<A>1 (K.kem_pk \<sigma>) (fst ck)) (\<lambda>y. bind_spmf kem_key_gen (\<lambda>k. fin b \<A>2 y (combine (fst (fst y)) k)))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_commute_spmf)
  also have "\<dots> = kdf_game True (kdf_red1 \<A>1) (fin b \<A>2)"
    by (simp add: kdf_game_def kdf_red1_def run1_def bind_spmf_assoc bind_map_spmf o_def bind_spmf_const
        lossless_weight_spmfD[OF lossless_bk_gen])
  finally show ?thesis .
qed

lemma hop_kdf_body: "kdf_game False (kdf_red1 \<A>1) (fin b \<A>2) = body_game b (body_red1 \<A>1) \<A>2"
  by (simp add: kdf_game_def kdf_red1_def body_game_def body_red1_def run1_def fin_def bind_spmf_assoc
      bind_map_spmf o_def bind_spmf_const lossless_weight_spmfD[OF lossless_kem_key_gen] cong: if_cong)

text \<open>Whoever lacks the recipient's secret key cannot tell which of two messages a recipient
  ciphertext holds, even with every member's seed and a message key of its own choice.\<close>

theorem recipient_secrecy:
  "rcp_adv \<A>1 \<A>2 \<le> K.cpa_adv (rcp_cpa True \<A>1 \<A>2) + K.cpa_adv (rcp_cpa False \<A>1 \<A>2)
     + kdf_adv (kdf_red1 \<A>1) (fin True \<A>2) + kdf_adv (kdf_red1 \<A>1) (fin False \<A>2)
     + body_adv (body_red1 \<A>1) \<A>2"
  unfolding rcp_adv_def K.cpa_adv_def kdf_adv_def body_adv_def
    hop_cpa_real hop_cpa_kdf hop_kdf_body
  by linarith

end

section \<open>Branch sealing: frames of one length\<close>

text \<open>
  \<open>seal_branches\<close> frames each payload as a presence flag, a length and the payload, padded
  with zeros to the longest payload; an absent branch is all zeros. (The code uses one byte
  for the flag and four for the length; here each is one cell.) All frames of one call have
  the same length whatever the payloads, and a frame determines its payload. So two branch
  plaintexts are always a valid pair of challenge messages for a secrecy game whose
  \<open>valid_msgs\<close> is equality of length, and the secrecy of a branch whose outcome did not happen
  is theorem \<open>ggm_secrecy\<close> for that branch's policy: its atoms are the tags of that outcome, of
  which honest members release none, and the released seed of the realized outcome is a
  different leaf of the same lane (a cut in the member's shape).
\<close>

definition frame :: "nat \<Rightarrow> nat list option \<Rightarrow> nat list" where
  "frame L p = (case p of None \<Rightarrow> replicate (2 + L) 0
     | Some x \<Rightarrow> 1 # length x # x @ replicate (L - length x) 0)"

definition unframe :: "nat list \<Rightarrow> nat list option" where
  "unframe f = (if hd f = 0 then None else Some (take (f ! 1) (drop 2 f)))"

lemma length_frame:
  assumes "\<And>x. p = Some x \<Longrightarrow> length x \<le> L"
  shows "length (frame L p) = 2 + L"
  using assms by (cases p) (simp_all add: frame_def)

lemma frames_equal_length:
  assumes "\<And>x. p = Some x \<Longrightarrow> length x \<le> L" "\<And>x. p' = Some x \<Longrightarrow> length x \<le> L"
  shows "length (frame L p) = length (frame L p')"
  using assms by (simp add: length_frame)

lemma unframe_frame: "unframe (frame L p) = p"
  by (cases p) (simp_all add: frame_def unframe_def numeral_2_eq_2)

end
