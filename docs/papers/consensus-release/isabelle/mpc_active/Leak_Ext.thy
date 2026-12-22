theory Leak_Ext
  imports Attempts
begin

text \<open>
  More state for a corrupted party, without a new simulation argument.

  A session design is extended: its randomness \<open>\<mu>'\<close> is larger, and the view \<open>view' C\<close> of a
  corrupted set contains more (dealt polynomials, mask shares, blinds, check openings, public
  coins, rows that are not used). \<open>proj\<close> reads off the randomness of the base session, which
  alone determines key, kept shares and opening. The extended session may also fail where the
  base one does not (\<open>oke\<close>).

  The one obligation, \<open>ext\<close>, is about a fixed corrupted set and has no adversary and no key
  in it: the extended view together with the base randomness is distributed as a function
  \<open>G\<close> of the base view and of independent randomness \<open>lk\<close>, together with the base randomness.
  In words: everything else the set C sees can be produced from what the base session already
  shows it, by a party that knows nothing about the honest parties' base randomness.

  Under \<open>ext\<close> the extended session satisfies \<open>attempt_keygen\<close> again, with the simulator of
  the base session applied to \<open>proj\<close>. So the simulator never has to invent the extra state:
  it runs the extended session honestly and hands out what is there.
\<close>

lemma bind3_rot:
  fixes p :: "'a spmf" and q :: "'b spmf" and e :: "'c spmf" and f :: "'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'x spmf"
  shows "p \<bind> (\<lambda>a. q \<bind> (\<lambda>b. e \<bind> (\<lambda>c. f a b c))) = e \<bind> (\<lambda>c. p \<bind> (\<lambda>a. q \<bind> (\<lambda>b. f a b c)))"
proof -
  have "p \<bind> (\<lambda>a. q \<bind> (\<lambda>b. e \<bind> (\<lambda>c. f a b c))) = p \<bind> (\<lambda>a. e \<bind> (\<lambda>c. q \<bind> (\<lambda>b. f a b c)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = e \<bind> (\<lambda>c. p \<bind> (\<lambda>a. q \<bind> (\<lambda>b. f a b c)))" by (rule bind_commute_spmf)
  finally show ?thesis .
qed

locale leak_ext = base: attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa>
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat +
  fixes \<mu>' :: "'r2 spmf"
    and view' :: "nat set \<Rightarrow> 'r2 \<Rightarrow> 'v2"
    and res' :: "nat set \<Rightarrow> 'v2 \<Rightarrow> 'v2"
    and proj :: "'r2 \<Rightarrow> 'r"
    and ok' :: "'r2 \<Rightarrow> bool"
    and lk :: "'e spmf"
    and G :: "nat set \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'v2"
    and oke :: "'e \<Rightarrow> bool"
  assumes view'_res: "C \<subseteq> C' \<Longrightarrow> view' C r' = res' C (view' C' r')"
    and lossless_mu': "lossless_spmf \<mu>'"
    and ext: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>r'. (view' C r', if ok' r' then Some (proj r') else None)) \<mu>'
     = map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), if oke (snd t) \<and> ok (fst t) then Some (fst t) else None))
         (pair_spmf \<mu> lk)"

sublocale leak_ext \<subseteq> ext: attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu>' view' res' ok' "\<lambda>\<pi> r'. kp \<pi> (proj r')" "\<lambda>\<pi> r'. ssh \<pi> (proj r')" "\<lambda>\<pi> r'. opn \<pi> (proj r')" aux
    "\<lambda>C r'. sopn C (proj r')" tr C0 \<kappa>
proof
  interpret g2: attempt_game keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu>' view' res' ok' "\<lambda>\<pi> r'. kp \<pi> (proj r')" "\<lambda>\<pi> r'. ssh \<pi> (proj r')" "\<lambda>\<pi> r'. opn \<pi> (proj r')" aux
    "\<lambda>C r'. sopn C (proj r')" tr C0 \<kappa> ..
  show "view' C r = res' C (view' C' r)" if "C \<subseteq> C'" for C C' r using that by (rule view'_res)
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule base.tr_local)
  show "lossless_spmf \<mu>'" by (rule lossless_mu')
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule base.C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, view' C (snd z), g2.spost (fst z) (snd z))) (pair_spmf pgen \<mu>')
     = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view' C (fst w), g2.spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu>' (pair_spmf base.key_and_shares aux))"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    define KA where "KA = pair_spmf base.key_and_shares aux"
    define W where "W \<pi> r = (opn \<pi> r, kp \<pi> r, map (ssh \<pi> r) [0..<n])" for \<pi> r
    define W' where "W' r ka = (sopn C r (fst (fst ka)) (snd ka), (fst (fst ka), fst (snd (fst ka))),
        map (\<lambda>j. tr C (ssh (pub (fst (fst ka))) r) (\<lambda>i. snd (snd (fst ka)) ! i) j (snd (snd (fst ka)) ! j)) [0..<n])"
      for r and ka :: "('ek \<times> 'dk \<times> 'sh list) \<times> 'x"
    text \<open>The two option-valued readings, as opaque functions (the simplifier does not rewrite
      inside the branches of a conditional under a binder).\<close>
    define po where "po r' = (if ok' r' then Some (proj r') else None)" for r'
    define pq where "pq t = (if oke (snd t) \<and> ok (fst t) then Some (fst t) else None)" for t :: "'r \<times> 'e"
    define bs where "bs e \<pi> r = (if oke e then base.spost \<pi> r else None)" for e \<pi> r
    define bs' where "bs' e r ka = (if oke e then base.spost' C r (fst ka) (snd ka) else None)"
      for e r and ka :: "('ek \<times> 'dk \<times> 'sh list) \<times> 'x"
    note ext' = ext[OF C, folded po_def pq_def]
    have sp: "g2.spost \<pi> r' = map_option (W \<pi>) (po r')" for \<pi> r'
      by (simp add: g2.spost_def W_def po_def)
    have sp': "g2.spost' C r' (fst ka) (snd ka) = map_option (\<lambda>r. W' r ka) (po r')" for r' ka
      by (simp add: g2.spost'_def W'_def po_def)
    have q: "map_option (W \<pi>) (pq (r, e)) = bs e \<pi> r" for \<pi> r e
      by (simp add: base.spost_def W_def pq_def bs_def)
    have q': "map_option (\<lambda>r. W' r ka) (pq (r, e)) = bs' e r ka" for r e ka
      by (simp add: base.spost'_def W'_def pq_def bs'_def)

    have "map_spmf (\<lambda>z. (fst z, view' C (snd z), g2.spost (fst z) (snd z))) (pair_spmf pgen \<mu>')
        = pgen \<bind> (\<lambda>\<pi>. map_spmf (\<lambda>vo. (\<pi>, fst vo, map_option (W \<pi>) (snd vo)))
            (map_spmf (\<lambda>r'. (view' C r', po r')) \<mu>'))"
      by (simp add: sp pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. map_spmf (\<lambda>vo. (\<pi>, fst vo, map_option (W \<pi>) (snd vo)))
            (map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), pq t)) (pair_spmf \<mu> lk)))"
      by (simp only: ext')
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. \<mu> \<bind> (\<lambda>r. lk \<bind> (\<lambda>e. return_spmf (\<pi>, G C (view C r) e, bs e \<pi> r))))"
      by (simp add: q pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = lk \<bind> (\<lambda>e. pgen \<bind> (\<lambda>\<pi>. \<mu> \<bind> (\<lambda>r. return_spmf (\<pi>, G C (view C r) e, bs e \<pi> r))))"
      by (rule bind3_rot)
    also have "\<dots> = lk \<bind> (\<lambda>e. map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>z. (fst z, view C (snd z), base.spost (fst z) (snd z))) (pair_spmf pgen \<mu>)))"
    proof (rule bind_spmf_cong[OF refl])
      fix e
      show "pgen \<bind> (\<lambda>\<pi>. \<mu> \<bind> (\<lambda>r. return_spmf (\<pi>, G C (view C r) e, bs e \<pi> r)))
          = map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>z. (fst z, view C (snd z), base.spost (fst z) (snd z))) (pair_spmf pgen \<mu>))"
        by (cases "oke e") (simp_all add: bs_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    qed
    also have "\<dots> = lk \<bind> (\<lambda>e. map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), base.spost' C (fst w) (fst (snd w)) (snd (snd w))))
               (pair_spmf \<mu> KA)))"
      unfolding KA_def by (simp only: base.pre_open_ok[OF C])
    also have "\<dots> = lk \<bind> (\<lambda>e. \<mu> \<bind> (\<lambda>r. KA \<bind> (\<lambda>ka. return_spmf (pub (fst (fst ka)), G C (view C r) e, bs' e r ka))))"
    proof (rule bind_spmf_cong[OF refl])
      fix e
      show "map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), base.spost' C (fst w) (fst (snd w)) (snd (snd w))))
               (pair_spmf \<mu> KA))
          = \<mu> \<bind> (\<lambda>r. KA \<bind> (\<lambda>ka. return_spmf (pub (fst (fst ka)), G C (view C r) e, bs' e r ka)))"
        by (cases "oke e") (simp_all add: bs'_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    qed
    also have "\<dots> = KA \<bind> (\<lambda>ka. \<mu> \<bind> (\<lambda>r. lk \<bind> (\<lambda>e. return_spmf (pub (fst (fst ka)), G C (view C r) e, bs' e r ka))))"
    proof -
      have "KA \<bind> (\<lambda>ka. \<mu> \<bind> (\<lambda>r. lk \<bind> (\<lambda>e. return_spmf (pub (fst (fst ka)), G C (view C r) e, bs' e r ka))))
          = lk \<bind> (\<lambda>e. KA \<bind> (\<lambda>ka. \<mu> \<bind> (\<lambda>r. return_spmf (pub (fst (fst ka)), G C (view C r) e, bs' e r ka))))"
        by (rule bind3_rot)
      also have "\<dots> = lk \<bind> (\<lambda>e. \<mu> \<bind> (\<lambda>r. KA \<bind> (\<lambda>ka. return_spmf (pub (fst (fst ka)), G C (view C r) e, bs' e r ka))))"
        by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
      finally show ?thesis by (rule sym)
    qed
    also have "\<dots> = KA \<bind> (\<lambda>ka. map_spmf (\<lambda>vo. (pub (fst (fst ka)), fst vo, map_option (\<lambda>r. W' r ka) (snd vo)))
            (map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), pq t)) (pair_spmf \<mu> lk)))"
      by (simp add: q' pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = KA \<bind> (\<lambda>ka. map_spmf (\<lambda>vo. (pub (fst (fst ka)), fst vo, map_option (\<lambda>r. W' r ka) (snd vo)))
            (map_spmf (\<lambda>r'. (view' C r', po r')) \<mu>'))"
      by (simp only: ext')
    also have "\<dots> = KA \<bind> (\<lambda>ka. \<mu>' \<bind> (\<lambda>r'.
            return_spmf (pub (fst (fst ka)), view' C r', g2.spost' C r' (fst ka) (snd ka))))"
      by (simp add: sp' map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = \<mu>' \<bind> (\<lambda>r'. KA \<bind> (\<lambda>ka.
            return_spmf (pub (fst (fst ka)), view' C r', g2.spost' C r' (fst ka) (snd ka))))"
      by (rule bind_commute_spmf)
    also have "\<dots> = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view' C (fst w), g2.spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu>' KA)"
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    finally show ?thesis unfolding KA_def .
  qed
qed

context leak_ext
begin

text \<open>The extended session, with aborts, adaptive corruptions and erasures, is the release
  game run by the simulator that runs the extended session honestly.\<close>

theorem ext_real_is_ideal: "ext.real_game b \<sigma> \<A> = base.release_game b (ext.sim \<sigma> \<A>)"
  by (rule ext.attempts_real_is_ideal)

theorem ext_secure:
  "ext.real_adv \<sigma> \<A> \<le> length slot_list * base.cca_adv (base.release_reduction (ext.sim \<sigma> \<A>))"
  by (rule ext.attempts_secure)

end

end
