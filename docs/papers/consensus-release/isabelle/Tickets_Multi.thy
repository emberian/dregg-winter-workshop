theory Tickets_Multi
  imports Tickets_Adaptive
begin

text \<open>
  Several challenge ciphertexts on one ticketed lane.

  The adversary sees the tables, then obtains n + 1 challenge ciphertexts one after another.
  For each it names a ticket, a context and two messages, after it has seen the ciphertexts
  before; every challenge is sealed to the left message or every one to the right. Then it
  names the lane's resolution, receives every honest member's release and kept state, and
  guesses. A run in which the resolution includes one of the challenge tickets is a loss, as
  is a run that names a ticket outside the space or two messages that are not a valid pair.
  (A ciphertext whose ticket is included carries a message the adversary may as well have
  sealed itself, with the same message on both sides: sealing is a public operation.)

  The theorem is the hybrid over the challenges. Its cost is the factor n + 1: one
  single-challenge advantage (theory Tickets_Adaptive) per challenge, each for a reduction that
  seals the other challenges itself through the oracle. The policy over members is the same for
  every challenge; the tickets are the adversary's choice.

  Two steps make the hybrid a matter of rewriting programs. First, the challenger's use of the
  oracle (take its value at the sealing point, then answer that point with it) is the same as
  one oracle query (\<open>seal_query\<close>), so the single-challenge game is one program run against the
  oracle (\<open>atk_gpv\<close>). Second, the key function the sender uses is a function of the published
  tables (\<open>ek_tables\<close>), so a reduction can seal.
\<close>

section \<open>How many points a program adds to the oracle's table\<close>

definition grows :: "(('x \<rightharpoonup> 'y) \<Rightarrow> 'x \<Rightarrow> ('y \<times> ('x \<rightharpoonup> 'y)) spmf) \<Rightarrow> bool" where
  "grows oracle \<longleftrightarrow> (\<forall>tab x y. y \<in> set_spmf (oracle tab x) \<longrightarrow> dom tab \<subseteq> dom (snd y) \<and> dom (snd y) \<subseteq> insert x (dom tab))"

definition adds :: "(('x \<rightharpoonup> 'y) \<Rightarrow> 'x \<Rightarrow> ('y \<times> ('x \<rightharpoonup> 'y)) spmf) \<Rightarrow> nat \<Rightarrow> ('r, 'x, 'y) gpv \<Rightarrow> bool" where
  "adds oracle c gpv \<longleftrightarrow> (\<forall>tab y. y \<in> set_spmf (exec_gpv oracle gpv tab) \<longrightarrow>
     dom tab \<subseteq> dom (snd y) \<and> (finite (dom tab) \<longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom tab) + c))"

lemma adds_Done: "adds oracle 0 (Done x)"
  by (simp add: adds_def)

lemma addsD:
  assumes "adds oracle c gpv" "y \<in> set_spmf (exec_gpv oracle gpv tab)" "finite (dom tab)"
  shows "dom tab \<subseteq> dom (snd y) \<and> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom tab) + c"
  using assms(1)[unfolded adds_def, rule_format, OF assms(2)] assms(3) by simp

lemma adds_mono:
  assumes "adds oracle c gpv" "c \<le> d"
  shows "adds oracle d gpv"
  unfolding adds_def
proof (intro allI impI conjI)
  fix tab y
  assume y: "y \<in> set_spmf (exec_gpv oracle gpv tab)"
  have 1: "dom tab \<subseteq> dom (snd y)"
    and 2: "finite (dom tab) \<Longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom tab) + c"
    using assms(1) y unfolding adds_def by blast+
  show "dom tab \<subseteq> dom (snd y)" by (rule 1)
  assume f: "finite (dom tab)"
  show "finite (dom (snd y))" using 2[OF f] by simp
  show "card (dom (snd y)) \<le> card (dom tab) + d" using 2[OF f] assms(2) by linarith
qed

lemma adds_lift: "adds oracle 0 (lift_spmf p)"
  by (auto simp add: adds_def)

lemma adds_bind:
  assumes g: "adds oracle c gpv" and f: "\<And>x. adds oracle d (f x)"
  shows "adds oracle (c + d) (bind_gpv gpv f)"
  unfolding adds_def
proof (intro allI impI)
  fix tab y
  assume "y \<in> set_spmf (exec_gpv oracle (bind_gpv gpv f) tab)"
  then obtain xs where xs: "xs \<in> set_spmf (exec_gpv oracle gpv tab)"
    and y: "y \<in> set_spmf (exec_gpv oracle (f (fst xs)) (snd xs))"
    by (auto simp add: exec_gpv_bind split_def)
  have 1: "dom tab \<subseteq> dom (snd xs)"
    and 2: "finite (dom tab) \<Longrightarrow> finite (dom (snd xs)) \<and> card (dom (snd xs)) \<le> card (dom tab) + c"
    using g xs unfolding adds_def by blast+
  have 3: "dom (snd xs) \<subseteq> dom (snd y)"
    and 4: "finite (dom (snd xs)) \<Longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom (snd xs)) + d"
    using f[of "fst xs"] y unfolding adds_def by blast+
  show "dom tab \<subseteq> dom (snd y) \<and> (finite (dom tab) \<longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom tab) + (c + d))"
  proof (intro conjI impI)
    show "dom tab \<subseteq> dom (snd y)" using 1 3 by blast
    assume fin: "finite (dom tab)"
    have a: "finite (dom (snd xs))" "card (dom (snd xs)) \<le> card (dom tab) + c" using 2[OF fin] by simp_all
    have b: "finite (dom (snd y))" "card (dom (snd y)) \<le> card (dom (snd xs)) + d" using 4[OF a(1)] by simp_all
    show "finite (dom (snd y))" by (rule b(1))
    show "card (dom (snd y)) \<le> card (dom tab) + (c + d)" using a(2) b(2) by linarith
  qed
qed

lemma adds_query:
  assumes gr: "grows oracle" and k: "\<And>y. adds oracle c (k y)"
  shows "adds oracle (Suc c) (Pause x k)"
  unfolding adds_def
proof (intro allI impI)
  fix tab y
  assume "y \<in> set_spmf (exec_gpv oracle (Pause x k) tab)"
  then obtain ys where ys: "ys \<in> set_spmf (oracle tab x)"
    and y: "y \<in> set_spmf (exec_gpv oracle (k (fst ys)) (snd ys))"
    by (auto simp add: split_def)
  have 1: "dom tab \<subseteq> dom (snd ys)" and 2: "dom (snd ys) \<subseteq> insert x (dom tab)"
    using gr ys unfolding grows_def by blast+
  have 3: "dom (snd ys) \<subseteq> dom (snd y)"
    and 4: "finite (dom (snd ys)) \<Longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom (snd ys)) + c"
    using k[of "fst ys"] y unfolding adds_def by blast+
  show "dom tab \<subseteq> dom (snd y) \<and> (finite (dom tab) \<longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom tab) + Suc c)"
  proof (intro conjI impI)
    show "dom tab \<subseteq> dom (snd y)" using 1 3 by blast
    assume fin: "finite (dom tab)"
    have a: "finite (dom (snd ys))" using 2 fin by (meson finite_insert finite_subset)
    have "card (dom (snd ys)) \<le> card (insert x (dom tab))" by (rule card_mono) (use 2 fin in simp_all)
    also have "\<dots> \<le> Suc (card (dom tab))" using fin by (simp add: card_insert_if)
    finally have a2: "card (dom (snd ys)) \<le> Suc (card (dom tab))" .
    have b: "finite (dom (snd y))" "card (dom (snd y)) \<le> card (dom (snd ys)) + c" using 4[OF a] by simp_all
    show "finite (dom (snd y))" by (rule b(1))
    show "card (dom (snd y)) \<le> card (dom tab) + Suc c" using a2 b(2) by linarith
  qed
qed

lemma sampf_off: "g \<in> set_spmf (sampf f xs) \<Longrightarrow> a \<notin> set xs \<Longrightarrow> g a = undefined"
  by (induction xs arbitrary: g) auto

section \<open>Sealing is one query\<close>

context secrecy_rom
begin

lemma grows_ro: "grows ro"
  by (auto simp add: grows_def ro_def split: option.split_asm)

lemma ro_at_ro:
  "map_spmf fst (exec_gpv (ro_at x0 \<rho>) A tab) = map_spmf fst (exec_gpv ro A (tab(x0 \<mapsto> \<rho>)))"
proof -
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = s1'(x0 \<mapsto> \<rho>))
      (exec_gpv (ro_at x0 \<rho>) A tab) (exec_gpv ro A (tab(x0 \<mapsto> \<rho>)))"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s1 s2. s2 = s1(x0 \<mapsto> \<rho>)"])
    show "tab(x0 \<mapsto> \<rho>) = tab(x0 \<mapsto> \<rho>)" ..
  next
    fix s1 s2 x
    assume X: "s2 = s1(x0 \<mapsto> \<rho>)"
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = s1'(x0 \<mapsto> \<rho>)) (ro_at x0 \<rho> s1 x) (ro s2 x)"
    proof (cases "x = x0")
      case True
      then show ?thesis using X by (simp add: ro_at_def ro_def)
    next
      case False
      have tw: "(s1(x0 \<mapsto> \<rho>))(x \<mapsto> y) = (s1(x \<mapsto> y))(x0 \<mapsto> \<rho>)" for y
        using False by (auto simp add: fun_eq_iff)
      show ?thesis
      proof (cases "s1 x")
        case None
        then show ?thesis using False
          by (auto simp add: X ro_at_def ro_def spmf_rel_map tw intro!: rel_spmf_reflI)
      next
        case (Some y)
        then show ?thesis using False by (simp add: X ro_at_def ro_def)
      qed
    qed
  qed
  then have "rel_spmf (=) (map_spmf fst (exec_gpv (ro_at x0 \<rho>) A tab)) (map_spmf fst (exec_gpv ro A (tab(x0 \<mapsto> \<rho>))))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

text \<open>The sender's value at the sealing point, with the oracle answering that point with it
  afterwards, is one oracle query.\<close>

lemma seal_query:
  "bind_spmf (sel tab x) (\<lambda>\<rho>. map_spmf fst (exec_gpv (ro_at x \<rho>) (A \<rho>) tab))
   = bind_spmf (ro tab x) (\<lambda>yt. map_spmf fst (exec_gpv ro (A (fst yt)) (snd yt)))"
proof (cases "tab x")
  case None
  then show ?thesis by (simp add: sel_def ro_def bind_map_spmf o_def ro_at_ro)
next
  case (Some y)
  then have "tab(x \<mapsto> y) = tab" by (auto simp add: fun_eq_iff)
  then show ?thesis using Some by (simp add: sel_def ro_def ro_at_ro)
qed

text \<open>Sealing as a program: draw the message key, ask the oracle at (key, header digest),
  encrypt with the answer.\<close>

definition sealg where
  "sealg b P ctx m0 m1 = bind_gpv (lift_spmf (spmf_of_set UNIV)) (\<lambda>K.
     Pause (K, digest (header (formula, P) ctx)) (\<lambda>\<rho>. Done (enc_with P ctx K \<rho> (if b then m0 else m1))))"

lemma sealg_lossless: "lossless_gpv \<I>_full (sealg b P ctx m0 m1)"
  by (simp add: sealg_def)

lemma sealg_adds: "adds ro 1 (sealg b P ctx m0 m1)"
proof -
  have "adds ro (0 + Suc 0) (sealg b P ctx m0 m1)"
    unfolding sealg_def by (rule adds_bind[OF adds_lift], rule adds_query[OF grows_ro], rule adds_Done)
  then show ?thesis by simp
qed

lemma chal_sealg:
  "chal b A2 sd ((ctx, m0, m1, st), tab)
   = map_spmf fst (exec_gpv ro (if valid_msgs m0 m1 then bind_gpv (sealg b (ek (pkf sd) ctx) ctx m0 m1) (A2 st) else Fail) tab)"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis by (simp add: chal_def)
next
  case True
  let ?x = "\<lambda>K. (K, digest (header (formula, ek (pkf sd) ctx) ctx))"
  let ?ct = "\<lambda>K \<rho>. enc_with (ek (pkf sd) ctx) ctx K \<rho> (if b then m0 else m1)"
  have "map_spmf fst (exec_gpv ro (bind_gpv (sealg b (ek (pkf sd) ctx) ctx m0 m1) (A2 st)) tab)
      = bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (ro tab (?x K)) (\<lambda>yt.
          map_spmf fst (exec_gpv ro (A2 st (?ct K (fst yt))) (snd yt))))"
    by (simp add: sealg_def bind_gpv_assoc exec_gpv_bind_lift_spmf map_spmf_bind_spmf o_def split_def)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (sel tab (?x K)) (\<lambda>\<rho>.
          map_spmf fst (exec_gpv (ro_at (?x K) \<rho>) (A2 st (?ct K \<rho>)) tab)))"
    by (simp only: seal_query)
  also have "\<dots> = chal b A2 sd ((ctx, m0, m1, st), tab)" using True by (simp add: chal_def)
  finally show ?thesis using True by simp
qed

end

section \<open>One ticket: the continuation of the game as a program\<close>

context ticket_static
begin

lemma sdu_spines_off:
  assumes "length ss = length ms" "c \<notin> a ` set ms"
  shows "sdu (concat (map2 (\<lambda>i s. T.ev (spine p (Tip (a i))) s) ms ss)) g c = g c"
  using assms by (induction ss ms rule: list_induct2) (simp_all add: leak_seed)

text \<open>The key function a sender to ticket jt holds, read from the published tables: the
  adversary's key at a rogue atom, the table entry at an honest member's atom.\<close>

definition pkt :: "(nat \<Rightarrow> ('pk \<times> 'l) option) list \<Rightarrow> 'ctx \<Rightarrow> 'a \<Rightarrow> 'pk \<times> 'l" where
  "pkt tb ctx a = (if a \<in> rogue then rkeys ctx a
     else case map_of (zip (map (\<lambda>i. tat i jt) mems) tb) a of Some rw \<Rightarrow> the (rw jt) | None \<Rightarrow> K.kem_pk undefined)"

text \<open>What every honest member publishes and keeps at a resolution (outcome oc, included set R):
  the nodes of the cover below the outcome's tag, and the punctured lane.\<close>

definition rls :: "'s list \<Rightarrow> bool list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> ('s list option \<times> 's list) list" where
  "rls ss oc R = map (\<lambda>s. (Some (map (\<lambda>c. T.node s (pl @ oc @ c)) (cover bits R)), T.punct s pl)) ss"

lemma ek_tables:
  assumes jt_lt: "jt < 2 ^ bits" and len: "length ss = length mems"
    and dist: "distinct (map (\<lambda>i. tat i jt) mems)" and rr: "set rest \<subseteq> rogue"
    and g: "g \<in> set_spmf (sampf (\<lambda>_. seed_gen) rest)"
  shows "ek (pkf (sdt ss g)) ctx = pkt (tbl ss) ctx"
proof (rule ext)
  fix a
  have lt: "length (tbl ss) = length (map (\<lambda>i. tat i jt) mems)" using len by (simp add: tbl_def T.ttab_def)
  show "ek (pkf (sdt ss g)) ctx a = pkt (tbl ss) ctx a"
  proof (cases "a \<in> rogue")
    case True
    then show ?thesis by (simp add: ek_def pkt_def)
  next
    case nr: False
    show ?thesis
    proof (cases "a \<in> (\<lambda>i. tat i jt) ` set mems")
      case True
      then obtain k where k: "k < length mems" "a = tat (mems ! k) jt" by (auto simp add: in_set_conv_nth)
      let ?a = "tat (mems ! k) jt"
      have nr': "?a \<notin> rogue" using nr k(2) by simp
      have sd: "sdt ss g ?a = E ?a (T.node (ss ! k) (pl @ ot @ bitsof bits jt))"
        unfolding sdt_def using sdu_spines[OF len dist k(1), of "pl @ ot @ bitsof bits jt" g] by simp
      have m: "map_of (zip (map (\<lambda>i. tat i jt) mems) (tbl ss)) ?a = Some (tbl ss ! k)"
        using map_of_zip_nth[OF lt[symmetric] dist, of k] k(1) lt by simp
      have rw: "tbl ss ! k = (\<lambda>j. if j < 2 ^ bits
          then Some (lpk j (E (tat (mems ! k) j) (T.node (ss ! k) ((pl @ ot) @ bitsof bits j)))) else None)"
        using k(1) len by (simp add: tbl_def T.ttab_def)
      show ?thesis unfolding k(2) using nr' jt_lt
        by (simp add: ek_def pkt_def m rw pkf_def K.kem_pk_def lpk_def sd)
    next
      case False
      have "a \<notin> set rest" using nr rr by blast
      then have "g a = undefined" by (rule sampf_off[OF g])
      moreover have "sdt ss g a = g a" unfolding sdt_def by (rule sdu_spines_off[OF len False])
      moreover have "map_of (zip (map (\<lambda>i. tat i jt) mems) (tbl ss)) a = None"
        using False lt by (simp add: map_of_zip_is_None)
      ultimately show ?thesis using nr by (simp add: ek_def pkt_def pkf_def)
    qed
  qed
qed

lemma adj_cont_gpv:
  assumes jt_lt: "jt < 2 ^ bits" and len: "length ss = length mems"
    and dist: "distinct (map (\<lambda>i. tat i jt) mems)" and rr: "set rest \<subseteq> rogue"
  shows "adj_cont b \<A>2 \<A>3 ss ((jt, ctx, m0, m1, st), tab)
     = map_spmf fst (exec_gpv ro (if valid_msgs m0 m1
         then bind_gpv (sealg b (pkt (tbl ss) ctx) ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>2 st ct) (\<lambda>r.
           if rel_ok (fst r) (fst (snd r)) then \<A>3 (snd (snd r)) (rls ss (fst r) (fst (snd r))) else Done False))
         else Fail) tab)" (is "_ = ?R")
proof -
  have a2: "A2of \<A>2 \<A>3 (jt, st, map2 tlk mems ss)
      = (\<lambda>ct. bind_gpv (\<A>2 st ct) (\<lambda>r. if rel_ok (fst r) (fst (snd r))
           then \<A>3 (snd (snd r)) (rls ss (fst r) (fst (snd r))) else Done False))"
    by (rule ext) (simp add: A2of_def rel_real[OF len] rls_def cong: if_cong)
  have c: "chal b (A2of \<A>2 \<A>3) (sdt ss g) (reshape ss ((jt, ctx, m0, m1, st), tab)) = ?R"
    if "g \<in> set_spmf (sampf (\<lambda>_. seed_gen) rest)" for g
    unfolding reshape_def by (simp add: chal_sealg ek_tables[OF jt_lt len dist rr that] a2)
  have ll: "lossless_spmf (sampf (\<lambda>_. seed_gen) rest)" by (rule lossless_sampf) (rule lossless_seed_gen)
  have "adj_cont b \<A>2 \<A>3 ss ((jt, ctx, m0, m1, st), tab) = bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g. ?R)"
    unfolding adj_cont_def by (rule bind_spmf_cong[OF refl]) (rule c)
  also have "\<dots> = ?R" by (simp add: bind_spmf_const lossless_weight_spmfD[OF ll])
  finally show ?thesis .
qed

end

section \<open>The single-challenge game as one program\<close>

context ticket_adaptive
begin

lemma tables_tbl: "tables ss = S.tbl ss"
  by (simp add: tables_def S.tbl_def S.lpk_def[abs_def])

definition sbody where
  "sbody b tb rl \<A>2 \<A>3 r = (case r of (j, ctx, m0, m1, st) \<Rightarrow>
     if j < 2 ^ bits then
       (if valid_msgs m0 m1
        then bind_gpv (S.sealg j b (S.pkt j tb ctx) ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>2 st ct) (\<lambda>r'.
          if S.rel_ok j (fst r') (fst (snd r')) then \<A>3 (snd (snd r')) (rl (fst r') (fst (snd r'))) else Done False))
        else Fail)
     else Done False)"

definition sprog where
  "sprog b tb u rl \<A>1 \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (sbody b tb rl \<A>2 \<A>3)"

theorem atk_gpv:
  "atk_game b \<A>1 \<A>2 \<A>3 = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     map_spmf fst (exec_gpv (S.ro 0) (sprog b (tables ss) (T.besides oth pl ot mems ss) (S.rls ss) \<A>1 \<A>2 \<A>3) Map.empty))"
  unfolding atk_game_def
proof (rule bind_spmf_cong[OF refl])
  fix ss assume "ss \<in> set_spmf (iid (length mems) node_gen)"
  then have len: "length ss = length mems" by (rule set_iid_length)
  have rr: "set (rst j) \<subseteq> opn j" for j by (simp add: rst_def opn_def)
  have pt: "(if fst (fst z) < 2 ^ bits then S.adj_cont (fst (fst z)) b \<A>2 \<A>3 ss z else return_spmf False)
      = map_spmf fst (exec_gpv (S.ro 0) (sbody b (tables ss) (S.rls ss) \<A>2 \<A>3 (fst z)) (snd z))" for z
  proof -
    obtain r tab where z: "z = (r, tab)" by (cases z)
    obtain j ctx m0 m1 st where r: "r = (j, ctx, m0, m1, st)" by (cases r)
    show ?thesis
    proof (cases "j < 2 ^ bits")
      case True
      show ?thesis unfolding z r using True
        by (simp add: sbody_def S.adj_cont_gpv[OF True len distinct_atoms rr] ro_agree[of j] tables_tbl)
    next
      case False
      then show ?thesis unfolding z r by (simp add: sbody_def)
    qed
  qed
  show "bind_spmf (exec_gpv (S.ro 0) (\<A>1 (tables ss) (T.besides oth pl ot mems ss)) Map.empty)
          (\<lambda>z. if fst (fst z) < 2 ^ bits then S.adj_cont (fst (fst z)) b \<A>2 \<A>3 ss z else return_spmf False)
      = map_spmf fst (exec_gpv (S.ro 0) (sprog b (tables ss) (T.besides oth pl ot mems ss) (S.rls ss) \<A>1 \<A>2 \<A>3) Map.empty)"
    by (simp only: pt) (simp add: sprog_def exec_gpv_bind map_spmf_bind_spmf o_def split_def)
qed

section \<open>Several challenges\<close>

text \<open>One challenge inside a longer run: seal request r (ticket, context, two messages, state)
  with the bit \<open>bs i\<close> and continue with k, or stop with \<open>bad\<close> if the ticket is outside the
  space or the messages are not a valid pair. \<open>js\<close> collects the challenge tickets.\<close>

definition step where
  "step bs tb i js r k bad = (case r of (j, ctx, m0, m1, st) \<Rightarrow>
     if j < 2 ^ bits \<and> valid_msgs m0 m1
     then bind_gpv (S.sealg j (bs i) (S.pkt j tb ctx) ctx m0 m1) (k (j # js) st) else bad)"

lemma step_tuple:
  "step bs tb i js (j, ctx, m0, m1, st) k bad = (if j < 2 ^ bits \<and> valid_msgs m0 m1
     then bind_gpv (S.sealg j (bs i) (S.pkt j tb ctx) ctx m0 m1) (k (j # js) st) else bad)"
  by (simp add: step_def)

lemma step_cong_bs:
  assumes "bs i = bs' i" "\<And>js st. k js st = k' js st"
  shows "step bs tb i js r k bad = step bs' tb i js r k' bad"
proof -
  obtain j ctx m0 m1 st where r: "r = (j, ctx, m0, m1, st)" by (cases r)
  show ?thesis unfolding r by (simp add: step_tuple assms)
qed

text \<open>After challenge i, with n challenges to come: the adversary's next request, its
  ciphertext, and so on; then \<open>fin\<close>.\<close>

primrec aft where
  "aft 0 bs tb \<A>c fin bad i js st ct = fin js st ct"
| "aft (Suc n) bs tb \<A>c fin bad i js st ct
     = bind_gpv (\<A>c st ct) (\<lambda>r. step bs tb (Suc i) js r (aft n bs tb \<A>c fin bad (Suc i)) bad)"

text \<open>The end of the game: the resolution, the check that it includes no challenge ticket, the
  releases and the kept states, the guess.\<close>

definition finA where
  "finA rl \<A>2 \<A>3 js st ct = bind_gpv (\<A>2 st ct) (\<lambda>r.
     if (\<forall>j\<in>set js. S.rel_ok j (fst r) (fst (snd r))) then \<A>3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)"

definition mprog where
  "mprog bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (\<lambda>r.
     step bs tb 0 [] r (aft n bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) 0) (Done False))"

text \<open>The game with n + 1 challenges; challenge i is sealed to the left message if \<open>bs i\<close>.\<close>

definition matk_game where
  "matk_game bs n \<A>1 \<A>c \<A>2 \<A>3 = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     map_spmf fst (exec_gpv (S.ro 0)
       (mprog bs n (tables ss) (T.besides oth pl ot mems ss) (S.rls ss) \<A>1 \<A>c \<A>2 \<A>3) Map.empty))"

definition matk_adv where
  "matk_adv n \<A>1 \<A>c \<A>2 \<A>3 = \<bar>spmf (matk_game (\<lambda>_. True) n \<A>1 \<A>c \<A>2 \<A>3) True
     - spmf (matk_game (\<lambda>_. False) n \<A>1 \<A>c \<A>2 \<A>3) True\<bar>"

subsection \<open>The reduction for challenge k\<close>

text \<open>The first m challenges of a run, sealed by whoever runs the adversary; the result is the
  next request, or None if the run has stopped.\<close>

primrec adv where
  "adv 0 bs tb \<A>c i js r = Done (Some (js, r))"
| "adv (Suc m) bs tb \<A>c i js r
     = step bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (adv m bs tb \<A>c (Suc i) js')) (Done None)"

text \<open>A request that the single-challenge game answers with a loss.\<close>

definition dead where
  "dead tb = ((2::nat) ^ bits, undefined, undefined, undefined, (tb, ([]::nat list), undefined))"

definition kreq where
  "kreq tb x = (case x of None \<Rightarrow> dead tb
     | Some (js, r) \<Rightarrow> (case r of (j, ctx, m0, m1, st) \<Rightarrow>
         if valid_msgs m0 m1 then (j, ctx, m0, m1, (tb, js, st)) else dead tb))"

text \<open>Stage 1 of the reduction: the adversary up to its request k, the earlier challenges
  sealed with the bits \<open>bs\<close>. Request k goes to the challenger.\<close>

definition B1 where
  "B1 k bs \<A>1 \<A>c tb u = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (adv k bs tb \<A>c 0 [] r) (\<lambda>x. Done (kreq tb x)))"

definition fin2 where
  "fin2 \<A>2 js st ct = bind_gpv (\<A>2 st ct) (\<lambda>r.
     Done (fst r, fst (snd r), ((\<forall>j\<in>set js. S.rel_ok j (fst r) (fst (snd r))), snd (snd r))))"

definition bad2 where
  "bad2 = Done (([]::bool list), (\<lambda>_::nat. False), (False, undefined))"

text \<open>Stage 2 of the reduction: the later challenges sealed with \<open>bs\<close>, then the adversary's
  resolution, with a flag saying whether it spares the other challenge tickets.\<close>

definition B2 where
  "B2 m k bs \<A>c \<A>2 s ct = (case s of (tb, js, st) \<Rightarrow> aft m bs tb \<A>c (fin2 \<A>2) bad2 k js st ct)"

definition B3 where
  "B3 \<A>3 s rel = (case s of (flag, st2) \<Rightarrow> if flag then \<A>3 st2 rel else Done False)"

definition post where
  "post j rl \<A>3 r = (if S.rel_ok j (fst r) (fst (snd r)) then B3 \<A>3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)"

lemma step_bind:
  "bind_gpv (step bs tb i js r k bad) K = step bs tb i js r (\<lambda>js' st ct. bind_gpv (k js' st ct) K) (bind_gpv bad K)"
proof -
  obtain j ctx m0 m1 st where r: "r = (j, ctx, m0, m1, st)" by (cases r)
  show ?thesis unfolding r by (simp add: step_tuple bind_gpv_assoc)
qed

lemma aft_Suc:
  "aft (Suc n) bs tb \<A>c fin bad i
   = (\<lambda>js st ct. bind_gpv (\<A>c st ct) (\<lambda>r. step bs tb (Suc i) js r (aft n bs tb \<A>c fin bad (Suc i)) bad))"
  by (intro ext) simp

lemma step_split:
  assumes "i' = i + m"
  shows "step bs tb i js r (aft (m + n') bs tb \<A>c fin bad i) bad
   = bind_gpv (adv m bs tb \<A>c i js r) (\<lambda>x. case x of None \<Rightarrow> bad
       | Some (js', r') \<Rightarrow> step bs tb i' js' r' (aft n' bs tb \<A>c fin bad i') bad)"
  using assms
proof (induction m arbitrary: i js r)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have i': "i' = Suc i + m" using Suc.prems by simp
  have "step bs tb i js r (aft (Suc m + n') bs tb \<A>c fin bad i) bad
      = step bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (\<lambda>r'. bind_gpv (adv m bs tb \<A>c (Suc i) js' r')
          (\<lambda>x. case x of None \<Rightarrow> bad
            | Some (js'', r'') \<Rightarrow> step bs tb i' js'' r'' (aft n' bs tb \<A>c fin bad i') bad))) bad"
    by (simp only: add_Suc aft_Suc Suc.IH[OF i'])
  also have "\<dots> = bind_gpv (adv (Suc m) bs tb \<A>c i js r) (\<lambda>x. case x of None \<Rightarrow> bad
       | Some (js', r') \<Rightarrow> step bs tb i' js' r' (aft n' bs tb \<A>c fin bad i') bad)"
    by (simp add: step_bind bind_gpv_assoc)
  finally show ?case .
qed

lemma step_split0:
  "step bs tb 0 js r (aft (m + n') bs tb \<A>c fin bad 0) bad
   = bind_gpv (adv m bs tb \<A>c 0 js r) (\<lambda>x. case x of None \<Rightarrow> bad
       | Some (js', r') \<Rightarrow> step bs tb m js' r' (aft n' bs tb \<A>c fin bad m) bad)"
  by (rule step_split) simp

lemma aft_tail:
  "aft m bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) i (js1 @ jk # js0) st ct
   = bind_gpv (aft m bs tb \<A>c (fin2 \<A>2) bad2 i (js1 @ js0) st ct) (post jk rl \<A>3)"
proof (induction m arbitrary: i js1 st ct)
  case 0
  have e: "(\<lambda>r. if (\<forall>j\<in>set (js1 @ jk # js0). S.rel_ok j (fst r) (fst (snd r)))
          then \<A>3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)
      = (\<lambda>r. post jk rl \<A>3 (fst r, fst (snd r), ((\<forall>j\<in>set (js1 @ js0). S.rel_ok j (fst r) (fst (snd r))), snd (snd r))))"
    by (rule ext) (auto simp add: post_def B3_def)
  show ?case by (simp only: aft.simps finA_def fin2_def bind_gpv_assoc Done_bind_gpv e)
next
  case (Suc m)
  have ih: "aft m bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) (Suc i) (j # js1 @ jk # js0) st'
      = (\<lambda>ct'. bind_gpv (aft m bs tb \<A>c (fin2 \<A>2) bad2 (Suc i) (j # js1 @ js0) st' ct') (post jk rl \<A>3))" for j st'
    by (rule ext) (use Suc.IH[of "Suc i" "j # js1"] in simp)
  have bp: "bind_gpv bad2 (post jk rl \<A>3) = Done False" by (simp add: bad2_def post_def B3_def)
  have e: "step bs tb (Suc i) (js1 @ jk # js0) r (aft m bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) (Suc i)) (Done False)
      = bind_gpv (step bs tb (Suc i) (js1 @ js0) r (aft m bs tb \<A>c (fin2 \<A>2) bad2 (Suc i)) bad2) (post jk rl \<A>3)" for r
  proof -
    obtain j ctx m0 m1 st' where r: "r = (j, ctx, m0, m1, st')" by (cases r)
    show ?thesis unfolding r by (simp add: step_tuple ih bp bind_gpv_assoc)
  qed
  show ?case by (simp only: aft.simps bind_gpv_assoc e)
qed

lemma adv_cong:
  assumes "\<And>i'. i \<le> i' \<Longrightarrow> i' < i + m \<Longrightarrow> bs i' = bs' i'"
  shows "adv m bs tb \<A>c i js r = adv m bs' tb \<A>c i js r"
  using assms
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have b: "bs i = bs' i" by (rule Suc.prems) simp_all
  have r: "adv m bs tb \<A>c (Suc i) js' = adv m bs' tb \<A>c (Suc i) js'" for js'
    by (rule ext, rule Suc.IH) (rule Suc.prems, simp_all)
  show ?case unfolding adv.simps by (rule step_cong_bs[where bs=bs and bs'=bs' and i=i, OF b]) (simp add: r)
qed

lemma aft_cong:
  assumes "\<And>i'. i < i' \<Longrightarrow> i' \<le> i + n \<Longrightarrow> bs i' = bs' i'"
  shows "aft n bs tb \<A>c fin bad i = aft n bs' tb \<A>c fin bad i"
  using assms
proof (induction n arbitrary: i)
  case 0
  show ?case by (intro ext) simp
next
  case (Suc n)
  have b: "bs (Suc i) = bs' (Suc i)" by (rule Suc.prems) simp_all
  have r: "aft n bs tb \<A>c fin bad (Suc i) = aft n bs' tb \<A>c fin bad (Suc i)"
    by (rule Suc.IH) (rule Suc.prems, simp_all)
  have s: "step bs tb (Suc i) js r k bad = step bs' tb (Suc i) js r k bad" for js r k
    by (rule step_cong_bs[where bs=bs and bs'=bs' and i="Suc i", OF b]) simp
  show ?case by (intro ext) (simp add: r s)
qed

text \<open>The run with n + 1 challenges whose challenge k carries the bit b is the single-challenge
  game for the reduction, as an equality of programs.\<close>

lemma hyb_prog:
  assumes kn: "k \<le> n"
  shows "mprog (bs(k := b)) n tb u rl \<A>1 \<A>c \<A>2 \<A>3
     = sprog b tb u rl (B1 k bs \<A>1 \<A>c) (B2 (n - k) k bs \<A>c \<A>2) (B3 \<A>3)"
proof -
  define n' where "n' = n - k"
  have n: "n = k + n'" using kn by (simp add: n'_def)
  let ?bs = "bs(k := b)"
  let ?mid = "\<lambda>x. case x of None \<Rightarrow> Done False
      | Some (js, r') \<Rightarrow> (case r' of (j, ctx, m0, m1, st) \<Rightarrow>
          if j < 2 ^ bits \<and> valid_msgs m0 m1
          then bind_gpv (S.sealg j b (S.pkt j tb ctx) ctx m0 m1)
            (\<lambda>ct. bind_gpv (aft n' bs tb \<A>c (fin2 \<A>2) bad2 k js st ct) (post j rl \<A>3))
          else Done False)"
  have a1: "adv k ?bs tb \<A>c 0 [] r = adv k bs tb \<A>c 0 [] r" for r by (rule adv_cong) simp
  have a2: "aft n' ?bs tb \<A>c fin bad k = aft n' bs tb \<A>c fin bad k" for fin bad by (rule aft_cong) simp
  have t0: "aft n' bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) k (j # js) st
      = (\<lambda>ct. bind_gpv (aft n' bs tb \<A>c (fin2 \<A>2) bad2 k js st ct) (post j rl \<A>3))" for j js st
    by (rule ext) (use aft_tail[where ?js1.0="[]"] in simp)
  have st: "step ?bs tb k js r' (aft n' bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) k) (Done False) = ?mid (Some (js, r'))" for js r'
  proof -
    obtain j ctx m0 m1 st' where r: "r' = (j, ctx, m0, m1, st')" by (cases r')
    show ?thesis unfolding r by (simp add: step_tuple t0)
  qed
  have m: "(case x of None \<Rightarrow> Done False
      | Some (js', r') \<Rightarrow> step ?bs tb k js' r' (aft n' ?bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) k) (Done False)) = ?mid x" for x
  proof (cases x)
    case None
    then show ?thesis by simp
  next
    case (Some a)
    obtain js' r' where a: "a = (js', r')" by (cases a)
    have "step ?bs tb k js' r' (aft n' ?bs tb \<A>c (finA rl \<A>2 \<A>3) (Done False) k) (Done False) = ?mid (Some (js', r'))"
      by (simp only: a2 st)
    then show ?thesis unfolding Some a by simp
  qed
  have L: "mprog ?bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (adv k bs tb \<A>c 0 [] r) ?mid)"
    unfolding mprog_def n by (simp only: step_split0 a1 m)
  have pt: "sbody b tb rl (B2 n' k bs \<A>c \<A>2) (B3 \<A>3) (kreq tb x) = ?mid x" for x
  proof (cases x)
    case None
    then show ?thesis by (simp add: kreq_def dead_def sbody_def)
  next
    case (Some a)
    obtain js j ctx m0 m1 st where a: "a = (js, j, ctx, m0, m1, st)" by (cases a) auto
    show ?thesis unfolding Some a
      by (simp add: kreq_def dead_def sbody_def B2_def post_def[abs_def])
  qed
  have R: "sprog b tb u rl (B1 k bs \<A>1 \<A>c) (B2 n' k bs \<A>c \<A>2) (B3 \<A>3)
      = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (adv k bs tb \<A>c 0 [] r) ?mid)"
    by (simp only: sprog_def B1_def bind_gpv_assoc Done_bind_gpv pt)
  show ?thesis unfolding n'_def[symmetric] by (simp only: L R)
qed

lemma hyb_game:
  assumes "k \<le> n"
  shows "matk_game (bs(k := b)) n \<A>1 \<A>c \<A>2 \<A>3
     = atk_game b (B1 k bs \<A>1 \<A>c) (B2 (n - k) k bs \<A>c \<A>2) (B3 \<A>3)"
  by (simp only: matk_game_def atk_gpv hyb_prog[OF assms])

lemma mprog_cong:
  assumes "\<And>i. i \<le> n \<Longrightarrow> bs i = bs' i"
  shows "mprog bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = mprog bs' n tb u rl \<A>1 \<A>c \<A>2 \<A>3"
proof -
  have a: "aft n bs tb \<A>c fin bad 0 = aft n bs' tb \<A>c fin bad 0" for fin bad
    by (rule aft_cong) (rule assms, simp)
  have b: "bs 0 = bs' 0" by (rule assms) simp
  have s: "step bs tb 0 js r k bad = step bs' tb 0 js r k bad" for js r k bad
    by (rule step_cong_bs[where bs=bs and bs'=bs' and i=0, OF b]) simp
  show ?thesis by (simp add: mprog_def a s)
qed

text \<open>The hybrid. The n + 1 challenges cost n + 1 single-challenge advantages; in the reduction
  for challenge k the earlier challenges carry the left message and the later ones the right.\<close>

theorem multi_hybrid:
  "matk_adv n \<A>1 \<A>c \<A>2 \<A>3
   \<le> (\<Sum>k<Suc n. atk_adv (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3))"
proof -
  let ?H = "\<lambda>k. spmf (matk_game (\<lambda>i. i < k) n \<A>1 \<A>c \<A>2 \<A>3) True"
  have "mprog (\<lambda>_. True) n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = mprog (\<lambda>i. i < Suc n) n tb u rl \<A>1 \<A>c \<A>2 \<A>3" for tb u rl
    by (rule mprog_cong) simp
  then have top: "matk_game (\<lambda>_. True) n \<A>1 \<A>c \<A>2 \<A>3 = matk_game (\<lambda>i. i < Suc n) n \<A>1 \<A>c \<A>2 \<A>3"
    by (simp only: matk_game_def)
  have bot: "matk_game (\<lambda>_. False) n \<A>1 \<A>c \<A>2 \<A>3 = matk_game (\<lambda>i. i < 0) n \<A>1 \<A>c \<A>2 \<A>3" by simp
  have stp: "\<bar>?H k - ?H (Suc k)\<bar>
      = atk_adv (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)" if "k \<le> n" for k
  proof -
    have u1: "(\<lambda>i. i < k)(k := True) = (\<lambda>i. i < Suc k)" by (auto simp add: fun_eq_iff)
    have u0: "(\<lambda>i. i < k)(k := False) = (\<lambda>i. i < k)" by (auto simp add: fun_eq_iff)
    have "matk_game ((\<lambda>i. i < k)(k := True)) n \<A>1 \<A>c \<A>2 \<A>3
        = atk_game True (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)"
      by (rule hyb_game[OF that])
    then have s: "?H (Suc k) = spmf (atk_game True (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)) True"
      by (simp only: u1)
    have "matk_game ((\<lambda>i. i < k)(k := False)) n \<A>1 \<A>c \<A>2 \<A>3
        = atk_game False (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)"
      by (rule hyb_game[OF that])
    then have z: "?H k = spmf (atk_game False (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)) True"
      by (simp only: u0)
    show ?thesis unfolding s z atk_adv_def by (rule abs_minus_commute)
  qed
  have "matk_adv n \<A>1 \<A>c \<A>2 \<A>3 = \<bar>?H (Suc n) - ?H 0\<bar>"
    by (simp only: matk_adv_def top bot)
  also have "\<dots> = \<bar>?H 0 - ?H (Suc n)\<bar>" by (rule abs_minus_commute)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<bar>?H k - ?H (Suc k)\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>k<Suc n. atk_adv (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3))"
    by (rule sum.cong[OF refl], rule stp) simp
  finally show ?thesis .
qed

subsection \<open>The premises of the single-challenge theorem, for the reductions\<close>

lemma step_lossless:
  assumes "\<And>js st ct. lossless_gpv \<I>_full (k js st ct)" "lossless_gpv \<I>_full bad"
  shows "lossless_gpv \<I>_full (step bs tb i js r k bad)"
  by (auto simp add: step_def S.sealg_lossless assms split: prod.split)

lemma aft_lossless:
  assumes c: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
    and f: "\<And>js st ct. lossless_gpv \<I>_full (fin js st ct)" and b: "lossless_gpv \<I>_full bad"
  shows "lossless_gpv \<I>_full (aft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: f)
next
  case (Suc n)
  have "lossless_gpv \<I>_full (step bs tb (Suc i) js r (aft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule step_lossless) (rule Suc.IH, rule b)
  then show ?case by (simp add: c)
qed

lemma B2_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
  shows "lossless_gpv \<I>_full (B2 m k bs \<A>c \<A>2 s ct)"
proof -
  obtain tb js st where s: "s = (tb, js, st)" by (cases s)
  show ?thesis unfolding s B2_def prod.case
    by (rule aft_lossless) (simp_all add: assms fin2_def bad2_def)
qed

lemma B3_lossless:
  assumes "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
  shows "lossless_gpv \<I>_full (B3 \<A>3 s r)"
  by (auto simp add: B3_def assms split: prod.split)

text \<open>Query counts. \<open>adds (S.ro 0) c p\<close>: from any table, a run of p leaves at most c more points
  in the oracle's table.\<close>

lemma seal_adds: "adds (S.ro 0) 1 (S.sealg j b P ctx m0 m1)"
proof -
  have "adds (S.ro j) 1 (S.sealg j b P ctx m0 m1)" by (rule S.sealg_adds)
  then show ?thesis by (simp only: ro_agree[of j])
qed

lemma step_adds:
  assumes k: "\<And>js st ct. adds (S.ro 0) c (k js st ct)" and bad: "adds (S.ro 0) 0 bad"
  shows "adds (S.ro 0) (Suc c) (step bs tb i js r k bad)"
proof -
  obtain j ctx m0 m1 st where r: "r = (j, ctx, m0, m1, st)" by (cases r)
  have "adds (S.ro 0) (1 + c) (bind_gpv (S.sealg j (bs i) (S.pkt j tb ctx) ctx m0 m1) (k (j # js) st))"
    by (rule adds_bind) (rule seal_adds, rule k)
  moreover have "adds (S.ro 0) (Suc c) bad" by (rule adds_mono[OF bad]) simp
  ultimately show ?thesis unfolding r by (simp add: step_def)
qed

lemma adv_adds:
  assumes c: "\<And>st ct. adds (S.ro 0) qc (\<A>c st ct)"
  shows "adds (S.ro 0) (m * Suc qc) (adv m bs tb \<A>c i js r)"
proof (induction m arbitrary: i js r)
  case 0
  show ?case by (simp add: adds_Done)
next
  case (Suc m)
  have h: "adds (S.ro 0) (qc + m * Suc qc) (bind_gpv (\<A>c st ct) (adv m bs tb \<A>c (Suc i) js'))" for js' st ct
    by (rule adds_bind) (rule c, rule Suc.IH)
  have "adds (S.ro 0) (Suc (qc + m * Suc qc))
      (step bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (adv m bs tb \<A>c (Suc i) js')) (Done None))"
    by (rule step_adds) (rule h, rule adds_Done)
  moreover have "Suc m * Suc qc = Suc (qc + m * Suc qc)" by simp
  ultimately show ?case by (simp only: adv.simps)
qed

lemma aft_adds:
  assumes c: "\<And>st ct. adds (S.ro 0) qc (\<A>c st ct)"
    and f: "\<And>js st ct. adds (S.ro 0) cf (fin js st ct)" and b: "adds (S.ro 0) 0 bad"
  shows "adds (S.ro 0) (n * Suc qc + cf) (aft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: f)
next
  case (Suc n)
  have h: "adds (S.ro 0) (Suc (n * Suc qc + cf)) (step bs tb (Suc i) js r (aft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule step_adds) (rule Suc.IH, rule b)
  have "adds (S.ro 0) (qc + Suc (n * Suc qc + cf))
      (bind_gpv (\<A>c st ct) (\<lambda>r. step bs tb (Suc i) js r (aft n bs tb \<A>c fin bad (Suc i)) bad))"
    by (rule adds_bind) (rule c, rule h)
  then show ?case by (simp add: algebra_simps)
qed

lemma abudget_adds:
  assumes a1: "\<And>tb u. adds (S.ro 0) c1 (\<A>1 tb u)" and a2: "\<And>st ct. adds (S.ro 0) c2 (\<A>2 st ct)"
    and a3: "\<And>st r. adds (S.ro 0) c3 (\<A>3 st r)" and q: "c1 + c2 + c3 \<le> q"
  shows "abudget q \<A>1 \<A>2 \<A>3"
  unfolding abudget_def
proof (intro allI impI conjI)
  fix tb u z
  assume z: "z \<in> set_spmf (exec_gpv (S.ro 0) (\<A>1 tb u) Map.empty)"
  have z1: "finite (dom (snd z))" "card (dom (snd z)) \<le> c1"
    using addsD[OF a1 z] by simp_all
  show "finite (dom (snd z))" by (rule z1(1))
  show "card (dom (snd z)) \<le> q" using z1(2) q by linarith
  fix ct y
  assume y: "y \<in> set_spmf (exec_gpv (S.ro 0) (\<A>2 (snd (snd (snd (snd (fst z))))) ct) (snd z))"
  have y1: "dom (snd z) \<subseteq> dom (snd y)" "finite (dom (snd y))" "card (dom (snd y)) \<le> card (dom (snd z)) + c2"
    using addsD[OF a2 y z1(1)] by simp_all
  have uy: "dom (snd z) \<union> dom (snd y) = dom (snd y)" using y1(1) by blast
  show "finite (dom (snd z) \<union> dom (snd y))" unfolding uy by (rule y1(2))
  show "card (dom (snd z) \<union> dom (snd y)) \<le> q" unfolding uy using y1(3) z1(2) q by linarith
  fix r w
  assume w: "w \<in> set_spmf (exec_gpv (S.ro 0) (\<A>3 (snd (snd (fst y))) r) (snd y))"
  have w1: "dom (snd y) \<subseteq> dom (snd w)" "finite (dom (snd w))" "card (dom (snd w)) \<le> card (dom (snd y)) + c3"
    using addsD[OF a3 w y1(2)] by simp_all
  have uw: "dom (snd z) \<union> dom (snd w) = dom (snd w)" using y1(1) w1(1) by blast
  show "finite (dom (snd z) \<union> dom (snd w))" unfolding uw by (rule w1(2))
  show "card (dom (snd z) \<union> dom (snd w)) \<le> q" unfolding uw using w1(3) y1(3) z1(2) q by linarith
qed

lemma B_budget:
  assumes kn: "k \<le> n"
    and a1: "\<And>tb u. adds (S.ro 0) q1 (\<A>1 tb u)" and ac: "\<And>st ct. adds (S.ro 0) qc (\<A>c st ct)"
    and a2: "\<And>st ct. adds (S.ro 0) q2 (\<A>2 st ct)" and a3: "\<And>st r. adds (S.ro 0) q3 (\<A>3 st r)"
  shows "abudget (q1 + n * Suc qc + q2 + q3) (B1 k bs \<A>1 \<A>c) (B2 (n - k) k bs \<A>c \<A>2) (B3 \<A>3)"
proof (rule abudget_adds[where ?c1.0="q1 + (k * Suc qc + 0)" and ?c2.0="(n - k) * Suc qc + (q2 + 0)" and ?c3.0=q3])
  show "adds (S.ro 0) (q1 + (k * Suc qc + 0)) (B1 k bs \<A>1 \<A>c tb u)" for tb u
    unfolding B1_def by (rule adds_bind, rule a1, rule adds_bind, rule adv_adds[OF ac], rule adds_Done)
  show "adds (S.ro 0) ((n - k) * Suc qc + (q2 + 0)) (B2 (n - k) k bs \<A>c \<A>2 s ct)" for s ct
  proof -
    obtain tb js st where s: "s = (tb, js, st)" by (cases s)
    have f: "adds (S.ro 0) (q2 + 0) (fin2 \<A>2 js st ct)" for js st ct
      unfolding fin2_def by (rule adds_bind) (rule a2, rule adds_Done)
    show ?thesis unfolding s B2_def prod.case
      by (rule aft_adds[OF ac f]) (simp add: bad2_def adds_Done)
  qed
  show "adds (S.ro 0) q3 (B3 \<A>3 s r)" for s r
  proof -
    obtain flag st2 where s: "s = (flag, st2)" by (cases s)
    show ?thesis unfolding s B3_def prod.case
      by (cases flag) (simp_all add: a3 adds_mono[OF adds_Done])
  qed
  have "k * Suc qc + (n - k) * Suc qc = n * Suc qc"
    using kn by (simp add: add_mult_distrib[symmetric])
  then show "q1 + (k * Suc qc + 0) + ((n - k) * Suc qc + (q2 + 0)) + q3 \<le> q1 + n * Suc qc + q2 + q3"
    by simp
qed

text \<open>
  Ticket secrecy for n + 1 challenge ciphertexts. The stages after the first are lossless;
  stage 1 adds at most q1 points to the oracle's table, each later request qc, the resolution
  q2 and the guess q3. The bound is the single-challenge bound of \<open>ticket_adaptive_secrecy\<close>,
  once per challenge, with the query budget enlarged by the n + 1 sealing queries.
\<close>

theorem ticket_multi_secrecy:
  assumes lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and a1: "\<And>tb u. adds (S.ro 0) q1 (\<A>1 tb u)" and ac: "\<And>st ct. adds (S.ro 0) qc (\<A>c st ct)"
    and a2: "\<And>st ct. adds (S.ro 0) q2 (\<A>2 st ct)" and a3: "\<And>st r. adds (S.ro 0) q3 (\<A>3 st r)"
  shows "matk_adv n \<A>1 \<A>c \<A>2 \<A>3
   \<le> (\<Sum>k<Suc n. \<Sum>j<2 ^ bits. S.tk_bound j (q1 + n * Suc qc + q2 + q3)
         (S.A1of j oth (B1 k (\<lambda>i. i < k) \<A>1 \<A>c)) (S.A2of j (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)))"
proof -
  have "matk_adv n \<A>1 \<A>c \<A>2 \<A>3
      \<le> (\<Sum>k<Suc n. atk_adv (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3))"
    by (rule multi_hybrid)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<Sum>j<2 ^ bits. S.tk_bound j (q1 + n * Suc qc + q2 + q3)
         (S.A1of j oth (B1 k (\<lambda>i. i < k) \<A>1 \<A>c)) (S.A2of j (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)))"
  proof (rule sum_mono)
    fix k assume "k \<in> {..<Suc n}"
    then have kn: "k \<le> n" by simp
    show "atk_adv (B1 k (\<lambda>i. i < k) \<A>1 \<A>c) (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)
        \<le> (\<Sum>j<2 ^ bits. S.tk_bound j (q1 + n * Suc qc + q2 + q3)
         (S.A1of j oth (B1 k (\<lambda>i. i < k) \<A>1 \<A>c)) (S.A2of j (B2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (B3 \<A>3)))"
      by (rule ticket_adaptive_secrecy[OF B2_lossless[OF lc l2] B3_lossless[OF l3] B_budget[OF kn a1 ac a2 a3]])
  qed
  finally show ?thesis .
qed

end

text \<open>The premises of the theorem hold for the adversary that asks nothing and guesses False.\<close>

lemma multi_premises_met:
  "lossless_gpv \<I>_full (Done x :: ('r, 'o, 'i) gpv)" "adds oracle 0 (Done x)"
  by (simp_all add: adds_Done)

end
