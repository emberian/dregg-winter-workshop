theory Dispute
  imports Main
begin

text \<open>
  Blame from a published dispute, after \<open>resolve_dispute\<close> in
  pqtr/crates/pqtr-mpc/src/protocol.rs (commit 7f1dcab, lines 817-924) and the rules in
  pqtr/docs/reports/pqtr-mpc-fix.md, section 1, item 6.

  Every party posts its seed, its inbox and its outbox on the chain. The resolver replays each
  party's deterministic program on its posted seed, on the inbox reconstructed from the chain,
  and on the public posts, and compares.

  Modelled: signed point-to-point messages (a validity predicate stands for signature, session
  and round checks), the dispute posts, relayed links, the public posts, the six blame rules,
  and disputed pairs. The adversary is implicit: the chain and the set of valid messages are
  arbitrary, except for what is stated about honest parties.
\<close>

record ('r, 'p, 'b, 'sig) msg =
  mround :: 'r
  mfrom :: 'p
  mto :: 'p
  mbody :: 'b
  msig :: 'sig

definition slot :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "slot r a b m \<longleftrightarrow> mround m = r \<and> mfrom m = a \<and> mto m = b"

record ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain =
  posts :: "'k \<Rightarrow> 'p \<Rightarrow> 'post option"
    \<comment> \<open>the first post of a party in a public round\<close>
  relays :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg option"
    \<comment> \<open>the first relay post by the sender for (round, sender, recipient)\<close>
  reveals :: "'p \<Rightarrow> ('seed \<times> ('r, 'p, 'b, 'sig) msg list \<times> ('r, 'p, 'b, 'sig) msg list) option"
    \<comment> \<open>the dispute post: seed, inbox, outbox\<close>

lemma find_SomeD: "find P xs = Some x \<Longrightarrow> P x \<and> x \<in> set xs"
  by (induction xs) (auto split: if_split_asm)

section \<open>The resolver\<close>

locale dispute_rules =
  fixes valid :: "('r, 'p, 'b, 'sig) msg \<Rightarrow> bool"
    and relayed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"   \<comment> \<open>sender, recipient: this link goes over the chain\<close>
    and prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)"
      \<comment> \<open>the program of a party: from its seed, its inbox (round, sender) and the public posts
          to the messages it sends (round, recipient) and the posts it makes\<close>
begin

definition seed_of :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'seed" where
  "seed_of C p = fst (the (reveals C p))"

definition inb :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg list" where
  "inb C p = (case reveals C p of None \<Rightarrow> [] | Some x \<Rightarrow> fst (snd x))"

definition outb :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg list" where
  "outb C p = (case reveals C p of None \<Rightarrow> [] | Some x \<Rightarrow> snd (snd x))"

text \<open>The first validly signed copy of a message slot that the recipient presents, and the
  first that the sender presents. Relayed links are not looked up here.\<close>

definition recv :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "recv C r a b = (if relayed a b then None else map_option mbody (find (\<lambda>m. valid m \<and> slot r a b m) (inb C b)))"

definition sent :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "sent C r a b = (if relayed a b then None else map_option mbody (find (\<lambda>m. valid m \<and> slot r a b m) (outb C a)))"

text \<open>The inbox the resolver replays party p on: (round, sender) to body.\<close>

definition rinbox :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "rinbox C p r a = (if relayed a p
     then (case relays C r a p of Some m \<Rightarrow> if valid m then Some (mbody m) else None | None \<Rightarrow> None)
     else recv C r a p)"

definition expected :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p
    \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)" where
  "expected C p = prog p (seed_of C p) (rinbox C p) (posts C)"

text \<open>The blame rules.\<close>

definition blamed :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "blamed C p \<longleftrightarrow>
     reveals C p = None
     \<comment> \<open>no dispute post\<close>
   \<or> (\<exists>m m'. m \<in> set (outb C p) \<and> m' \<in> set (outb C p) \<and> valid m \<and> valid m' \<and> mfrom m = p \<and> mfrom m' = p
        \<and> \<not> relayed p (mto m) \<and> mround m = mround m' \<and> mto m = mto m' \<and> mbody m \<noteq> mbody m')
     \<comment> \<open>two signed versions of one message in its own outbox\<close>
   \<or> (\<exists>q m m'. m \<in> set (inb C q) \<and> m' \<in> set (inb C q) \<and> valid m \<and> valid m' \<and> mto m = q \<and> mto m' = q
        \<and> mfrom m = p \<and> mfrom m' = p \<and> \<not> relayed p q \<and> mround m = mround m' \<and> mbody m \<noteq> mbody m')
     \<comment> \<open>two signed versions of one message in a recipient's inbox\<close>
   \<or> (\<exists>r q bs br. sent C r p q = Some bs \<and> recv C r p q = Some br \<and> bs \<noteq> br)
     \<comment> \<open>sender and recipient present different signed copies\<close>
   \<or> (\<exists>r q b. fst (expected C p) r q = Some b \<and>
        (if relayed p q then \<not> (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)
         else (case recv C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> sent C r p q = None)))
     \<comment> \<open>a message of its replay: the recipient's signed copy differs, or nobody presents it,
         or (relayed link) the relay post is missing, invalid or different\<close>
   \<or> (\<exists>k post. snd (expected C p) k = Some post \<and> posts C k p \<noteq> Some post)
     \<comment> \<open>a public post differs from its replay or is missing\<close>"

text \<open>A disputed pair: a message of the sender's replay that only the sender presents, when
  neither of the two is blamed.\<close>

definition unseen :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "unseen C p q \<longleftrightarrow> (\<exists>r b. fst (expected C p) r q = Some b \<and> \<not> relayed p q \<and> recv C r p q = None \<and> sent C r p q \<noteq> None)"

definition disputed :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "disputed C p q \<longleftrightarrow> (unseen C p q \<or> unseen C q p) \<and> \<not> blamed C p \<and> \<not> blamed C q"

lemma blamed_replay:
  "\<lbrakk> fst (expected C p) r q = Some b;
     if relayed p q then \<not> (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)
     else (case recv C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> sent C r p q = None) \<rbrakk>
   \<Longrightarrow> blamed C p"
  unfolding blamed_def by (rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1) blast

lemma blamed_post: "\<lbrakk> snd (expected C p) k = Some x; posts C k p \<noteq> Some x \<rbrakk> \<Longrightarrow> blamed C p"
  unfolding blamed_def by (rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2) blast

lemma recv_SomeD:
  "recv C r a b = Some x \<Longrightarrow> \<exists>m. m \<in> set (inb C b) \<and> valid m \<and> slot r a b m \<and> mbody m = x"
  unfolding recv_def by (auto split: if_split_asm dest: find_SomeD)

lemma sent_SomeD:
  "sent C r a b = Some x \<Longrightarrow> \<exists>m. m \<in> set (outb C a) \<and> valid m \<and> slot r a b m \<and> mbody m = x"
  unfolding sent_def by (auto split: if_split_asm dest: find_SomeD)

lemma recv_presented:
  "\<lbrakk> m \<in> set (inb C b); valid m; slot r a b m; \<not> relayed a b \<rbrakk> \<Longrightarrow> recv C r a b \<noteq> None"
  unfolding recv_def by (auto simp add: find_None_iff)

lemma sent_presented:
  "\<lbrakk> m \<in> set (outb C a); valid m; slot r a b m; \<not> relayed a b \<rbrakk> \<Longrightarrow> sent C r a b \<noteq> None"
  unfolding sent_def by (auto simp add: find_None_iff)

section \<open>What an honest party does\<close>

text \<open>
  For an honest party p, on the final chain C:
  \<^item> it posted its dispute reveal;
  \<^item> every validly signed message with sender p is one its program sent: nobody forges its
    signature, and it signs only its program's messages, where the program ran on the seed it
    reveals and on the inbox the resolver reconstructs for it (it presents the inbox it used,
    it used the first validly signed message of each slot, and on a relayed link the first
    relay post of the sender if validly signed);
  \<^item> it presents every message it sent, or posted it as a relay on a relayed link;
  \<^item> its public posts are those of its program.
\<close>

definition honest_view :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "honest_view C p \<longleftrightarrow>
     reveals C p \<noteq> None
   \<and> (\<forall>m. valid m \<and> mfrom m = p \<longrightarrow> fst (expected C p) (mround m) (mto m) = Some (mbody m))
   \<and> (\<forall>r q b. fst (expected C p) r q = Some b \<longrightarrow>
        (if relayed p q then (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)
         else (\<exists>m \<in> set (outb C p). valid m \<and> slot r p q m)))
   \<and> (\<forall>k post. snd (expected C p) k = Some post \<longrightarrow> posts C k p = Some post)"

text \<open>Delivery from p to q: every message of p's replay on a direct link is in the inbox q
  presents. Between two honest parties this is synchrony of the point-to-point network.\<close>

definition delivered :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "delivered C p q \<longleftrightarrow> (\<forall>r b. fst (expected C p) r q = Some b \<and> \<not> relayed p q
     \<longrightarrow> (\<exists>m \<in> set (inb C q). valid m \<and> slot r p q m))"

section \<open>Soundness\<close>

text \<open>An honest party is never blamed, whatever the other parties post and sign.\<close>

theorem honest_never_blamed:
  assumes h: "honest_view C p"
  shows "\<not> blamed C p"
proof
  assume b: "blamed C p"
  from h have rev: "reveals C p \<noteq> None"
    and sig0: "\<forall>m. valid m \<and> mfrom m = p \<longrightarrow> fst (expected C p) (mround m) (mto m) = Some (mbody m)"
    and pres0: "\<forall>r q b. fst (expected C p) r q = Some b \<longrightarrow>
        (if relayed p q then (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)
         else (\<exists>m \<in> set (outb C p). valid m \<and> slot r p q m))"
    and post0: "\<forall>k post. snd (expected C p) k = Some post \<longrightarrow> posts C k p = Some post"
    unfolding honest_view_def by simp_all
  have sig: "fst (expected C p) (mround m) (mto m) = Some (mbody m)" if "valid m" "mfrom m = p" for m
    using sig0 that by simp
  have pres: "if relayed p q then (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)
         else (\<exists>m \<in> set (outb C p). valid m \<and> slot r p q m)" if "fst (expected C p) r q = Some b" for r q b
    using pres0 that by simp
  have same: "mbody m = mbody m'"
    if "valid m" "valid m'" "mfrom m = p" "mfrom m' = p" "mround m = mround m'" "mto m = mto m'" for m m'
    using sig[OF that(1,3)] sig[OF that(2,4)] that(5,6) by simp
  have slot_body: "x = b" if "valid m" "slot r p q m" "mbody m = x" "fst (expected C p) r q = Some b" for m r q x b
    using sig[OF that(1)] that(2-4) by (simp add: slot_def)
  have n1: "reveals C p \<noteq> None" by (rule rev)
  have n2: "\<not> (\<exists>m m'. m \<in> set (outb C p) \<and> m' \<in> set (outb C p) \<and> valid m \<and> valid m' \<and> mfrom m = p \<and> mfrom m' = p
        \<and> \<not> relayed p (mto m) \<and> mround m = mround m' \<and> mto m = mto m' \<and> mbody m \<noteq> mbody m')"
    using same by blast
  have n3: "\<not> (\<exists>q m m'. m \<in> set (inb C q) \<and> m' \<in> set (inb C q) \<and> valid m \<and> valid m' \<and> mto m = q \<and> mto m' = q
        \<and> mfrom m = p \<and> mfrom m' = p \<and> \<not> relayed p q \<and> mround m = mround m' \<and> mbody m \<noteq> mbody m')"
  proof (intro notI, elim exE conjE)
    fix q m m'
    assume "valid m" "valid m'" "mto m = q" "mto m' = q" "mfrom m = p" "mfrom m' = p" "mround m = mround m'"
      "mbody m \<noteq> mbody m'"
    then show False using same[of m m'] by simp
  qed
  have n4: "\<not> (\<exists>r q bs br. sent C r p q = Some bs \<and> recv C r p q = Some br \<and> bs \<noteq> br)"
  proof (intro notI, elim exE conjE)
    fix r q bs br
    assume c: "sent C r p q = Some bs" "recv C r p q = Some br" "bs \<noteq> br"
    from sent_SomeD[OF c(1)] obtain m where m: "valid m" "slot r p q m" "mbody m = bs" by blast
    from recv_SomeD[OF c(2)] obtain m' where m': "valid m'" "slot r p q m'" "mbody m' = br" by blast
    have "mbody m = mbody m'" using same[OF m(1) m'(1)] m(2) m'(2) by (simp add: slot_def)
    then show False using c(3) m(3) m'(3) by simp
  qed
  have n5: "\<not> (\<exists>r q b. fst (expected C p) r q = Some b \<and>
        (if relayed p q then \<not> (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)
         else (case recv C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> sent C r p q = None)))"
  proof (intro notI, elim exE conjE)
    fix r q x
    assume e: "fst (expected C p) r q = Some x"
      and c: "if relayed p q then \<not> (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = x)
         else (case recv C r p q of Some b' \<Rightarrow> b' \<noteq> x | None \<Rightarrow> sent C r p q = None)"
    show False
    proof (cases "relayed p q")
      case True then show False using c pres[OF e] by simp
    next
      case False
      show False
      proof (cases "recv C r p q")
        case None
        from pres[OF e] False obtain m where "m \<in> set (outb C p)" "valid m" "slot r p q m" by auto
        then have "sent C r p q \<noteq> None" using False by (rule sent_presented)
        then show False using c False None by simp
      next
        case (Some b')
        from recv_SomeD[OF Some] obtain m where "valid m" "slot r p q m" "mbody m = b'" by blast
        then have "b' = x" using e by (rule slot_body)
        then show False using c False Some by simp
      qed
    qed
  qed
  have n6: "\<not> (\<exists>k post. snd (expected C p) k = Some post \<and> posts C k p \<noteq> Some post)"
    using post0 by blast
  show False using b unfolding blamed_def by (simp only: n1 n2 n3 n4 n5 n6 simp_thms)
qed

text \<open>A disputed pair never consists of two parties between which messages are delivered. So
  if messages between honest parties are delivered, a disputed pair contains a corrupt party.\<close>

theorem disputed_pair_not_delivered:
  assumes "disputed C p q"
  shows "\<not> (delivered C p q \<and> delivered C q p)"
proof
  assume d: "delivered C p q \<and> delivered C q p"
  have no: "\<not> unseen C a b" if "delivered C a b" for a b
  proof
    assume "unseen C a b"
    then obtain r x where e: "fst (expected C a) r b = Some x" "\<not> relayed a b" "recv C r a b = None"
      unfolding unseen_def by blast
    from that e(1,2) obtain m where "m \<in> set (inb C b)" "valid m" "slot r a b m" unfolding delivered_def by blast
    then have "recv C r a b \<noteq> None" using e(2) by (rule recv_presented)
    then show False using e(3) by simp
  qed
  show False using assms d no unfolding disputed_def by blast
qed

corollary disputed_pair_has_corrupt:
  assumes "disputed C p q" and "\<And>a b. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> delivered C a b"
  shows "p \<notin> H \<or> q \<notin> H"
  using disputed_pair_not_delivered[OF assms(1)] assms(2) by blast

text \<open>Exclusion: a party in disputes with more parties than can be corrupt is itself corrupt
  (H is the set of honest parties, at most t parties are outside it).\<close>

corollary many_disputes_corrupt:
  assumes del: "\<And>a b. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> delivered C a b"
    and "finite (- H)" "card (- H) \<le> t"
    and "\<And>q. q \<in> Q \<Longrightarrow> disputed C p q" "t < card Q"
  shows "p \<notin> H"
proof
  assume p: "p \<in> H"
  have "Q \<subseteq> - H" using disputed_pair_has_corrupt[OF assms(4) del] p by blast
  then have "card Q \<le> card (- H)" using assms(2) by (intro card_mono) auto
  then show False using assms(3,5) by linarith
qed

end

section \<open>Completeness: a failed check names someone or yields a disputed pair\<close>

text \<open>
  \<open>check_fails\<close> is the public check on the posts (it includes a complaint flag). The
  assumption on the protocol: whenever every party's messages and posts are those of its
  program on some seed and on an inbox that contains at least the messages the other
  programs sent, the check passes. This is correctness of the underlying protocol for every
  choice of seeds.
\<close>

locale dispute = dispute_rules valid relayed prog
  for valid :: "('r, 'p, 'b, 'sig) msg \<Rightarrow> bool" and relayed
    and prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)" +
  fixes check_fails :: "('k \<Rightarrow> 'p \<Rightarrow> 'post option) \<Rightarrow> bool"
  assumes complete: "\<lbrakk> \<And>p r q b. fst (prog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b;
                       \<And>p k x. snd (prog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x \<rbrakk>
      \<Longrightarrow> \<not> check_fails P"
begin

theorem failed_check_names_someone:
  assumes "check_fails (posts C)"
  shows "(\<exists>p. blamed C p) \<or> (\<exists>p q. disputed C p q)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have nb: "\<And>p. \<not> blamed C p" and nd: "\<And>p q. \<not> disputed C p q" by blast+
  have nu: "\<not> unseen C p q" for p q using nd[of p q] nb unfolding disputed_def by blast
  have msgs: "rinbox C q r p = Some b" if e: "fst (expected C p) r q = Some b" for p r q b
  proof (cases "relayed p q")
    case True
    have "\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b"
    proof (rule ccontr)
      assume "\<not> (\<exists>m. relays C r p q = Some m \<and> valid m \<and> mbody m = b)"
      then have "blamed C p" using True by (intro blamed_replay[OF e]) simp
      then show False using nb by blast
    qed
    then show ?thesis using True by (auto simp add: rinbox_def)
  next
    case False
    have c: "\<not> (case recv C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> sent C r p q = None)"
    proof
      assume "case recv C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> sent C r p q = None"
      then have "blamed C p" using False by (intro blamed_replay[OF e]) simp
      then show False using nb by blast
    qed
    have "recv C r p q = Some b"
    proof (cases "recv C r p q")
      case None
      then have "sent C r p q \<noteq> None" using c by simp
      then have "unseen C p q" unfolding unseen_def using e False None by blast
      then show ?thesis using nu by blast
    next
      case (Some b') then show ?thesis using c by simp
    qed
    then show ?thesis using False by (simp add: rinbox_def)
  qed
  have psts: "posts C k p = Some x" if "snd (expected C p) k = Some x" for p k x
    using nb[of p] blamed_post[OF that] by blast
  have "\<not> check_fails (posts C)"
    by (rule complete[of "seed_of C" "rinbox C" "posts C"])
       (use msgs psts in \<open>auto simp add: expected_def\<close>)
  then show False using assms by simp
qed

end

section \<open>An instance, and a run where a corrupt party is blamed\<close>

text \<open>
  Two parties (True, False), one message round, one public round. A party sends its seed (a
  bit) to the other and posts the exclusive or of its seed and the bit it received. The check
  fails unless both posts are present and equal. The valid messages are the two that exist:
  the honest party True sends its seed True; the corrupt party False sends True although the
  seed it later reveals is False.
\<close>

definition toy_prog :: "bool \<Rightarrow> bool \<Rightarrow> (unit \<Rightarrow> bool \<Rightarrow> bool option) \<Rightarrow> (unit \<Rightarrow> bool \<Rightarrow> bool option)
    \<Rightarrow> (unit \<Rightarrow> bool \<Rightarrow> bool option) \<times> (unit \<Rightarrow> bool option)" where
  "toy_prog p sd I P = ((\<lambda>r q. if q \<noteq> p then Some sd else None),
                        (\<lambda>k. Some (sd \<noteq> (case I () (\<not> p) of Some b \<Rightarrow> b | None \<Rightarrow> False))))"

definition toy_check :: "(unit \<Rightarrow> bool \<Rightarrow> bool option) \<Rightarrow> bool" where
  "toy_check P \<longleftrightarrow> P () True = None \<or> P () True \<noteq> P () False"

definition m_honest :: "(unit, bool, bool, unit) msg" where
  "m_honest = \<lparr>mround = (), mfrom = True, mto = False, mbody = True, msig = ()\<rparr>"

definition m_corrupt :: "(unit, bool, bool, unit) msg" where
  "m_corrupt = \<lparr>mround = (), mfrom = False, mto = True, mbody = True, msig = ()\<rparr>"

definition toy_valid :: "(unit, bool, bool, unit) msg \<Rightarrow> bool" where
  "toy_valid m \<longleftrightarrow> m = m_honest \<or> m = m_corrupt"

interpretation toy: dispute toy_valid "\<lambda>_ _. False" toy_prog toy_check
proof
  fix \<sigma> :: "bool \<Rightarrow> bool" and I :: "bool \<Rightarrow> unit \<Rightarrow> bool \<Rightarrow> bool option" and P :: "unit \<Rightarrow> bool \<Rightarrow> bool option"
  assume m: "\<And>p r q b. fst (toy_prog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b"
    and p: "\<And>p k x. snd (toy_prog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x"
  have i: "I q () (\<not> q) = Some (\<sigma> (\<not> q))" for q
    using m[of "\<not> q" "()" q "\<sigma> (\<not> q)"] by (simp add: toy_prog_def)
  have "P () q = Some (\<sigma> q \<noteq> \<sigma> (\<not> q))" for q
    using p[of q "()" "\<sigma> q \<noteq> \<sigma> (\<not> q)"] i[of q] by (simp add: toy_prog_def)
  from this[of True] this[of False] show "\<not> toy_check P" by (auto simp add: toy_check_def)
qed

definition toy_chain :: "(unit, bool, bool, unit, unit, bool, bool) chain" where
  "toy_chain = \<lparr>posts = (\<lambda>k p. Some (if p then False else True)),
                relays = (\<lambda>_ _ _. None),
                reveals = (\<lambda>p. if p then Some (True, [m_corrupt], [m_honest]) else Some (False, [m_honest], [m_corrupt]))\<rparr>"

lemma toy_recv: "toy.recv toy_chain () False True = Some True" "toy.recv toy_chain () True False = Some True"
  by (simp_all add: toy.recv_def toy.inb_def toy_chain_def toy_valid_def slot_def m_honest_def m_corrupt_def)

lemma toy_expected_honest:
  "fst (toy.expected toy_chain True) r q = (if q then None else Some True)"
  "snd (toy.expected toy_chain True) k = Some False"
  using toy_recv
  by (simp_all add: toy.expected_def toy_prog_def toy.rinbox_def toy.seed_of_def toy_chain_def)

text \<open>The honest party satisfies the hypothesis of \<open>honest_never_blamed\<close>; the check fails;
  the corrupt party is blamed; the honest party is not.\<close>

lemma toy_run:
  "toy.honest_view toy_chain True"
  "toy_check (posts toy_chain)"
  "toy.blamed toy_chain False"
  "\<not> toy.blamed toy_chain True"
proof -
  show h: "toy.honest_view toy_chain True"
    unfolding toy.honest_view_def
  proof (intro conjI allI impI)
    show "reveals toy_chain True \<noteq> None" by (simp add: toy_chain_def)
  next
    fix m :: "(unit, bool, bool, unit) msg"
    assume "toy_valid m \<and> mfrom m = True"
    then have "m = m_honest" by (auto simp add: toy_valid_def m_corrupt_def)
    then show "fst (toy.expected toy_chain True) (mround m) (mto m) = Some (mbody m)"
      by (simp add: toy_expected_honest m_honest_def)
  next
    fix r q b
    assume "fst (toy.expected toy_chain True) r q = Some b"
    then have "\<not> q" by (simp add: toy_expected_honest split: if_split_asm)
    then show "if False then \<exists>m. relays toy_chain r True q = Some m \<and> toy_valid m \<and> mbody m = b
        else \<exists>m\<in>set (toy.outb toy_chain True). toy_valid m \<and> slot r True q m"
      by (simp add: toy.outb_def toy_chain_def toy_valid_def slot_def m_honest_def)
  next
    fix k x
    assume "snd (toy.expected toy_chain True) k = Some x"
    then have "x = False" by (simp add: toy_expected_honest)
    then show "posts toy_chain k True = Some x" by (simp add: toy_chain_def)
  qed
  show "toy_check (posts toy_chain)" by (simp add: toy_check_def toy_chain_def)
  have e: "fst (toy.expected toy_chain False) () True = Some False"
    by (simp add: toy.expected_def toy_prog_def toy.seed_of_def toy_chain_def)
  show "toy.blamed toy_chain False" by (rule toy.blamed_replay[OF e]) (simp add: toy_recv(1))
  show "\<not> toy.blamed toy_chain True" using h by (rule toy.honest_never_blamed)
qed

section \<open>Why the honest party must use the inbox the resolver reconstructs\<close>

text \<open>
  \<open>honest_view\<close> runs the honest program on \<open>rinbox\<close>: on a relayed link, the first relay post
  of the sender, and only if its signature is valid. If an honest party instead reads the
  first relay post without checking the signature (as \<open>inbox_map\<close> does in commit 7f1dcab),
  its replay differs from what it did, and the rules blame it. The same toy protocol, with the
  link relayed: the corrupt party False posts a relay with an invalid signature and body True;
  the honest party True reads it and posts its seed xor True. The resolver drops the relay,
  replays True on an empty inbox, expects the other post, and blames True.
\<close>

interpretation toy2: dispute_rules "\<lambda>m :: (unit, bool, bool, bool) msg. msig m" "\<lambda>_ _. True" toy_prog .

definition bad_relay :: "(unit, bool, bool, bool) msg" where
  "bad_relay = \<lparr>mround = (), mfrom = False, mto = True, mbody = True, msig = False\<rparr>"

definition good_relay :: "(unit, bool, bool, bool) msg" where
  "good_relay = \<lparr>mround = (), mfrom = True, mto = False, mbody = True, msig = True\<rparr>"

definition relay_chain :: "(unit, bool, bool, bool, unit, bool, bool) chain" where
  "relay_chain = \<lparr>posts = (\<lambda>k p. Some False),
                  relays = (\<lambda>r a b. if a = b then None else Some (if a then good_relay else bad_relay)),
                  reveals = (\<lambda>p. Some (p, [], []))\<rparr>"

text \<open>The inbox an honest party reads when it does not verify relay posts.\<close>

definition unverified_inbox :: "(unit, bool, bool, bool, unit, bool, bool) chain \<Rightarrow> bool \<Rightarrow> unit \<Rightarrow> bool \<Rightarrow> bool option" where
  "unverified_inbox C p r a = map_option mbody (relays C r a p)"

theorem unverified_relay_blames_honest:
  \<comment> \<open>party True did exactly what its program says on its seed and on the unverified inbox:\<close>
  "snd (toy_prog True True (unverified_inbox relay_chain True) (posts relay_chain)) () = posts relay_chain () True"
  "fst (toy_prog True True (unverified_inbox relay_chain True) (posts relay_chain)) () False = Some (mbody good_relay)"
  "relays relay_chain () True False = Some good_relay" "msig good_relay"
  \<comment> \<open>and yet it is blamed:\<close>
  "toy2.blamed relay_chain True"
proof -
  show "snd (toy_prog True True (unverified_inbox relay_chain True) (posts relay_chain)) () = posts relay_chain () True"
    by (simp add: toy_prog_def unverified_inbox_def relay_chain_def bad_relay_def)
  show "fst (toy_prog True True (unverified_inbox relay_chain True) (posts relay_chain)) () False = Some (mbody good_relay)"
    by (simp add: toy_prog_def good_relay_def)
  show "relays relay_chain () True False = Some good_relay" by (simp add: relay_chain_def)
  show "msig good_relay" by (simp add: good_relay_def)
  have e: "snd (toy2.expected relay_chain True) () = Some True"
    by (simp add: toy2.expected_def toy_prog_def toy2.rinbox_def toy2.seed_of_def relay_chain_def bad_relay_def)
  show "toy2.blamed relay_chain True"
    by (rule toy2.blamed_post[OF e]) (simp add: relay_chain_def)
qed

end
