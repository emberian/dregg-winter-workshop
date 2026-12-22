theory Replay_Read
  imports Main
begin

text \<open>
  The rule by which a party and the dispute resolver read point-to-point messages, after
  \<open>readable\<close>, \<open>Chain::get\<close>, \<open>Chain::posted\<close>, \<open>Chain::signed_root\<close>, \<open>Chain::relay\<close>,
  \<open>Chain::answer\<close>, \<open>Chain::carried_wrongly\<close>, \<open>Plan::complained\<close>, \<open>Party::complaints\<close>,
  \<open>Party::receive\<close> and \<open>inbox_map\<close> in pqtr/crates/pqtr-mpc/src/protocol.rs at commit 13cf42d (the rules read here are those of
  cc352b8; 13cf42d adds that a party closes a round only on a chain in which it is final, and
  closes every round before the one it steps).
  A message is authenticated by opening, with its salt, under the Merkle root that its sender
  signed and posted on the chain in the message's round, so whether a message verifies depends
  on the chain.

  Both readers call the same functions, so there is one definition here and no second one to
  compare it with. The lemmas say what that one rule guarantees: every inbox entry is backed by
  a readable message of that sender, round and recipient; with unforgeable signatures an entry
  attributed to an honest sender was sent by it; a relay posted in another round, or not
  readable, is ignored; a post with a non-canonical value counts as no post; where the
  recipient complained, nothing it holds is read; a message carried on the chain that is not
  there is a wrong post of its sender only if the sender posted something wrong, and an
  omission otherwise; and once a party has closed a round, what it holds of that round does not
  change, so what it read of the round is what the rule gives on the inbox it presents later.
  That last one is why the resolver's replay of an honest party runs on the inbox that party
  used, whether or not its complaints reached the chain.

  This is the interface of the dispute replay towards the adaptive-security argument: the
  replay is a deterministic function of the chain and of what the parties present, read by
  this rule, and it is only ever run on a session that is discarded before its opening.
\<close>

record ('s, 'r, 'p, 'b, 'sig) msg =
  msession :: 's
  mround :: 'r
  mfrom :: 'p
  mto :: 'p
  mbody :: 'b
  msig :: 'sig

text \<open>\<open>Root ok\<close> is a round root; \<open>ok\<close> says whether it carries its author's signature for this
  session and round (\<open>Pki::verify_root\<close>).\<close>

datatype ('b, 'm, 'p) pbody = Plain 'b | Relay 'm | Complain "'p list" | Root bool

record ('r, 'p, 'b, 'm) post =
  pround :: 'r
  pfrom :: 'p
  pbody :: "('b, 'm, 'p) pbody"

lemma find_Some_holds: "find P xs = Some x \<Longrightarrow> P x \<and> x \<in> set xs"
  by (induction xs) (auto split: if_split_asm)

lemma find_None_all: "(\<And>x. x \<in> set xs \<Longrightarrow> \<not> P x) \<Longrightarrow> find P xs = None"
  by (induction xs) auto

lemma find_append_Some: "find P xs = Some x \<Longrightarrow> find P (xs @ ys) = Some x"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (cases "P a") simp_all
qed

lemma find_append_None:
  assumes "\<And>y. y \<in> set ys \<Longrightarrow> \<not> P y"
  shows "find P (xs @ ys) = find P xs"
proof (induction xs)
  case Nil
  have "find P ys = None" by (rule find_None_all) (rule assms)
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by simp
qed

text \<open>The two events that change what a party stores: a message is delivered, with the chain as
  it stands then, and the party closes a round.\<close>

datatype ('r, 'm, 'c) ev = Recv 'c 'm | Close 'r

section \<open>Final rounds\<close>

text \<open>
  A chain with its set of final rounds, under the two operations that change it since 13cf42d:
  a post is appended unless its round is final (\<open>Chain::push\<close> returns false and appends
  nothing), and a round is made final (\<open>Chain::finalize\<close>). Whatever is done to a chain, the posts
  of a round that is final in it stay what they are, and the round stays final.
\<close>

datatype ('r, 'q) cop = Push 'q | Final 'r

fun crun :: "('r, 'p, 'b, 'm) post list \<times> 'r set \<Rightarrow> ('r, ('r, 'p, 'b, 'm) post) cop list
    \<Rightarrow> ('r, 'p, 'b, 'm) post list \<times> 'r set" where
  "crun c [] = c"
| "crun c (Push q # es) = crun (if pround q \<in> snd c then c else (fst c @ [q], snd c)) es"
| "crun c (Final r # es) = crun (fst c, insert r (snd c)) es"

lemma crun_final:
  "r \<in> snd c \<Longrightarrow> filter (\<lambda>q. pround q = r) (fst (crun c es)) = filter (\<lambda>q. pround q = r) (fst c) \<and> r \<in> snd (crun c es)"
proof (induction es arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases e)
    case (Push q)
    show ?thesis
    proof (cases "pround q \<in> snd c")
      case True
      then show ?thesis using Cons.IH[OF Cons.prems] Push by simp
    next
      case False
      then have ne: "pround q \<noteq> r" using Cons.prems by auto
      have "r \<in> snd (fst c @ [q], snd c)" using Cons.prems by simp
      from Cons.IH[OF this] show ?thesis using Push False ne by simp
    qed
  next
    case (Final r')
    have "r \<in> snd (fst c, insert r' (snd c))" using Cons.prems by simp
    from Cons.IH[OF this] show ?thesis using Final by simp
  qed
qed

lemma find_filter_conj: "find (\<lambda>x. P x \<and> Q x) xs = find Q (filter P xs)"
  by (induction xs) auto

text \<open>\<open>Plan::final_before(chain, round)\<close>: the round is one of the session's (\<open>sq\<close> is
  \<open>Plan::sequence\<close> followed by the output rounds) and every round before it is final.\<close>

definition final_before :: "'r set \<Rightarrow> 'r list \<Rightarrow> 'r \<Rightarrow> bool" where
  "final_before fin sq r \<longleftrightarrow> r \<in> set sq \<and> set (takeWhile (\<lambda>x. x \<noteq> r) sq) \<subseteq> fin"

text \<open>The guard of \<open>Party::step\<close>: on a chain in which a round before \<open>r\<close> is not final, the party
  produces nothing.\<close>

definition guarded :: "'r set \<Rightarrow> 'r list \<Rightarrow> 'r \<Rightarrow> 'o option \<Rightarrow> 'o option" where
  "guarded fin sq r out = (if final_before fin sq r then out else None)"

lemma guarded_not_final: "\<not> final_before fin sq r \<Longrightarrow> guarded fin sq r out = None"
  by (simp add: guarded_def)

section \<open>The reading rule\<close>

locale reading =
  fixes canon :: "'b \<Rightarrow> bool"       \<comment> \<open>every field element of the body is below q\<close>
    and verify :: "('r, 'p::linorder, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool"
      \<comment> \<open>the message opens under the root its sender signed and posted in the message's round;
         the leaf and the signed digest contain the session\<close>
    and relayed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"   \<comment> \<open>the pair's link goes over the chain\<close>
    and expects :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"   \<comment> \<open>round, sender, recipient: an honest sender sends this message\<close>
    and crounds :: "'r \<Rightarrow> ('r \<times> 'r) option"
      \<comment> \<open>the complaint round and the answer round that follow a point-to-point round\<close>
    and member :: "'p \<Rightarrow> bool"   \<comment> \<open>a participant of the session (\<open>Plan::committee_of\<close>)\<close>
    and blen :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b \<Rightarrow> bool"
      \<comment> \<open>round, sender, recipient, body: the plan has a message in this slot and the body has its
         length (\<open>Plan::body_len(round, from, to) = Some(body.len())\<close>)\<close>
begin

definition readable :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "readable posts m \<longleftrightarrow> member (mfrom m) \<and> canon (mbody m) \<and> verify posts m"

text \<open>A party's post of a round: its first post of that round that is not a relay.\<close>

definition cpost :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p
    \<Rightarrow> ('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post option" where
  "cpost posts r a = find (\<lambda>q. pround q = r \<and> pfrom q = a \<and> (\<forall>m. pbody q \<noteq> Relay m)) posts"

text \<open>Whether it posted anything but relays in that round, well formed or not (\<open>Chain::posted\<close>),
  and whether that post is a root with its signature (\<open>Chain::signed_root\<close>).\<close>

definition cposted :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> bool" where
  "cposted posts r a \<longleftrightarrow> cpost posts r a \<noteq> None"

definition rooted :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> bool" where
  "rooted posts r a \<longleftrightarrow> (\<exists>q. cpost posts r a = Some q \<and> pbody q = Root True)"

text \<open>Its value, and only if canonical.\<close>

definition cget :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "cget posts r a = (case cpost posts r a of
       Some q \<Rightarrow> (case pbody q of Plain b \<Rightarrow> if canon b then Some b else None | _ \<Rightarrow> None)
     | None \<Rightarrow> None)"

text \<open>A message carried on the chain: the first relay the sender posted in round k that is a
  readable message of round r from it to that recipient. On a relayed link k is r itself; the
  answer to a complaint is posted in the answer round.\<close>

definition is_relay :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p
    \<Rightarrow> ('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post \<Rightarrow> bool" where
  "is_relay posts k r a p q \<longleftrightarrow> pround q = k \<and> pfrom q = a
     \<and> (\<exists>m. pbody q = Relay m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p \<and> readable posts m)"

definition ccarried :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p
    \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg option" where
  "ccarried posts k r a p = (case find (is_relay posts k r a p) posts of
       Some q \<Rightarrow> (case pbody q of Relay m \<Rightarrow> Some m | _ \<Rightarrow> None)
     | None \<Rightarrow> None)"

definition crelay :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p
    \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg option" where
  "crelay posts r a p = ccarried posts r r a p"

definition canswer :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p
    \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg option" where
  "canswer posts r a p = (case crounds r of Some ca \<Rightarrow> ccarried posts (snd ca) r a p | None \<Rightarrow> None)"

text \<open>
  \<open>Chain::carried_wrongly\<close>, asked when no readable message of round r from a to p is carried in
  round k: is that a wrong post of a, and not only a missing one? Yes if a's post of round r is
  not its signed root, and yes if its signed root is there and it posted in round k a relay for
  the slot that is not readable.
\<close>

definition cwrongly :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "cwrongly posts k r a p \<longleftrightarrow> (if rooted posts r a
     then (\<exists>q \<in> set posts. pround q = k \<and> pfrom q = a
            \<and> (\<exists>m. pbody q = Relay m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p \<and> \<not> readable posts m))
     else cposted posts r a)"

text \<open>The senders a party named after round r, and whether its complaint about a counts: only
  about an expected message on a direct link. A complaint post whose list is not strictly
  increasing is not well formed (\<open>PostBody::well_formed\<close>, cc352b8) and names nobody; it is still
  the party's post of that round (\<open>cposted\<close>).\<close>

definition cnamed :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p set" where
  "cnamed posts r p = (case crounds r of None \<Rightarrow> {}
     | Some ca \<Rightarrow> (case cpost posts (fst ca) p of
         Some q \<Rightarrow> (case pbody q of Complain l \<Rightarrow> if sorted_wrt (<) l then set l else {} | _ \<Rightarrow> {})
       | None \<Rightarrow> {}))"

definition complained :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "complained posts r a p \<longleftrightarrow> a \<noteq> p \<and> \<not> relayed a p \<and> expects r a p \<and> a \<in> cnamed posts r p"

text \<open>The first readable message of a slot among those a party holds.\<close>

definition held :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list
    \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg option" where
  "held posts msgs p r a = find (\<lambda>m. mround m = r \<and> mto m = p \<and> mfrom m = a \<and> readable posts m) msgs"

text \<open>What an honest party names after round r when it holds \<open>msgs\<close> (\<open>Party::complaints\<close>).\<close>

definition missing :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list
    \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p set" where
  "missing posts msgs p r = {a. a \<noteq> p \<and> expects r a p \<and> \<not> relayed a p \<and> held posts msgs p r a = None}"

text \<open>What party p reads from sender a in round r: over the chain if the link is relayed; the
  sender's answer, and nothing else, if p complained; otherwise the first readable message
  among those delivered to it.\<close>

definition inbox :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list
    \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "inbox posts msgs p r a =
     (if relayed a p then map_option mbody (crelay posts r a p)
      else if complained posts r a p then map_option mbody (canswer posts r a p)
      else map_option mbody (held posts msgs p r a))"

lemma ccarried_Some:
  assumes "ccarried posts k r a p = Some m"
  shows "readable posts m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p
       \<and> (\<exists>q \<in> set posts. pround q = k \<and> pfrom q = a \<and> pbody q = Relay m)"
proof -
  from assms obtain q where q: "find (is_relay posts k r a p) posts = Some q" "pbody q = Relay m"
    by (auto simp add: ccarried_def split: option.split_asm pbody.split_asm)
  from find_Some_holds[OF q(1)] have "is_relay posts k r a p q" "q \<in> set posts" by simp_all
  then show ?thesis using q(2) by (auto simp add: is_relay_def)
qed

lemma crelay_Some:
  assumes "crelay posts r a p = Some m"
  shows "readable posts m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p
       \<and> (\<exists>q \<in> set posts. pround q = r \<and> pfrom q = a \<and> pbody q = Relay m)"
  using ccarried_Some[of posts r r a p m] assms by (simp add: crelay_def)

lemma canswer_Some:
  assumes "canswer posts r a p = Some m"
  shows "readable posts m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p
       \<and> (\<exists>q \<in> set posts. \<exists>c. crounds r = Some (c, pround q) \<and> pfrom q = a \<and> pbody q = Relay m)"
proof -
  from assms obtain ca where ca: "crounds r = Some ca" "ccarried posts (snd ca) r a p = Some m"
    by (auto simp add: canswer_def split: option.split_asm)
  from ccarried_Some[OF ca(2)] show ?thesis using ca(1) by (cases ca) auto
qed

text \<open>Every entry of an inbox is a readable message of that sender, round and recipient.\<close>

theorem inbox_backed:
  assumes "inbox posts msgs p r a = Some b"
  shows "\<exists>m. readable posts m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p \<and> mbody m = b"
proof (cases "relayed a p")
  case True
  with assms obtain m where "crelay posts r a p = Some m" "mbody m = b" by (auto simp add: inbox_def)
  then show ?thesis using crelay_Some[of posts r a p m] by blast
next
  case nr: False
  show ?thesis
  proof (cases "complained posts r a p")
    case True
    with assms nr obtain m where "canswer posts r a p = Some m" "mbody m = b" by (auto simp add: inbox_def)
    then show ?thesis using canswer_Some[of posts r a p m] by blast
  next
    case False
    with assms nr obtain m where m: "held posts msgs p r a = Some m" "mbody m = b" by (auto simp add: inbox_def)
    from find_Some_holds[OF m(1)[unfolded held_def]] show ?thesis using m(2) by blast
  qed
qed

text \<open>With unforgeable signatures and a binding Merkle tree (a message that opens under an honest
  sender's signed root was sent by it), what
  a reader attributes to an honest sender is what that sender sent. So neither a party nor the
  resolver can be made to act on, or to blame for, a message an honest party did not send.\<close>

theorem inbox_honest:
  assumes unf: "\<And>m. verify posts m \<Longrightarrow> mfrom m \<in> H \<Longrightarrow> m \<in> sent"
    and a: "a \<in> H" and i: "inbox posts msgs p r a = Some b"
  shows "\<exists>m \<in> sent. mround m = r \<and> mfrom m = a \<and> mto m = p \<and> mbody m = b"
proof -
  from inbox_backed[OF i] obtain m where m: "readable posts m" "mround m = r" "mfrom m = a" "mto m = p" "mbody m = b"
    by blast
  then have "m \<in> sent" using unf[of m] a by (simp add: readable_def)
  then show ?thesis using m by (auto simp add: readable_def)
qed

text \<open>A relay that is not readable, or that was posted in another round, is not read.\<close>

theorem unreadable_or_late_relay_ignored:
  assumes "\<And>q m. q \<in> set posts \<Longrightarrow> pfrom q = a \<Longrightarrow> pbody q = Relay m \<Longrightarrow> mto m = p
             \<Longrightarrow> pround q \<noteq> r \<or> mround m \<noteq> r \<or> \<not> readable posts m"
  shows "crelay posts r a p = None"
proof -
  have "find (is_relay posts r r a p) posts = None"
    by (rule find_None_all) (use assms in \<open>auto simp add: is_relay_def\<close>)
  then show ?thesis by (simp add: crelay_def ccarried_def)
qed

text \<open>A post with a value that is not canonical counts as no post.\<close>

theorem cget_canonical: "cget posts r a = Some b \<Longrightarrow> canon b"
  by (auto simp add: cget_def split: option.split_asm pbody.split_asm if_split_asm)

text \<open>Where the recipient complained, what it holds is not read: a message that arrives after
  the complaint changes nothing.\<close>

theorem complained_reads_answer:
  assumes "complained posts r a p"
  shows "inbox posts msgs p r a = map_option mbody (canswer posts r a p)"
    and "inbox posts msgs p r a = inbox posts msgs' p r a"
  using assms by (simp_all add: inbox_def complained_def)

text \<open>A message that arrives later does not replace one that was held.\<close>

lemma held_append:
  assumes "held posts msgs p r a \<noteq> None"
  shows "held posts (msgs @ late) p r a = held posts msgs p r a"
proof -
  from assms obtain m where m: "held posts msgs p r a = Some m" by auto
  then have "held posts (msgs @ late) p r a = Some m" unfolding held_def by (rule find_append_Some)
  then show ?thesis using m by simp
qed

text \<open>
  An honest party that held \<open>msgs\<close> after round r named exactly \<open>missing posts msgs p r\<close>.
  Then for every expected message of another party, what it read is what the rule gives on
  every longer list: on the inbox it presents in a dispute in particular. (For a message that
  is not expected the two can differ; no program reads one.)
\<close>

theorem honest_reading_stable:
  assumes named: "cnamed posts r p = missing posts msgs p r"
    and e: "expects r a p" and ne: "a \<noteq> p"
  shows "inbox posts (msgs @ late) p r a = inbox posts msgs p r a"
proof (cases "relayed a p \<or> complained posts r a p")
  case True
  then show ?thesis by (auto simp add: inbox_def)
next
  case False
  then have "a \<notin> cnamed posts r p" using e ne by (auto simp add: complained_def)
  then have "held posts msgs p r a \<noteq> None" using named e ne False by (simp add: missing_def)
  then show ?thesis using False by (simp add: inbox_def held_append)
qed

text \<open>And it complained about a sender exactly when it held nothing readable from it.\<close>

theorem honest_complaint_iff:
  assumes named: "cnamed posts r p = missing posts msgs p r"
    and e: "expects r a p" and ne: "a \<noteq> p" and nr: "\<not> relayed a p"
  shows "complained posts r a p \<longleftrightarrow> held posts msgs p r a = None"
  using assms by (simp add: complained_def missing_def)

text \<open>Only a message from a participant is read.\<close>

theorem inbox_member: "inbox posts msgs p r a = Some b \<Longrightarrow> member a"
  using inbox_backed[of posts msgs p r a b] by (auto simp add: readable_def)

text \<open>
  Wrong post or omission. A sender with no post in round r has only omitted. A sender whose
  post of round r, if there is one, is its signed root, and whose relays for the slot in round
  k are all readable, has posted nothing wrong: if its message is not carried, it is missing.
  That is every honest sender, late or not: it posts its signed root or nothing, and as a relay
  only a message it committed to.
\<close>

theorem no_post_is_omission:
  assumes "cpost posts r a = None"
  shows "\<not> cwrongly posts k r a p"
  using assms by (simp add: cwrongly_def rooted_def cposted_def)

theorem honest_relay_not_wrong:
  assumes root: "cposted posts r a \<Longrightarrow> rooted posts r a"
    and rel: "\<And>q m. q \<in> set posts \<Longrightarrow> pround q = k \<Longrightarrow> pfrom q = a \<Longrightarrow> pbody q = Relay m
        \<Longrightarrow> mround m = r \<Longrightarrow> mfrom m = a \<Longrightarrow> mto m = p \<Longrightarrow> readable posts m"
  shows "\<not> cwrongly posts k r a p"
proof (cases "rooted posts r a")
  case True
  then show ?thesis using rel by (auto simp add: cwrongly_def)
next
  case False
  then show ?thesis using root by (auto simp add: cwrongly_def)
qed

text \<open>
  Once a party has closed round r, what it holds of round r is fixed: on every later inbox the
  first readable message of every slot of round r, the senders it would name, and what the rule
  reads are the same. No hypothesis about its complaint: whether the complaint post reached the
  chain or not, the party and the resolver read the same thing from the inbox it presents.
\<close>

lemma held_other_rounds:
  assumes "\<forall>m \<in> set late. mround m \<noteq> r"
  shows "held posts (msgs @ late) p r a = held posts msgs p r a"
  unfolding held_def by (rule find_append_None) (use assms in auto)

theorem closed_reading_stable:
  assumes "\<forall>m \<in> set late. mround m \<noteq> r"
  shows "inbox posts (msgs @ late) p r a = inbox posts msgs p r a"
    and "missing posts (msgs @ late) p r = missing posts msgs p r"
  using held_other_rounds[OF assms] by (simp_all add: inbox_def missing_def)


text \<open>An honest party posts the senders it misses in increasing order (\<open>Party::complaints\<close> filters
  \<open>Plan::participants\<close>, which is ordered), so its complaint post is well formed and names exactly
  them.\<close>

lemma honest_complaint_well_formed:
  assumes "finite A" and "crounds r = Some (c, a')" and "cpost posts c p = Some q"
    and "pbody q = Complain (sorted_list_of_set A)"
  shows "cnamed posts r p = A"
  using assms by (simp add: cnamed_def strict_sorted_iff[symmetric])

lemma malformed_complaint_names_nobody:
  assumes "crounds r = Some (c, a')" and "cpost posts c p = Some q" and "pbody q = Complain l" and "\<not> sorted_wrt (<) l"
  shows "cnamed posts r p = {}" and "\<not> complained posts r a p" and "cposted posts c p"
  using assms by (simp_all add: cnamed_def complained_def cposted_def)

section \<open>What a party stores\<close>

text \<open>
  A party's stored messages and its set of closed point-to-point rounds, under the two events
  that change them: a message is delivered (\<open>Party::receive(m, pki, chain)\<close>), and the party looks
  at what it holds of a round and closes it (\<open>Party::complaints\<close>). \<open>Recv posts m\<close> carries the
  chain as it stands when m is delivered.

  \<open>keeps\<close> is the test of \<open>Party::receive\<close> at cc352b8. A message is stored only if its round is
  not closed, it is for this party, on a direct link, in a slot where the plan has a message for
  it and of that message's length, its slot (round, sender) holds fewer than two messages
  (\<open>HELD_PER_SLOT\<close>) and none with this body, and it is readable on the chain as it stands.
\<close>

definition slot_of :: "('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "slot_of m x \<longleftrightarrow> mround x = mround m \<and> mfrom x = mfrom m"

definition arrives :: "'p \<Rightarrow> 'r set \<Rightarrow> ('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "arrives me cl posts m \<longleftrightarrow> mround m \<notin> cl \<and> mto m = me \<and> \<not> relayed (mfrom m) me
     \<and> blen (mround m) (mfrom m) me (mbody m) \<and> readable posts m"

definition keeps :: "'p \<Rightarrow> 'r set \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list
    \<Rightarrow> ('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "keeps me cl ms posts m \<longleftrightarrow> arrives me cl posts m \<and> length (filter (slot_of m) ms) < 2
     \<and> (\<forall>x \<in> set ms. slot_of m x \<longrightarrow> mbody x \<noteq> mbody m)"

fun party_run :: "'p \<Rightarrow> 'r set \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list
    \<Rightarrow> ('r, ('s, 'r, 'p, 'b, 'sig) msg, ('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list) ev list
    \<Rightarrow> 'r set \<times> ('s, 'r, 'p, 'b, 'sig) msg list" where
  "party_run me cl ms [] = (cl, ms)"
| "party_run me cl ms (Recv posts m # es) = party_run me cl (if keeps me cl ms posts m then ms @ [m] else ms) es"
| "party_run me cl ms (Close r # es) = party_run me (insert r cl) ms es"

text \<open>The store only grows, and whatever happens after a round is closed, the party holds what
  it held, followed by messages of other rounds.\<close>

lemma party_run_grows: "\<exists>more. snd (party_run me cl ms es) = ms @ more"
proof (induction es arbitrary: cl ms)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases e)
    case (Recv posts m)
    from Cons.IH[of cl "if keeps me cl ms posts m then ms @ [m] else ms"] show ?thesis
      using Recv by (auto split: if_split_asm)
  next
    case (Close r')
    from Cons.IH[of "insert r' cl" ms] show ?thesis using Close by simp
  qed
qed

lemma party_run_closed:
  "r \<in> cl \<Longrightarrow> \<exists>late. snd (party_run me cl ms es) = ms @ late \<and> (\<forall>m \<in> set late. mround m \<noteq> r)"
proof (induction es arbitrary: cl ms)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases e)
    case (Recv posts m)
    show ?thesis
    proof (cases "keeps me cl ms posts m")
      case False
      then show ?thesis using Cons.IH[OF Cons.prems, of ms] Recv by simp
    next
      case True
      then have ne: "mround m \<noteq> r" using Cons.prems by (auto simp add: keeps_def arrives_def)
      from Cons.IH[OF Cons.prems, of "ms @ [m]"] obtain late
        where l: "snd (party_run me cl (ms @ [m]) es) = (ms @ [m]) @ late" "\<forall>x \<in> set late. mround x \<noteq> r" by blast
      have "snd (party_run me cl ms (e # es)) = ms @ (m # late)" using l(1) Recv True by simp
      moreover have "\<forall>x \<in> set (m # late). mround x \<noteq> r" using l(2) ne by simp
      ultimately show ?thesis by blast
    qed
  next
    case (Close r')
    have "r \<in> insert r' cl" using Cons.prems by simp
    from Cons.IH[OF this, of ms] show ?thesis using Close by simp
  qed
qed

theorem closed_round_kept:
  "\<exists>late. snd (party_run me cl ms (Close r # es)) = ms @ late \<and> (\<forall>m \<in> set late. mround m \<noteq> r)"
  using party_run_closed[of r "insert r cl" me ms es] by simp

corollary closed_round_read:
  "inbox posts (snd (party_run me cl msgs (Close r # es))) p r a = inbox posts msgs p r a"
proof -
  from closed_round_kept[of me cl msgs r es] obtain late
    where l: "snd (party_run me cl msgs (Close r # es)) = msgs @ late" "\<forall>m \<in> set late. mround m \<noteq> r" by blast
  show ?thesis unfolding l(1) by (rule closed_reading_stable(1)[OF l(2)])
qed

text \<open>
  What is stored is bounded by the plan, whatever is delivered (input audit rows B1 to B3 of
  cc352b8): every stored message is for this party, on a direct link, of the plan's length for
  its slot; a slot holds at most two messages, with different bodies.
\<close>

definition bounded_store :: "'p \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list \<Rightarrow> bool" where
  "bounded_store me ms \<longleftrightarrow> (\<forall>m \<in> set ms. mto m = me \<and> \<not> relayed (mfrom m) me \<and> blen (mround m) (mfrom m) me (mbody m))
     \<and> (\<forall>m. length (filter (slot_of m) ms) \<le> 2 \<and> distinct (map mbody (filter (slot_of m) ms)))"

lemma slot_of_sym: "slot_of m x \<Longrightarrow> slot_of x = slot_of m"
  by (auto simp add: slot_of_def fun_eq_iff)

lemma keeps_bounded:
  assumes b: "bounded_store me ms" and k: "keeps me cl ms posts m"
  shows "bounded_store me (ms @ [m])"
proof -
  have p1: "\<forall>x \<in> set (ms @ [m]). mto x = me \<and> \<not> relayed (mfrom x) me \<and> blen (mround x) (mfrom x) me (mbody x)"
    using b k by (auto simp add: bounded_store_def keeps_def arrives_def)
  have p2: "length (filter (slot_of y) (ms @ [m])) \<le> 2 \<and> distinct (map mbody (filter (slot_of y) (ms @ [m])))" for y
  proof (cases "slot_of y m")
    case True
    then have e: "slot_of y = slot_of m" using slot_of_sym[of y m] by simp
    have "mbody m \<notin> mbody ` {x \<in> set ms. slot_of m x}" using k by (auto simp add: keeps_def)
    moreover have "length (filter (slot_of m) ms) < 2" using k by (simp add: keeps_def)
    moreover have "slot_of m m" by (simp add: slot_of_def)
    ultimately show ?thesis using b by (simp add: bounded_store_def e)
  next
    case False
    then show ?thesis using b by (simp add: bounded_store_def)
  qed
  show ?thesis unfolding bounded_store_def using p1 p2 by blast
qed

theorem party_run_bounded:
  "bounded_store me ms \<Longrightarrow> bounded_store me (snd (party_run me cl ms es))"
proof (induction es arbitrary: cl ms)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases e)
    case (Recv posts m)
    have "bounded_store me (if keeps me cl ms posts m then ms @ [m] else ms)"
      using Cons.prems keeps_bounded by simp
    from Cons.IH[OF this] show ?thesis using Recv by simp
  next
    case (Close r')
    from Cons.IH[OF Cons.prems] show ?thesis using Close by simp
  qed
qed

corollary stored_is_bounded: "bounded_store me (snd (party_run me {} [] es))"
  by (rule party_run_bounded) (simp add: bounded_store_def)

text \<open>A third copy for a slot is not stored, nor is a message of another length, nor one that is
  not readable when it arrives.\<close>

lemma not_kept:
  "2 \<le> length (filter (slot_of m) ms) \<Longrightarrow> \<not> keeps me cl ms posts m"
  "\<not> blen (mround m) (mfrom m) me (mbody m) \<Longrightarrow> \<not> keeps me cl ms posts m"
  "\<not> readable posts m \<Longrightarrow> \<not> keeps me cl ms posts m"
  by (simp_all add: keeps_def arrives_def)

text \<open>
  Two is enough. If two messages for one slot with different bodies are delivered while the
  round is open, each of the plan's length and readable when it arrives, then whatever was
  stored before and whatever comes after, the party ends up holding two messages of that slot
  with different bodies: what it takes to show that their sender signed two.
\<close>

lemma two_in_slot:
  assumes b: "bounded_store me ms" and c: "2 \<le> length (filter (slot_of m) ms)"
  shows "\<exists>x \<in> set ms. \<exists>y \<in> set ms. slot_of m x \<and> slot_of m y \<and> mbody x \<noteq> mbody y"
proof -
  let ?f = "filter (slot_of m) ms"
  have d: "distinct (map mbody ?f)" using b by (simp add: bounded_store_def)
  from c obtain x y zs where f: "?f = x # y # zs" by (cases ?f; cases "tl ?f") auto
  have "x \<in> set ?f" "y \<in> set ?f" "mbody x \<noteq> mbody y" using d f by auto
  then show ?thesis by auto
qed

lemma after_arrival:
  assumes b: "bounded_store me ms" and a: "arrives me cl posts m"
  defines "ms' \<equiv> (if keeps me cl ms posts m then ms @ [m] else ms)"
  shows "(\<exists>x \<in> set ms'. slot_of m x \<and> mbody x = mbody m)
       \<or> (\<exists>x \<in> set ms. \<exists>y \<in> set ms. slot_of m x \<and> slot_of m y \<and> mbody x \<noteq> mbody y)"
proof (cases "keeps me cl ms posts m")
  case True
  then show ?thesis by (auto simp add: ms'_def slot_of_def)
next
  case False
  then consider "2 \<le> length (filter (slot_of m) ms)" | "\<exists>x \<in> set ms. slot_of m x \<and> mbody x = mbody m"
    using a by (auto simp add: keeps_def not_less)
  then show ?thesis
  proof cases
    case 1
    from two_in_slot[OF b 1] show ?thesis by blast
  next
    case 2
    then show ?thesis using False by (auto simp add: ms'_def)
  qed
qed

theorem two_versions_kept:
  assumes b: "bounded_store me ms"
    and a1: "arrives me cl p1 m1" and a2: "arrives me cl p2 m2"
    and same: "mround m2 = mround m1" "mfrom m2 = mfrom m1" and ne: "mbody m1 \<noteq> mbody m2"
  shows "\<exists>x \<in> set (snd (party_run me cl ms (Recv p1 m1 # Recv p2 m2 # es))).
         \<exists>y \<in> set (snd (party_run me cl ms (Recv p1 m1 # Recv p2 m2 # es))).
           slot_of m1 x \<and> slot_of m1 y \<and> mbody x \<noteq> mbody y"
proof -
  define ms1 where "ms1 = (if keeps me cl ms p1 m1 then ms @ [m1] else ms)"
  define ms2 where "ms2 = (if keeps me cl ms1 p2 m2 then ms1 @ [m2] else ms1)"
  have sl: "slot_of m2 = slot_of m1" using same by (simp add: slot_of_def fun_eq_iff)
  have b1: "bounded_store me ms1" unfolding ms1_def using b keeps_bounded by simp
  have sub1: "set ms \<subseteq> set ms1" by (simp add: ms1_def subset_insertI)
  have sub2: "set ms1 \<subseteq> set ms2" by (simp add: ms2_def subset_insertI)
  note s1 = after_arrival[OF b a1, folded ms1_def]
  note s2 = after_arrival[OF b1 a2, folded ms2_def, unfolded sl]
  have two: "\<exists>x \<in> set ms2. \<exists>y \<in> set ms2. slot_of m1 x \<and> slot_of m1 y \<and> mbody x \<noteq> mbody y"
  proof (cases "\<exists>x \<in> set ms. \<exists>y \<in> set ms. slot_of m1 x \<and> slot_of m1 y \<and> mbody x \<noteq> mbody y")
    case True
    then show ?thesis using sub1 sub2 by blast
  next
    case False
    then obtain x where x: "x \<in> set ms1" "slot_of m1 x" "mbody x = mbody m1" using s1 by blast
    show ?thesis
    proof (cases "\<exists>x \<in> set ms1. \<exists>y \<in> set ms1. slot_of m1 x \<and> slot_of m1 y \<and> mbody x \<noteq> mbody y")
      case True
      then show ?thesis using sub2 by blast
    next
      case False
      then obtain y where y: "y \<in> set ms2" "slot_of m1 y" "mbody y = mbody m2" using s2 by blast
      have "x \<in> set ms2" using x(1) sub2 by blast
      moreover have "mbody x \<noteq> mbody y" using x(3) y(3) ne by simp
      ultimately show ?thesis using x(2) y(1,2) by blast
    qed
  qed
  have run: "party_run me cl ms (Recv p1 m1 # Recv p2 m2 # es) = party_run me cl ms2 es"
    by (simp add: ms1_def ms2_def)
  from party_run_grows[of me cl ms2 es] obtain more
    where "snd (party_run me cl ms2 es) = ms2 @ more" by blast
  then have "set ms2 \<subseteq> set (snd (party_run me cl ms (Recv p1 m1 # Recv p2 m2 # es)))" unfolding run by simp
  then show ?thesis using two by blast
qed

text \<open>
  What the readers give for a round depends on the posts of that round only, so for a round
  that is final in a chain they give the same on every chain that comes of it: a party's post
  (\<open>Chain::get\<close>, \<open>Chain::posted\<close>), whether it is its signed root, and whom a party named in a
  final complaint round. So when the guard of \<open>Party::step\<close> lets a party act for a round, what
  it reads of every earlier round through these readers is what every later reader finds
  (\<open>guarded_reads_final\<close>); this is the fact the dispute theory takes as \<open>agree_below\<close>. For a
  relayed or answered message the same holds once \<open>verify\<close> of a message is a function of the
  posts of the message's round (its sender's root); \<open>verify\<close> is a parameter here and that is
  not stated.
\<close>

lemma cpost_round:
  assumes "filter (\<lambda>q. pround q = r) ps = filter (\<lambda>q. pround q = r) ps'"
  shows "cpost ps r a = cpost ps' r a"
proof -
  have "cpost xs r a = find (\<lambda>q. pfrom q = a \<and> (\<forall>m. pbody q \<noteq> Relay m)) (filter (\<lambda>q. pround q = r) xs)" for xs
    unfolding cpost_def
    by (rule find_filter_conj[of "\<lambda>q. pround q = r" "\<lambda>q. pfrom q = a \<and> (\<forall>m. pbody q \<noteq> Relay m)" xs])
  then show ?thesis using assms by simp
qed

theorem final_round_read:
  assumes "r \<in> snd c"
  shows "cpost (fst (crun c es)) r a = cpost (fst c) r a"
    and "cget (fst (crun c es)) r a = cget (fst c) r a"
    and "cposted (fst (crun c es)) r a = cposted (fst c) r a"
    and "rooted (fst (crun c es)) r a = rooted (fst c) r a"
proof -
  show p: "cpost (fst (crun c es)) r a = cpost (fst c) r a"
    by (rule cpost_round) (use crun_final[OF assms, of es] in simp)
  show "cget (fst (crun c es)) r a = cget (fst c) r a" by (simp add: cget_def p)
  show "cposted (fst (crun c es)) r a = cposted (fst c) r a" by (simp add: cposted_def p)
  show "rooted (fst (crun c es)) r a = rooted (fst c) r a" by (simp add: rooted_def p)
qed

corollary final_complaint_read:
  assumes "crounds r = Some (k, k')" and "k \<in> snd c"
  shows "cnamed (fst (crun c es)) r p = cnamed (fst c) r p"
  using final_round_read(1)[OF assms(2), of es p] assms(1) by (simp add: cnamed_def)

corollary guarded_reads_final:
  assumes "final_before (snd c) sq r" and "k \<in> set (takeWhile (\<lambda>x. x \<noteq> r) sq)"
  shows "cget (fst (crun c es)) k a = cget (fst c) k a"
  by (rule final_round_read(2)) (use assms in \<open>auto simp add: final_before_def\<close>)

end

text \<open>
  An instance: bodies are natural numbers below 3329, every message verifies, every party is a
  participant, no link is relayed, party 3 expects a message from party 2 in round 1, and the
  complaint and answer rounds of round 1 are 2 and 3. First: a non-canonical message is
  skipped. Second: party 3 holds nothing readable from party 2, names it, and reads the answer
  that party 2 posts in round 3; a copy that arrives later is not read. Third: party 2 deviates
  and answers with a message that is not readable, which is a wrong post. Fourth: party 2 posts
  no answer, which is an omission. Fifth: party 3 is late. It holds nothing of round 1 when it
  closes the round, its complaint is not on the chain, and the message arrives afterwards: it is
  not stored, and party 3 reads nothing and presents nothing for the slot. Sixth (cc352b8): the
  body 8 stands for a body of another length than the plan's. Party 3 is delivered such a
  message, readable, and does not store it; it holds nothing of the slot and names party 2.
  Seventh: of three versions delivered, two are stored.
\<close>

definition toy_exp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "toy_exp r a p \<longleftrightarrow> r = 1 \<and> a = 2 \<and> p = 3"

definition toy_cr :: "nat \<Rightarrow> (nat \<times> nat) option" where
  "toy_cr r = (if r = 1 then Some (2, 3) else None)"

interpretation toy_reading: reading "\<lambda>b :: nat. b < 3329"
  "\<lambda>(posts :: (nat, nat, nat, (nat, nat, nat, nat, unit) msg) post list) (m :: (nat, nat, nat, nat, unit) msg). True"
  "\<lambda>a p :: nat. False" toy_exp toy_cr "\<lambda>a :: nat. True" "\<lambda>(r :: nat) (a :: nat) (p :: nat) (b :: nat). b \<noteq> 8" .

lemma toy_reading_example:
  "toy_reading.inbox [] [\<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 5000, msig = ()\<rparr>,
                         \<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 7, msig = ()\<rparr>] 3 1 2 = Some 7"
  by (simp add: toy_reading.inbox_def toy_reading.readable_def toy_reading.held_def toy_reading.complained_def
      toy_reading.cnamed_def toy_reading.cpost_def toy_exp_def toy_cr_def)

definition toy_posts :: "(nat, nat, nat, (nat, nat, nat, nat, unit) msg) post list" where
  "toy_posts = [\<lparr>pround = 2, pfrom = 3, pbody = Complain [2]\<rparr>,
                \<lparr>pround = 3, pfrom = 2, pbody = Relay \<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 9, msig = ()\<rparr>\<rparr>]"

lemma toy_complaint_example:
  "toy_reading.cnamed toy_posts 1 3 = toy_reading.missing toy_posts [] 3 1"
  "toy_reading.complained toy_posts 1 2 3"
  "toy_reading.inbox toy_posts [] 3 1 2 = Some 9"
  "toy_reading.inbox toy_posts [\<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 7, msig = ()\<rparr>] 3 1 2 = Some 9"
proof -
  have n: "toy_reading.cnamed toy_posts 1 3 = {2}"
    by (simp add: toy_reading.cnamed_def toy_reading.cpost_def toy_posts_def toy_cr_def)
  show "toy_reading.cnamed toy_posts 1 3 = toy_reading.missing toy_posts [] 3 1"
    unfolding n by (auto simp add: toy_reading.missing_def toy_reading.held_def toy_exp_def)
  show c: "toy_reading.complained toy_posts 1 2 3" using n by (simp add: toy_reading.complained_def toy_exp_def)
  have a: "toy_reading.canswer toy_posts 1 2 3
      = Some \<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 9, msig = ()\<rparr>"
    by (simp add: toy_reading.canswer_def toy_reading.ccarried_def toy_reading.is_relay_def toy_reading.readable_def
        toy_posts_def toy_cr_def)
  note ra = toy_reading.complained_reads_answer(1)[OF c]
  show "toy_reading.inbox toy_posts [] 3 1 2 = Some 9"
    using ra[of "[]"] a by simp
  show "toy_reading.inbox toy_posts [\<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 7, msig = ()\<rparr>] 3 1 2 = Some 9"
    using ra[of "[\<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 7, msig = ()\<rparr>]"] a by simp
qed

definition toy_m :: "nat \<Rightarrow> (nat, nat, nat, nat, unit) msg" where
  "toy_m b = \<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = b, msig = ()\<rparr>"

definition toy_bad_posts :: "(nat, nat, nat, (nat, nat, nat, nat, unit) msg) post list" where
  "toy_bad_posts = [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>,
                    \<lparr>pround = 2, pfrom = 3, pbody = Complain [2]\<rparr>,
                    \<lparr>pround = 3, pfrom = 2, pbody = Relay (toy_m 5000)\<rparr>]"

definition toy_mute_posts :: "(nat, nat, nat, (nat, nat, nat, nat, unit) msg) post list" where
  "toy_mute_posts = [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>,
                     \<lparr>pround = 2, pfrom = 3, pbody = Complain [2]\<rparr>]"

lemma toy_wrong_answer_example:
  "toy_reading.complained toy_bad_posts 1 2 3"
  "toy_reading.canswer toy_bad_posts 1 2 3 = None"
  "toy_reading.cwrongly toy_bad_posts 3 1 2 3"
proof -
  show "toy_reading.complained toy_bad_posts 1 2 3"
    by (simp add: toy_reading.complained_def toy_reading.cnamed_def toy_reading.cpost_def toy_bad_posts_def
        toy_exp_def toy_cr_def)
  show "toy_reading.canswer toy_bad_posts 1 2 3 = None"
    by (simp add: toy_reading.canswer_def toy_reading.ccarried_def toy_reading.is_relay_def toy_reading.readable_def
        toy_bad_posts_def toy_cr_def toy_m_def)
  have r: "toy_reading.rooted toy_bad_posts 1 2"
    by (simp add: toy_reading.rooted_def toy_reading.cpost_def toy_bad_posts_def)
  have nr: "\<not> toy_reading.readable toy_bad_posts (toy_m 5000)"
    by (simp add: toy_reading.readable_def toy_m_def)
  have "\<lparr>pround = 3, pfrom = 2, pbody = Relay (toy_m 5000)\<rparr> \<in> set toy_bad_posts" by (simp add: toy_bad_posts_def)
  then show "toy_reading.cwrongly toy_bad_posts 3 1 2 3"
    unfolding toy_reading.cwrongly_def using r nr by (auto simp add: toy_m_def intro!: bexI[of _ "\<lparr>pround = 3, pfrom = 2, pbody = Relay (toy_m 5000)\<rparr>"])
qed

lemma toy_no_answer_example:
  "toy_reading.complained toy_mute_posts 1 2 3"
  "toy_reading.canswer toy_mute_posts 1 2 3 = None"
  "\<not> toy_reading.cwrongly toy_mute_posts 3 1 2 3"
proof -
  show "toy_reading.complained toy_mute_posts 1 2 3"
    by (simp add: toy_reading.complained_def toy_reading.cnamed_def toy_reading.cpost_def toy_mute_posts_def
        toy_exp_def toy_cr_def)
  show "toy_reading.canswer toy_mute_posts 1 2 3 = None"
    by (simp add: toy_reading.canswer_def toy_reading.ccarried_def toy_reading.is_relay_def toy_mute_posts_def toy_cr_def)
  have r: "toy_reading.rooted toy_mute_posts 1 2"
    by (simp add: toy_reading.rooted_def toy_reading.cpost_def toy_mute_posts_def)
  show "\<not> toy_reading.cwrongly toy_mute_posts 3 1 2 3"
    by (rule toy_reading.honest_relay_not_wrong) (use r in \<open>auto simp add: toy_mute_posts_def\<close>)
qed

lemma toy_late_example:
  "toy_reading.party_run 3 {} [] [Close 1, Recv [] (toy_m 7)] = ({1 :: nat}, [])"
  "\<not> toy_reading.complained [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>] 1 2 3"
  "toy_reading.inbox [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>]
     (snd (toy_reading.party_run 3 {} [] [Close 1, Recv [] (toy_m 7)])) 3 1 2 = None"
  "toy_reading.inbox [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>] [toy_m 7] 3 1 2 = Some 7"
proof -
  show "toy_reading.party_run 3 {} [] [Close 1, Recv [] (toy_m 7)] = ({1 :: nat}, [])"
    by (simp add: toy_m_def toy_reading.keeps_def toy_reading.arrives_def)
  show nc: "\<not> toy_reading.complained [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>] 1 2 3"
    by (simp add: toy_reading.complained_def toy_reading.cnamed_def toy_reading.cpost_def toy_cr_def)
  show "toy_reading.inbox [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>]
     (snd (toy_reading.party_run 3 {} [] [Close 1, Recv [] (toy_m 7)])) 3 1 2 = None"
    using nc by (simp add: toy_reading.inbox_def toy_reading.held_def toy_m_def toy_reading.keeps_def toy_reading.arrives_def)
  show "toy_reading.inbox [\<lparr>pround = 1, pfrom = 2, pbody = Root True\<rparr>] [toy_m 7] 3 1 2 = Some 7"
    using nc by (simp add: toy_reading.inbox_def toy_reading.held_def toy_reading.readable_def toy_m_def)
qed

lemma toy_wrong_length_example:
  "toy_reading.readable [] (toy_m 8)"
  "toy_reading.party_run 3 {} [] [Recv [] (toy_m 8), Close 1] = ({1 :: nat}, [])"
  "2 \<in> toy_reading.missing [] (snd (toy_reading.party_run 3 {} [] [Recv [] (toy_m 8), Close 1])) 3 1"
  by (simp_all add: toy_m_def toy_reading.readable_def toy_reading.keeps_def toy_reading.arrives_def
      toy_reading.missing_def toy_reading.held_def toy_exp_def)

lemma toy_third_copy_example:
  "toy_reading.party_run 3 {} [] [Recv [] (toy_m 7), Recv [] (toy_m 7), Recv [] (toy_m 9), Recv [] (toy_m 11)]
     = ({} :: nat set, [toy_m 7, toy_m 9])"
  by (simp add: toy_m_def toy_reading.readable_def toy_reading.keeps_def toy_reading.arrives_def
      toy_reading.slot_of_def)

lemma toy_malformed_complaint_example:
  "toy_reading.cnamed [\<lparr>pround = 2, pfrom = 3, pbody = Complain [2, 2]\<rparr>] 1 3 = {}"
  "toy_reading.cposted [\<lparr>pround = 2, pfrom = 3, pbody = Complain [2, 2]\<rparr>] 2 3"
  by (simp_all add: toy_reading.cnamed_def toy_reading.cpost_def toy_reading.cposted_def toy_cr_def)

text \<open>A party that is handed a chain in which a round it would read is not final produces
  nothing. The session's rounds are 1, 2, 3 and only round 1 is final: the guard lets the party
  act for round 2 and not for round 3. And a post of a final round is not admitted.\<close>

lemma toy_guard_example:
  "final_before {1 :: nat} [1, 2, 3] 2"
  "\<not> final_before {1 :: nat} [1, 2, 3] 3"
  "guarded {1 :: nat} [1, 2, 3] 3 (Some x) = None"
  "crun ([], {1 :: nat}) [Push \<lparr>pround = 1, pfrom = 2 :: nat, pbody = Root True :: (nat, (nat, nat, nat, nat, unit) msg, nat) pbody\<rparr>] = ([], {1})"
  by (simp_all add: final_before_def guarded_def)

end
