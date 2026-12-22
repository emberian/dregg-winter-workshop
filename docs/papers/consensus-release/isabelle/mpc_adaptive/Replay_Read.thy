theory Replay_Read
  imports Main
begin

text \<open>
  The rule by which a party and the dispute resolver read point-to-point messages, after
  \<open>readable\<close>, \<open>Chain::get\<close>, \<open>Chain::relay\<close> and \<open>inbox_map\<close> in
  pqtr/crates/pqtr-mpc/src/protocol.rs at commit cf77693 (the one rule is from 7e73ddb; since
  cf77693 a message is authenticated by opening under the Merkle root that its sender signed
  and posted on the chain in the message's round, so whether a message verifies depends on the
  chain). Both readers call the same functions, so there is one definition here and no second
  one to compare it with. The lemmas say what
  that one rule guarantees: every inbox entry is backed by a readable message of that sender,
  round and recipient; with unforgeable signatures an entry attributed to an honest sender was
  sent by it; a relay posted in another round, or not readable, is ignored; a post with a
  non-canonical value counts as no post.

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

datatype ('b, 'm) pbody = Plain 'b | Relay 'm

record ('r, 'p, 'b, 'm) post =
  pround :: 'r
  pfrom :: 'p
  pbody :: "('b, 'm) pbody"

lemma find_Some_holds: "find P xs = Some x \<Longrightarrow> P x \<and> x \<in> set xs"
  by (induction xs) (auto split: if_split_asm)

lemma find_None_all: "(\<And>x. x \<in> set xs \<Longrightarrow> \<not> P x) \<Longrightarrow> find P xs = None"
  by (induction xs) auto

locale reading =
  fixes canon :: "'b \<Rightarrow> bool"       \<comment> \<open>every field element of the body is below q\<close>
    and verify :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool"
      \<comment> \<open>the message opens under the root its sender signed and posted in the message's round;
         the leaf and the signed digest contain the session\<close>
    and relayed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"   \<comment> \<open>the pair's link goes over the chain\<close>
begin

definition readable :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "readable posts m \<longleftrightarrow> canon (mbody m) \<and> verify posts m"

text \<open>A party's post of a round: its first post of that round that is not a relay, and only if
  its values are canonical.\<close>

definition cget :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "cget posts r a = (case find (\<lambda>q. pround q = r \<and> pfrom q = a \<and> (\<forall>m. pbody q \<noteq> Relay m)) posts of
       Some q \<Rightarrow> (case pbody q of Plain b \<Rightarrow> if canon b then Some b else None | Relay m \<Rightarrow> None)
     | None \<Rightarrow> None)"

text \<open>The message of a relayed link: the first relay the sender posted in that round that is a
  readable message of that round from it to that recipient.\<close>

definition is_relay :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p
    \<Rightarrow> ('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post \<Rightarrow> bool" where
  "is_relay posts r a p q \<longleftrightarrow> pround q = r \<and> pfrom q = a
     \<and> (\<exists>m. pbody q = Relay m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p \<and> readable posts m)"

definition crelay :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p
    \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg option" where
  "crelay posts r a p = (case find (is_relay posts r a p) posts of
       Some q \<Rightarrow> (case pbody q of Relay m \<Rightarrow> Some m | Plain b \<Rightarrow> None)
     | None \<Rightarrow> None)"

text \<open>What party p reads from sender a in round r: over the chain if the link is relayed,
  otherwise the first readable message among those delivered to it.\<close>

definition inbox :: "('r, 'p, 'b, ('s, 'r, 'p, 'b, 'sig) msg) post list \<Rightarrow> ('s, 'r, 'p, 'b, 'sig) msg list
    \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "inbox posts msgs p r a =
     (if relayed a p then map_option mbody (crelay posts r a p)
      else map_option mbody (find (\<lambda>m. mround m = r \<and> mto m = p \<and> mfrom m = a \<and> readable posts m) msgs))"

lemma crelay_Some:
  assumes "crelay posts r a p = Some m"
  shows "readable posts m \<and> mround m = r \<and> mfrom m = a \<and> mto m = p
       \<and> (\<exists>q \<in> set posts. pround q = r \<and> pfrom q = a \<and> pbody q = Relay m)"
proof -
  from assms obtain q where q: "find (is_relay posts r a p) posts = Some q" "pbody q = Relay m"
    by (auto simp add: crelay_def split: option.split_asm pbody.split_asm)
  from find_Some_holds[OF q(1)] have "is_relay posts r a p q" "q \<in> set posts" by simp_all
  then show ?thesis using q(2) by (auto simp add: is_relay_def)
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
  case False
  with assms obtain m where m: "find (\<lambda>m. mround m = r \<and> mto m = p \<and> mfrom m = a \<and> readable posts m) msgs = Some m"
    "mbody m = b" by (auto simp add: inbox_def)
  from find_Some_holds[OF m(1)] show ?thesis using m(2) by blast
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
  have "find (is_relay posts r a p) posts = None"
    by (rule find_None_all) (use assms in \<open>auto simp add: is_relay_def\<close>)
  then show ?thesis by (simp add: crelay_def)
qed

text \<open>A post with a value that is not canonical counts as no post.\<close>

theorem cget_canonical: "cget posts r a = Some b \<Longrightarrow> canon b"
  by (auto simp add: cget_def split: option.split_asm pbody.split_asm if_split_asm)

end

text \<open>An instance: bodies are natural numbers below 3329, every message verifies, no link is relayed.\<close>

interpretation toy_reading: reading "\<lambda>b :: nat. b < 3329"
  "\<lambda>(posts :: (nat, nat, nat, (nat, nat, nat, nat, unit) msg) post list) (m :: (nat, nat, nat, nat, unit) msg). True"
  "\<lambda>a p :: nat. False" .

lemma toy_reading_example:
  "toy_reading.inbox [] [\<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 5000, msig = ()\<rparr>,
                         \<lparr>msession = 0, mround = 1, mfrom = 2, mto = 3, mbody = 7, msig = ()\<rparr>] 3 1 2 = Some 7"
  by (simp add: toy_reading.inbox_def toy_reading.readable_def)

end
