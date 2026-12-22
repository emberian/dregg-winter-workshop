theory Dispute
  imports Main
begin

text \<open>
  Blame and silence in a session of pqtr-mpc, after pqtr/crates/pqtr-mpc/src/protocol.rs at
  commit 13cf42d (the two sets are from 9838691, the closed rounds of \<open>Party::receive\<close> from
  b621674, the well-formed complaint lists and what \<open>Party::receive\<close> stores from cc352b8, final
  rounds and the party's rule about them from 13cf42d): \<open>Plan::expects\<close>, \<open>Plan::complained\<close>, \<open>Party::complaints\<close>, \<open>Party::answers\<close>,
  \<open>Party::receive\<close>, \<open>inbox_map\<close>, \<open>Chain::carried\<close>, \<open>Chain::carried_wrongly\<close>, \<open>Chain::posted\<close>,
  \<open>CoinFault\<close>, \<open>public_coin\<close>, \<open>Net::settle\<close>, \<open>resolve_dispute\<close>, \<open>replay\<close>.

  A session has point-to-point rounds and public rounds. Which point-to-point messages the
  honest programs send is a public predicate \<open>expects\<close>. After every point-to-point round each
  party posts the senders whose expected message on a direct link it does not hold in readable
  form (a complaint), and each sender named posts that message on the chain (an answer). From a
  complaint on, the recipient and the resolver read the answer and nothing else for that slot.

  An aborted session sorts the parties at fault into two sets. \<open>blamed\<close>: a post that the chain
  shows to be wrong. \<open>silent\<close>: nothing where something was due. Both are excluded from the
  sessions that follow; only the first is slashed. There are three aborts that exclude:
  \<^item> a coin is not opened (\<open>coin_wrong\<close>, \<open>coin_missing\<close>, read from the chain);
  \<^item> a complaint about a message of round r is left unanswered (\<open>answered_wrongly\<close>, or
    \<open>unanswered\<close> without it, read from the chain);
  \<^item> the public check fails: every party posts its seed and its inbox, the resolver replays each
    party's program on its seed, on the inbox reconstructed by the one reading rule, and on the
    public posts, and applies the rules of \<open>blamed\<close> and \<open>omitted\<close>. A sender's own copy of a
    message is never presented.

  Modelled: signed point-to-point messages (\<open>valid\<close> stands for \<open>readable\<close>: from a participant,
  canonical body, opens with its salt under the Merkle root its sender signed and posted in the
  message's round, of this session; \<open>msig\<close> stands for the salt and the Merkle path),
  the posts the rules read and whether a party posted at all where a post is not readable,
  relayed links, complaints, answers, the dispute posts. The adversary is implicit: the chain
  and the set of valid messages are arbitrary, except for what \<open>honest_late\<close>, \<open>honest_live\<close> and
  \<open>honest_run\<close> say about honest parties.
\<close>

record ('r, 'p, 'b, 'sig) msg =
  mround :: 'r
  mfrom :: 'p
  mto :: 'p
  mbody :: 'b
  msig :: 'sig

definition slot :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg \<Rightarrow> bool" where
  "slot r a b m \<longleftrightarrow> mround m = r \<and> mfrom m = a \<and> mto m = b"

text \<open>A party's post of a point-to-point round (its first post there that is not a relay): none,
  a root that carries its signature (\<open>Chain::signed_root\<close>), or anything else.\<close>

datatype rootpost = NoRoot | SignedRoot | OtherPost

record ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain =
  posts :: "'k \<Rightarrow> 'p \<Rightarrow> 'post option"
    \<comment> \<open>the first post of a party in a public round, if it is well formed (\<open>Chain::get\<close>)\<close>
  malformed :: "'k \<Rightarrow> 'p \<Rightarrow> bool"
    \<comment> \<open>the party's first post of that round is there and is not canonical: \<open>Chain::get\<close> gives nothing, \<open>Chain::posted\<close> is true\<close>
  roots :: "'r \<Rightarrow> 'p \<Rightarrow> rootpost"
  relays :: "'r \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg list"
    \<comment> \<open>the messages the party posted as relays in point-to-point round r, in order\<close>
  clists :: "'r \<Rightarrow> 'p \<Rightarrow> 'p list option"
    \<comment> \<open>the list in the party's post of the complaint round after round r, if that post is a list of senders (\<open>PostBody::Complain\<close>)\<close>
  answers :: "'r \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg list"
    \<comment> \<open>the messages the party posted as relays in the answer round after round r, in order\<close>
  reveals :: "'p \<Rightarrow> ('seed \<times> ('r, 'p, 'b, 'sig) msg list) option"
    \<comment> \<open>the dispute post: seed and inbox (\<open>DisputeReveal\<close>)\<close>
  junk_reveal :: "'p \<Rightarrow> bool"
    \<comment> \<open>the party's post of the dispute round is there and is not a reveal\<close>

text \<open>\<open>Chain::posted\<close>: the party posted something other than relays in that public round.\<close>

definition posted :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'k \<Rightarrow> 'p \<Rightarrow> bool" where
  "posted C k p \<longleftrightarrow> posts C k p \<noteq> None \<or> malformed C k p"

text \<open>
  The senders that q named in its complaint post after round r (\<open>Plan::complained_about\<close>,
  \<open>Plan::complained\<close>). Since cc352b8 a complaint post is well formed only if its list is strictly
  increasing (\<open>PostBody::well_formed\<close>, decided once in \<open>Chain::push\<close>); a post that is not well
  formed is no post to \<open>Chain::get\<close>, so such a list names nobody. (\<open>Chain::posted\<close> is true of it,
  and no rule asks \<open>Chain::posted\<close> of a complaint round: the complaint rounds are not in
  \<open>Plan::schedule\<close>, so no replay has a post there.) Party indices are ordered as the code orders
  them (\<open>Pid = usize\<close>).
\<close>

definition complaints :: "('r, 'p::linorder, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p set" where
  "complaints C r q = (case clists C r q of None \<Rightarrow> {} | Some l \<Rightarrow> if sorted_wrt (<) l then set l else {})"

lemma complaints_none [simp]: "clists C r q = None \<Longrightarrow> complaints C r q = {}"
  by (simp add: complaints_def)

lemma complaints_well_formed: "clists C r q = Some l \<Longrightarrow> sorted_wrt (<) l \<Longrightarrow> complaints C r q = set l"
  by (simp add: complaints_def)

lemma complaints_malformed: "clists C r q = Some l \<Longrightarrow> \<not> sorted_wrt (<) l \<Longrightarrow> complaints C r q = {}"
  by (simp add: complaints_def)

lemma find_SomeD: "find P xs = Some x \<Longrightarrow> P x \<and> x \<in> set xs"
  by (induction xs) (auto split: if_split_asm)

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
  have "find P ys = None" using assms by (simp add: find_None_iff)
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by simp
qed

section \<open>The rules\<close>

text \<open>
  \<open>parts\<close> are the participants of the session (the validators not excluded so far).
  \<open>valid_parts\<close>: only a message from a participant is readable (\<open>readable\<close> asks for
  \<open>plan.committee_of(m.from)\<close>).
  \<open>sends_expected\<close>: a program sends only expected messages, whatever its input.
  \<open>reads_expected\<close>: a program reads only expected messages.
  \<open>coin_fault P p = Some k\<close>: the share of party p in the coin is not there, and k is the round
  whose post did not give it (\<open>CoinFault::file\<close>: the commitment round if the commitment is not
  well formed, otherwise the reveal round).
  \<open>coin_posts\<close>: a program posts in both rounds of a coin, on every input.
  \<open>coin_sound\<close>: a fault with a readable post in its round means that some post of the party is
  not what its program posts in that round (on any seed: the commitment and the reveal of a
  program depend on the seed only, and they open each other).
\<close>

locale dispute_rules =
  fixes valid :: "('r, 'p::linorder, 'b, 'sig) msg \<Rightarrow> bool"
    and relayed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"   \<comment> \<open>sender, recipient: this link goes over the chain\<close>
    and expects :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"   \<comment> \<open>round, sender, recipient (\<open>Plan::expects\<close>)\<close>
    and parts :: "'p set"
    and prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)"
      \<comment> \<open>the program of a party: from its seed, its inbox (round, sender) and the public posts
          to the messages it sends (round, recipient) and the posts it makes\<close>
    and coin_fault :: "('k \<Rightarrow> 'p \<Rightarrow> 'post option) \<Rightarrow> 'p \<Rightarrow> 'k option"
  assumes valid_parts: "valid m \<Longrightarrow> mfrom m \<in> parts"
    and sends_expected: "fst (prog p s I P) r q = Some b \<Longrightarrow> expects r p q"
    and reads_expected: "(\<And>r a. expects r a p \<Longrightarrow> I r a = I' r a) \<Longrightarrow> prog p s I P = prog p s I' P"
    and expects_parts: "expects r a q \<Longrightarrow> a \<in> parts \<and> q \<in> parts"
    and coin_posts: "coin_fault P p = Some k \<Longrightarrow> snd (prog p s I P') k \<noteq> None"
    and coin_sound: "coin_fault P p = Some k \<Longrightarrow> P k p = Some x
        \<Longrightarrow> \<exists>k' y. P k' p = Some y \<and> snd (prog p s I P') k' \<noteq> Some y"
begin

text \<open>Only the dispute posts of participants are read.\<close>

definition rev :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p
    \<Rightarrow> ('seed \<times> ('r, 'p, 'b, 'sig) msg list) option" where
  "rev C p = (if p \<in> parts then reveals C p else None)"

definition seed_of :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'seed" where
  "seed_of C p = fst (the (rev C p))"

definition inb :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> ('r, 'p, 'b, 'sig) msg list" where
  "inb C p = (case rev C p of None \<Rightarrow> [] | Some x \<Rightarrow> snd x)"

text \<open>A complaint counts only about an expected message on a direct link (\<open>Plan::complained\<close>).\<close>

definition complained :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "complained C r a b \<longleftrightarrow> a \<noteq> b \<and> \<not> relayed a b \<and> expects r a b \<and> a \<in> complaints C r b"

definition direct :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "direct C r a b \<longleftrightarrow> \<not> relayed a b \<and> \<not> complained C r a b"

text \<open>The first valid message of a slot in a list of messages.\<close>

definition pick :: "('r, 'p, 'b, 'sig) msg list \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "pick ms r a b = map_option mbody (find (\<lambda>m. valid m \<and> slot r a b m) ms)"

text \<open>A message carried on the chain (\<open>Chain::carried\<close>): the first valid message of the slot
  among the relays its sender posted in the round where it was due. That is the round itself on
  a relayed link (\<open>Chain::relay\<close>) and the answer round after a complaint (\<open>Chain::answer\<close>).\<close>

definition rel :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "rel C r a b = pick (relays C r a) r a b"

definition ans :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "ans C r a b = pick (answers C r a) r a b"

text \<open>\<open>Chain::carried_wrongly\<close>, asked when nothing valid is carried: the sender's post of round r
  is something other than its signed root, or its signed root is there and among the relays
  \<open>ms\<close> it posted where the message was due is one for the slot that is not valid. With no post
  in round r there is only an omission.\<close>

definition wrongly :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> ('r, 'p, 'b, 'sig) msg list
    \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "wrongly C ms r a b = (case roots C r a of NoRoot \<Rightarrow> False | OtherPost \<Rightarrow> True
     | SignedRoot \<Rightarrow> (\<exists>m \<in> set ms. slot r a b m \<and> \<not> valid m))"

text \<open>The chain copy of a slot that is not direct, and whether its absence is a wrong post.\<close>

definition chan :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "chan C r a b = (if relayed a b then rel C r a b else ans C r a b)"

definition chan_wrong :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "chan_wrong C r a b = (if relayed a b then wrongly C (relays C r a) r a b else wrongly C (answers C r a) r a b)"

text \<open>The one reading rule (\<open>inbox_map\<close>): what party p acts on from sender a in round r when it
  holds the messages \<open>ms\<close>. Over the chain on a relayed link; the answer where p complained;
  otherwise the first valid message p holds.\<close>

definition reading :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> ('r, 'p, 'b, 'sig) msg list
    \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "reading C ms p r a = (if relayed a p then rel C r a p else if complained C r a p then ans C r a p else pick ms r a p)"

text \<open>The copy of a direct slot that the recipient presents in the dispute.\<close>

definition recv :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "recv C r a b = (if direct C r a b then pick (inb C b) r a b else None)"

text \<open>The inbox the resolver replays party p on: the reading rule on the inbox p presents.\<close>

definition rinbox :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> 'b option" where
  "rinbox C p = reading C (inb C p) p"

definition expected :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p
    \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)" where
  "expected C p = prog p (seed_of C p) (rinbox C p) (posts C)"

subsection \<open>From the chain alone\<close>

text \<open>\<open>public_coin\<close> with \<open>CoinFault\<close>: a share of the coin that is not there is a wrong post if
  the party posted in the round that failed, and a missing one if it did not.\<close>

definition coin_wrong :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "coin_wrong C p \<longleftrightarrow> p \<in> parts \<and> (\<exists>k. coin_fault (posts C) p = Some k \<and> posted C k p)"

definition coin_missing :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "coin_missing C p \<longleftrightarrow> p \<in> parts \<and> (\<exists>k. coin_fault (posts C) p = Some k \<and> \<not> posted C k p)"

text \<open>\<open>Net::settle\<close>: the senders that left a complaint without a valid answer; blamed if what
  they posted is wrong, silent otherwise.\<close>

definition unanswered :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> bool" where
  "unanswered C r a \<longleftrightarrow> (\<exists>b. complained C r a b \<and> ans C r a b = None)"

definition answered_wrongly :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'r \<Rightarrow> 'p \<Rightarrow> bool" where
  "answered_wrongly C r a \<longleftrightarrow> (\<exists>b. complained C r a b \<and> ans C r a b = None \<and> wrongly C (answers C r a) r a b)"

lemma answered_wrongly_unanswered: "answered_wrongly C r a \<Longrightarrow> unanswered C r a"
  unfolding answered_wrongly_def unanswered_def by blast

subsection \<open>From a published dispute: wrong posts\<close>

text \<open>The rules of \<open>resolve_dispute\<close> that fill \<open>blamed\<close>, one definition each.\<close>

text \<open>A post in the dispute round that is not a reveal.\<close>

definition wrong_reveal :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "wrong_reveal C p \<longleftrightarrow> p \<in> parts \<and> reveals C p = None \<and> junk_reveal C p"

text \<open>Two valid versions of one direct message in a recipient's inbox.\<close>

definition double_in :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "double_in C p \<longleftrightarrow> (\<exists>q m m'. m \<in> set (inb C q) \<and> m' \<in> set (inb C q) \<and> valid m \<and> valid m'
     \<and> mto m = q \<and> mto m' = q \<and> mfrom m = p \<and> mfrom m' = p \<and> direct C (mround m) p q
     \<and> mround m = mround m' \<and> mbody m \<noteq> mbody m')"

text \<open>A message of its replay: on a direct link the recipient presents a valid copy that
  differs; on the chain (relayed link, or the recipient complained) the carried message
  differs, or none is carried and that is a wrong post.\<close>

definition replay_differs :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "replay_differs C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>r q b. fst (expected C p) r q = Some b \<and>
     (if direct C r p q then (\<exists>b'. recv C r p q = Some b' \<and> b' \<noteq> b)
      else (case chan C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> chan_wrong C r p q)))"

text \<open>A public post is there and differs from its replay.\<close>

definition post_differs :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "post_differs C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>k x. snd (expected C p) k = Some x \<and> posts C k p \<noteq> Some x \<and> posted C k p)"

definition blamed :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "blamed C p \<longleftrightarrow> wrong_reveal C p \<or> double_in C p \<or> replay_differs C p \<or> post_differs C p"

subsection \<open>From a published dispute: omissions\<close>

text \<open>No post in the dispute round.\<close>

definition no_reveal :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "no_reveal C p \<longleftrightarrow> p \<in> parts \<and> reveals C p = None \<and> \<not> junk_reveal C p"

text \<open>A message of its replay that was due on the chain is not carried there, and nothing it
  posted is wrong.\<close>

definition not_carried :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "not_carried C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>r q b. fst (expected C p) r q = Some b \<and> \<not> direct C r p q
     \<and> chan C r p q = None \<and> \<not> chan_wrong C r p q)"

text \<open>The recipient of an expected direct message of some replay: it did not complain when the
  message was due, it posted a reveal, and it presents no valid copy.\<close>

definition withheld_copy :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "withheld_copy C q \<longleftrightarrow> (\<exists>a r b. rev C a \<noteq> None \<and> fst (expected C a) r q = Some b \<and> direct C r a q
     \<and> recv C r a q = None \<and> rev C q \<noteq> None \<and> expects r a q)"

text \<open>A public post of its replay with nothing posted in that round.\<close>

definition post_missing :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "post_missing C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>k x. snd (expected C p) k = Some x \<and> \<not> posted C k p)"

definition omitted :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "omitted C p \<longleftrightarrow> no_reveal C p \<or> not_carried C p \<or> withheld_copy C p \<or> post_missing C p"

text \<open>\<open>DisputeResult::settled\<close>: a party with a wrong post is not also listed as silent.\<close>

definition silent :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "silent C p \<longleftrightarrow> omitted C p \<and> \<not> blamed C p"

text \<open>
  \<open>resolve_dispute\<close> has one more branch: a message of a replay on a direct link that its
  recipient (with a reveal) does not present and that is not expected makes the two parties a
  pair. No replay sends a message that is not expected, so the branch is never taken.
\<close>

definition odd_pair :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "odd_pair C p q \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>r b. fst (expected C p) r q = Some b \<and> direct C r p q
     \<and> recv C r p q = None \<and> rev C q \<noteq> None \<and> \<not> expects r p q)"

theorem no_pair_from_a_replay: "\<not> odd_pair C p q"
  unfolding odd_pair_def expected_def using sends_expected by blast

text \<open>The pairs of a session: the two members of a complaint (\<open>Plan::complaint_pairs\<close>).\<close>

definition cpair :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "cpair C a b \<longleftrightarrow> (\<exists>r. complained C r a b \<or> complained C r b a)"

subsection \<open>Reading lemmas\<close>

lemma pick_SomeD: "pick ms r a b = Some x \<Longrightarrow> \<exists>m. m \<in> set ms \<and> valid m \<and> slot r a b m \<and> mbody m = x"
  unfolding pick_def by (auto dest: find_SomeD)

lemma pick_presented: "\<lbrakk> m \<in> set ms; valid m; slot r a b m \<rbrakk> \<Longrightarrow> pick ms r a b \<noteq> None"
  unfolding pick_def by (auto simp add: find_None_iff)

lemma pick_append:
  assumes "pick ms r a b \<noteq> None"
  shows "pick (ms @ late) r a b = pick ms r a b"
proof -
  from assms obtain m where m: "find (\<lambda>m. valid m \<and> slot r a b m) ms = Some m" by (auto simp add: pick_def)
  then have "find (\<lambda>m. valid m \<and> slot r a b m) (ms @ late) = Some m" by (rule find_append_Some)
  then show ?thesis using m by (simp add: pick_def)
qed

text \<open>Messages of other rounds change nothing for a round.\<close>

lemma pick_other_rounds:
  assumes "\<And>m. m \<in> set late \<Longrightarrow> mround m \<noteq> r"
  shows "pick (ms @ late) r a b = pick ms r a b"
proof -
  have "find (\<lambda>m. valid m \<and> slot r a b m) (ms @ late) = find (\<lambda>m. valid m \<and> slot r a b m) ms"
    by (rule find_append_None) (simp add: slot_def assms)
  then show ?thesis by (simp add: pick_def)
qed

lemma chan_SomeD:
  assumes "chan C r a b = Some x"
  shows "\<exists>m. valid m \<and> slot r a b m \<and> mbody m = x"
proof (cases "relayed a b")
  case True
  then have "pick (relays C r a) r a b = Some x" using assms by (simp add: chan_def rel_def)
  from pick_SomeD[OF this] show ?thesis by blast
next
  case False
  then have "pick (answers C r a) r a b = Some x" using assms by (simp add: chan_def ans_def)
  from pick_SomeD[OF this] show ?thesis by blast
qed

lemma recv_SomeD:
  "recv C r a b = Some x \<Longrightarrow> \<exists>m. m \<in> set (inb C b) \<and> valid m \<and> slot r a b m \<and> mbody m = x"
  unfolding recv_def by (auto split: if_split_asm dest: pick_SomeD)

lemma replay_differs_direct:
  "\<lbrakk> rev C p \<noteq> None; fst (expected C p) r q = Some b; direct C r p q; recv C r p q = Some b'; b' \<noteq> b \<rbrakk>
   \<Longrightarrow> replay_differs C p"
  unfolding replay_differs_def
  by (rule conjI, assumption, rule exI[of _ r], rule exI[of _ q], rule exI[of _ b]) simp

lemma replay_differs_chain:
  "\<lbrakk> rev C p \<noteq> None; fst (expected C p) r q = Some b; \<not> direct C r p q;
     case chan C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> chan_wrong C r p q \<rbrakk>
   \<Longrightarrow> replay_differs C p"
  unfolding replay_differs_def
  by (rule conjI, assumption, rule exI[of _ r], rule exI[of _ q], rule exI[of _ b]) simp

section \<open>What an honest party does\<close>

text \<open>
  \<open>did V p s held\<close> is the program of p on its seed s and on what it read: for round r it held
  the messages \<open>held r\<close> and read them by the reading rule, on the chain \<open>V\<close> as it saw it.

  An honest party follows its program on what it holds. It is \<^emph>\<open>late\<close> when some round does not
  reach it in time: then some of its posts are not on the chain in their rounds. The code has no
  state by which a \<open>Party\<close> that missed a round stops (\<open>Party::step_stored\<close>, \<open>Party::complaints\<close>,
  \<open>Party::answers\<close>, \<open>Party::dispute_reveal\<close> act whenever they are called), so a late party goes
  on, and whatever of its later posts reaches the chain is there.

  \<open>held r\<close> is what p holds when it closes the point-to-point round r: \<open>Party::complaints\<close> looks
  at what p holds of round r, puts r into \<open>closed\<close>, and from then on \<open>Party::receive\<close> drops
  every message of round r. \<open>run_session\<close> calls \<open>Party::complaints\<close> for round r (in
  \<open>Net::settle\<close>) before any later step, and only later steps read round r. So what p reads of
  round r is the reading rule on \<open>held r\<close>, and the inbox it presents in a dispute is \<open>held r\<close>
  followed by messages of other rounds.

  \<open>honest_late C V p s held\<close>, an honest party that may be late: what p has on the chain C is
  what its program made.
  \<^item> p is a participant;
  \<^item> every valid message with sender p is one its program sent: nobody forges its signature,
    its Merkle root binds, and it signs only the root of its program's messages (if its root of
    a round is not on the chain, no message of that round from it is valid);
  \<^item> a public post of p that is on the chain is its program's post of that round, and well formed;
  \<^item> its post of a point-to-point round, if there is one, is its signed root;
  \<^item> what it posts as a relay, on a relayed link or as an answer, is a message it committed to;
  \<^item> its post of the dispute round, if there is one, is its reveal, with its seed, and the inbox
    in it is, for every round r, \<open>held r\<close> followed by messages of other rounds
    (\<open>Party::receive\<close> with \<open>closed\<close>, \<open>Party::dispute_reveal\<close>).
  Nothing here says that a post of p is on the chain. Its complaints are not constrained: no
  rule that blames looks at whether a complaint was true.

  \<open>honest_live C p s held\<close>, an honest party that every round reaches in time, in a session
  that is running: \<open>honest_late C C p s held\<close> (it acted on the chain as it is), and what is due
  is there:
  \<^item> after round r it complained about exactly the senders of expected direct messages of which
    \<open>held r\<close> has no valid copy (\<open>Party::complaints\<close>; for its own message to itself this says
    that it holds it);
  \<^item> on a relayed link it posted its message as a relay;
  \<^item> it answered every counted complaint about a message of its own with a valid copy
    (\<open>Party::answers\<close>: it holds what it committed to for every expected slot);
  \<^item> every public post of its program is on the chain.

  \<open>honest_run C p s held\<close>, when the session is discarded after a failed check, adds that p
  posted its dispute reveal.

  Nothing here says that a point-to-point message arrives. \<open>did\<close> evaluates the program on
  final public posts; a program's output of a round reads only posts of earlier rounds. For a
  party in time these are final when it runs. For a late party that is the hypothesis
  \<open>view_current\<close> below.
\<close>

definition did :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> ('r, 'p, 'b, 'sig) msg list)
    \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)" where
  "did V p s held = prog p s (\<lambda>r a. reading V (held r) p r a) (posts V)"

definition honest_late :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain
    \<Rightarrow> 'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> ('r, 'p, 'b, 'sig) msg list) \<Rightarrow> bool" where
  "honest_late C V p s held \<longleftrightarrow>
     p \<in> parts
   \<and> (\<forall>m. valid m \<and> mfrom m = p \<longrightarrow> fst (did V p s held) (mround m) (mto m) = Some (mbody m))
   \<and> (\<forall>k x. posts C k p = Some x \<longrightarrow> snd (did V p s held) k = Some x)
   \<and> (\<forall>k. \<not> malformed C k p)
   \<and> (\<forall>r. roots C r p \<noteq> OtherPost)
   \<and> (\<forall>r m. (m \<in> set (relays C r p) \<or> m \<in> set (answers C r p)) \<and> roots C r p = SignedRoot \<and> mround m = r \<and> mfrom m = p
        \<longrightarrow> valid m)
   \<and> \<not> junk_reveal C p
   \<and> (rev C p \<noteq> None \<longrightarrow> seed_of C p = s
        \<and> (\<forall>r. \<exists>late. inb C p = held r @ late \<and> (\<forall>m \<in> set late. mround m \<noteq> r)))"

definition honest_live :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'seed
    \<Rightarrow> ('r \<Rightarrow> ('r, 'p, 'b, 'sig) msg list) \<Rightarrow> bool" where
  "honest_live C p s held \<longleftrightarrow>
     honest_late C C p s held
   \<and> (\<forall>r a. expects r a p \<and> \<not> relayed a p \<longrightarrow> (complained C r a p \<longleftrightarrow> pick (held r) r a p = None))
   \<and> (\<forall>r q b. fst (did C p s held) r q = Some b \<and> relayed p q \<longrightarrow> rel C r p q = Some b)
   \<and> (\<forall>r q. complained C r p q \<longrightarrow> ans C r p q \<noteq> None)
   \<and> (\<forall>k x. snd (did C p s held) k = Some x \<longrightarrow> posts C k p = Some x)"

definition honest_run :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> 'seed
    \<Rightarrow> ('r \<Rightarrow> ('r, 'p, 'b, 'sig) msg list) \<Rightarrow> bool" where
  "honest_run C p s held \<longleftrightarrow> honest_live C p s held \<and> reveals C p \<noteq> None"

definition honest_live_view :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "honest_live_view C p \<longleftrightarrow> (\<exists>s held. honest_live C p s held)"

definition honest_view :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "honest_view C p \<longleftrightarrow> (\<exists>s held. honest_run C p s held)"

text \<open>
  One hypothesis about a late party, on the chain that its \<open>Party\<close> is stepped on.

  \<open>view_current C V p\<close>: what p saw of the public posts, of the relays and answers, and of its
  own complaints when it read them is what the chain has. That is the rule in the header of
  protocol.rs, "it acts on a round of the chain only once that round is final". It is a rule for
  whoever drives a \<open>Party\<close>: \<open>Party::step_stored\<close> and \<open>inbox_map\<close> take the chain they are handed
  and cannot tell whether an earlier round is complete in it. In \<open>run_session\<close> every party is
  stepped on the whole chain. \<open>stale_view_blames_honest\<close> at the end shows that the hypothesis
  cannot be dropped.

  That the presented inbox is what the party read is not a hypothesis: it is the last clause
  of \<open>honest_late\<close>, a property of \<open>Party::receive\<close> since b621674.
\<close>

definition view_current :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain
    \<Rightarrow> 'p \<Rightarrow> bool" where
  "view_current C V p \<longleftrightarrow> posts V = posts C \<and> relays V = relays C \<and> answers V = answers C
     \<and> (\<forall>r. complaints V r p = complaints C r p)"

definition late_live_view :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "late_live_view C p \<longleftrightarrow> (\<exists>V s held. honest_late C V p s held)"

definition late_view :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "late_view C p \<longleftrightarrow> (\<exists>V s held. honest_late C V p s held \<and> view_current C V p)"

lemma lateD:
  assumes "honest_late C V p s held"
  shows "p \<in> parts"
    and "\<And>m. valid m \<Longrightarrow> mfrom m = p \<Longrightarrow> fst (did V p s held) (mround m) (mto m) = Some (mbody m)"
    and "\<And>k x. posts C k p = Some x \<Longrightarrow> snd (did V p s held) k = Some x"
    and "\<And>k. \<not> malformed C k p"
    and "\<And>r. roots C r p \<noteq> OtherPost"
    and "\<And>r m. m \<in> set (relays C r p) \<Longrightarrow> roots C r p = SignedRoot \<Longrightarrow> mround m = r \<Longrightarrow> mfrom m = p \<Longrightarrow> valid m"
    and "\<And>r m. m \<in> set (answers C r p) \<Longrightarrow> roots C r p = SignedRoot \<Longrightarrow> mround m = r \<Longrightarrow> mfrom m = p \<Longrightarrow> valid m"
    and "\<not> junk_reveal C p"
    and "rev C p \<noteq> None \<Longrightarrow> seed_of C p = s"
    and "\<And>r. rev C p \<noteq> None \<Longrightarrow> \<exists>late. inb C p = held r @ late \<and> (\<forall>m \<in> set late. mround m \<noteq> r)"
  using assms unfolding honest_late_def by blast+

lemma liveD:
  assumes "honest_live C p s held"
  shows "honest_late C C p s held"
    and "\<And>r a. expects r a p \<Longrightarrow> \<not> relayed a p \<Longrightarrow> (complained C r a p \<longleftrightarrow> pick (held r) r a p = None)"
    and "\<And>r q b. fst (did C p s held) r q = Some b \<Longrightarrow> relayed p q \<Longrightarrow> rel C r p q = Some b"
    and "\<And>r q. complained C r p q \<Longrightarrow> ans C r p q \<noteq> None"
    and "\<And>k x. snd (did C p s held) k = Some x \<Longrightarrow> posts C k p = Some x"
  using assms unfolding honest_live_def by blast+

lemma runD:
  assumes "honest_run C p s held"
  shows "honest_live C p s held" and "honest_late C C p s held" and "rev C p \<noteq> None"
proof -
  show l: "honest_live C p s held" using assms by (simp add: honest_run_def)
  show t: "honest_late C C p s held" using l by (rule liveD(1))
  show "rev C p \<noteq> None" using assms lateD(1)[OF t] by (simp add: honest_run_def rev_def)
qed

lemma honest_view_live: "honest_view C p \<Longrightarrow> honest_live_view C p"
  unfolding honest_view_def honest_live_view_def honest_run_def by blast

text \<open>A party in time read the chain as it is.\<close>

lemma view_current_refl: "view_current C C p"
  by (simp add: view_current_def)

lemma honest_view_late: "honest_view C p \<Longrightarrow> late_view C p"
  unfolding honest_view_def late_view_def using runD(2) view_current_refl by blast

text \<open>A party in time is a late party with nothing missing, on the chain as it is.\<close>

lemma honest_live_late: "honest_live_view C p \<Longrightarrow> late_live_view C p"
  unfolding honest_live_view_def late_live_view_def using liveD(1) by blast

text \<open>A party in time: the resolver reconstructs, on every expected slot, exactly what it read.
  Where it complained both read the answer, and where it did not it held a valid copy, which
  is still the first valid copy of the inbox it presents.\<close>

lemma read_is_rinbox:
  assumes h: "honest_run C p s held" and e: "expects r a p"
  shows "reading C (held r) p r a = rinbox C p r a"
proof (cases "relayed a p \<or> complained C r a p")
  case True
  then show ?thesis by (auto simp add: reading_def rinbox_def)
next
  case False
  note rn = runD[OF h]
  from lateD(10)[OF rn(2) rn(3)] obtain late where l: "inb C p = held r @ late" by blast
  from liveD(2)[OF rn(1) e] False have "pick (held r) r a p \<noteq> None" by blast
  then have "pick (held r @ late) r a p = pick (held r) r a p" by (rule pick_append)
  then show ?thesis using False by (simp add: reading_def rinbox_def l)
qed

text \<open>So the replay of a party in time is what it did.\<close>

lemma did_expected:
  assumes h: "honest_run C p s held"
  shows "did C p s held = expected C p"
proof -
  note rn = runD[OF h]
  have s: "seed_of C p = s" by (rule lateD(9)[OF rn(2) rn(3)])
  have "prog p s (\<lambda>r a. reading C (held r) p r a) (posts C) = prog p s (rinbox C p) (posts C)"
    by (rule reads_expected) (rule read_is_rinbox[OF h])
  then show ?thesis by (simp add: did_def expected_def s)
qed

text \<open>A late party that read the chain as it is: the resolver reconstructs what it read, on
  every slot, whether or not its complaint is on the chain. A slot of round r reads the first
  valid message of round r, and the inbox it presents has the messages of round r that it held
  when it closed the round and no other.\<close>

lemma read_is_rinbox_late:
  assumes h: "honest_late C V p s held" and rv: "rev C p \<noteq> None" and vc: "view_current C V p"
  shows "reading V (held r) p r a = rinbox C p r a"
proof -
  from lateD(10)[OF h rv] obtain late where l: "inb C p = held r @ late" "\<And>m. m \<in> set late \<Longrightarrow> mround m \<noteq> r"
    by blast
  have "pick (held r @ late) r a p = pick (held r) r a p" by (rule pick_other_rounds) (simp add: l(2))
  moreover have "reading V (held r) p r a = reading C (held r) p r a"
    using vc by (simp add: view_current_def reading_def rel_def ans_def complained_def)
  ultimately show ?thesis by (simp add: reading_def rinbox_def l(1))
qed

lemma did_expected_late:
  assumes h: "honest_late C V p s held" and rv: "rev C p \<noteq> None" and vc: "view_current C V p"
  shows "did V p s held = expected C p"
proof -
  have s: "seed_of C p = s" by (rule lateD(9)[OF h rv])
  have pv: "posts V = posts C" using vc by (simp add: view_current_def)
  have "(\<lambda>r a. reading V (held r) p r a) = rinbox C p"
    by (intro ext) (rule read_is_rinbox_late[OF h rv vc])
  then show ?thesis by (simp add: did_def expected_def s pv)
qed

section \<open>Soundness of the wrong-post rules\<close>

text \<open>What an honest party posts as a relay is never a wrong post, late or not.\<close>

lemma late_not_wrongly:
  assumes h: "honest_late C V p s held"
  shows "\<not> wrongly C (relays C r p) r p q" and "\<not> wrongly C (answers C r p) r p q"
proof -
  note l = lateD[OF h]
  have v1: "valid m" if "m \<in> set (relays C r p)" "roots C r p = SignedRoot" "slot r p q m" for m
    using that l(6) unfolding slot_def by blast
  have v2: "valid m" if "m \<in> set (answers C r p)" "roots C r p = SignedRoot" "slot r p q m" for m
    using that l(7) unfolding slot_def by blast
  show "\<not> wrongly C (relays C r p) r p q"
    using l(5)[of r] v1 by (cases "roots C r p") (auto simp add: wrongly_def)
  show "\<not> wrongly C (answers C r p) r p q"
    using l(5)[of r] v2 by (cases "roots C r p") (auto simp add: wrongly_def)
qed

text \<open>The core: a party whose posts are its program's, and whose replay is what it did, is
  blamed by no rule of the resolver, whatever the other parties post, sign and present.\<close>

lemma replay_agrees_not_blamed:
  assumes h: "honest_late C V p s held" and de: "rev C p \<noteq> None \<Longrightarrow> did V p s held = expected C p"
  shows "\<not> blamed C p"
proof -
  note l = lateD[OF h]
  have same: "mbody m = mbody m'"
    if "valid m" "valid m'" "mfrom m = p" "mfrom m' = p" "mround m = mround m'" "mto m = mto m'" for m m'
    using l(2)[OF that(1,3)] l(2)[OF that(2,4)] that(5,6) by simp
  have n1: "\<not> wrong_reveal C p" using l(8) by (simp add: wrong_reveal_def)
  have n2: "\<not> double_in C p"
    unfolding double_in_def
  proof (intro notI, elim exE conjE)
    fix q m m'
    assume "valid m" "valid m'" "mto m = q" "mto m' = q" "mfrom m = p" "mfrom m' = p" "mround m = mround m'"
      "mbody m \<noteq> mbody m'"
    then show False using same[of m m'] by simp
  qed
  have n3: "\<not> replay_differs C p"
  proof
    assume "replay_differs C p"
    then obtain r q b where rv: "rev C p \<noteq> None" and e: "fst (expected C p) r q = Some b"
      and c: "if direct C r p q then (\<exists>b'. recv C r p q = Some b' \<and> b' \<noteq> b)
              else (case chan C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> chan_wrong C r p q)"
      unfolding replay_differs_def by blast
    note d = de[OF rv]
    have body: "x = b" if v: "valid m" and sl: "slot r p q m" and mb: "mbody m = x" for m x
    proof -
      have f: "mfrom m = p" and "mround m = r" "mto m = q" using sl by (simp_all add: slot_def)
      with l(2)[OF v f] have "fst (did V p s held) r q = Some x" using mb by simp
      then show ?thesis using e d by simp
    qed
    show False
    proof (cases "direct C r p q")
      case True
      with c obtain b' where b': "recv C r p q = Some b'" "b' \<noteq> b" by auto
      from recv_SomeD[OF b'(1)] obtain m where "valid m" "slot r p q m" "mbody m = b'" by blast
      then have "b' = b" by (rule body)
      then show False using b'(2) by simp
    next
      case False
      show False
      proof (cases "chan C r p q")
        case None
        then have "chan_wrong C r p q" using c False by simp
        then show False using late_not_wrongly[OF h] by (auto simp add: chan_wrong_def split: if_split_asm)
      next
        case (Some b')
        then have ne: "b' \<noteq> b" using c False by simp
        from chan_SomeD[OF Some] obtain m where "valid m" "slot r p q m" "mbody m = b'" by blast
        then have "b' = b" by (rule body)
        then show False using ne by simp
      qed
    qed
  qed
  have n4: "\<not> post_differs C p"
  proof
    assume "post_differs C p"
    then obtain k x where rv: "rev C p \<noteq> None" and e: "snd (expected C p) k = Some x"
      and ne: "posts C k p \<noteq> Some x" and po: "posted C k p"
      unfolding post_differs_def by blast
    from po l(4)[of k] obtain y where y: "posts C k p = Some y" by (auto simp add: posted_def)
    from l(3)[OF y] have "snd (expected C p) k = Some y" by (simp add: de[OF rv])
    then show False using e ne y by simp
  qed
  show ?thesis by (simp add: blamed_def n1 n2 n3 n4)
qed

text \<open>A party in time is not blamed.\<close>

theorem honest_never_blamed:
  assumes hv: "honest_view C p"
  shows "\<not> blamed C p"
proof -
  from hv obtain s held where h: "honest_run C p s held" unfolding honest_view_def by blast
  show ?thesis by (rule replay_agrees_not_blamed[OF runD(2)[OF h]]) (rule did_expected[OF h])
qed

text \<open>A late party that read the chain as it is, is not blamed: whatever of its posts is
  missing, and whatever the other parties post, sign and present.\<close>

theorem late_never_blamed:
  assumes h: "honest_late C V p s held" and vc: "view_current C V p"
  shows "\<not> blamed C p"
  by (rule replay_agrees_not_blamed[OF h]) (rule did_expected_late[OF h _ vc])

corollary late_view_never_blamed: "late_view C p \<Longrightarrow> \<not> blamed C p"
  unfolding late_view_def using late_never_blamed by blast

text \<open>From the chain alone no hypothesis is needed: a late party has no wrong coin post and no
  wrong answer.\<close>

theorem late_not_wrong_from_chain:
  assumes h: "honest_late C V p s held"
  shows "\<not> coin_wrong C p" and "\<not> answered_wrongly C r p"
proof -
  note l = lateD[OF h]
  show "\<not> coin_wrong C p"
  proof
    assume "coin_wrong C p"
    then obtain k where k: "coin_fault (posts C) p = Some k" and po: "posted C k p"
      unfolding coin_wrong_def by blast
    from po l(4)[of k] obtain x where x: "posts C k p = Some x" by (auto simp add: posted_def)
    have "\<exists>k' y. posts C k' p = Some y \<and> snd (did V p s held) k' \<noteq> Some y"
      unfolding did_def by (rule coin_sound[OF k x])
    then obtain k' y where y: "posts C k' p = Some y" "snd (did V p s held) k' \<noteq> Some y" by blast
    from l(3)[OF y(1)] y(2) show False by simp
  qed
  show "\<not> answered_wrongly C r p"
    using late_not_wrongly(2)[OF h] unfolding answered_wrongly_def by blast
qed

section \<open>A party in time is not silent either\<close>

theorem honest_never_silent:
  assumes hv: "honest_view C p"
  shows "\<not> omitted C p" and "\<not> silent C p"
proof -
  from hv obtain s held where h: "honest_run C p s held" unfolding honest_view_def by blast
  note rn = runD[OF h]
  note lv = liveD[OF rn(1)]
  note l = lateD[OF rn(2)]
  note de = did_expected[OF h]
  have n1: "\<not> no_reveal C p" using h by (simp add: no_reveal_def honest_run_def)
  have n2: "\<not> not_carried C p"
  proof
    assume "not_carried C p"
    then obtain r q b where e: "fst (expected C p) r q = Some b" and nd: "\<not> direct C r p q"
      and cn: "chan C r p q = None"
      unfolding not_carried_def by blast
    have e': "fst (did C p s held) r q = Some b" using e by (simp add: de)
    show False
    proof (cases "relayed p q")
      case True
      from lv(3)[OF e' True] show False using cn True by (simp add: chan_def)
    next
      case False
      then have "complained C r p q" using nd by (simp add: direct_def)
      from lv(4)[OF this] show False using cn False by (simp add: chan_def)
    qed
  qed
  have n3: "\<not> withheld_copy C p"
  proof
    assume "withheld_copy C p"
    then obtain a r where d: "direct C r a p" and ex: "expects r a p" and rc: "recv C r a p = None"
      unfolding withheld_copy_def by blast
    from l(10)[OF rn(3)] obtain late where la: "inb C p = held r @ late" by blast
    have "pick (held r) r a p \<noteq> None" using lv(2)[OF ex] d by (auto simp add: direct_def)
    then have "pick (held r @ late) r a p \<noteq> None" using pick_append[of "held r" r a p late] by simp
    then show False using rc d by (simp add: recv_def la)
  qed
  have n4: "\<not> post_missing C p"
  proof
    assume "post_missing C p"
    then obtain k x where e: "snd (expected C p) k = Some x" and np: "\<not> posted C k p"
      unfolding post_missing_def by blast
    have "snd (did C p s held) k = Some x" using e by (simp add: de)
    then have "posts C k p = Some x" by (rule lv(5))
    then show False using np by (simp add: posted_def)
  qed
  show "\<not> omitted C p" by (simp add: omitted_def n1 n2 n3 n4)
  then show "\<not> silent C p" by (simp add: silent_def)
qed

text \<open>From the chain alone: a party in time leaves no complaint unanswered and opens its coins.\<close>

theorem honest_answers:
  assumes "honest_live_view C p"
  shows "\<not> unanswered C r p"
  using assms unfolding honest_live_view_def honest_live_def unanswered_def by blast

theorem honest_opens_coins:
  assumes "honest_live_view C p"
  shows "\<not> coin_wrong C p" and "\<not> coin_missing C p"
proof -
  from assms obtain s held where h: "honest_live C p s held" unfolding honest_live_view_def by blast
  note lv = liveD[OF h]
  note l = lateD[OF lv(1)]
  have nf: "coin_fault (posts C) p = None"
  proof (rule ccontr)
    assume "coin_fault (posts C) p \<noteq> None"
    then obtain k where k: "coin_fault (posts C) p = Some k" by auto
    have "snd (did C p s held) k \<noteq> None" unfolding did_def by (rule coin_posts[OF k])
    then obtain x where "snd (did C p s held) k = Some x" by auto
    then have x: "posts C k p = Some x" by (rule lv(5))
    have "\<exists>k' y. posts C k' p = Some y \<and> snd (did C p s held) k' \<noteq> Some y"
      unfolding did_def by (rule coin_sound[OF k x])
    then obtain k' y where y: "posts C k' p = Some y" "snd (did C p s held) k' \<noteq> Some y" by blast
    from l(3)[OF y(1)] y(2) show False by simp
  qed
  show "\<not> coin_wrong C p" by (simp add: coin_wrong_def nf)
  show "\<not> coin_missing C p" by (simp add: coin_missing_def nf)
qed

section \<open>A complaint has an end that is not in time\<close>

text \<open>
  This is where delivery on the point-to-point network is used, and the only place: if the
  message of a for b of round r, valid under the root a posted in that round, is among what b
  holds when it posts its complaints, then a party b that is in time does not complain about a.
\<close>

theorem no_complaint_about_a_delivered_message:
  assumes hb: "honest_live C b s held"
    and arr: "expects r a b \<Longrightarrow> \<not> relayed a b \<Longrightarrow> pick (held r) r a b \<noteq> None"
  shows "\<not> complained C r a b"
proof
  assume c: "complained C r a b"
  then have e: "expects r a b" "\<not> relayed a b" by (simp_all add: complained_def)
  from liveD(2)[OF hb e] c have "pick (held r) r a b = None" by blast
  then show False using arr[OF e] by simp
qed

text \<open>H is the set of honest parties that every round reaches in time. \<open>sd\<close> and \<open>held\<close> give
  their seeds and what they held. Delivery between them is the second hypothesis. A party
  outside H is corrupt or late.\<close>

theorem complaint_has_corrupt_end:
  assumes hon: "\<And>p. p \<in> H \<Longrightarrow> honest_live C p (sd p) (held p)"
    and del: "\<And>a b r. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> expects r a b \<Longrightarrow> \<not> relayed a b \<Longrightarrow> pick (held b r) r a b \<noteq> None"
    and c: "complained C r a b"
  shows "a \<notin> H \<or> b \<notin> H"
proof (rule ccontr)
  assume "\<not> (a \<notin> H \<or> b \<notin> H)"
  then have ab: "a \<in> H" "b \<in> H" by simp_all
  have "\<not> complained C r a b"
    by (rule no_complaint_about_a_delivered_message[OF hon[OF ab(2)]]) (rule del[OF ab])
  then show False using c by simp
qed

corollary pair_has_corrupt:
  assumes hon: "\<And>p. p \<in> H \<Longrightarrow> honest_live C p (sd p) (held p)"
    and del: "\<And>a b r. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> expects r a b \<Longrightarrow> \<not> relayed a b \<Longrightarrow> pick (held b r) r a b \<noteq> None"
    and c: "cpair C a b"
  shows "a \<notin> H \<or> b \<notin> H"
  using c complaint_has_corrupt_end[OF hon del] unfolding cpair_def by blast

text \<open>A party in pairs with more parties than can be outside H is itself outside H (at most t
  parties are outside H).\<close>

corollary many_pairs_corrupt:
  assumes hon: "\<And>p. p \<in> H \<Longrightarrow> honest_live C p (sd p) (held p)"
    and del: "\<And>a b r. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> expects r a b \<Longrightarrow> \<not> relayed a b \<Longrightarrow> pick (held b r) r a b \<noteq> None"
    and "finite (- H)" "card (- H) \<le> t"
    and "\<And>q. q \<in> Q \<Longrightarrow> cpair C p q" "t < card Q"
  shows "p \<notin> H"
proof
  assume p: "p \<in> H"
  have "Q \<subseteq> - H" using pair_has_corrupt[OF hon del assms(5)] p by blast
  then have "card Q \<le> card (- H)" using assms(3) by (intro card_mono) auto
  then show False using assms(4,6) by linarith
qed

section \<open>Everybody who is named is a participant\<close>

text \<open>Only participants have valid messages (\<open>valid_parts\<close>), so every rule names a participant.\<close>

lemma rev_parts: "rev C p \<noteq> None \<Longrightarrow> p \<in> parts"
  by (simp add: rev_def split: if_split_asm)

theorem blamed_is_participant:
  shows "blamed C p \<Longrightarrow> p \<in> parts" "omitted C p \<Longrightarrow> p \<in> parts" "unanswered C r p \<Longrightarrow> p \<in> parts"
    "coin_wrong C p \<Longrightarrow> p \<in> parts" "coin_missing C p \<Longrightarrow> p \<in> parts"
proof -
  show "p \<in> parts" if "blamed C p"
    using that unfolding blamed_def
  proof (elim disjE)
    assume "wrong_reveal C p" then show ?thesis by (simp add: wrong_reveal_def)
  next
    assume "double_in C p" then show ?thesis unfolding double_in_def using valid_parts by blast
  next
    assume "replay_differs C p" then show ?thesis unfolding replay_differs_def using rev_parts by blast
  next
    assume "post_differs C p" then show ?thesis unfolding post_differs_def using rev_parts by blast
  qed
  show "p \<in> parts" if "omitted C p"
    using that unfolding omitted_def
  proof (elim disjE)
    assume "no_reveal C p" then show ?thesis by (simp add: no_reveal_def)
  next
    assume "not_carried C p" then show ?thesis unfolding not_carried_def using rev_parts by blast
  next
    assume "withheld_copy C p" then show ?thesis unfolding withheld_copy_def using rev_parts by blast
  next
    assume "post_missing C p" then show ?thesis unfolding post_missing_def using rev_parts by blast
  qed
  show "p \<in> parts" if "unanswered C r p"
    using that expects_parts unfolding unanswered_def complained_def by blast
  show "p \<in> parts" if "coin_wrong C p" using that by (simp add: coin_wrong_def)
  show "p \<in> parts" if "coin_missing C p" using that by (simp add: coin_missing_def)
qed

section \<open>The rules over finite ranges\<close>

text \<open>
  Every rule of the resolver quantifies over rounds, parties and messages. The same rules with
  each quantifier bounded by a set: by the participants, by a set \<open>R\<close> that holds every round
  with an expected message, by a set \<open>K\<close> that holds every round in which a program posts. With
  these three finite the two sets of the resolver are computable from the chain; the executable
  form exported for the conformance tests is these lemmas (\<open>export/coupling/Conf_Dispute.thy\<close>).
\<close>

lemma inb_parts: "m \<in> set (inb C q) \<Longrightarrow> q \<in> parts"
  by (auto simp add: inb_def rev_def split: option.split_asm if_split_asm)

lemma double_in_bounded:
  "double_in C p \<longleftrightarrow> (\<exists>q \<in> parts. \<exists>m \<in> set (inb C q). \<exists>m' \<in> set (inb C q). valid m \<and> valid m'
     \<and> mto m = q \<and> mto m' = q \<and> mfrom m = p \<and> mfrom m' = p \<and> direct C (mround m) p q
     \<and> mround m = mround m' \<and> mbody m \<noteq> mbody m')"
  unfolding double_in_def using inb_parts by blast

lemma expected_sendD:
  assumes "fst (expected C p) r q = Some b"
  shows "expects r p q" and "q \<in> parts"
proof -
  show "expects r p q" using assms sends_expected unfolding expected_def by blast
  then show "q \<in> parts" using expects_parts by blast
qed

lemma ex_Some_case: "(\<exists>x. f = Some x \<and> P x) \<longleftrightarrow> (case f of None \<Rightarrow> False | Some x \<Rightarrow> P x)"
  by (cases f) auto

lemma replay_differs_bounded:
  assumes R: "\<And>r a b. expects r a b \<Longrightarrow> r \<in> R"
  shows "replay_differs C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>r \<in> R. \<exists>q \<in> parts.
     case fst (expected C p) r q of None \<Rightarrow> False
     | Some b \<Rightarrow> (if direct C r p q then (case recv C r p q of None \<Rightarrow> False | Some b' \<Rightarrow> b' \<noteq> b)
          else (case chan C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> chan_wrong C r p q)))"
proof -
  have h: "r \<in> R \<and> q \<in> parts" if "fst (expected C p) r q = Some b" for r q b
    using expected_sendD[OF that] R by blast
  have "replay_differs C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>r \<in> R. \<exists>q \<in> parts. \<exists>b. fst (expected C p) r q = Some b \<and>
     (if direct C r p q then (\<exists>b'. recv C r p q = Some b' \<and> b' \<noteq> b)
      else (case chan C r p q of Some b' \<Rightarrow> b' \<noteq> b | None \<Rightarrow> chan_wrong C r p q)))"
    unfolding replay_differs_def using h by blast
  then show ?thesis by (simp only: ex_Some_case)
qed

lemma post_differs_bounded:
  assumes K: "\<And>p s I P k. snd (prog p s I P) k \<noteq> None \<Longrightarrow> k \<in> K"
  shows "post_differs C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>k \<in> K.
     case snd (expected C p) k of None \<Rightarrow> False | Some x \<Rightarrow> posts C k p \<noteq> Some x \<and> posted C k p)"
proof -
  have h: "k \<in> K" if "snd (expected C p) k = Some x" for k x
    using that K[of p "seed_of C p" "rinbox C p" "posts C" k] by (simp add: expected_def)
  have "post_differs C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>k \<in> K. \<exists>x. snd (expected C p) k = Some x
     \<and> (posts C k p \<noteq> Some x \<and> posted C k p))"
    unfolding post_differs_def using h by blast
  then show ?thesis by (simp only: ex_Some_case)
qed

lemma not_carried_bounded:
  assumes R: "\<And>r a b. expects r a b \<Longrightarrow> r \<in> R"
  shows "not_carried C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>r \<in> R. \<exists>q \<in> parts.
     fst (expected C p) r q \<noteq> None \<and> \<not> direct C r p q \<and> chan C r p q = None \<and> \<not> chan_wrong C r p q)"
proof -
  have h: "r \<in> R \<and> q \<in> parts" if "fst (expected C p) r q = Some b" for r q b
    using expected_sendD[OF that] R by blast
  show ?thesis unfolding not_carried_def not_None_eq using h by blast
qed

lemma withheld_copy_bounded:
  assumes R: "\<And>r a b. expects r a b \<Longrightarrow> r \<in> R"
  shows "withheld_copy C q \<longleftrightarrow> rev C q \<noteq> None \<and> (\<exists>a \<in> parts. \<exists>r \<in> R.
     rev C a \<noteq> None \<and> fst (expected C a) r q \<noteq> None \<and> direct C r a q \<and> recv C r a q = None \<and> expects r a q)"
proof -
  have h: "r \<in> R \<and> a \<in> parts" if "expects r a q" for r a
    using that R expects_parts by blast
  show ?thesis unfolding withheld_copy_def not_None_eq using h by blast
qed

lemma post_missing_bounded:
  assumes K: "\<And>p s I P k. snd (prog p s I P) k \<noteq> None \<Longrightarrow> k \<in> K"
  shows "post_missing C p \<longleftrightarrow> rev C p \<noteq> None \<and> (\<exists>k \<in> K. snd (expected C p) k \<noteq> None \<and> \<not> posted C k p)"
proof -
  have h: "k \<in> K" if "snd (expected C p) k = Some x" for k x
    using that K[of p "seed_of C p" "rinbox C p" "posts C" k] by (simp add: expected_def)
  show ?thesis unfolding post_missing_def not_None_eq using h by blast
qed

end

section \<open>Finality: a late party's posts are its program's on the chain as it is\<close>

text \<open>
  The rule of the honest party that makes \<open>view_current\<close> a property of the party and not of
  whoever drives it: a party produces its output of a round only when every round that this
  output reads is final in the chain it is handed.

  In the code since 13cf42d: a chain says which of its rounds are final (\<open>Chain::finalize\<close>,
  \<open>Chain::is_final\<close>) and admits no post of a final round (\<open>Chain::push\<close>), so what
  \<open>Chain::get\<close>, \<open>Chain::relay\<close>, \<open>Chain::answer\<close> and \<open>Plan::complained\<close> give for a final round is
  the same on every later chain. \<open>Party::step\<close> returns nothing and changes no state unless
  \<open>Plan::final_before(chain, round)\<close>: every round before it in \<open>Plan::sequence\<close> (the schedule,
  with the complaint round and the answer round after each point-to-point round) is final.
  \<open>Party::complaints\<close> closes a round and names senders only when that round and all before it
  are final, \<open>Party::answers\<close> answers only when the complaint round is final, and
  \<open>Party::step_stored\<close> closes every point-to-point round before the one it steps, so a round is
  read only after it is closed, whatever order a driver calls the party in. The resolver judges
  only a chain whose dispute round is final.

  Rounds are ranked by their place in the schedule: \<open>rkr r\<close> for a point-to-point round (its
  complaint and answer rounds belong to it), \<open>rkk k\<close> for a public round. \<open>causal_posts\<close> and
  \<open>causal_msgs\<close> say that a program's output of a round is a function of what earlier rounds put
  into its inbox and on the chain: \<open>Party::step\<close> for a round calls \<open>inbox\<close> and \<open>Chain::get\<close> for
  earlier rounds only.

  \<open>agree_below n V C p\<close>: the chain V that p was handed has, for every round of rank below n,
  what the chain C has in the end: the public posts, the relays, the answers, and p's own
  complaint. That is finality of those rounds in V (a final round's posts do not change) seen
  from C.

  \<open>honest_final C Vs p s held\<close>: an honest party, late or not, under the rule. It is
  \<open>honest_late\<close> with the one view replaced by a view per rank, \<open>Vs n\<close> the chain p was handed
  when it produced its output of rank n, and the clause that in \<open>Vs n\<close> the rounds below n are
  final. \<open>final_reads_the_chain\<close>: such a party is \<open>honest_late\<close> on the chain as it is, so the
  hypothesis \<open>view_current\<close> holds of it by its own rule.
\<close>

locale dispute_final = dispute_rules valid relayed expects parts prog coin_fault
  for valid :: "('r, 'p::linorder, 'b, 'sig) msg \<Rightarrow> bool" and relayed and expects and parts
    and prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)"
    and coin_fault +
  fixes rkr :: "'r \<Rightarrow> nat" and rkk :: "'k \<Rightarrow> nat"
  assumes causal_posts: "\<lbrakk> \<And>k'. rkk k' < rkk k \<Longrightarrow> P k' = P' k'; \<And>r a. rkr r < rkk k \<Longrightarrow> I r a = I' r a \<rbrakk>
      \<Longrightarrow> snd (prog p s I P) k = snd (prog p s I' P') k"
    and causal_msgs: "\<lbrakk> \<And>k'. rkk k' < rkr r \<Longrightarrow> P k' = P' k'; \<And>r' a. rkr r' < rkr r \<Longrightarrow> I r' a = I' r' a \<rbrakk>
      \<Longrightarrow> fst (prog p s I P) r = fst (prog p s I' P') r"
begin

definition agree_below :: "nat \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain
    \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "agree_below n V C p \<longleftrightarrow> (\<forall>k. rkk k < n \<longrightarrow> posts V k = posts C k)
     \<and> (\<forall>r. rkr r < n \<longrightarrow> relays V r = relays C r \<and> answers V r = answers C r \<and> complaints V r p = complaints C r p)"

definition honest_final :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> (nat \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain)
    \<Rightarrow> 'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> ('r, 'p, 'b, 'sig) msg list) \<Rightarrow> bool" where
  "honest_final C Vs p s held \<longleftrightarrow>
     p \<in> parts
   \<and> (\<forall>n. agree_below n (Vs n) C p)
   \<and> (\<forall>m. valid m \<and> mfrom m = p \<longrightarrow> fst (did (Vs (rkr (mround m))) p s held) (mround m) (mto m) = Some (mbody m))
   \<and> (\<forall>k x. posts C k p = Some x \<longrightarrow> snd (did (Vs (rkk k)) p s held) k = Some x)
   \<and> (\<forall>k. \<not> malformed C k p)
   \<and> (\<forall>r. roots C r p \<noteq> OtherPost)
   \<and> (\<forall>r m. (m \<in> set (relays C r p) \<or> m \<in> set (answers C r p)) \<and> roots C r p = SignedRoot \<and> mround m = r \<and> mfrom m = p
        \<longrightarrow> valid m)
   \<and> \<not> junk_reveal C p
   \<and> (rev C p \<noteq> None \<longrightarrow> seed_of C p = s
        \<and> (\<forall>r. \<exists>late. inb C p = held r @ late \<and> (\<forall>m \<in> set late. mround m \<noteq> r)))"

lemma agree_reading:
  assumes "agree_below n V C p" and "rkr r < n"
  shows "reading V ms p r a = reading C ms p r a"
  using assms by (simp add: agree_below_def reading_def rel_def ans_def complained_def)

text \<open>What the party produced at a rank on the chain it was handed is what its program
  produces at that rank on the chain as it is.\<close>

lemma final_did:
  assumes ag: "agree_below n V C p"
  shows "rkk k = n \<Longrightarrow> snd (did V p s held) k = snd (did C p s held) k"
    and "rkr r = n \<Longrightarrow> fst (did V p s held) r = fst (did C p s held) r"
proof -
  have P: "posts V k' = posts C k'" if "rkk k' < n" for k' using ag that by (simp add: agree_below_def)
  have I: "reading V (held r') p r' a = reading C (held r') p r' a" if "rkr r' < n" for r' a
    by (rule agree_reading[OF ag that])
  show "snd (did V p s held) k = snd (did C p s held) k" if "rkk k = n"
    unfolding did_def by (rule causal_posts) (use that P I in auto)
  show "fst (did V p s held) r = fst (did C p s held) r" if "rkr r = n"
    unfolding did_def by (rule causal_msgs) (use that P I in auto)
qed

theorem final_reads_the_chain:
  assumes h: "honest_final C Vs p s held"
  shows "honest_late C C p s held"
proof -
  have ag: "agree_below n (Vs n) C p" for n using h by (simp add: honest_final_def)
  have m: "fst (did C p s held) (mround m) (mto m) = Some (mbody m)" if "valid m" "mfrom m = p" for m
  proof -
    have "fst (did (Vs (rkr (mround m))) p s held) (mround m) (mto m) = Some (mbody m)"
      using h that unfolding honest_final_def by blast
    then show ?thesis using final_did(2)[OF ag[of "rkr (mround m)"], where r = "mround m" and s = s and held = held] by simp
  qed
  have k: "snd (did C p s held) k = Some x" if "posts C k p = Some x" for k x
  proof -
    have "snd (did (Vs (rkk k)) p s held) k = Some x" using h that unfolding honest_final_def by blast
    then show ?thesis using final_did(1)[OF ag[of "rkk k"], where k = k and s = s and held = held] by simp
  qed
  show ?thesis unfolding honest_late_def using h m k unfolding honest_final_def by blast
qed

text \<open>No honest party is blamed, the late ones included, with no hypothesis about what it saw.\<close>

theorem final_never_blamed:
  assumes "honest_final C Vs p s held"
  shows "\<not> blamed C p"
  by (rule late_never_blamed[OF final_reads_the_chain[OF assms] view_current_refl])

theorem final_not_wrong_from_chain:
  assumes "honest_final C Vs p s held"
  shows "\<not> coin_wrong C p" and "\<not> answered_wrongly C r p"
  using late_not_wrong_from_chain[OF final_reads_the_chain[OF assms]] by blast+

definition final_view :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p \<Rightarrow> bool" where
  "final_view C p \<longleftrightarrow> (\<exists>Vs s held. honest_final C Vs p s held)"

lemma final_view_late: "final_view C p \<Longrightarrow> late_view C p"
  unfolding final_view_def late_view_def using final_reads_the_chain view_current_refl by blast

text \<open>A party in time is one that was handed the chain as it is at every rank.\<close>

lemma honest_late_final: "honest_late C C p s held \<Longrightarrow> honest_final C (\<lambda>_. C) p s held"
  unfolding honest_late_def honest_final_def agree_below_def by blast

end

section \<open>Completeness: a failed check names someone\<close>

text \<open>
  \<open>check_fails\<close> is the public check on the posts (it includes the complaint flags of the check
  round). The assumption on the protocol, \<open>complete\<close>: whenever every participant's messages and
  posts are those of its program on some seed and on an inbox that contains the messages the
  other programs sent it, the check passes. This is correctness of the underlying protocol for
  every choice of seeds. It is a hypothesis here: the programs are parameters of this theory.
\<close>

locale dispute = dispute_rules valid relayed expects parts prog coin_fault
  for valid :: "('r, 'p::linorder, 'b, 'sig) msg \<Rightarrow> bool" and relayed and expects and parts
    and prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)"
    and coin_fault +
  fixes check_fails :: "('k \<Rightarrow> 'p \<Rightarrow> 'post option) \<Rightarrow> bool"
  assumes complete: "\<lbrakk> \<And>p r q b. p \<in> parts \<Longrightarrow> fst (prog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b;
                       \<And>p k x. p \<in> parts \<Longrightarrow> snd (prog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x \<rbrakk>
      \<Longrightarrow> \<not> check_fails P"
begin

text \<open>If the check fails, the resolver puts somebody into \<open>blamed\<close> or into \<open>silent\<close>. There is
  no other outcome: a message that its recipient neither complained about nor presents makes
  the recipient silent.\<close>

theorem failed_check_names_someone:
  assumes "check_fails (posts C)"
  shows "\<exists>p. blamed C p \<or> silent C p"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have nb: "\<And>p. \<not> blamed C p" and no: "\<And>p. \<not> omitted C p" by (auto simp add: silent_def)
  have rv: "rev C p \<noteq> None" if "p \<in> parts" for p
  proof (cases "junk_reveal C p")
    case True
    then show ?thesis using nb[of p] that by (simp add: blamed_def wrong_reveal_def rev_def)
  next
    case False
    then show ?thesis using no[of p] that by (simp add: omitted_def no_reveal_def rev_def)
  qed
  have msgs: "rinbox C q r p = Some b" if p: "p \<in> parts" and e: "fst (expected C p) r q = Some b" for p r q b
  proof (cases "direct C r p q")
    case True
    have "recv C r p q = Some b"
    proof (cases "recv C r p q")
      case None
      have ex: "expects r p q" using e sends_expected unfolding expected_def by blast
      then have "rev C q \<noteq> None" using expects_parts rv by blast
      then have "withheld_copy C q" unfolding withheld_copy_def using rv[OF p] e True None ex by blast
      then show ?thesis using no[of q] by (simp add: omitted_def)
    next
      case (Some b')
      have "b' = b"
      proof (rule ccontr)
        assume "b' \<noteq> b"
        with rv[OF p] e True Some have "replay_differs C p" by (rule replay_differs_direct)
        then show False using nb[of p] by (simp add: blamed_def)
      qed
      then show ?thesis using Some by simp
    qed
    then show ?thesis using True by (simp add: rinbox_def reading_def recv_def direct_def)
  next
    case False
    have "chan C r p q = Some b"
    proof (cases "chan C r p q")
      case None
      show ?thesis
      proof (cases "chan_wrong C r p q")
        case True
        have "replay_differs C p" by (rule replay_differs_chain[OF rv[OF p] e False]) (simp add: None True)
        then show ?thesis using nb[of p] by (simp add: blamed_def)
      next
        case nw: False
        then have "not_carried C p" unfolding not_carried_def using rv[OF p] e False None by blast
        then show ?thesis using no[of p] by (simp add: omitted_def)
      qed
    next
      case (Some b')
      have "b' = b"
      proof (rule ccontr)
        assume ne: "b' \<noteq> b"
        have "replay_differs C p" by (rule replay_differs_chain[OF rv[OF p] e False]) (simp add: Some ne)
        then show False using nb[of p] by (simp add: blamed_def)
      qed
      then show ?thesis using Some by simp
    qed
    then show ?thesis using False by (auto simp add: rinbox_def reading_def chan_def direct_def)
  qed
  have psts: "posts C k p = Some x" if p: "p \<in> parts" and e: "snd (expected C p) k = Some x" for p k x
  proof (rule ccontr)
    assume ne: "posts C k p \<noteq> Some x"
    show False
    proof (cases "posted C k p")
      case True
      then have "post_differs C p" unfolding post_differs_def using rv[OF p] e ne by blast
      then show False using nb[of p] by (simp add: blamed_def)
    next
      case False
      then have "post_missing C p" unfolding post_missing_def using rv[OF p] e by blast
      then show False using no[of p] by (simp add: omitted_def)
    qed
  qed
  have "\<not> check_fails (posts C)"
    by (rule complete[of "seed_of C" "rinbox C" "posts C"])
       (use msgs psts in \<open>auto simp add: expected_def\<close>)
  then show False using assms by simp
qed

end

section \<open>Instances\<close>

text \<open>
  Two parties (True, False), one message round, three public rounds. A party sends its seed (a
  bit) to the other. It posts its seed as its coin commitment and again as its reveal (the coin
  is drawn if the two posts are there and equal), and in the check round the exclusive or of
  its seed and the bit it read (False if it read nothing). The check fails unless both check
  posts are present and equal. The valid messages are the two that exist: one signed by each
  party, both with body True.
\<close>

datatype tk = KCommit | KReveal | KCheck

definition toy_prog :: "bool \<Rightarrow> bool \<Rightarrow> (unit \<Rightarrow> bool \<Rightarrow> bool option) \<Rightarrow> (tk \<Rightarrow> bool \<Rightarrow> bool option)
    \<Rightarrow> (unit \<Rightarrow> bool \<Rightarrow> bool option) \<times> (tk \<Rightarrow> bool option)" where
  "toy_prog p sd I P = ((\<lambda>r q. if q \<noteq> p then Some sd else None),
       (\<lambda>k. Some (if k = KCheck then sd \<noteq> (case I () (\<not> p) of Some b \<Rightarrow> b | None \<Rightarrow> False) else sd)))"

definition toy_coin :: "(tk \<Rightarrow> bool \<Rightarrow> bool option) \<Rightarrow> bool \<Rightarrow> tk option" where
  "toy_coin P p = (case P KCommit p of None \<Rightarrow> Some KCommit
     | Some c \<Rightarrow> if P KReveal p = Some c then None else Some KReveal)"

definition toy_check :: "(tk \<Rightarrow> bool \<Rightarrow> bool option) \<Rightarrow> bool" where
  "toy_check P \<longleftrightarrow> P KCheck True = None \<or> P KCheck True \<noteq> P KCheck False"

definition m_T :: "(unit, bool, bool, unit) msg" where
  "m_T = \<lparr>mround = (), mfrom = True, mto = False, mbody = True, msig = ()\<rparr>"

definition m_F :: "(unit, bool, bool, unit) msg" where
  "m_F = \<lparr>mround = (), mfrom = False, mto = True, mbody = True, msig = ()\<rparr>"

definition toy_valid :: "(unit, bool, bool, unit) msg \<Rightarrow> bool" where
  "toy_valid m \<longleftrightarrow> m = m_T \<or> m = m_F"

definition toy_expects :: "unit \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "toy_expects r a b \<longleftrightarrow> a \<noteq> b"

interpretation toy: dispute toy_valid "\<lambda>_ _. False" toy_expects UNIV toy_prog toy_coin toy_check
proof
  fix p :: bool and s :: bool and I I' :: "unit \<Rightarrow> bool \<Rightarrow> bool option" and P :: "tk \<Rightarrow> bool \<Rightarrow> bool option"
  assume "\<And>r a. toy_expects r a p \<Longrightarrow> I r a = I' r a"
  then have "I () (\<not> p) = I' () (\<not> p)" by (simp add: toy_expects_def)
  then show "toy_prog p s I P = toy_prog p s I' P" by (simp add: toy_prog_def cong: if_cong)
next
  fix P P' :: "tk \<Rightarrow> bool \<Rightarrow> bool option" and p :: bool and k :: tk and x :: bool and s :: bool
    and I :: "unit \<Rightarrow> bool \<Rightarrow> bool option"
  assume f: "toy_coin P p = Some k" and x: "P k p = Some x"
  show "\<exists>k' y. P k' p = Some y \<and> snd (toy_prog p s I P') k' \<noteq> Some y"
  proof (cases "P KCommit p")
    case None
    then show ?thesis using f x by (simp add: toy_coin_def)
  next
    case (Some c)
    then have k: "k = KReveal" and ne: "x \<noteq> c" using f x by (auto simp add: toy_coin_def split: if_split_asm)
    show ?thesis
    proof (cases "c = s")
      case True
      then have "P KReveal p = Some x \<and> snd (toy_prog p s I P') KReveal \<noteq> Some x"
        using x k ne by (simp add: toy_prog_def)
      then show ?thesis by blast
    next
      case False
      then have "P KCommit p = Some c \<and> snd (toy_prog p s I P') KCommit \<noteq> Some c"
        using Some by (simp add: toy_prog_def)
      then show ?thesis by blast
    qed
  qed
next
  fix \<sigma> :: "bool \<Rightarrow> bool" and I :: "bool \<Rightarrow> unit \<Rightarrow> bool \<Rightarrow> bool option" and P :: "tk \<Rightarrow> bool \<Rightarrow> bool option"
  assume m: "\<And>p r q b. p \<in> UNIV \<Longrightarrow> fst (toy_prog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b"
    and p: "\<And>p k x. p \<in> UNIV \<Longrightarrow> snd (toy_prog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x"
  have i: "I q () (\<not> q) = Some (\<sigma> (\<not> q))" for q
    using m[of "\<not> q" "()" q "\<sigma> (\<not> q)"] by (simp add: toy_prog_def)
  have "P KCheck q = Some (\<sigma> q \<noteq> \<sigma> (\<not> q))" for q
    using p[of q KCheck "\<sigma> q \<noteq> \<sigma> (\<not> q)"] i[of q] by (simp add: toy_prog_def)
  from this[of True] this[of False] show "\<not> toy_check P" by (auto simp add: toy_check_def)
qed (auto simp add: toy_prog_def toy_expects_def split: if_split_asm)

text \<open>The chain with nothing on it but signed roots; the instances update it.\<close>

definition toy_base :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "toy_base = \<lparr>posts = (\<lambda>k p. None), malformed = (\<lambda>k p. False), roots = (\<lambda>r p. SignedRoot),
       relays = (\<lambda>r p. []), clists = (\<lambda>r p. None), answers = (\<lambda>r p. []), reveals = (\<lambda>p. None),
       junk_reveal = (\<lambda>p. False)\<rparr>"

lemma toy_pick [simp]:
  "toy.pick [] r a b = None"
  "toy.pick [m_F] r a b = (if \<not> a \<and> b then Some True else None)"
  "toy.pick [m_T] r a b = (if a \<and> \<not> b then Some True else None)"
  by (auto simp add: toy.pick_def toy_valid_def slot_def m_T_def m_F_def)

lemma toy_complained: "toy.complained C r a b \<longleftrightarrow> a \<noteq> b
     \<and> a \<in> (case clists C r b of None \<Rightarrow> {} | Some l \<Rightarrow> if sorted_wrt (<) l then set l else {})"
  by (auto simp add: toy.complained_def toy_expects_def complaints_def)

lemma toy_direct: "toy.direct C r a b \<longleftrightarrow> \<not> toy.complained C r a b"
  by (simp add: toy.direct_def)

lemma toy_reading: "toy.reading C ms p r a = (if toy.complained C r a p then toy.ans C r a p else toy.pick ms r a p)"
  by (simp add: toy.reading_def)

lemma toy_did:
  "fst (toy.did C p sd held) r q = (if q \<noteq> p then Some sd else None)"
  "snd (toy.did C p sd held) k = Some (if k = KCheck
      then sd \<noteq> (case toy.reading C (held ()) p () (\<not> p) of Some b \<Rightarrow> b | None \<Rightarrow> False) else sd)"
  by (simp_all add: toy.did_def toy_prog_def)

lemma toy_expected:
  "fst (toy.expected C p) r q = (if q \<noteq> p then Some (toy.seed_of C p) else None)"
  "snd (toy.expected C p) k = Some (if k = KCheck
      then toy.seed_of C p \<noteq> (case toy.rinbox C p () (\<not> p) of Some b \<Rightarrow> b | None \<Rightarrow> False) else toy.seed_of C p)"
  by (simp_all add: toy.expected_def toy_prog_def)

lemma toy_valid_from: "toy_valid m \<Longrightarrow> mto m = (\<not> mfrom m) \<and> mbody m = True"
  by (auto simp add: toy_valid_def m_T_def m_F_def)

lemma toy_lateI:
  assumes sd: "sd = True"
    and po: "\<And>k x. posts C k p = Some x \<Longrightarrow> snd (toy.did V p sd held) k = Some x"
    and nm: "\<And>k. \<not> malformed C k p" and ro: "roots C () p \<noteq> OtherPost"
    and rl: "\<And>m. m \<in> set (relays C () p) \<or> m \<in> set (answers C () p) \<Longrightarrow> toy_valid m"
    and nj: "\<not> junk_reveal C p"
    and rv: "reveals C p \<noteq> None \<Longrightarrow> toy.seed_of C p = sd \<and> toy.inb C p = held ()"
  shows "toy.honest_late C V p sd held"
  unfolding toy.honest_late_def
proof (intro conjI allI impI)
  show "p \<in> UNIV" by simp
next
  fix m :: "(unit, bool, bool, unit) msg"
  assume a: "toy_valid m \<and> mfrom m = p"
  then show "fst (toy.did V p sd held) (mround m) (mto m) = Some (mbody m)"
    using toy_valid_from[of m] sd by (auto simp add: toy_did)
next
  fix k x
  assume "posts C k p = Some x"
  then show "snd (toy.did V p sd held) k = Some x" by (rule po)
next
  fix k
  show "\<not> malformed C k p" by (rule nm)
next
  fix r :: unit
  show "roots C r p \<noteq> OtherPost" using ro by simp
next
  fix r :: unit and m :: "(unit, bool, bool, unit) msg"
  assume "(m \<in> set (relays C r p) \<or> m \<in> set (answers C r p)) \<and> roots C r p = SignedRoot \<and> mround m = r \<and> mfrom m = p"
  then show "toy_valid m" using rl[of m] by simp
next
  show "\<not> junk_reveal C p" by (rule nj)
next
  assume "toy.rev C p \<noteq> None"
  then show "toy.seed_of C p = sd" using rv by (simp add: toy.rev_def)
next
  fix r :: unit
  assume "toy.rev C p \<noteq> None"
  then have "toy.inb C p = held r @ []" using rv by (simp add: toy.rev_def)
  then show "\<exists>late. toy.inb C p = held r @ late \<and> (\<forall>m \<in> set late. mround m \<noteq> r)" by (intro exI[of _ "[]"]) simp
qed

lemma toy_liveI:
  assumes late: "toy.honest_late C C p sd held"
    and co: "toy.complained C () (\<not> p) p \<longleftrightarrow> toy.pick (held ()) () (\<not> p) p = None"
    and an: "toy.complained C () p (\<not> p) \<Longrightarrow> toy.ans C () p (\<not> p) \<noteq> None"
    and po: "\<And>k. posts C k p = snd (toy.did C p sd held) k"
  shows "toy.honest_live C p sd held"
  unfolding toy.honest_live_def
proof (intro conjI allI impI)
  show "toy.honest_late C C p sd held" by (rule late)
next
  fix r :: unit and a :: bool
  assume "toy_expects r a p \<and> \<not> False"
  then have "a = (\<not> p)" by (auto simp add: toy_expects_def)
  then show "toy.complained C r a p \<longleftrightarrow> toy.pick (held r) r a p = None" using co by simp
next
  fix r :: unit and q :: bool and b :: bool
  assume "fst (toy.did C p sd held) r q = Some b \<and> False"
  then show "toy.rel C r p q = Some b" by simp
next
  fix r :: unit and q :: bool
  assume c: "toy.complained C r p q"
  then have "q = (\<not> p)" by (auto simp add: toy_complained)
  then show "toy.ans C r p q \<noteq> None" using an c by simp
next
  fix k x
  assume "snd (toy.did C p sd held) k = Some x"
  then show "posts C k p = Some x" by (simp add: po)
qed

subsection \<open>A failed check: the corrupt party is blamed by its replay\<close>

text \<open>The corrupt party False signs the message True although the seed it reveals is False.
  The party True is in time. The check fails; False is blamed; True is in neither set.\<close>

definition toy_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "toy_chain = toy_base\<lparr>posts := (\<lambda>k p. Some (if k = KCheck then \<not> p else p)),
       reveals := (\<lambda>p. if p then Some (True, [m_F]) else Some (False, [m_T]))\<rparr>"

lemma toy_run:
  "toy.honest_view toy_chain True"
  "toy_check (posts toy_chain)"
  "toy.blamed toy_chain False"
  "\<not> toy.blamed toy_chain True"
  "\<not> toy.silent toy_chain True"
proof -
  have nc: "\<not> toy.complained toy_chain r a b" for r a b
    by (simp add: toy_complained toy_chain_def toy_base_def)
  have rd: "toy.reading toy_chain [m_F] True () False = Some True" by (simp add: toy_reading nc)
  have dd: "snd (toy.did toy_chain True True (\<lambda>_. [m_F])) k = Some (k \<noteq> KCheck)" for k
    by (simp add: toy_did rd)
  have late: "toy.honest_late toy_chain toy_chain True True (\<lambda>_. [m_F])"
  proof (rule toy_lateI)
    fix k x
    assume "posts toy_chain k True = Some x"
    then show "snd (toy.did toy_chain True True (\<lambda>_. [m_F])) k = Some x"
      using dd[of k] by (auto simp add: toy_chain_def toy_base_def)
  next
    assume "reveals toy_chain True \<noteq> None"
    show "toy.seed_of toy_chain True = True \<and> toy.inb toy_chain True = [m_F]"
      by (simp add: toy.seed_of_def toy.inb_def toy.rev_def toy_chain_def toy_base_def)
  qed (simp_all add: toy_chain_def toy_base_def)
  have pp: "posts toy_chain k True = Some (k \<noteq> KCheck)" for k by (auto simp add: toy_chain_def toy_base_def)
  have live: "toy.honest_live toy_chain True True (\<lambda>_. [m_F])"
  proof (rule toy_liveI[OF late])
    show "toy.complained toy_chain () (\<not> True) True \<longleftrightarrow> toy.pick [m_F] () (\<not> True) True = None" by (simp add: nc)
    show "toy.ans toy_chain () True (\<not> True) \<noteq> None" if "toy.complained toy_chain () True (\<not> True)"
      using that by (simp add: nc)
    show "posts toy_chain k True = snd (toy.did toy_chain True True (\<lambda>_. [m_F])) k" for k by (simp add: pp dd)
  qed
  have run: "toy.honest_run toy_chain True True (\<lambda>_. [m_F])"
    using live by (simp add: toy.honest_run_def toy_chain_def toy_base_def)
  show h: "toy.honest_view toy_chain True" unfolding toy.honest_view_def using run by blast
  show "toy_check (posts toy_chain)" by (simp add: toy_check_def toy_chain_def toy_base_def)
  have "toy.replay_differs toy_chain False"
  proof (rule toy.replay_differs_direct)
    show "toy.rev toy_chain False \<noteq> None" by (simp add: toy.rev_def toy_chain_def toy_base_def)
    show "fst (toy.expected toy_chain False) () True = Some False"
      by (simp add: toy_expected toy.seed_of_def toy.rev_def toy_chain_def toy_base_def)
    show "toy.direct toy_chain () False True" by (simp add: toy_direct nc)
    show "toy.recv toy_chain () False True = Some True"
      by (simp add: toy.recv_def toy_direct toy_complained toy.inb_def toy.rev_def toy_chain_def toy_base_def)
    show "True \<noteq> False" by simp
  qed
  then show "toy.blamed toy_chain False" by (simp add: toy.blamed_def)
  show "\<not> toy.blamed toy_chain True" using h by (rule toy.honest_never_blamed)
  show "\<not> toy.silent toy_chain True" using h by (rule toy.honest_never_silent(2))
qed

subsection \<open>A late party in a failed check: silent, not blamed\<close>

text \<open>Both parties are honest, with seed True, and every message arrives. The check post of the
  party False does not reach the chain in the check round. The check fails. False's replay
  has a check post and the chain has none: False is silent, and it is not blamed. True is in
  neither set.\<close>

definition late_run_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "late_run_chain = toy_base\<lparr>posts := (\<lambda>k p. if k = KCheck then (if p then Some False else None) else Some True),
       reveals := (\<lambda>p. if p then Some (True, [m_F]) else Some (True, [m_T]))\<rparr>"

lemma late_run:
  "toy.honest_view late_run_chain True"
  "toy.honest_late late_run_chain late_run_chain False True (\<lambda>_. [m_T])"
  "toy.view_current late_run_chain late_run_chain False"
  "toy_check (posts late_run_chain)"
  "\<not> toy.blamed late_run_chain False"
  "toy.silent late_run_chain False"
  "\<not> toy.blamed late_run_chain True"
  "\<not> toy.silent late_run_chain True"
proof -
  have nc: "\<not> toy.complained late_run_chain r a b" for r a b
    by (simp add: toy_complained late_run_chain_def toy_base_def)
  have rdT: "toy.reading late_run_chain [m_F] True () False = Some True" by (simp add: toy_reading nc)
  have rdF: "toy.reading late_run_chain [m_T] False () True = Some True" by (simp add: toy_reading nc)
  have ddT: "snd (toy.did late_run_chain True True (\<lambda>_. [m_F])) k = Some (k \<noteq> KCheck)" for k
    by (simp add: toy_did rdT)
  have ddF: "snd (toy.did late_run_chain False True (\<lambda>_. [m_T])) k = Some (k \<noteq> KCheck)" for k
    by (simp add: toy_did rdF)
  have lateT: "toy.honest_late late_run_chain late_run_chain True True (\<lambda>_. [m_F])"
  proof (rule toy_lateI)
    fix k x
    assume "posts late_run_chain k True = Some x"
    then show "snd (toy.did late_run_chain True True (\<lambda>_. [m_F])) k = Some x"
      using ddT[of k] by (auto simp add: late_run_chain_def toy_base_def split: if_split_asm)
  next
    assume "reveals late_run_chain True \<noteq> None"
    show "toy.seed_of late_run_chain True = True \<and> toy.inb late_run_chain True = [m_F]"
      by (simp add: toy.seed_of_def toy.inb_def toy.rev_def late_run_chain_def toy_base_def)
  qed (simp_all add: late_run_chain_def toy_base_def)
  have pp: "posts late_run_chain k True = Some (k \<noteq> KCheck)" for k by (auto simp add: late_run_chain_def toy_base_def)
  have live: "toy.honest_live late_run_chain True True (\<lambda>_. [m_F])"
  proof (rule toy_liveI[OF lateT])
    show "toy.complained late_run_chain () (\<not> True) True \<longleftrightarrow> toy.pick [m_F] () (\<not> True) True = None" by (simp add: nc)
    show "toy.ans late_run_chain () True (\<not> True) \<noteq> None" if "toy.complained late_run_chain () True (\<not> True)"
      using that by (simp add: nc)
    show "posts late_run_chain k True = snd (toy.did late_run_chain True True (\<lambda>_. [m_F])) k" for k by (simp add: pp ddT)
  qed
  have run: "toy.honest_run late_run_chain True True (\<lambda>_. [m_F])"
    using live by (simp add: toy.honest_run_def late_run_chain_def toy_base_def)
  show h: "toy.honest_view late_run_chain True" unfolding toy.honest_view_def using run by blast
  show lateF: "toy.honest_late late_run_chain late_run_chain False True (\<lambda>_. [m_T])"
  proof (rule toy_lateI)
    fix k x
    assume "posts late_run_chain k False = Some x"
    then show "snd (toy.did late_run_chain False True (\<lambda>_. [m_T])) k = Some x"
      using ddF[of k] by (auto simp add: late_run_chain_def toy_base_def split: if_split_asm)
  next
    assume "reveals late_run_chain False \<noteq> None"
    show "toy.seed_of late_run_chain False = True \<and> toy.inb late_run_chain False = [m_T]"
      by (simp add: toy.seed_of_def toy.inb_def toy.rev_def late_run_chain_def toy_base_def)
  qed (simp_all add: late_run_chain_def toy_base_def)
  show vc: "toy.view_current late_run_chain late_run_chain False" by (simp add: toy.view_current_def)
  show "toy_check (posts late_run_chain)" by (simp add: toy_check_def late_run_chain_def toy_base_def)
  show nb: "\<not> toy.blamed late_run_chain False" by (rule toy.late_never_blamed[OF lateF vc])
  have "toy.post_missing late_run_chain False"
    unfolding toy.post_missing_def
    by (rule conjI, simp add: toy.rev_def late_run_chain_def toy_base_def, rule exI[of _ KCheck], rule exI[of _ False])
       (simp add: toy_expected toy.seed_of_def toy.rinbox_def toy_reading toy_complained toy.inb_def toy.rev_def posted_def
          late_run_chain_def toy_base_def)
  then show "toy.silent late_run_chain False" using nb by (simp add: toy.silent_def toy.omitted_def)
  show "\<not> toy.blamed late_run_chain True" using h by (rule toy.honest_never_blamed)
  show "\<not> toy.silent late_run_chain True" using h by (rule toy.honest_never_silent(2))
qed

subsection \<open>An unanswered complaint: silent from the chain, or blamed for a wrong answer\<close>

text \<open>The message of the party False does not reach True, and False posts nothing in the answer
  round and no check post. True holds nothing after the round, complains, reads no answer, and
  posts its seed xor False. False is unanswered and has posted nothing wrong: it is silent. A
  late honest party looks exactly like that (the fourth statement: False satisfies
  \<open>honest_late\<close> with seed True).\<close>

definition silent_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "silent_chain = toy_base\<lparr>posts := (\<lambda>k p. if k = KCheck \<and> \<not> p then None else Some True),
       clists := (\<lambda>r q. if q then Some [False] else None)\<rparr>"

lemma silent_run:
  "toy.honest_live_view silent_chain True"
  "toy.unanswered silent_chain () False"
  "\<not> toy.answered_wrongly silent_chain () False"
  "toy.honest_late silent_chain silent_chain False True (\<lambda>_. [m_T])"
  "\<not> toy.unanswered silent_chain () True"
  "toy.cpair silent_chain False True"
proof -
  have c: "toy.complained silent_chain r a b \<longleftrightarrow> (\<not> a \<and> b)" for r a b
    by (auto simp add: toy_complained silent_chain_def toy_base_def)
  have a: "toy.ans silent_chain r a b = None" for r a b
    by (simp add: toy.ans_def silent_chain_def toy_base_def)
  have rdT: "toy.reading silent_chain [] True () False = None" by (simp add: toy_reading c a)
  have rdF: "toy.reading silent_chain [m_T] False () True = Some True" by (simp add: toy_reading c)
  have ddT: "snd (toy.did silent_chain True True (\<lambda>_. [])) k = Some True" for k
    by (simp add: toy_did rdT)
  have ddF: "snd (toy.did silent_chain False True (\<lambda>_. [m_T])) k = Some (k \<noteq> KCheck)" for k
    by (simp add: toy_did rdF)
  have lateT: "toy.honest_late silent_chain silent_chain True True (\<lambda>_. [])"
  proof (rule toy_lateI)
    fix k x
    assume "posts silent_chain k True = Some x"
    then show "snd (toy.did silent_chain True True (\<lambda>_. [])) k = Some x"
      using ddT[of k] by (auto simp add: silent_chain_def toy_base_def)
  qed (simp_all add: silent_chain_def toy_base_def)
  have pp: "posts silent_chain k True = Some True" for k by (simp add: silent_chain_def toy_base_def)
  have live: "toy.honest_live silent_chain True True (\<lambda>_. [])"
  proof (rule toy_liveI[OF lateT])
    show "toy.complained silent_chain () (\<not> True) True \<longleftrightarrow> toy.pick [] () (\<not> True) True = None" by (simp add: c)
    show "toy.ans silent_chain () True (\<not> True) \<noteq> None" if "toy.complained silent_chain () True (\<not> True)"
      using that by (simp add: c)
    show "posts silent_chain k True = snd (toy.did silent_chain True True (\<lambda>_. [])) k" for k by (simp add: pp ddT)
  qed
  show v: "toy.honest_live_view silent_chain True" unfolding toy.honest_live_view_def using live by blast
  show "toy.unanswered silent_chain () False" unfolding toy.unanswered_def by (rule exI[of _ True]) (simp add: c a)
  show "\<not> toy.answered_wrongly silent_chain () False"
    by (simp add: toy.answered_wrongly_def toy.wrongly_def silent_chain_def toy_base_def)
  show "toy.honest_late silent_chain silent_chain False True (\<lambda>_. [m_T])"
  proof (rule toy_lateI)
    fix k x
    assume "posts silent_chain k False = Some x"
    then show "snd (toy.did silent_chain False True (\<lambda>_. [m_T])) k = Some x"
      using ddF[of k] by (auto simp add: silent_chain_def toy_base_def split: if_split_asm)
  qed (simp_all add: silent_chain_def toy_base_def)
  show "\<not> toy.unanswered silent_chain () True" using v by (rule toy.honest_answers)
  show "toy.cpair silent_chain False True" unfolding toy.cpair_def by (simp add: c)
qed

text \<open>The same session, but False posts in the answer round a message for the slot that does
  not open under its root. That is a wrong post: False is blamed, and it is no honest party,
  late or not.\<close>

definition junk_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "junk_chain = silent_chain\<lparr>answers := (\<lambda>r p. if p then [] else [m_F\<lparr>mbody := False\<rparr>])\<rparr>"

lemma junk_answer_run:
  "toy.unanswered junk_chain () False"
  "toy.answered_wrongly junk_chain () False"
  "\<not> toy.late_live_view junk_chain False"
proof -
  have c: "toy.complained junk_chain r a b \<longleftrightarrow> (\<not> a \<and> b)" for r a b
    by (auto simp add: toy_complained junk_chain_def silent_chain_def toy_base_def)
  have nv: "\<not> toy_valid (m_F\<lparr>mbody := False\<rparr>)" by (simp add: toy_valid_def m_T_def m_F_def)
  have a: "toy.ans junk_chain () False True = None"
    by (simp add: toy.ans_def toy.pick_def nv junk_chain_def silent_chain_def toy_base_def)
  show "toy.unanswered junk_chain () False" unfolding toy.unanswered_def by (rule exI[of _ True]) (simp add: c a)
  have rt: "roots junk_chain () False = SignedRoot" by (simp add: junk_chain_def silent_chain_def toy_base_def)
  have an: "answers junk_chain () False = [m_F\<lparr>mbody := False\<rparr>]" by (simp add: junk_chain_def)
  have sl: "slot () False True (m_F\<lparr>mbody := False\<rparr>)" by (simp add: slot_def m_F_def)
  show w: "toy.answered_wrongly junk_chain () False"
    unfolding toy.answered_wrongly_def
    by (rule exI[of _ True]) (simp add: c a toy.wrongly_def rt an sl nv)
  show "\<not> toy.late_live_view junk_chain False"
    unfolding toy.late_live_view_def using w toy.late_not_wrong_from_chain(2) by blast
qed

subsection \<open>A coin that is not drawn: wrong, or missing\<close>

text \<open>First chain: the reveal of False does not open its commitment. That is a wrong post, and
  False is no honest party. Second chain: the commitment of False is not on the chain. That is
  a missing post, and a late honest party with seed True looks exactly like that.\<close>

definition coin_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "coin_chain = toy_base\<lparr>posts := (\<lambda>k p. if k = KCheck then None else if k = KReveal \<and> \<not> p then Some False else Some True)\<rparr>"

definition coin_late_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "coin_late_chain = toy_base\<lparr>posts := (\<lambda>k p. if k = KCheck \<or> (k = KCommit \<and> \<not> p) then None else Some True)\<rparr>"

lemma coin_run:
  "toy.coin_wrong coin_chain False" "\<not> toy.coin_missing coin_chain False"
  "\<not> toy.coin_wrong coin_chain True" "\<not> toy.coin_missing coin_chain True"
  "\<not> toy.late_live_view coin_chain False"
proof -
  have cF: "toy_coin (posts coin_chain) False = Some KReveal" by (simp add: toy_coin_def coin_chain_def toy_base_def)
  have cT: "toy_coin (posts coin_chain) True = None" by (simp add: toy_coin_def coin_chain_def toy_base_def)
  have po: "posted coin_chain KReveal False" by (simp add: posted_def coin_chain_def toy_base_def)
  show w: "toy.coin_wrong coin_chain False" by (simp add: toy.coin_wrong_def cF po)
  show "\<not> toy.coin_missing coin_chain False" by (simp add: toy.coin_missing_def cF po)
  show "\<not> toy.coin_wrong coin_chain True" by (simp add: toy.coin_wrong_def cT)
  show "\<not> toy.coin_missing coin_chain True" by (simp add: toy.coin_missing_def cT)
  show "\<not> toy.late_live_view coin_chain False"
    unfolding toy.late_live_view_def using w toy.late_not_wrong_from_chain(1) by blast
qed

lemma coin_late_run:
  "toy.honest_late coin_late_chain coin_late_chain False True (\<lambda>_. [m_T])"
  "toy.coin_missing coin_late_chain False" "\<not> toy.coin_wrong coin_late_chain False"
proof -
  show "toy.honest_late coin_late_chain coin_late_chain False True (\<lambda>_. [m_T])"
  proof (rule toy_lateI)
    fix k x
    assume "posts coin_late_chain k False = Some x"
    then show "snd (toy.did coin_late_chain False True (\<lambda>_. [m_T])) k = Some x"
      by (auto simp add: toy_did coin_late_chain_def toy_base_def split: if_split_asm)
  qed (simp_all add: coin_late_chain_def toy_base_def)
  have cF: "toy_coin (posts coin_late_chain) False = Some KCommit" by (simp add: toy_coin_def coin_late_chain_def toy_base_def)
  have po: "\<not> posted coin_late_chain KCommit False" by (simp add: posted_def coin_late_chain_def toy_base_def)
  show "toy.coin_missing coin_late_chain False" by (simp add: toy.coin_missing_def cF po)
  show "\<not> toy.coin_wrong coin_late_chain False" by (simp add: toy.coin_wrong_def cF po)
qed

subsection \<open>A complaint that misses its round: the late party is silent, not blamed\<close>

text \<open>
  The party False withholds its message. The honest party True holds nothing when it closes
  the round; its complaint does not reach the chain in the complaint round, so by the reading
  rule it reads nothing and posts its seed xor False. Then the withheld message arrives:
  \<open>Party::receive\<close> drops it, the round is closed. The check fails and True presents the inbox
  it read. The resolver finds an expected message with no complaint and no copy: its recipient
  True is silent. True is not blamed. Nobody else is named: False posted what its replay gives,
  and a message that was not complained about is not asked from its sender.

  Up to 9838691 \<open>Party::receive\<close> stored the late message. True then presented it, the resolver
  replayed True on it, and True's check post differed from the replay: an honest late party in
  \<open>blamed\<close> (this theory had the trace as \<open>late_complaint_blames_honest\<close>). b621674 closed it.
\<close>

definition late_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "late_chain = toy_base\<lparr>posts := (\<lambda>k p. if k = KCheck then Some p else Some True),
       reveals := (\<lambda>p. if p then Some (True, []) else Some (True, [m_T]))\<rparr>"

lemma late_complaint_run:
  \<comment> \<open>party True is an honest late party that held nothing when it closed the round and saw the chain as it is:\<close>
  "toy.honest_late late_chain late_chain True True (\<lambda>_. [])"
  "toy.view_current late_chain late_chain True"
  \<comment> \<open>its complaint is not on the chain, and the check fails:\<close>
  "\<not> toy.complained late_chain () False True"
  "toy_check (posts late_chain)"
  \<comment> \<open>it is silent and not blamed, and the other party is in neither set:\<close>
  "toy.withheld_copy late_chain True" "toy.silent late_chain True" "\<not> toy.blamed late_chain True"
  "\<not> toy.blamed late_chain False" "\<not> toy.silent late_chain False"
proof -
  have nc: "\<not> toy.complained late_chain r a b" for r a b
    by (simp add: toy_complained late_chain_def toy_base_def)
  have dr: "toy.direct late_chain r a b" for r a b by (simp add: toy_direct nc)
  have rd: "toy.reading late_chain [] True () False = None" by (simp add: toy_reading nc)
  have dd: "snd (toy.did late_chain True True (\<lambda>_. [])) k = Some True" for k
    by (simp add: toy_did rd)
  have rvT: "toy.rev late_chain True = Some (True, [])" and rvF: "toy.rev late_chain False = Some (True, [m_T])"
    by (simp_all add: toy.rev_def late_chain_def toy_base_def)
  have sd: "toy.seed_of late_chain p = True" for p by (cases p) (simp_all add: toy.seed_of_def rvT rvF)
  have ib: "toy.inb late_chain True = []" "toy.inb late_chain False = [m_T]" by (simp_all add: toy.inb_def rvT rvF)
  show late: "toy.honest_late late_chain late_chain True True (\<lambda>_. [])"
  proof (rule toy_lateI)
    fix k x
    assume "posts late_chain k True = Some x"
    then show "snd (toy.did late_chain True True (\<lambda>_. [])) k = Some x"
      using dd[of k] by (auto simp add: late_chain_def toy_base_def split: if_split_asm)
  next
    assume "reveals late_chain True \<noteq> None"
    show "toy.seed_of late_chain True = True \<and> toy.inb late_chain True = []" by (simp add: sd ib)
  qed (simp_all add: late_chain_def toy_base_def)
  show vc: "toy.view_current late_chain late_chain True" by (rule toy.view_current_refl)
  show "\<not> toy.complained late_chain () False True" by (rule nc)
  show "toy_check (posts late_chain)" by (simp add: toy_check_def late_chain_def toy_base_def)
  have rcT: "toy.recv late_chain () False True = None" by (simp add: toy.recv_def dr ib)
  have rcF: "toy.recv late_chain () True False = Some True" by (simp add: toy.recv_def dr ib)
  have e1: "fst (toy.expected late_chain p) r q = (if q \<noteq> p then Some True else None)" for p r q
    by (simp add: toy_expected sd)
  have w: "toy.rev late_chain False \<noteq> None \<and> fst (toy.expected late_chain False) () True = Some True
      \<and> toy.direct late_chain () False True \<and> toy.recv late_chain () False True = None
      \<and> toy.rev late_chain True \<noteq> None \<and> toy_expects () False True"
    by (simp add: rvF rvT e1 dr rcT toy_expects_def)
  show wc: "toy.withheld_copy late_chain True" unfolding toy.withheld_copy_def using w by blast
  show nb: "\<not> toy.blamed late_chain True" by (rule toy.late_never_blamed[OF late vc])
  show "toy.silent late_chain True" using wc nb by (simp add: toy.silent_def toy.omitted_def)
  have riF: "toy.rinbox late_chain False () True = Some True" by (simp add: toy.rinbox_def toy_reading nc ib)
  have e2: "snd (toy.expected late_chain False) k = Some (k \<noteq> KCheck)" for k
    by (simp add: toy_expected sd riF)
  have pF: "posts late_chain k False = Some (k \<noteq> KCheck)" for k by (simp add: late_chain_def toy_base_def)
  have vF: "mbody m = mbody m'" if "toy_valid m" "toy_valid m'" for m m'
    using toy_valid_from[OF that(1)] toy_valid_from[OF that(2)] by simp
  have b1: "\<not> toy.wrong_reveal late_chain False" by (simp add: toy.wrong_reveal_def late_chain_def toy_base_def)
  have b2: "\<not> toy.double_in late_chain False" unfolding toy.double_in_def using vF by blast
  have b3: "\<not> toy.replay_differs late_chain False"
  proof
    assume "toy.replay_differs late_chain False"
    then obtain r q b where e: "fst (toy.expected late_chain False) r q = Some b"
      and c: "\<exists>b'. toy.recv late_chain r False q = Some b' \<and> b' \<noteq> b"
      unfolding toy.replay_differs_def by (auto simp add: dr)
    from e have "q = True" by (simp add: e1 split: if_split_asm)
    then show False using c rcT by simp
  qed
  have b4: "\<not> toy.post_differs late_chain False" unfolding toy.post_differs_def by (simp add: e2 pF)
  show "\<not> toy.blamed late_chain False" by (simp add: toy.blamed_def b1 b2 b3 b4)
  have o1: "\<not> toy.no_reveal late_chain False" by (simp add: toy.no_reveal_def late_chain_def toy_base_def)
  have o2: "\<not> toy.not_carried late_chain False" by (simp add: toy.not_carried_def dr)
  have o3: "\<not> toy.withheld_copy late_chain False"
  proof
    assume "toy.withheld_copy late_chain False"
    then obtain a r b where e: "fst (toy.expected late_chain a) r False = Some b" and n: "toy.recv late_chain r a False = None"
      unfolding toy.withheld_copy_def by blast
    from e have "a = True" by (simp add: e1 split: if_split_asm)
    then show False using n rcF by simp
  qed
  have o4: "\<not> toy.post_missing late_chain False" by (simp add: toy.post_missing_def posted_def pF)
  show "\<not> toy.silent late_chain False" by (simp add: toy.silent_def toy.omitted_def o1 o2 o3 o4)
qed

subsection \<open>Why a late party must have read the chain as it is\<close>

text \<open>
  \<open>late_never_blamed\<close> has one hypothesis beyond \<open>honest_late\<close>, \<open>view_current\<close>, and it cannot be
  dropped. The party False sends True nothing in the round. True complains, in time, and False
  posts the message in the answer round. True is stepped on a chain that does not have the
  answer round yet: it reads nothing and posts its seed xor False, and that post reaches the
  chain in the check round. It stored nothing after closing the round. The resolver reads the
  answer, replays True on it, and True's check post differs from the replay: True is blamed.
  A \<open>Party\<close> that is stepped only on a chain in which the rounds it reads are final is not
  exposed to this. Up to cc352b8 that was a rule for the driver of \<open>Party\<close>,
  which \<open>run_session\<close> kept. Since 13cf42d it is the party's own (\<open>Party::step\<close> does nothing
  on such a chain), and the party of this trace is one that breaks it
  (\<open>stale_view_is_not_final\<close> below).
\<close>

definition stale_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "stale_chain = toy_base\<lparr>posts := (\<lambda>k p. if k = KCheck then Some p else Some True),
       clists := (\<lambda>r q. if q then Some [False] else None),
       answers := (\<lambda>r p. if p then [] else [m_F]),
       reveals := (\<lambda>p. if p then Some (True, []) else Some (True, [m_T]))\<rparr>"

definition stale_view :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "stale_view = stale_chain\<lparr>answers := (\<lambda>r p. [])\<rparr>"

theorem stale_view_blames_honest:
  "toy.honest_late stale_chain stale_view True True (\<lambda>_. [])"
  "\<not> toy.view_current stale_chain stale_view True"
  "toy.post_differs stale_chain True" "toy.blamed stale_chain True"
proof -
  have cv: "toy.complained stale_view r a b \<longleftrightarrow> (\<not> a \<and> b)" for r a b
    by (auto simp add: toy_complained stale_view_def stale_chain_def toy_base_def)
  have rd: "toy.reading stale_view [] True () False = None"
    by (simp add: toy_reading cv toy.ans_def stale_view_def stale_chain_def toy_base_def)
  have dd: "snd (toy.did stale_view True True (\<lambda>_. [])) k = Some True" for k
    by (simp add: toy_did rd)
  show "toy.honest_late stale_chain stale_view True True (\<lambda>_. [])"
  proof (rule toy_lateI)
    fix k x
    assume "posts stale_chain k True = Some x"
    then show "snd (toy.did stale_view True True (\<lambda>_. [])) k = Some x"
      using dd[of k] by (auto simp add: stale_chain_def toy_base_def split: if_split_asm)
  next
    assume "reveals stale_chain True \<noteq> None"
    show "toy.seed_of stale_chain True = True \<and> toy.inb stale_chain True = []"
      by (simp add: toy.seed_of_def toy.inb_def toy.rev_def stale_chain_def toy_base_def)
  qed (simp_all add: stale_chain_def toy_base_def)
  show "\<not> toy.view_current stale_chain stale_view True"
  proof
    assume "toy.view_current stale_chain stale_view True"
    then have "answers stale_view = answers stale_chain" by (simp add: toy.view_current_def)
    then have "answers stale_view () False = answers stale_chain () False" by simp
    then show False by (simp add: stale_view_def stale_chain_def toy_base_def)
  qed
  have r: "toy.rinbox stale_chain True () False = Some True"
    by (simp add: toy.rinbox_def toy_reading toy_complained toy.ans_def stale_chain_def toy_base_def)
  have sd: "toy.seed_of stale_chain True = True" by (simp add: toy.seed_of_def toy.rev_def stale_chain_def toy_base_def)
  have ex: "snd (toy.expected stale_chain True) KCheck = Some False" by (simp add: toy_expected r sd)
  have p1: "posts stale_chain KCheck True \<noteq> Some False" by (simp add: stale_chain_def toy_base_def)
  have p2: "posted stale_chain KCheck True" by (simp add: posted_def stale_chain_def toy_base_def)
  have p3: "toy.rev stale_chain True \<noteq> None" by (simp add: toy.rev_def stale_chain_def toy_base_def)
  show d: "toy.post_differs stale_chain True"
    unfolding toy.post_differs_def using ex p1 p2 p3 by blast
  show "toy.blamed stale_chain True" using d by (simp add: toy.blamed_def)
qed

subsection \<open>The same party under the finality rule\<close>

text \<open>
  The ranks of the instance: the message round is 0, the commitment 0, the reveal 1, the check 2
  (it reads the message round). The programs are causal. The stale view of the trace above is
  not a view a party under the rule acts on: the check has rank 2, the answer round belongs to
  the message round of rank 0, and \<open>stale_view\<close> does not have the answers of the chain. So no
  family of views that hands the party \<open>stale_view\<close> for its check satisfies \<open>honest_final\<close>, and
  for every family that does, the party is not blamed (\<open>final_never_blamed\<close>).
\<close>

definition toy_rkk :: "tk \<Rightarrow> nat" where
  "toy_rkk k = (case k of KCommit \<Rightarrow> 0 | KReveal \<Rightarrow> 1 | KCheck \<Rightarrow> 2)"

interpretation toyf: dispute_final toy_valid "\<lambda>_ _. False" toy_expects UNIV toy_prog toy_coin "\<lambda>_ :: unit. 0" toy_rkk
proof
  fix k :: tk and P P' :: "tk \<Rightarrow> bool \<Rightarrow> bool option" and I I' :: "unit \<Rightarrow> bool \<Rightarrow> bool option" and p s :: bool
  assume "\<And>k'. toy_rkk k' < toy_rkk k \<Longrightarrow> P k' = P' k'" and i: "\<And>(r :: unit) a. 0 < toy_rkk k \<Longrightarrow> I r a = I' r a"
  show "snd (toy_prog p s I P) k = snd (toy_prog p s I' P') k"
  proof (cases "k = KCheck")
    case True
    then have "I () (\<not> p) = I' () (\<not> p)" using i by (simp add: toy_rkk_def)
    then show ?thesis by (simp add: toy_prog_def)
  next
    case False
    then show ?thesis by (simp add: toy_prog_def)
  qed
next
  fix r :: unit and P P' :: "tk \<Rightarrow> bool \<Rightarrow> bool option" and I I' :: "unit \<Rightarrow> bool \<Rightarrow> bool option" and p s :: bool
  show "fst (toy_prog p s I P) r = fst (toy_prog p s I' P') r" by (simp add: toy_prog_def)
qed

lemma stale_view_is_not_final:
  "\<not> toyf.agree_below 2 stale_view stale_chain True"
  "Vs 2 = stale_view \<Longrightarrow> \<not> toyf.honest_final stale_chain Vs True s held"
proof -
  have ne: "answers stale_view () \<noteq> answers stale_chain ()"
  proof
    assume "answers stale_view () = answers stale_chain ()"
    then have "answers stale_view () False = answers stale_chain () False" by simp
    then show False by (simp add: stale_view_def stale_chain_def toy_base_def)
  qed
  have z: "(0 :: nat) < 2" by simp
  show a: "\<not> toyf.agree_below 2 stale_view stale_chain True"
  proof
    assume "toyf.agree_below 2 stale_view stale_chain True"
    then have "answers stale_view () = answers stale_chain ()" using z unfolding toyf.agree_below_def by blast
    then show False using ne by simp
  qed
  show "\<not> toyf.honest_final stale_chain Vs True s held" if "Vs 2 = stale_view"
    using a that unfolding toyf.honest_final_def by metis
qed

text \<open>The late party of \<open>late_run\<close> under the rule: its check post is missing, it is silent, and
  it is not blamed, with no hypothesis about what it saw.\<close>

lemma late_run_final:
  "toyf.honest_final late_run_chain (\<lambda>_. late_run_chain) False True (\<lambda>_. [m_T])"
  "\<not> toy.blamed late_run_chain False"
proof -
  show f: "toyf.honest_final late_run_chain (\<lambda>_. late_run_chain) False True (\<lambda>_. [m_T])"
    by (rule toyf.honest_late_final) (rule late_run(2))
  show "\<not> toy.blamed late_run_chain False" by (rule toyf.final_never_blamed[OF f])
qed

subsection \<open>A complaint list that is not strictly increasing is no complaint\<close>

text \<open>The chain of \<open>silent_run\<close>, but the complaint post of the party True lists the sender twice.
  Since cc352b8 that post is not well formed: it names nobody, nothing is unanswered, and the
  two parties are not a pair.\<close>

definition dup_chain :: "(unit, bool, bool, unit, tk, bool, bool) chain" where
  "dup_chain = silent_chain\<lparr>clists := (\<lambda>r q. if q then Some [False, False] else None)\<rparr>"

lemma malformed_complaint_run:
  "\<not> toy.complained dup_chain () False True"
  "\<not> toy.unanswered dup_chain () False"
  "\<not> toy.cpair dup_chain False True"
proof -
  have c: "\<not> toy.complained dup_chain r a b" for r a b
    by (simp add: toy_complained dup_chain_def silent_chain_def toy_base_def)
  show "\<not> toy.complained dup_chain () False True" by (rule c)
  show "\<not> toy.unanswered dup_chain () False" by (simp add: toy.unanswered_def c)
  show "\<not> toy.cpair dup_chain False True" by (simp add: toy.cpair_def c)
qed

end
