theory Conf_Dispute
  imports
    "Consensus_Coupling.Dispute"
    "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  The two sets of the dispute resolver, \<open>blamed\<close> and \<open>silent\<close> of
  @{theory Consensus_Coupling.Dispute}, for the test driver, against \<open>resolve_dispute\<close> of
  pqtr-mpc (protocol.rs).

  The locale \<open>dispute_rules\<close> is instantiated with finite tables. Rounds and parties are natural
  numbers, a message body and a post are lists of integers (compared for equality only), the
  signature component of a message is an integer that tells apart two messages of one slot
  with one body. The tables:
  \<^item> \<open>ps\<close>: the participants.
  \<^item> \<open>ex\<close>: the expected messages (round, sender, recipient), \<open>Plan::expects\<close>.
  \<^item> \<open>rl\<close>: the relayed pairs, \<open>Plan::relayed\<close>.
  \<^item> \<open>vs\<close>: the readable messages (\<open>readable\<close> on the final chain), among all messages that occur.
  \<^item> \<open>tb\<close>: per party with a reveal, what its replay sends and posts. The model's replay is
    \<open>prog p (seed_of C p) (rinbox C p) (posts C)\<close>; here \<open>prog\<close> is the table, whatever its
    arguments, so the driver must have computed the table by running the code's program on the
    seed the party revealed, on the public posts, and on the inbox that the entry point
    \<open>conf_rinbox\<close> returns for the party (the model's \<open>rinbox\<close>). A send that the table lists
    for a slot that is not expected is dropped (the locale assumption \<open>sends_expected\<close>); the
    code would make the two parties a pair there, which the model proves never happens
    (\<open>no_pair_from_a_replay\<close>).
  The coin component of the locale is not used by the two sets and is instantiated with "no
  fault"; \<open>coin_wrong\<close> and \<open>coin_missing\<close> are not exported here.

  Every entry point is the model constant of the interpretation applied to converted arguments.
  The rules quantify over all rounds, parties and messages; their code equations are the
  bounded forms proved in the model theory (\<open>double_in_bounded\<close>, \<open>replay_differs_bounded\<close>,
  \<open>post_differs_bounded\<close>, \<open>not_carried_bounded\<close>, \<open>withheld_copy_bounded\<close>, \<open>post_missing_bounded\<close>),
  with the rounds of \<open>ex\<close> and the posting rounds of \<open>tb\<close> as the finite ranges.
\<close>

type_synonym cmsg = "(nat, nat, integer list, integer) msg"
type_synonym cchain = "(nat, nat, integer list, integer, nat, integer list, integer) chain"
type_synonym ctab = "(nat \<times> ((nat \<times> nat) \<times> integer list) list \<times> (nat \<times> integer list) list) list"

definition c_valid :: "nat list \<Rightarrow> cmsg list \<Rightarrow> cmsg \<Rightarrow> bool" where
  "c_valid ps vs m \<longleftrightarrow> m \<in> set vs \<and> mfrom m \<in> set ps"

definition c_relayed :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "c_relayed rl a b \<longleftrightarrow> (a, b) \<in> set rl \<or> (b, a) \<in> set rl"

definition c_expects :: "nat list \<Rightarrow> (nat \<times> nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "c_expects ps ex r a b \<longleftrightarrow> (r, a, b) \<in> set ex \<and> a \<in> set ps \<and> b \<in> set ps"

definition c_prog :: "nat list \<Rightarrow> (nat \<times> nat \<times> nat) list \<Rightarrow> ctab \<Rightarrow> nat \<Rightarrow> integer
    \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> integer list option) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> integer list option)
    \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> integer list option) \<times> (nat \<Rightarrow> integer list option)" where
  "c_prog ps ex tb p s I P = (case map_of tb p of None \<Rightarrow> (\<lambda>r q. None, \<lambda>k. None)
     | Some t \<Rightarrow> (\<lambda>r q. if c_expects ps ex r p q then map_of (fst t) (r, q) else None, map_of (snd t)))"

definition c_nofault :: "(nat \<Rightarrow> nat \<Rightarrow> integer list option) \<Rightarrow> nat \<Rightarrow> nat option" where
  "c_nofault P p = None"

definition c_rounds :: "(nat \<times> nat \<times> nat) list \<Rightarrow> nat set" where
  "c_rounds ex = set (map fst ex)"

definition c_posting :: "ctab \<Rightarrow> nat set" where
  "c_posting tb = set (concat (map (\<lambda>e. map fst (snd (snd e))) tb))"

global_interpretation cd: dispute_rules "c_valid ps vs" "c_relayed rl" "c_expects ps ex" "set ps" "c_prog ps ex tb" c_nofault
  for ps vs rl ex tb
  defines cd_rev = cd.rev and cd_seed_of = cd.seed_of and cd_inb = cd.inb and cd_complained = cd.complained
    and cd_direct = cd.direct and cd_pick = cd.pick and cd_rel = cd.rel and cd_ans = cd.ans
    and cd_wrongly = cd.wrongly and cd_chan = cd.chan and cd_chan_wrong = cd.chan_wrong
    and cd_reading = cd.reading and cd_recv = cd.recv and cd_rinbox = cd.rinbox and cd_expected = cd.expected
    and cd_wrong_reveal = cd.wrong_reveal and cd_double_in = cd.double_in and cd_replay_differs = cd.replay_differs
    and cd_post_differs = cd.post_differs and cd_blamed = cd.blamed and cd_no_reveal = cd.no_reveal
    and cd_not_carried = cd.not_carried and cd_withheld_copy = cd.withheld_copy and cd_post_missing = cd.post_missing
    and cd_omitted = cd.omitted and cd_silent = cd.silent
proof
  fix m :: cmsg assume "c_valid ps vs m" then show "mfrom m \<in> set ps" by (simp add: c_valid_def)
next
  fix p s I P r q b assume "fst (c_prog ps ex tb p s I P) r q = Some b"
  then show "c_expects ps ex r p q" by (auto simp add: c_prog_def split: option.split_asm if_split_asm)
next
  fix p s P and I I' :: "nat \<Rightarrow> nat \<Rightarrow> integer list option"
  show "c_prog ps ex tb p s I P = c_prog ps ex tb p s I' P" by (simp add: c_prog_def)
next
  fix r a q assume "c_expects ps ex r a q" then show "a \<in> set ps \<and> q \<in> set ps" by (simp add: c_expects_def)
qed (simp_all add: c_nofault_def)

lemma cd_rounds: "c_expects ps ex r a b \<Longrightarrow> r \<in> c_rounds ex"
  by (force simp add: c_expects_def c_rounds_def)

lemma cd_posting: "snd (c_prog ps ex tb p s I P) k \<noteq> None \<Longrightarrow> k \<in> c_posting tb"
proof -
  assume a: "snd (c_prog ps ex tb p s I P) k \<noteq> None"
  then obtain t where t: "map_of tb p = Some t" and k: "map_of (snd t) k \<noteq> None"
    by (auto simp add: c_prog_def split: option.split_asm)
  from k have "k \<in> fst ` set (snd t)" by (simp add: map_of_eq_None_iff)
  then have 1: "k \<in> fst ` set (snd (snd (p, t)))" by simp
  have 2: "(p, t) \<in> set tb" by (rule map_of_SomeD[OF t])
  have "\<exists>x\<in>set tb. k \<in> fst ` set (snd (snd x))" by (rule bexI[where x = "(p, t)"]) (rule 1, rule 2)
  then show ?thesis by (simp add: c_posting_def)
qed

text \<open>The bounded forms at the tables, with their range hypotheses discharged. The right-hand
  sides are those of the model theory's lemmas; they are not restated here.\<close>

schematic_goal cd_replay_differs_code: "cd_replay_differs ps vs rl ex tb C p = ?rhs"
  by (rule cd.replay_differs_bounded) (erule cd_rounds)

schematic_goal cd_post_differs_code: "cd_post_differs ps vs rl ex tb C p = ?rhs"
  by (rule cd.post_differs_bounded) (erule cd_posting)

schematic_goal cd_not_carried_code: "cd_not_carried ps vs rl ex tb C p = ?rhs"
  by (rule cd.not_carried_bounded) (erule cd_rounds)

schematic_goal cd_withheld_copy_code: "cd_withheld_copy ps vs rl ex tb C p = ?rhs"
  by (rule cd.withheld_copy_bounded) (erule cd_rounds)

schematic_goal cd_post_missing_code: "cd_post_missing ps vs rl ex tb C p = ?rhs"
  by (rule cd.post_missing_bounded) (erule cd_posting)

lemmas cd_code [code] = cd.double_in_bounded cd_replay_differs_code cd_post_differs_code
  cd_not_carried_code cd_withheld_copy_code cd_post_missing_code

section \<open>Arguments from integers\<close>

type_synonym imsg = "integer \<times> integer \<times> integer \<times> integer list \<times> integer"

definition c_msg :: "imsg \<Rightarrow> cmsg" where
  "c_msg t = (case t of (r, a, b, body, sg) \<Rightarrow>
     \<lparr>mround = nat_of_integer r, mfrom = nat_of_integer a, mto = nat_of_integer b, mbody = body, msig = sg\<rparr>)"

definition c_key :: "integer \<times> integer \<Rightarrow> nat \<times> nat" where
  "c_key t = (nat_of_integer (fst t), nat_of_integer (snd t))"

text \<open>The chain: public posts by (round, party); the (round, party) whose post is not well formed;
  root posts by (point-to-point round, party), 1 for a signed root and anything else for another
  post; relays, complaint lists and answers by (point-to-point round, party); dispute reveals
  by party; the parties whose dispute post is not a reveal.\<close>

definition c_chain :: "((integer \<times> integer) \<times> integer list) list \<Rightarrow> (integer \<times> integer) list
    \<Rightarrow> ((integer \<times> integer) \<times> integer) list \<Rightarrow> ((integer \<times> integer) \<times> imsg list) list
    \<Rightarrow> ((integer \<times> integer) \<times> integer list) list \<Rightarrow> ((integer \<times> integer) \<times> imsg list) list
    \<Rightarrow> (integer \<times> integer \<times> imsg list) list \<Rightarrow> integer list \<Rightarrow> cchain" where
  "c_chain po ml ro rel cl an rv jk =
     \<lparr>posts = (\<lambda>k p. map_of (map (\<lambda>e. (c_key (fst e), snd e)) po) (k, p)),
      malformed = (\<lambda>k p. (k, p) \<in> set (map c_key ml)),
      roots = (\<lambda>r p. case map_of (map (\<lambda>e. (c_key (fst e), snd e)) ro) (r, p) of None \<Rightarrow> NoRoot
                 | Some c \<Rightarrow> if c = 1 then SignedRoot else OtherPost),
      relays = (\<lambda>r p. case map_of (map (\<lambda>e. (c_key (fst e), map c_msg (snd e))) rel) (r, p) of None \<Rightarrow> [] | Some ms \<Rightarrow> ms),
      clists = (\<lambda>r p. map_of (map (\<lambda>e. (c_key (fst e), map nat_of_integer (snd e))) cl) (r, p)),
      answers = (\<lambda>r p. case map_of (map (\<lambda>e. (c_key (fst e), map c_msg (snd e))) an) (r, p) of None \<Rightarrow> [] | Some ms \<Rightarrow> ms),
      reveals = map_of (map (\<lambda>e. (nat_of_integer (fst e), (fst (snd e), map c_msg (snd (snd e))))) rv),
      junk_reveal = (\<lambda>p. p \<in> set (map nat_of_integer jk))\<rparr>"

definition c_tab :: "(integer \<times> ((integer \<times> integer) \<times> integer list) list \<times> (integer \<times> integer list) list) list \<Rightarrow> ctab" where
  "c_tab tb = map (\<lambda>e. (nat_of_integer (fst e), map (\<lambda>x. (c_key (fst x), snd x)) (fst (snd e)),
     map (\<lambda>x. (nat_of_integer (fst x), snd x)) (snd (snd e)))) tb"

definition c_ex :: "(integer \<times> integer \<times> integer) list \<Rightarrow> (nat \<times> nat \<times> nat) list" where
  "c_ex ex = map (\<lambda>e. (nat_of_integer (fst e), nat_of_integer (fst (snd e)), nat_of_integer (snd (snd e)))) ex"

section \<open>Entry points\<close>

text \<open>The parties in \<open>blamed\<close> and those in \<open>silent\<close> (\<open>DisputeResult::blamed\<close>, \<open>silent\<close> after
  \<open>settled\<close>), in the order of \<open>ps\<close>. Both sets hold participants only (\<open>blamed_is_participant\<close>), so
  filtering \<open>ps\<close> loses nobody. \<open>cd_blamed\<close> and \<open>cd_silent\<close> are the model's \<open>blamed\<close> and \<open>silent\<close> at the
  tables, by the interpretation above.\<close>

definition conf_dispute :: "integer list \<Rightarrow> (integer \<times> integer \<times> integer) list \<Rightarrow> (integer \<times> integer) list
    \<Rightarrow> imsg list \<Rightarrow> (integer \<times> ((integer \<times> integer) \<times> integer list) list \<times> (integer \<times> integer list) list) list
    \<Rightarrow> cchain \<Rightarrow> integer list \<times> integer list" where
  "conf_dispute ps ex rl vs tb C =
     (let ps' = map nat_of_integer ps; ex' = c_ex ex; rl' = map c_key rl; vs' = map c_msg vs; tb' = c_tab tb
      in (concat (map (\<lambda>p. if cd_blamed ps' vs' rl' ex' tb' C p then [integer_of_nat p] else []) ps'),
          concat (map (\<lambda>p. if cd_silent ps' vs' rl' ex' tb' C p then [integer_of_nat p] else []) ps')))"

text \<open>The code equation of the entry point: the model's two sets unfolded to the rules, and each
  rule replaced by its form over finite ranges (lemmas of the model theory, at the tables).\<close>

lemmas conf_dispute_code [code] = conf_dispute_def[unfolded cd.silent_def cd.omitted_def cd.blamed_def
  cd.double_in_bounded cd_replay_differs_code cd_post_differs_code cd_not_carried_code cd_withheld_copy_code
  cd_post_missing_code]

text \<open>The inbox the resolver replays party p on (\<open>rinbox\<close>): for every expected slot with a body,
  (round, sender, body). The driver runs the code's program on it to fill \<open>tb\<close>, and compares it
  with what the code reconstructs.\<close>

definition conf_rinbox :: "integer list \<Rightarrow> (integer \<times> integer \<times> integer) list \<Rightarrow> (integer \<times> integer) list
    \<Rightarrow> imsg list \<Rightarrow> cchain \<Rightarrow> integer \<Rightarrow> (integer \<times> integer \<times> integer list) list" where
  "conf_rinbox ps ex rl vs C p =
     (let ps' = map nat_of_integer ps; ex' = c_ex ex; rl' = map c_key rl; vs' = map c_msg vs
      in concat (map (\<lambda>e. if snd (snd e) = nat_of_integer p
            then (case cd_rinbox ps' vs' rl' ex' C (nat_of_integer p) (fst e) (fst (snd e)) of None \<Rightarrow> []
                  | Some b \<Rightarrow> [(integer_of_nat (fst e), integer_of_nat (fst (snd e)), b)])
            else []) (remdups ex')))"

export_code conf_dispute conf_rinbox c_chain
  in SML module_name Conf_Dispute file_prefix conf_dispute

end
