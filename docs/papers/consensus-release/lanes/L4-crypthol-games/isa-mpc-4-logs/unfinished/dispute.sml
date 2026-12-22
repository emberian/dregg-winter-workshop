(* requires: conf_dispute *)
(* Driver for Conf_Dispute: the two sets of the dispute resolver (Dispute.blamed, Dispute.silent)
   and the inbox the resolver replays a party on (Dispute.rinbox), on finite tables.

   <msg>    = round from to <list body> sig          (sig tells two messages of one slot and body apart)
   <key>    = a b                                    (round party, or two parties)
   <common> = <list party> <list (round from to)> <list <key>> <list <msg>>
              participants, expected messages, relayed pairs, readable messages
   <tab>    = <list (party <list (<key> <list body>)> <list (round <list post>)>)>
              per party with a reveal: what its replay sends, by (round, recipient), and posts, by round
   <chain>  = <list (<key> <list post>)>   public posts by (round, party)
              <list <key>>                 (round, party) whose post is not well formed
              <list (<key> code)>          root posts by (round, party): 1 signed root, other: another post
              <list (<key> <list <msg>>)>  relays by (round, party)
              <list (<key> <list party>)>  complaint lists by (round, party)
              <list (<key> <list <msg>>)>  answers by (round, party)
              <list (party seed <list <msg>>)>  dispute reveals
              <list party>                 parties whose dispute post is not a reveal

   dispute <common> <tab> <chain>            -> <list blamed> <list silent>
   dispute_rinbox <common> <chain> party     -> <list (round from <list body>)> *)
local
  open Conf
  structure D = Conf_Dispute
  fun triple ts =
    let val (a, ts) = int ts val (b, ts) = int ts val (c, ts) = int ts in ((a, (b, c)), ts) end
  fun imsg ts =
    let
      val (r, ts) = int ts val (a, ts) = int ts val (b, ts) = int ts
      val (body, ts) = list int ts val (sg, ts) = int ts
    in ((r, (a, (b, (body, sg)))), ts) end
  fun key ts = pair int int ts
  fun chain ts =
    let
      val (po, ts) = list (pair key (list int)) ts
      val (ml, ts) = list key ts
      val (ro, ts) = list (pair key int) ts
      val (rel, ts) = list (pair key (list imsg)) ts
      val (cl, ts) = list (pair key (list int)) ts
      val (an, ts) = list (pair key (list imsg)) ts
      val (rv, ts) =
        list (fn ts =>
          let val (p, ts) = int ts val (seed, ts) = int ts val (ib, ts) = list imsg ts
          in ((p, (seed, ib)), ts) end) ts
      val (jk, ts) = list int ts
    in (D.c_chain po ml ro rel cl an rv jk, ts) end
  fun common ts =
    let
      val (ps, ts) = list int ts
      val (ex, ts) = list triple ts
      val (rl, ts) = list key ts
      val (vs, ts) = list imsg ts
    in ((ps, ex, rl, vs), ts) end
  fun tab ts =
    list (fn ts =>
      let
        val (p, ts) = int ts
        val (sends, ts) = list (pair key (list int)) ts
        val (posts, ts) = list (pair int (list int)) ts
      in ((p, (sends, posts)), ts) end) ts
in
val () = register "dispute" (fn ts =>
  let
    val ((ps, ex, rl, vs), ts) = common ts
    val (tb, ts) = tab ts
    val (c, ts) = chain ts
    val () = done ts
    val (bl, sl) = D.conf_dispute ps ex rl vs tb c
  in words [wlist wint bl, wlist wint sl] end)
val () = register "dispute_rinbox" (fn ts =>
  let
    val ((ps, ex, rl, vs), ts) = common ts
    val (c, ts) = chain ts
    val (p, ts) = int ts
    val () = done ts
  in wlist (fn (r, (a, b)) => words [wint r, wint a, wlist wint b]) (D.conf_rinbox ps ex rl vs c p) end)
end
