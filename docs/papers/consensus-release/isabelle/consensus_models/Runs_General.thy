theory Runs_General
  imports Tendermint_Alg1
begin

section \<open>Four seats in proposer order: G0, G1, Z, G2\<close>

abbreviation rr4 :: "nat \<Rightarrow> nat" where "rr4 r \<equiv> r mod 4"
abbreviation ones :: "nat \<Rightarrow> nat" where "ones \<equiv> \<lambda>_. 1"
abbreviation all_valid :: "bool \<Rightarrow> bool" where "all_valid \<equiv> \<lambda>_. True"

text \<open>False is u, True is w. Seat 3 times out in the even rounds. In
  the odd rounds the nil voters are successively seats 0, 1 and 3.\<close>

definition pv4 :: "nat \<Rightarrow> nat \<Rightarrow> bool option" where
  "pv4 r i = (if (if even r then i = 3 else i = (if r = 1 then 0 else if r = 3 then 1 else 3))
              then None else Some (odd r))"

definition pc4 :: "nat \<Rightarrow> nat \<Rightarrow> bool option" where
  "pc4 r i = (if (r,i) \<in> {(0,0),(2,1),(4,3)} then Some False
              else if r = 5 \<and> i < 3 then Some True else None)"

definition proof_round :: "nat \<Rightarrow> nat option" where
  "proof_round r = (if r < 2 then None else Some (r - 2))"

definition see_pv :: "nat \<Rightarrow> nat \<Rightarrow> bool aevent list" where
  "see_pv p r = map (\<lambda>q. ADeliverPrevote p q r (pv4 r q)) [0,1,2,3]"

definition see_pc :: "nat \<Rightarrow> nat \<Rightarrow> bool aevent list" where
  "see_pc p r = map (\<lambda>q. ADeliverPrecommit p q r (pc4 r q)) [0,1,3]"

definition proposal4 :: "nat \<Rightarrow> nat \<Rightarrow> bool aevent" where
  "proposal4 p r = ADeliverProposal p (rr4 r) r (odd r) (proof_round r)"

definition vote4 :: "nat \<Rightarrow> nat \<Rightarrow> bool aevent list" where
  "vote4 r p =
    (if p = 2 \<and> 2 \<le> r then [AByzPrevote p r (Some (odd r))]
     else if p = 3 \<and> even r then [ATimeoutPropose p r, proposal4 p r]
     else [proposal4 p r] @
       (if r < 2 then [ARule22 p (odd r)]
        else see_pv p (r - 2) @ [ARule28 p (odd r) (r - 2)]))"

text \<open>A late line 36 learns a valid pair without relocking. In particular seat 2
  learns round 0 this way, votes for True in round 1 and proposes False in round 2.\<close>

definition commit4 :: "nat \<Rightarrow> nat \<Rightarrow> bool aevent list" where
  "commit4 r p = see_pv p r @
    (if pc4 r p = None then [ARule34 p, ATimeoutPrevote p r] else []) @
    (if pc4 r p \<noteq> None \<or> (r,p) \<in> {(0,2),(1,3),(2,0),(3,1)}
     then [ARule36 p (odd r) (proof_round r)] else [])"

text \<open>The adaptive list. Seat 2 follows the algorithm through rounds 0 and 1,
  makes the proposal of round 2 as an honest proposer and receives it, and is
  corrupted after that. Everyone uses the three permanently correct seats for
  line 47. The decide quorum instead uses 0, 1 and 2.\<close>

definition phase4 :: "nat \<Rightarrow> bool aevent list" where
  "phase4 r = (if r = 2 then [proposal4 2 2, ACorrupt 2] else []) @
    concat (map (vote4 r) [0,1,2,3]) @
    concat (map (commit4 r) (if r < 2 then [0,1,2,3] else [0,1,3])) @
    (if r < 5 then concat (map (\<lambda>p. see_pc p r @ [ARule47 p, ATimeoutPrecommit p r (even r)])
                                    (if r < 2 then [0,1,2,3] else [0,1,3]))
     else [AByzPrecommit 2 5 (Some True)] @
          map (\<lambda>q. ADeliverPrecommit 0 q 5 (Some True)) [0,1,2] @ [ARule49 0 5 True (Some 3)])"

definition asix_rounds :: "bool aevent list" where
  "asix_rounds = map (\<lambda>p. AStart p False) [0,1,2,3] @ concat (map phase4 [0,1,2,3,4,5])"

abbreviation small_run where "small_run \<equiv> arun 4 ones 1 rr4 all_valid"
definition asix_final where "asix_final = the (small_run ainit asix_rounds)"

section \<open>The same schedule with seat 2 corrupt from the start\<close>

text \<open>Seat 2 is corrupted by the first event and never starts. A corrupt
  validator sends whatever it likes: seat 2 signs the prevote of each round for
  the proposed block, the proposal of round 2 (False with valid round 0, as the
  proposer of round 2 may send any proposal), and the third precommit for True
  in round 5. The correct seats take the steps of the adaptive list, without
  those that answered seat 2's own messages.\<close>

definition vote4s :: "nat \<Rightarrow> nat \<Rightarrow> bool aevent list" where
  "vote4s r p = (if p = 2 then [AByzPrevote p r (Some (odd r))] else vote4 r p)"

definition phase4s :: "nat \<Rightarrow> bool aevent list" where
  "phase4s r = (if r = 2 then [AByzProposal 2 2 False (Some 0)] else []) @
    concat (map (vote4s r) [0,1,2,3]) @
    concat (map (commit4 r) [0,1,3]) @
    (if r < 5 then concat (map (\<lambda>p. see_pc p r @ [ARule47 p, ATimeoutPrecommit p r (even r)]) [0,1,3])
     else [AByzPrecommit 2 5 (Some True)] @
          map (\<lambda>q. ADeliverPrecommit 0 q 5 (Some True)) [0,1,2] @ [ARule49 0 5 True (Some 3)])"

definition sstart4 :: "bool aevent list" where
  "sstart4 = ACorrupt 2 # map (\<lambda>p. AStart p False) [0,1,3]"

definition ssix_rounds :: "bool aevent list" where
  "ssix_rounds = sstart4 @ concat (map phase4s [0,1,2,3,4,5])"

definition ssix_final where "ssix_final = the (small_run ainit ssix_rounds)"

fun acorrupt_ev :: "'v aevent \<Rightarrow> bool" where
  "acorrupt_ev (ACorrupt _) = True"
| "acorrupt_ev _ = False"

end
