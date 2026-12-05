(* Control-flow laws used by the ZK compiler, stated over an arbitrary state
   type.  The theory depends only on bool; under the OpenTheory logging kernel
   every primitive inference below is recorded in panZkArticle.art. *)
Theory panZkArticle[bare]
Libs
  HolKernel Parse boolLib

val pz_skip_def = new_definition("pz_skip_def",
  “pz_skip = \s:'s. s”);

val pz_seq_def = new_definition("pz_seq_def",
  “pz_seq (c1:'s -> 's) (c2:'s -> 's) = \s. c2 (c1 s)”);

val pz_if_def = new_definition("pz_if_def",
  “pz_if (g:'s -> bool) (c1:'s -> 's) (c2:'s -> 's) =
     \s. if g s then c1 s else c2 s”);

val defs = [pz_skip_def, pz_seq_def, pz_if_def];

(* unfold, go pointwise, beta-reduce *)
val POINTWISE_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC (FUN_EQ_THM :: defs) THEN BETA_TAC

(* case split on the guard at the state in hand *)
val GUARD_CASES_TAC =
  X_GEN_TAC “s:'s” THEN BOOL_CASES_TAC “(g:'s -> bool) s” THEN REWRITE_TAC []

val pz_seq_assoc = store_thm("pz_seq_assoc",
  “!(a:'s -> 's) b c. pz_seq (pz_seq a b) c = pz_seq a (pz_seq b c)”,
  POINTWISE_TAC THEN REWRITE_TAC []);

val pz_seq_skip = store_thm("pz_seq_skip",
  “!(c:'s -> 's). (pz_seq pz_skip c = c) /\ (pz_seq c pz_skip = c)”,
  POINTWISE_TAC THEN REWRITE_TAC []);

val pz_if_seq = store_thm("pz_if_seq",
  “!(g:'s -> bool) a b c.
     pz_seq (pz_if g a b) c = pz_if g (pz_seq a c) (pz_seq b c)”,
  POINTWISE_TAC THEN GUARD_CASES_TAC);

val pz_seq_if = store_thm("pz_seq_if",
  “!(g:'s -> bool) a b c.
     pz_seq c (pz_if g a b) =
     pz_if (\s. g (c s)) (pz_seq c a) (pz_seq c b)”,
  POINTWISE_TAC THEN REWRITE_TAC []);

val pz_if_same = store_thm("pz_if_same",
  “!(g:'s -> bool) a. pz_if g a a = a”,
  POINTWISE_TAC THEN REWRITE_TAC [COND_ID]);

val pz_if_not = store_thm("pz_if_not",
  “!(g:'s -> bool) a b. pz_if (\s. ~g s) a b = pz_if g b a”,
  POINTWISE_TAC THEN GUARD_CASES_TAC);

val pz_if_nest = store_thm("pz_if_nest",
  “!(g:'s -> bool) a b c.
     (pz_if g (pz_if g a b) c = pz_if g a c) /\
     (pz_if g a (pz_if g b c) = pz_if g a c)”,
  POINTWISE_TAC THEN CONJ_TAC THEN GUARD_CASES_TAC);

val pz_mux = store_thm("pz_mux",
  “!b (x:'a) y.
     (b ==> ((if b then x else y) = x)) /\
     (~b ==> ((if b then x else y) = y))”,
  REPEAT GEN_TAC THEN CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC []);

(* Any fixed point of the while-unfolding equation exits when the guard is
   false and takes one more iteration when it is true. *)
val pz_while_unroll = store_thm("pz_while_unroll",
  “!(g:'s -> bool) (c:'s -> 's) (w:'s -> 's).
     (!s. w s = if g s then w (c s) else s) ==>
     (!s. ~g s ==> (w s = s)) /\ (!s. g s ==> (w s = w (c s)))”,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  POP_ASSUM (fn gs => POP_ASSUM (fn eq =>
    CONV_TAC (LAND_CONV (REWR_CONV eq)) THEN REWRITE_TAC [gs])));

(* The exported statements, as HOL4 prints them. *)
val _ = let
  val out = TextIO.openOut "panZkArticle.thms.txt"
  fun pr kind (nm, th) =
    TextIO.output (out, kind ^ " " ^ nm ^ "\n" ^
                        Parse.thm_to_string th ^ "\n\n")
  val byname = Lib.sort (fn (a, _) => fn (b, _) => String.<= (a, b))
in
  List.app (pr "definition") (byname (current_definitions ()));
  List.app (pr "theorem") (byname (current_theorems ()));
  TextIO.closeOut out
end
