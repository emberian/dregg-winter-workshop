theory PE_Dump
  imports
    FO_Transform.FO_Tools FO_Transform.FO_Transform
    TSKE_CCA.TSKE_CCA TSKE_CCA.TSKE_CCA_Release
    TSKE_E2E.TSKE_Total TSKE_E2E.TSKE_E2E TSKE_E2E.TSKE_E2E_Signs TSKE_E2E.TSKE_E2E_Grind
    TSKE_E2E.TSKE_E2E_Numbers TSKE_E2E.TSKE_E2E_Dealers
begin

ML \<open>
local
  val out_dir = getenv "PE_DUMP_DIR";
  fun squeeze s = space_implode " " (filter (fn x => x <> "") (space_explode " " (translate_string (fn "\n" => " " | c => c) s)));
  fun dump thy =
    let
      val name = Context.theory_long_name thy;
      val prevs = map Global_Theory.facts_of (Theory.parents_of thy);
      val facts = Facts.dest_static false prevs (Global_Theory.facts_of thy);
      val ctxt = Proof_Context.init_global thy;
      fun lines (fname, ths) =
        map_index (fn (i, th) =>
          let
            val t = Thm.full_prop_of th;
            val raw = ML_Syntax.print_term t;
            val pretty = squeeze (Pretty.pure_string_of (Syntax.pretty_term ctxt t));
            val key = fname ^ "\t" ^ string_of_int i ^ "\t";
          in (key ^ pretty ^ "\n", key ^ raw ^ "\n") end) ths;
      val ls = maps lines (sort_by fst facts);
    in
      File.write_list (Path.explode (out_dir ^ "/" ^ name ^ ".stmts")) (map fst ls);
      File.write_list (Path.explode (out_dir ^ "/" ^ name ^ ".raw")) (map snd ls)
    end;
in
  val _ = List.app (dump o Context.get_theory {long = true} \<^theory>)
    ["Game_Tools.Game_Tools", "FO_Transform.FO_Tools", "FO_Transform.FO_Transform",
     "TSKE_CCA.TSKE_CCA", "TSKE_CCA.TSKE_CCA_Release",
     "TSKE_E2E.TSKE_Total", "TSKE_E2E.TSKE_E2E", "TSKE_E2E.TSKE_E2E_Signs",
     "TSKE_E2E.TSKE_E2E_Grind", "TSKE_E2E.TSKE_E2E_Numbers", "TSKE_E2E.TSKE_E2E_Dealers"];
end
\<close>

end
