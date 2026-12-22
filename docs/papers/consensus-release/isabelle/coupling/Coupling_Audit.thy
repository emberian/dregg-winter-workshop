theory Coupling_Audit
  imports Coupled_Release Dispute
begin

text \<open>The main results of this session depend on no oracle (no sorry, no code-generator
  evaluation): the build fails here otherwise.\<close>

ML \<open>
  val audit_thms = @{thms
    release_after_decision.undecided_sealed
    release_after_decision.conflicting_decision_seals
    release_on_locked_vote.locked_vote_exposure
    tm_agreement tm_locking tm_release_after_decision tm_release_on_locked_vote
    round_free_binding_exposes_all round_free_binding_not_locking
    coupled_release.prot_game_is_release_game coupled_release.coupled_secure
    coupled_release_stable.unchecked_game coupled_release_stable.coupled_secure_unchecked
    release_after_decision_mlkem.sealed_while_undecided
    release_after_decision_mlkem.sealed_once_decided_otherwise
    release_on_locked_vote_mlkem.sealed_once_decided_otherwise
    release_after_decision_mlkem_instance release_on_locked_vote_mlkem_instance
    gf3329_release.gf3329_release_secure
    dispute_rules.honest_never_blamed dispute_rules.honest_never_silent dispute_rules.honest_answers
    dispute_rules.honest_opens_coins dispute_rules.late_never_blamed dispute_rules.late_not_wrong_from_chain
    dispute_rules.complaint_has_corrupt_end dispute_rules.pair_has_corrupt dispute_rules.many_pairs_corrupt
    dispute_rules.no_pair_from_a_replay dispute_rules.blamed_is_participant
    dispute.failed_check_names_someone toy_run late_run silent_run junk_answer_run coin_run coin_late_run
    late_complaint_run stale_view_blames_honest};
  val audit_oracles = Thm_Deps.all_oracles audit_thms;
  val _ = warning ("COUPLING AUDIT: " ^ string_of_int (length audit_thms) ^ " theorems, oracles: " ^
    string_of_int (length audit_oracles) ^ " " ^ commas (map (fn ((name, _), _) => name) audit_oracles));
  val _ = if null audit_oracles then () else error "COUPLING AUDIT: oracle found";
\<close>

end
