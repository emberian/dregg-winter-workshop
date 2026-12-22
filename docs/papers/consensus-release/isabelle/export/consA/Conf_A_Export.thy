theory Conf_A_Export
  imports Conf_Formula Conf_Tickets
begin

export_code conf_g16_add conf_g16_mul conf_g16_inv conf_g16_inv_range conf_g16_shamir_eval conf_g16_interp
  conf_sat conf_wf conf_leaf_paths conf_leaf_atoms conf_gate_ks conf_dist conf_recon
  Atom Gate nat_of_integer
  conf_punct conf_diverge conf_bitsof conf_cover
  in SML module_name Conf_A file_prefix conf_a

end
