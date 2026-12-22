theory Conf_Shared_Z
  imports
    "Release_E2E.Shared_Z"
    "Conformance_Threshold.Conf_GF3329"
begin

text \<open>The implicit-rejection value of @{theory Release_E2E.Shared_Z}: the shared randomness r,
  a list of field elements, read as an integer in base 3329 and reduced modulo \<open>2^256\<close>. The
  coordinates of r are indexed by their positions in the list.\<close>

definition conf_zint :: "integer list \<Rightarrow> integer" where
  "conf_zint rs = integer_of_nat (zint (map gfi rs))"

definition conf_z_of :: "integer list \<Rightarrow> integer" where
  "conf_z_of rs = integer_of_nat (z_of [0..<length rs] (\<lambda>i. gfi (rs ! i)))"

export_code conf_zint conf_z_of
  in SML module_name Conf_Shared_Z file_prefix conf_shared_z

end
