theory Comma_Symbolic_Zero7_Physical_Rejection
  imports Comma_Symbolic_Source_Point_Issuer.Comma_Symbolic_Source_Point_Issuer
    Comma_Symbolic_Source_Point_Unique.Comma_Symbolic_Source_Point_Unique
    Comma_Symbolic_Future_Physical.Comma_Symbolic_Future_Physical
begin

theorem comma_n2_zero7_physical_rejected:
  "\<not> comma_literal_unbounded 7000000000000"
proof -
  let ?q = "(Comma_Z,7,12)"
  have boundary: "comma_boundary_valid ?q" by (simp add: comma_boundary_valid_def)
  have expo: "5 \<le> (12::nat)" by simp
  have phase: "snd (snd ?q) = (12::nat) mod 924" by simp
  obtain duration endpoint where path:
    "comma_unique_literal_path duration (comma_boundary_value ?q 12) endpoint"
    and stop: "\<And>v. \<not> comma_child endpoint v"
    using comma_source_point_boundary_terminal[OF boundary expo phase comma_source_point_checked_probes(1)]
    by auto
  have "\<not> comma_literal_unbounded endpoint"
    using comma_literal_unbounded_has_child stop by blast
  then show ?thesis
    using comma_unique_literal_path_unbounded[OF path]
    by (simp add: comma_boundary_value_def comma_zero_boundary_def)
qed

ML \<open>
  val checked = @{thms comma_n2_zero7_physical_rejected};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Actual Zero7 physical rejection" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Zero7 physical rejection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
