theory Comma_Source_Cycle_Global_Safety
  imports Comma_Source_Cycle_Compiled_Writer.Comma_Source_Cycle_Compiled_Writer
    Comma_P5_Global_Root.Comma_P5_Global_Root
    Comma_Source20_Query_Contract.Comma_Source20_Query_Contract
begin

theorem comma_source_cycle_global_safety:
  "(\<forall>root\<in>comma_decimal_roots. comma_literal_unbounded root \<longleftrightarrow> root=20) \<and>
   (\<forall>source. 0 < source \<longrightarrow> comma_literal_unbounded source \<longrightarrow> 20 \<le> source) \<and>
   (\<exists>!path. comma_source20_stream path)"
proof (intro conjI)
  show "\<forall>root\<in>comma_decimal_roots. comma_literal_unbounded root \<longleftrightarrow> root=20"
    by (intro ballI, rule comma_source20_global_decimal_root, assumption)
  show "\<forall>source. 0 < source \<longrightarrow> comma_literal_unbounded source \<longrightarrow> 20 \<le> source"
    by (intro allI impI, rule comma_source20_least_positive_unbounded, assumption+)
  show "\<exists>!path. comma_source20_stream path"
    using comma_source20_actual_stream_exists_unique by (simp only: comma_source20_stream_def)
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_symbolic_closed_expected_paths @{context}
    "Source-cycle root and uniqueness obligations"
    ["comma_source20_global_decimal_root", "comma_source20_least_positive_unbounded",
     "comma_source20_actual_stream_exists_unique"] @{thms comma_source_cycle_global_safety};
\<close>
end
