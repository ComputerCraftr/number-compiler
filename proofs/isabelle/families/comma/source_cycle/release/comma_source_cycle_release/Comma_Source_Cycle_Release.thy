theory Comma_Source_Cycle_Release
  imports Comma_Source_Cycle_Global_Safety.Comma_Source_Cycle_Global_Safety
    Comma_Source_Cycle_Export_Contract.Comma_Source_Cycle_Export_Contract
    Comma_Source20_Finite_Prefix_Query.Comma_Source20_Finite_Prefix_Query
    Comma_Compiled_Point_Elapsed.Comma_Compiled_Point_Elapsed
    Comma_Source20_Prelude_Recipe.Comma_Source20_Prelude_Recipe
begin

definition comma_source_cycle_release_contract :: bool where
  "comma_source_cycle_release_contract \<longleftrightarrow>
    comma_source_cycle_export_contract \<and>
    comma_source_cycle_compiled_writer_claim \<and>
    (\<forall>root\<in>comma_decimal_roots. comma_literal_unbounded root \<longleftrightarrow> root=20) \<and>
    (\<forall>source. 0 < source \<longrightarrow> comma_literal_unbounded source \<longrightarrow> 20 \<le> source) \<and>
    (\<exists>!path. comma_source20_stream path) \<and>
    comma_source20_exact_query 0 = 20 \<and>
    comma_source20_exact_query 412987858 = 19999999918 \<and>
    comma_source20_exact_query 412987859 = 19999999999 \<and>
    (\<forall>i\<le>1939. comma_source20_exact_query i = comma_source20_finite_prefix_cut i) \<and>
    (\<forall>phase source crossings programs p.
      comma_compiled_point_checked (comma_point_round_requests phase source crossings) programs \<longrightarrow>
      5 \<le> p \<longrightarrow> phase = p mod 924 \<longrightarrow>
      comma_compiled_point_elapsed p programs =
        comma_source_rounds_elapsed p (comma_point_round_requests phase source crossings)) \<and>
    (\<forall>phase source crossings terminal programs p.
      comma_compiled_point_checked (comma_point_round_requests phase source crossings) programs \<longrightarrow>
      comma_source_point_trace phase source crossings terminal \<longrightarrow>
      5 \<le> p \<longrightarrow> comma_round_admitted source \<longrightarrow> phase = p mod 924 \<longrightarrow>
      (\<exists>final_source endpoint duration.
        comma_round_admitted final_source \<and>
        comma_symbolic_round_receipt (p+crossings) final_source =
          (duration,endpoint,comma_source_trace_terminal_result terminal) \<and>
        comma_unique_literal_path (comma_compiled_point_elapsed p programs)
          (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint)))"

theorem comma_source_cycle_release_checked:
  "comma_source_cycle_release_contract"
  unfolding comma_source_cycle_release_contract_def
proof (intro conjI)
  show "comma_source_cycle_export_contract" by (rule comma_source_cycle_export_contract_checked)
  show "comma_source_cycle_compiled_writer_claim" by (rule comma_source_cycle_compiled_writer_checked)
  note global = comma_source_cycle_global_safety
  show "\<forall>root\<in>comma_decimal_roots. comma_literal_unbounded root \<longleftrightarrow> root=20"
    by (rule conjunct1[OF global])
  show "\<forall>source. 0 < source \<longrightarrow> comma_literal_unbounded source \<longrightarrow> 20 \<le> source"
    by (rule conjunct1[OF conjunct2[OF global]])
  show "\<exists>!path. comma_source20_stream path"
    by (rule conjunct2[OF conjunct2[OF global]])
  show "comma_source20_exact_query 0 = 20" by (rule comma_source20_query_first_fork(1))
  show "comma_source20_exact_query 412987858 = 19999999918" by (rule comma_source20_query_first_fork(2))
  show "comma_source20_exact_query 412987859 = 19999999999" by (rule comma_source20_query_first_fork(3))
  show "\<forall>i\<le>1939. comma_source20_exact_query i = comma_source20_finite_prefix_cut i"
    by (intro allI impI, rule comma_source20_finite_prefix_query_exact, assumption)
  show "\<forall>phase source crossings programs p.
      comma_compiled_point_checked (comma_point_round_requests phase source crossings) programs \<longrightarrow>
      5 \<le> p \<longrightarrow> phase = p mod 924 \<longrightarrow>
      comma_compiled_point_elapsed p programs =
        comma_source_rounds_elapsed p (comma_point_round_requests phase source crossings)"
    by (intro allI impI, rule comma_compiled_point_elapsed_exact, assumption+)
  show "\<forall>phase source crossings terminal programs p.
      comma_compiled_point_checked (comma_point_round_requests phase source crossings) programs \<longrightarrow>
      comma_source_point_trace phase source crossings terminal \<longrightarrow>
      5 \<le> p \<longrightarrow> comma_round_admitted source \<longrightarrow> phase = p mod 924 \<longrightarrow>
      (\<exists>final_source endpoint duration.
        comma_round_admitted final_source \<and>
        comma_symbolic_round_receipt (p+crossings) final_source =
          (duration,endpoint,comma_source_trace_terminal_result terminal) \<and>
        comma_unique_literal_path (comma_compiled_point_elapsed p programs)
          (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint))"
  proof (intro allI impI)
    fix phase crossings p :: nat and source :: comma_finite_position
      and terminal :: comma_decade_terminal and programs :: "comma_compiled_round list"
    assume checked: "comma_compiled_point_checked (comma_point_round_requests phase source crossings) programs"
      and trace: "comma_source_point_trace phase source crossings terminal"
      and exponent: "5 \<le> p" and admitted: "comma_round_admitted source"
      and phase: "phase = p mod 924"
    from comma_compiled_point_first_stop_path[OF checked trace exponent admitted phase]
    obtain final_source endpoint duration where
      "comma_round_admitted final_source"
      "comma_symbolic_round_receipt (p+crossings) final_source =
        (duration,endpoint,comma_source_trace_terminal_result terminal)"
      "comma_unique_literal_path (comma_compiled_point_elapsed p programs)
        (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint)" .
    then show "\<exists>final_source endpoint duration.
        comma_round_admitted final_source \<and>
        comma_symbolic_round_receipt (p+crossings) final_source =
          (duration,endpoint,comma_source_trace_terminal_result terminal) \<and>
        comma_unique_literal_path (comma_compiled_point_elapsed p programs)
          (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint)"
      by (intro exI[of _ final_source] exI[of _ endpoint] exI[of _ duration] conjI) assumption+
  qed
qed

ML_file "source_cycle_release.ML"

ML \<open>
  val closed_release = @{thm comma_source_cycle_release_checked};
  val _ = Comma_Proof_Dependency_Audit.require_symbolic_closed_expected_paths @{context}
    "Source-cycle production authority"
    ["comma_source_cycle_export_contract_checked", "comma_source_cycle_compiled_writer_checked",
     "comma_source20_global_decimal_root", "comma_source20_least_positive_unbounded",
     "comma_source20_actual_stream_exists_unique", "comma_source20_query_first_fork",
     "comma_source20_finite_prefix_query_exact", "comma_compiled_point_elapsed_exact",
     "comma_compiled_point_first_stop_path"] @{thms comma_source_cycle_release_checked};
  val _ = Comma_Proof_Profile.semantic_scope "Comma_Source_Cycle_Release" "writer" NONE NONE
    "native-release-bytes" (fn _ =>
      Comma_Source_Cycle_Release_Export.publish @{context} closed_release
        @{thm comma_source_cycle_export_contract_checked} Comma_Source20_Prelude_Recipe.rows
        (Comma_Source_Cycle_Compiled_Writer_Assembly.cycle_rows @{context}));
\<close>

end
