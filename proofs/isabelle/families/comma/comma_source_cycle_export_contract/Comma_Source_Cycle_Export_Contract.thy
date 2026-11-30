theory Comma_Source_Cycle_Export_Contract
  imports Comma_Source20_Query_Contract.Comma_Source20_Query_Contract
    Comma_Symbolic_Source_Live_Cycle_Assembly.Comma_Symbolic_Source_Live_Cycle_Assembly
begin

text \<open>Cycle-scoped export carries only authenticated source-cycle rows.
The writer clause certifies the native one-round writer and its checked cuts;
it does not assert that a separately implemented runtime writer is equivalent.\<close>

definition comma_source_cycle_export_contract :: bool where
  "comma_source_cycle_export_contract \<longleftrightarrow>
    comma_point_cycle_trace_obligations comma_source_live_cycle_candidate \<and>
    (\<forall>index. \<exists>!value. \<exists>stream. comma_source20_stream stream \<and> stream index=value) \<and>
    comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted comma_source_round_writer \<and>
    (\<forall>state base endpoint i. comma_source_writer_admitted state \<longrightarrow>
      comma_source_writer_value state = comma_source20_exact_query base \<longrightarrow>
      comma_unique_literal_path (comma_writer_duration comma_source_round_writer state)
        (comma_source_writer_value state) endpoint \<longrightarrow>
      i \<le> comma_writer_duration comma_source_round_writer state \<longrightarrow>
      comma_source20_exact_query (base+i) = comma_writer_point comma_source_round_writer state i)"

theorem comma_source_cycle_export_contract_checked:
  "comma_source_cycle_export_contract"
  unfolding comma_source_cycle_export_contract_def
  using comma_source_live_cycle_checked comma_source20_exact_query_contract(1)
    comma_source_round_writer_sound comma_source20_weighted_writer_query(1)
  by blast

ML_file "source_cycle_export.ML"

ML \<open>
  val contract = @{thm comma_source_cycle_export_contract_checked};
  val prepared = Comma_Source_Cycle_Export.prepare @{context} contract;
  val _ = Comma_Source_Cycle_Export.verify @{context} contract prepared;
  fun must_reject label run =
    (case Exn.capture run () of Exn.Exn _ => () | Exn.Res _ => error (label ^ " was accepted"));
  val _ = must_reject "Mutated cycle payload" (fn () =>
    Comma_Source_Cycle_Export.verify @{context} contract
      {payload = #payload prepared ^ " ", sha256 = #sha256 prepared});
  val _ = must_reject "Mutated cycle digest" (fn () =>
    Comma_Source_Cycle_Export.verify @{context} contract
      {payload = #payload prepared, sha256 = #sha256 prepared ^ "0"});
  val _ = must_reject "Unrelated theorem" (fn () =>
    Comma_Source_Cycle_Export.prepare @{context} @{thm TrueI});
\<close>

ML \<open>
  val checked = @{thms comma_source_cycle_export_contract_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source cycle export contract"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
