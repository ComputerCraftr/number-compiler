theory Comma_Cycle_Writer_Request_Assembly
  imports Comma_Cycle_Writer_Request_308.Comma_Cycle_Writer_Request_308
begin

definition comma_cycle_writer_lists_checked ::
    "comma_point_cycle_proposal \<Rightarrow> (nat \<times> comma_finite_position) list list \<Rightarrow> bool" where
  "comma_cycle_writer_lists_checked rows request_rows \<longleftrightarrow>
    list_all2 (\<lambda>(q,crossings,digit) requests.
      requests = comma_point_round_requests (snd (snd q)) (comma_finite_initial q) crossings) rows request_rows"

lemma comma_cycle_writer_lists_nil: "comma_cycle_writer_lists_checked [] []"
  by (simp add: comma_cycle_writer_lists_checked_def)

lemma comma_cycle_writer_lists_cons:
  assumes "requests = comma_point_round_requests (snd (snd q)) (comma_finite_initial q) crossings"
    and "comma_cycle_writer_lists_checked rows request_rows"
  shows "comma_cycle_writer_lists_checked ((q,crossings,digit)#rows) (requests#request_rows)"
  using assms by (simp add: comma_cycle_writer_lists_checked_def)

ML_file "cycle_request_assembly.ML"

local_setup \<open>Comma_Cycle_Request_Assembly.publish
  @{thms comma_cycle_writer_requests_batch_000
    comma_cycle_writer_requests_batch_004
    comma_cycle_writer_requests_batch_028
    comma_cycle_writer_requests_batch_052
    comma_cycle_writer_requests_batch_076
    comma_cycle_writer_requests_batch_100
    comma_cycle_writer_requests_batch_124
    comma_cycle_writer_requests_batch_148
    comma_cycle_writer_requests_batch_172
    comma_cycle_writer_requests_batch_196
    comma_cycle_writer_requests_batch_220
    comma_cycle_writer_requests_batch_244
    comma_cycle_writer_requests_batch_268
    comma_cycle_writer_requests_batch_292
    comma_cycle_writer_requests_batch_308
  }\<close>

ML \<open>
  val checked = @{thms comma_actual_cycle_writer_lists_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Complete cycle writer requests"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
