theory Comma_Future_Graph_Assembly_Smoke
  imports Comma_Future_Graph_Assembly
begin

text \<open>The existing bounded source-derived class table is checked as a closed
region. This fixture does not establish the full graph, a physical source
binding, or total Future.\<close>

ML_file "crt_future_graph_assembly_smoke.ML"

local_setup \<open>fn lthy =>
  let val facts = Comma_Future_Graph_Assembly_Smoke.check (Local_Theory.target_of lthy)
  in #2 (Local_Theory.note ((Binding.name "comma_future_actual_leaf_receipt",[]),facts) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_future_actual_leaf_receipt};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "actual source Future leaf assembly" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Actual Future leaf uses an oracle or skipped proof";
\<close>
end
