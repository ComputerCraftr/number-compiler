theory Comma_Future_Dead_Issuer
  imports Comma_Future_Termination_Bridge.Comma_Future_Termination_Bridge
    Comma_CRT_Real_Heads_Source.Comma_CRT_Real_Heads_Source
    Comma_CRT_Synchronized.Comma_CRT_Synchronized
    Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
begin

text \<open>These proofs certify termination only for checked class-child
relations. They do not bind those classes to physical source histories.\<close>

lemma comma_dead_issuer_zero:
  fixes children :: "nat \<Rightarrow> nat list"
  assumes "children q = []"
  shows "comma_all_branches_terminate children q"
  using assms by (rule comma_all_branches_terminate.terminal)

lemma comma_dead_issuer_one:
  fixes children :: "nat \<Rightarrow> nat list"
  assumes "children q = [left]" "comma_all_branches_terminate children left"
  shows "comma_all_branches_terminate children q"
  by (rule comma_all_branches_terminate.branch) (use assms in auto)+

lemma comma_dead_issuer_two:
  fixes children :: "nat \<Rightarrow> nat list"
  assumes "children q = [left,right]" "comma_all_branches_terminate children left"
    "comma_all_branches_terminate children right"
  shows "comma_all_branches_terminate children q"
  by (rule comma_all_branches_terminate.branch) (use assms in auto)+

ML_file "../comma_crt_ordered_real_future/crt_future_class_graph_verifier.ML"
ML_file "crt_future_dead_issuer.ML"
ML_file "crt_future_dead_smoke.ML"
local_setup \<open>Comma_Future_Dead_Smoke.issue\<close>

ML \<open>
  val checked = @{thms comma_dead_issuer_zero comma_dead_issuer_one comma_dead_issuer_two
    comma_future_dead_actual_smoke comma_future_dead_scoped_7 comma_future_dead_scoped_8 comma_future_dead_scoped_39};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered dead-class termination receipts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Dead-class termination depends on an oracle or skipped proof";
\<close>

end
