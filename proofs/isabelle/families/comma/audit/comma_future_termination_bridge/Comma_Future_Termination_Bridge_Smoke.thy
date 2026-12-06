theory Comma_Future_Termination_Bridge_Smoke
  imports Comma_Future_Termination_Bridge
begin

text \<open>Two local controls exercise compositional termination and rejection
of a closed self-edge. They are not a certificate for the concrete graph.\<close>

lemma comma_future_termination_two_node_smoke:
  "comma_all_branches_terminate (\<lambda>n::nat. if n=0 then [1] else []) 0"
proof -
  let ?children = "\<lambda>n::nat. if n=0 then [1] else []"
  have tail: "comma_all_branches_terminate ?children 1"
    by (rule comma_all_branches_terminate.terminal) simp
  show ?thesis
  proof (rule comma_all_branches_terminate.branch)
    show "?children 0 \<noteq> []" by simp
    fix r :: nat assume "r\<in>set (?children 0)"
    then show "comma_all_branches_terminate ?children r" using tail by simp
  qed
qed

lemma comma_future_termination_self_loop_smoke:
  "\<not> comma_all_branches_terminate (\<lambda>n::nat. [n]) 0"
  by (rule comma_terminating_graph_rejects_self_edge) simp

ML \<open>
  val checks = @{thms comma_future_termination_two_node_smoke
    comma_future_termination_self_loop_smoke};
  val _ = if null (Thm_Deps.all_oracles checks) andalso not (Thm_Deps.has_skip_proof checks)
    then () else error "Future termination controls depend on an oracle or skip";
\<close>
end
