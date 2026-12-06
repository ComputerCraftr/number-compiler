theory Comma_Unique_Path
  imports Comma_Macro_Selection Comma_Literal_Unique.Comma_Literal_Unique
begin

lemma comma_source_indexed_unique_path:
  assumes trace: "comma_indexed_trace p source rows outcome terminal"
    and exponent: "5 \<le> p"
  shows "comma_unique_literal_path (sum_list (map fst rows))
    (comma_chart_value p source) (comma_chart_value p terminal)"
  using trace exponent
proof (induction rule: comma_indexed_trace.induct)
  case (fork p position a delta)
  then show ?case by (simp add: comma_unique_literal_path.zero)
next
  case (landmine p position delta)
  then show ?case by (simp add: comma_unique_literal_path.zero)
next
  case (advance p position successor weight rows outcome terminal)
  have local: "comma_unique_literal_path (comma_chart_weight_value p weight)
      (comma_chart_value p position) (comma_chart_value p successor)"
    using comma_source_chart_unique_path[OF advance.prems advance.hyps(1)] .
  show ?case
    using comma_unique_literal_path_append[OF local advance.IH[OF advance.prems]]
    by simp
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_unique_literal_path_append comma_unique_literal_path_literal
      comma_unique_literal_path_endpoint comma_unique_literal_path_from_points
      comma_source_chart_step_unique comma_source_chart_unique_path
      comma_source_indexed_unique_path})
    then () else error "Comma generic unique path depends on an oracle";
\<close>
end
