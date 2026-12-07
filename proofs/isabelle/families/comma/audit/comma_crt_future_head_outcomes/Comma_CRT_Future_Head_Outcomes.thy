theory Comma_CRT_Future_Head_Outcomes
  imports Comma_CRT_Physical_Upper_Heads.Comma_CRT_Physical_Upper_Heads
    Comma_CRT_Rep35_Publisher.Comma_CRT_Rep35_Publisher
    Comma_CRT_Projected_Boundary.Comma_CRT_Projected_Boundary
begin

text \<open>The proposed output reader for the north-three head is checked against its
physical Control reader and the indexed summary receiver on the full CRT
domain. The result is an equality of exact readers. It can be combined
with the independent semantic certificate for that same receiver.\<close>

lemma comma_crt_head_outcome_from_indexed_view:
  assumes view: "comma_crt_summary_indexed_view control output receiving clock"
    and selected: "control clock = Some action"
    and receiver: "\<And>y. action = Comma_Summary_Cross y \<Longrightarrow>
      receiving y (comma_summary_clock_next clock) = Some (summary (comma_summary_clock_next clock) y)"
  shows "output clock = comma_crt_boundary_summary summary clock action"
  using view selected receiver
  by (cases action; auto simp: comma_crt_summary_indexed_view_def split: prod.splits)


lemma comma_crt_head_outcome_named:
  assumes view: "comma_crt_summary_indexed_view control output receiving clock"
    and present: "output clock \<noteq> None"
  shows "output clock = (case control clock of None \<Rightarrow> None
    | Some action \<Rightarrow> comma_crt_boundary_summary
        (\<lambda>c y. case_option fallback id (receiving y c)) clock action)"
proof (cases "control clock")
  case None
  then show ?thesis using view by (simp add: comma_crt_summary_indexed_view_def)
next
  case (Some action)
  let ?summary = "\<lambda>c y. case_option fallback id (receiving y c)"
  have receive: "receiving y (comma_summary_clock_next clock) =
      Some (?summary (comma_summary_clock_next clock) y)"
    if cross: "action = Comma_Summary_Cross y" for y
  proof -
    have "receiving y (comma_summary_clock_next clock) \<noteq> None"
      using view Some cross present by (auto simp: comma_crt_summary_indexed_view_def)
    then show ?thesis by (cases "receiving y (comma_summary_clock_next clock)") simp_all
  qed
  have "output clock = comma_crt_boundary_summary ?summary clock action"
    by (rule comma_crt_head_outcome_from_indexed_view[where summary="?summary"])
      (rule view, rule Some, rule receive)
  then show ?thesis using Some by simp
qed

ML_file "crt_future_head_outcomes.ML"
local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.North,3)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val (_,with_views) = Local_Theory.note
      ((Binding.name "comma_crt_future_head_outcome_views",[]),map fst pairs) registered
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_future_head_outcome_named",[]),map snd pairs) with_views) end
\<close>

ML \<open>
  val views = @{thms comma_crt_future_head_outcome_views comma_crt_future_head_outcome_named};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT future boundary outcome views" views;
  val _ = if null (Thm_Deps.all_oracles views) andalso not (Thm_Deps.has_skip_proof views)
    then () else error "CRT future boundary outcome uses an oracle or skip";
\<close>
end
