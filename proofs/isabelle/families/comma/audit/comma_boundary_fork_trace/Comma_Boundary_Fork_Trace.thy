theory Comma_Boundary_Fork_Trace
  imports Comma_Source_Point_Trace_From_Summary.Comma_Source_Point_Trace_From_Summary
    Comma_Normalized_Source_Round.Comma_Normalized_Source_Round
    Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
begin

text \<open>The source trace begins at the actual first boundary round. Its
crossing count and terminal are derived from the semantic macro, not from a
historical class key or a proposed trace.\<close>

theorem comma_boundary_fork_source_point_trace:
  fixes q :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
    and fork: "comma_semantic_total_macro q = Comma_Fork_At a d"
  shows "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      d (Comma_Terminal_Fork a)"
proof -
  obtain kind digit phase where q: "q = (kind,digit,phase)" by (cases q) auto
  have phase_bound: "phase < 924" using valid by (simp add: q comma_boundary_valid_def)
  have source: "comma_round_admitted (comma_finite_initial q)"
    and delta: "comma_round_delta (comma_finite_initial q) = 0"
    using valid by (cases q; auto simp: comma_finite_initial_def comma_boundary_valid_def)+
  have defined: "comma_semantic_macro_defined q"
    using comma_semantic_total_boundary_checked[OF checked valid]
    unfolding comma_semantic_macro_defined_def by blast
  have semantics: "comma_boundary_summary_semantics q (Comma_Fork_At a d)"
    using comma_semantic_total_macro_correct[OF defined] fork by simp
  obtain elapsed target event where close:
    "comma_round_close phase (comma_finite_initial q) = (elapsed,target,event)"
    by (cases "comma_round_close phase (comma_finite_initial q)") auto
  have selected: "P" if "(if guard then False else P)" for guard P :: bool
    using that by (cases guard) auto
  note branch = semantics[unfolded comma_boundary_summary_semantics_def q
    prod.case close[unfolded q]]
  note decoded = selected[OF branch]
  have control: "comma_decisive_endpoint_round phase (comma_finite_initial q) = event"
    using comma_decisive_endpoint_round_refines_close[OF source, of phase] close by simp
  have normalized: "(case event of
      Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
    | Comma_Round_Fork b k \<Rightarrow> k = 0 \<and> 2 \<le> b \<and> b \<le> 9
    | Comma_Round_Landmine k \<Rightarrow> k = 0
    | Comma_Round_Invalid \<Rightarrow> False)"
    using comma_decisive_round_normalized[OF source delta, of phase] control by simp
  show ?thesis
  proof (cases event)
    case (Comma_Round_Fork b k)
    have k: "k = 0" using normalized Comma_Round_Fork by simp
    have same: "Comma_Fork_At a d = Comma_Fork_At b k"
      by (rule decoded[unfolded Comma_Round_Fork comma_round_result.case])
    have equal: "a = b" "d = k" using same by simp_all
    have trace: "comma_source_point_trace phase (comma_finite_initial q) 0 (Comma_Terminal_Fork b)"
      by (rule comma_source_point_trace.fork[OF phase_bound]) (use control Comma_Round_Fork k in simp)
    show ?thesis using trace equal k by (simp add: q)
  next
    case (Comma_Round_Cross child)
    obtain x where x: "x \<le> 90" "child = Comma_Entry 1 1 x"
      using normalized Comma_Round_Cross by auto
    let ?state = "Comma_Decade ((phase+1) mod 924) x"
    obtain h terminal where admitted: "comma_decade_admitted ?state"
      and summary: "comma_decade_exact_summary ?state h terminal"
      and outcome: "Comma_Fork_At a d = comma_summary_outcome (h+1) terminal"
      using decoded[unfolded Comma_Round_Cross x(2) comma_round_result.case comma_finite_position.case] x
      by (auto simp: Let_def)
    have terminal: "terminal = Comma_Terminal_Fork a"
      using outcome by (cases terminal) auto
    have count: "d = Suc h" using outcome terminal by simp
    have tail: "comma_source_point_trace ((phase+1) mod 924) (Comma_Entry 1 0 x)
        h (Comma_Terminal_Fork a)"
      using comma_decade_exact_summary_source_point_trace[OF summary] admitted terminal
      by auto
    have first: "comma_decisive_endpoint_round phase (comma_finite_initial q) =
        Comma_Round_Cross (Comma_Entry 1 1 x)"
      using control Comma_Round_Cross x by simp
    have trace: "comma_source_point_trace phase (comma_finite_initial q)
        (Suc h) (Comma_Terminal_Fork a)"
      by (rule comma_source_point_trace.cross[OF phase_bound x(1) first tail])
    show ?thesis using trace count by (simp add: q)
  next
    case (Comma_Round_Landmine k)
    show ?thesis using decoded[unfolded Comma_Round_Landmine comma_round_result.case] by simp
  next
    case Comma_Round_Invalid
    then show ?thesis using normalized by simp
  qed
qed

ML \<open>
  val checked = @{thms comma_boundary_fork_source_point_trace};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Comma source proof";
\<close>
end
