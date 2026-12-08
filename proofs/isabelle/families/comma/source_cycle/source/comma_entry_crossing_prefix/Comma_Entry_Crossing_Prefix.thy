theory Comma_Entry_Crossing_Prefix
  imports Comma_Source_Trace_Elapsed.Comma_Source_Trace_Elapsed
    Comma_Cycle_Writer_Request_Literal.Comma_Cycle_Writer_Request_Literal
    Comma_Ordered_Cycle_Path.Comma_Ordered_Cycle_Path
begin

text \<open>The ordered crossing positions determine the exact elapsed
physical prefix and the remaining trace. The query clock is a sum of
whole-round durations.\<close>

theorem comma_point_crossing_prefix:
  assumes trace: "comma_source_point_trace phase source crossings terminal"
    and exponent: "5 \<le> p" and admitted: "comma_round_admitted source"
    and phase: "phase = p mod 924"
    and cut: "i \<le> crossings"
    and target: "comma_point_round_requests phase source crossings ! i = (r,pos)"
  shows "comma_unique_literal_path
      (comma_source_rounds_elapsed p (take i (comma_point_round_requests phase source crossings)))
      (comma_chart_value p source) (comma_chart_value (p+i) pos) \<and>
    comma_source_point_trace r pos (crossings-i) terminal \<and>
    comma_round_admitted pos \<and> r = (p+i) mod 924"
  using trace exponent admitted phase cut target
proof (induction arbitrary: p i r pos rule: comma_source_point_trace.induct)
  case (fork phase source a)
  have "i = 0" using fork.prems(4) by simp
  with fork show ?case by (auto intro: comma_unique_literal_path.zero comma_source_point_trace.fork)
next
  case (landmine phase source)
  have "i = 0" using landmine.prems(4) by simp
  with landmine show ?case by (auto intro: comma_unique_literal_path.zero comma_source_point_trace.landmine)
next
  case (cross phase offset source remaining terminal)
  show ?case
  proof (cases i)
    case 0
    with cross show ?thesis
      by (auto intro: comma_unique_literal_path.zero comma_source_point_trace.cross)
  next
    case (Suc j)
    let ?next = "Comma_Entry 1 0 offset"
    let ?next_phase = "(phase+1) mod 924"
    let ?tail = "comma_point_round_requests ?next_phase ?next remaining"
    have requests: "comma_point_round_requests phase source (Suc remaining) = (phase,source) # ?tail"
      using cross.hyps(3) by simp
    have j: "j \<le> remaining" and target: "?tail ! j = (r,pos)"
      using cross.prems(4,5) Suc unfolding requests by simp_all
    obtain elapsed endpoint where receipt:
      "comma_symbolic_round_receipt p source = (elapsed,endpoint,Comma_Round_Cross (Comma_Entry 1 1 offset))"
      and path: "comma_unique_literal_path elapsed (comma_chart_value p source) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_unique[OF cross.prems(1,2,3) cross.hyps(3)]) blast
    have endpoint: "endpoint = Comma_Entry 1 1 offset"
      by (rule comma_point_cross_receipt_terminal[OF cross.prems(2,1) receipt])
    have head: "comma_unique_literal_path elapsed (comma_chart_value p source)
        (comma_chart_value (Suc p) ?next)"
      using path endpoint by (simp add: comma_chart_value_def)
    have exp': "5 \<le> Suc p" using cross.prems(1) by simp
    have admitted': "comma_round_admitted ?next" using cross.hyps(2) by simp
    have phase': "?next_phase = Suc p mod 924"
      using mod_Suc_eq[of p 924] cross.prems(3) by simp
    from cross.IH[OF exp' admitted' phase' j target]
    have tail: "comma_unique_literal_path (comma_source_rounds_elapsed (Suc p) (take j ?tail))
          (comma_chart_value (Suc p) ?next) (comma_chart_value (Suc p+j) pos)"
      and trace: "comma_source_point_trace r pos (remaining-j) terminal"
      and admitted: "comma_round_admitted pos"
      and phase: "r = (Suc p+j) mod 924" by blast+
    have duration:
      "comma_source_rounds_elapsed p (take (Suc j) (comma_point_round_requests phase source (Suc remaining))) =
        elapsed + comma_source_rounds_elapsed (Suc p) (take j ?tail)"
      unfolding requests by (simp only: take_Suc_Cons comma_source_rounds_elapsed.simps receipt fst_conv)
    show ?thesis using comma_unique_literal_path_append[OF head tail] trace admitted phase
      unfolding Suc duration by (simp only: add_Suc_right add_Suc diff_Suc_Suc; blast)
  qed
qed

lemma source20_query_strict_mono:
  "strict_mono comma_source20_exact_query"
  unfolding strict_mono_Suc_iff
  using comma_source20_exact_query_is_stream
  unfolding comma_source20_stream_def
  by (auto intro: comma_child_strict_growth)

lemma source20_exact_first_hit:
  assumes hit: "comma_source20_exact_query n = value"
  shows "(THE i. comma_source20_exact_query i = value) = n"
proof (rule the_equality)
  show "comma_source20_exact_query n = value" by (rule hit)
next
  fix i
  assume equal: "comma_source20_exact_query i = value"
  have injection: "inj comma_source20_exact_query"
    by (rule strict_mono_imp_inj_on[OF source20_query_strict_mono])
  show "i = n" using injection equal hit unfolding inj_on_def by blast
qed

lemma source20_query_unique_prefix:
  assumes source: "comma_source20_exact_query base = value"
    and path: "comma_unique_literal_path elapsed value target"
  shows "comma_source20_exact_query (base+elapsed) = target"
proof -
  let ?tail = "\<lambda>i. comma_source20_exact_query (base+i)"
  have edges: "comma_child (?tail i) (?tail (Suc i))" for i
    using comma_source20_exact_query_is_stream unfolding comma_source20_stream_def by simp
  have actual: "comma_literal_path elapsed value (?tail elapsed)"
    using comma_infinite_literal_prefix[where path="?tail" and n=elapsed, OF edges] source by simp
  show ?thesis by (rule comma_unique_literal_path_endpoint[OF path actual])
qed

local_setup \<open>fn lthy =>
  let
    val session = "Comma_Entry_Crossing_Prefix"
    val issuer = Comma_Cycle_Control_Issuer.make (Local_Theory.target_of lthy) session
    val controls = #controls issuer 0 (false,8,1,9,2)
  in Comma_Cycle_Request_Literal.publish session
    @{term "1::nat"} @{term "Comma_Entry 8 0 0"} @{term "9::nat"}
    controls "comma_source20_z8_point_requests" lthy end
\<close>

definition comma_source20_z8_prefix_elapsed :: "nat \<Rightarrow> nat" where
  "comma_source20_z8_prefix_elapsed k =
    comma_source_rounds_elapsed (925+924*k)
      (take 4 (comma_point_round_requests 1 (Comma_Entry 8 0 0) 9))"

theorem source_entry_1_0_3_prefix_receipt:
  fixes k :: nat
  obtains index where
    "comma_source20_exact_query index = comma_chart_value (925+924*k) (Comma_Entry 8 0 0)"
    "comma_unique_literal_path (comma_source20_z8_prefix_elapsed k)
      (comma_chart_value (925+924*k) (Comma_Entry 8 0 0))
      (comma_chart_value (929+924*k) (Comma_Entry 1 0 3))"
    "comma_source20_exact_query (index+comma_source20_z8_prefix_elapsed k) =
      comma_chart_value (929+924*k) (Comma_Entry 1 0 3)"
    "comma_source_point_trace 5 (Comma_Entry 1 0 3) 5 (Comma_Terminal_Fork 2)"
proof -
  let ?p = "925+924*k"
  let ?source = "Comma_Entry 8 0 0"
  let ?target = "Comma_Entry 1 0 3"
  obtain index where start:
    "comma_source20_exact_query index = comma_boundary_value (Comma_Z,8,1) ?p"
    using source20_checked_query_reaches_Z8[of k] by blast
  have start_chart: "comma_source20_exact_query index = comma_chart_value ?p ?source"
    using start by (simp add: comma_boundary_value_def comma_zero_boundary_def comma_chart_value_def)
  have edge: "comma_point_cycle_step ((Comma_Z,8,1),9,2) ((Comma_N,2,10),2,7)"
    by (rule comma_source_live_cycle_batch_308(6))
  have trace: "comma_source_point_trace 1 ?source 9 (Comma_Terminal_Fork 2)"
    using edge by (simp add: comma_point_cycle_step_def Let_def comma_finite_initial_def)
  have p: "5 \<le> ?p" and phase: "1 = ?p mod 924" and admitted: "comma_round_admitted ?source"
    by simp_all
  have count: "(4::nat) \<le> 9" by simp
  have target: "comma_point_round_requests 1 ?source 9 ! 4 = (5,?target)"
    using comma_source20_z8_point_requests by simp
  let ?elapsed = "comma_source20_z8_prefix_elapsed k"
  note projected = comma_point_crossing_prefix[OF trace p admitted phase count target]
  have segment: "comma_unique_literal_path ?elapsed (comma_chart_value ?p ?source)
      (comma_chart_value (?p+4) ?target)"
    using conjunct1[OF projected] by (simp only: comma_source20_z8_prefix_elapsed_def)
  have residual: "comma_source_point_trace 5 ?target (9-4) (Comma_Terminal_Fork 2)"
    by (rule conjunct1[OF conjunct2[OF projected]])
  have tail: "comma_source_point_trace 5 ?target 5 (Comma_Terminal_Fork 2)"
    using residual by simp
  have hit: "comma_source20_exact_query (index+?elapsed) = comma_chart_value (?p+4) ?target"
    by (rule source20_query_unique_prefix[OF start_chart segment])
  have places: "?p+4 = 929+924*k" by (simp add: algebra_simps)
  show thesis
    by (rule that[OF start_chart segment[unfolded places] hit[unfolded places] tail])
qed

definition comma_source20_z8_fork_elapsed :: "nat \<Rightarrow> nat" where
  "comma_source20_z8_fork_elapsed k =
    comma_source_rounds_elapsed (925+924*k)
      (comma_point_round_requests 1 (Comma_Entry 8 0 0) 9)"

theorem source20_z8_checked_north_port:
  fixes k :: nat
  obtains index endpoint where
    "comma_source20_exact_query index = comma_chart_value (925+924*k) (Comma_Entry 8 0 0)"
    "comma_source20_exact_query (index+comma_source20_z8_fork_elapsed k) =
      comma_chart_value (934+924*k) endpoint"
    "comma_source20_exact_query (index+comma_source20_z8_fork_elapsed k+1) =
      comma_near_boundary 2 (934+924*k)"
proof -
  let ?p = "925+924*k"
  let ?end = "?p+9"
  let ?source = "Comma_Entry 8 0 0"
  let ?elapsed = "comma_source20_z8_fork_elapsed k"
  have exp: "5 \<le> ?p" and phase: "1 = ?p mod 924"
    and admit: "comma_round_admitted ?source" by simp_all
  have edge: "comma_point_cycle_step ((Comma_Z,8,1),9,2) ((Comma_N,2,10),2,7)"
    by (rule comma_source_live_cycle_batch_308(6))
  have trace: "comma_source_point_trace 1 ?source 9 (Comma_Terminal_Fork 2)"
    using edge by (simp add: comma_point_cycle_step_def Let_def comma_finite_initial_def)
  obtain source endpoint duration where terminal_source: "comma_round_admitted source"
    and receipt: "comma_symbolic_round_receipt ?end source =
      (duration,endpoint,comma_source_trace_terminal_result (Comma_Terminal_Fork 2))"
    and path: "comma_unique_literal_path ?elapsed (comma_chart_value ?p ?source)
      (comma_chart_value ?end endpoint)"
    using comma_source_trace_elapsed_exact[OF trace exp admit phase]
    unfolding comma_source20_z8_fork_elapsed_def by blast
  have final_exp: "5 \<le> ?end" and final_phase: "?end mod 924 = 10" by simp_all
  have final_admit: "comma_round_admitted endpoint"
    and final_stop: "comma_finite_step (?end mod 924) endpoint = Comma_Fork 2 0"
    using comma_symbolic_round_terminal_chart[OF terminal_source, of ?end] receipt
    by (simp_all add: comma_source_trace_terminal_result_def)
  have north: "comma_child (comma_chart_value ?end endpoint) (comma_near_boundary 2 ?end)"
    using comma_terminal_chart_ordered_children[OF final_admit final_exp final_stop]
    by simp
  obtain index where base: "comma_literal_path index 20 (comma_boundary_value (Comma_Z,8,1) ?p)"
    using source20_reaches_every_Z8_phase1[of k] by blast
  have base_chart: "comma_literal_path index 20 (comma_chart_value ?p ?source)"
    using base by (simp add: comma_boundary_value_def comma_zero_boundary_def comma_chart_value_def)
  have base_live: "comma_literal_unbounded (comma_boundary_value (Comma_Z,8,1) ?p)"
    by (rule concrete_Z8_live) simp_all
  have start: "comma_source20_exact_query index = comma_chart_value ?p ?source"
    using comma_source20_query_checked_live_prefix[OF base base_live]
    by (simp add: comma_boundary_value_def comma_zero_boundary_def comma_chart_value_def)
  have stop: "comma_source20_exact_query (index+?elapsed) = comma_chart_value ?end endpoint"
    by (rule source20_query_unique_prefix[OF start path])
  have complete: "comma_literal_path (index+?elapsed) 20 (comma_chart_value ?end endpoint)"
    by (rule comma_literal_path_append[OF base_chart comma_unique_literal_path_literal[OF path]])
  have present: "((Comma_N,2,10),2,7) \<in> set comma_source_live_cycle_candidate"
    by (simp add: comma_source_live_cycle_candidate_def)
  have live: "comma_literal_unbounded (comma_near_boundary 2 ?end)"
    using comma_point_cycle_trace_unbounded
      [OF comma_source_live_cycle_checked present final_exp] final_phase
    by (simp add: comma_boundary_value_def comma_near_boundary_def)
  have selected: "comma_source20_exact_query (index+?elapsed+1) = comma_near_boundary 2 ?end"
    using comma_source20_query_checked_live_prefix
      [OF comma_literal_path_snoc[OF complete north] live] by simp
  have place: "?end = 934+924*k" by (simp add: algebra_simps)
  show thesis by (rule that[OF start stop[unfolded place] selected[unfolded place]])
qed

ML \<open>
  val checked = @{thms comma_point_crossing_prefix source20_query_strict_mono source20_exact_first_hit source20_query_unique_prefix
    source_entry_1_0_3_prefix_receipt}
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Comma point crossing prefix is untrusted"
\<close>

end
