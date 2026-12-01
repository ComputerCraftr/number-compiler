theory Comma_Entry_Crossing_Prefix
  imports Comma_Source_Cycle_Release.Comma_Source_Cycle_Release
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

ML \<open>
  val checked = @{thms comma_point_crossing_prefix source20_query_strict_mono source20_exact_first_hit source20_query_unique_prefix}
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Comma point crossing prefix is untrusted"
\<close>

end
