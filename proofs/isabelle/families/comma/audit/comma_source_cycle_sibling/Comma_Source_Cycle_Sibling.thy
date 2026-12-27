theory Comma_Source_Cycle_Sibling
  imports Comma_Source_Cycle_Return_Replacement.Comma_Source_Cycle_Return_Replacement
    Comma_Source_Cycle_Closure.Comma_Source_Cycle_Closure
begin

theorem comma_checked_cycle_selected_z_rejects_n:
  assumes index: "i < length comma_source_live_cycle_candidate"
    and selected: "fst (comma_source_live_cycle_candidate !
      (Suc i mod length comma_source_live_cycle_candidate)) = (Comma_Z,a,r)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = r"
  shows "\<not> comma_literal_unbounded (comma_boundary_value (Comma_N,a,r) p)"
proof -
  let ?rows = comma_source_live_cycle_candidate
  let ?j = "Suc i mod length ?rows"
  have nonempty: "?rows \<noteq> []" using index by auto
  have positive: "0 < length ?rows" using nonempty by simp
  have len: "length (tl ?rows @ [hd ?rows]) = length ?rows" using nonempty by simp
  have selected_nth: "(tl ?rows @ [hd ?rows]) ! i = ?rows ! ?j"
  proof (cases "Suc i < length ?rows")
    case True
    then have "i < length (tl ?rows)" using nonempty by simp
    with True show ?thesis by (simp add: nth_append nth_tl)
  next
    case False
    have last: "Suc i = length ?rows" using index False by arith
    have idx: "i = length (tl ?rows)" using nonempty last by simp
    have zero: "?j = 0" using last positive by simp
    have hd: "hd ?rows = ?rows ! 0" by (rule hd_conv_nth[OF nonempty])
    show ?thesis using idx zero hd by (simp add: nth_append)
  qed
  have zip_bound: "i < length (zip ?rows (tl ?rows @ [hd ?rows]))" using index len by simp
  have zip_nth: "zip ?rows (tl ?rows @ [hd ?rows]) ! i = (?rows ! i,?rows ! ?j)"
    using index len selected_nth by (simp add: nth_zip)
  have pair_raw: "(?rows ! i,?rows ! ?j) \<in> set (zip ?rows (tl ?rows @ [hd ?rows]))"
    using nth_mem[OF zip_bound] zip_nth by simp
  obtain q crossings digit where row: "?rows ! i = (q,crossings,digit)"
    by (cases "?rows ! i") auto
  obtain following next_crossings next_digit where next_row:
      "?rows ! ?j = (following,next_crossings,next_digit)"
    by (cases "?rows ! ?j") auto
  have pair: "((q,crossings,digit),(following,next_crossings,next_digit)) \<in>
      set (zip ?rows (tl ?rows @ [hd ?rows]))"
    using pair_raw row next_row by simp
  have chosen: "following = (Comma_Z,a,r)" using selected next_row by simp
  have step: "comma_point_cycle_step (q,crossings,digit) (following,next_crossings,next_digit)"
    using comma_source_live_cycle_checked pair
    by (auto simp: comma_point_cycle_trace_obligations_def list_all_iff)
  have digit: "digit = a" and phase_at_fork: "(snd (snd q)+crossings) mod 924 = r"
    using step chosen by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have children: "comma_semantic_total_children q = [(Comma_N,a,r),(Comma_Z,a,r)]"
    using comma_source_cycle_ordered_physical_children[OF pair] digit phase_at_fork by simp
  have child: "(Comma_N,a,r) \<in> set (comma_semantic_total_children q)" using children by simp
  have different: "(Comma_N,a,r) \<noteq> following" using chosen by simp
  have actual_phase: "p mod 924 = snd (snd (Comma_N,a,r))" using phase by simp
  obtain bound where bounded: "\<And>weight target. bound \<le> weight \<Longrightarrow>
      \<not> comma_literal_path weight (comma_boundary_value (Comma_N,a,r) p) target"
    using comma_source_cycle_other_child_literal_bounded[OF pair child different exponent actual_phase]
    by blast
  show ?thesis using bounded unfolding comma_literal_unbounded_def by blast
qed

ML \<open>
  val checked = @{thms comma_checked_cycle_selected_z_rejects_n};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Cycle sibling rejection" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle sibling rejection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
