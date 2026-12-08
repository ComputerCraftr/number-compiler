theory Reverse_Q19_Uniform_Erosion
  imports "Reverse_Residuals.Reverse_Native_Slab_Core"
begin

lemma q19_six_phase_reset:
  assumes phase: "s \<in> {2,4,8,10,14,16}"
  shows "carry_apply (domain s) c = (10 \<le> s)"
  using phase by (cases c; auto simp: domain_def)

lemma q19_six_phase_selected_emission:
  assumes prefix: "\<forall>x\<in>set (before @ [s]). x < 19"
      and suffix: "\<forall>x\<in>set (s # after). x < 19"
      and phase: "s \<in> {2,4,8,10,14,16}"
  defines "grows \<equiv> carry_out
    (carry_apply (domain s) (carry_out False (before @ [s]))) (s # after)"
  shows "reverse_emit (reverse_left_fold (before @ [s])) s
      (reverse_right_fold (s # after)) = (2 * s) mod 18"
proof -
  have cell: "s < 19" using phase by auto
  have left: "carry_out False (before @ [s]) = (10 \<le> s)"
    using q19_six_phase_reset[OF phase, of "carry_out False before"]
    by (simp add: carry_out_append carry_out_def)
  have right: "carry_out False (rev (s # after)) = (10 \<le> s)"
    using q19_six_phase_reset[OF phase, of "carry_out False (rev after)"]
    by (simp add: carry_out_append carry_out_def)
  have through: "carry_apply (domain s) (carry_out False (rev (s # after))) = (10 \<le> s)"
    by (rule q19_six_phase_reset[OF phase])
  show ?thesis
  proof (cases grows)
    case True
    have result: "reverse_emit (reverse_left_fold (before @ [s])) s
        (reverse_right_fold (s # after)) =
      growth_pair_step s (last (before @ [s]))
        (carry_bit (carry_out False (before @ [s])))
        (carry_bit (carry_apply (domain s) (carry_out False (rev (s # after)))))"
      by (rule reverse_emit_growth_interior[OF prefix suffix cell _])
        (use True in \<open>simp_all add: grows_def\<close>)
    show ?thesis using result True left through phase
      by (auto simp: growth_pair_step_def carry_bit_def)
  next
    case False
    have result: "reverse_emit (reverse_left_fold (before @ [s])) s
        (reverse_right_fold (s # after)) =
      mirror_pair_step s (carry_bit (carry_out False (before @ [s])))
        (carry_bit (carry_out False (rev (s # after))))"
      by (rule reverse_emit_no_growth_cell[OF prefix suffix cell])
        (use False in \<open>simp add: grows_def\<close>)
    show ?thesis using result False left right phase
      by (auto simp: mirror_pair_step_def carry_bit_def)
  qed
qed

theorem q19_six_phase_physical_cell:
  assumes valid: "valid_pair (before @ [s,s,s] @ after)"
      and phase: "s \<in> {2,4,8,10,14,16}"
  shows "step (before @ [s,s,s] @ after) ! (length before + 1) = (2 * s) mod 18"
proof -
  let ?source = "before @ [s,s,s] @ after"
  let ?i = "length before + 1"
  have admitted: "\<forall>x\<in>set ?source. x < 19"
  proof
    fix x assume member: "x \<in> set ?source"
    have "x \<le> 18" using valid member by (auto simp: valid_pair_def)
    then show "x < 19" by arith
  qed
  have prefix: "\<forall>x\<in>set (before @ [s]). x < 19"
    using admitted by auto
  have suffix: "\<forall>x\<in>set (s # after). x < 19"
    using admitted by auto
  have selected: "reverse_emit (reverse_left_fold (before @ [s])) s
      (reverse_right_fold (s # after)) = (2 * s) mod 18"
    by (rule q19_six_phase_selected_emission[OF prefix suffix phase])
  show ?thesis using slab_core_physical_scan[OF valid, of ?i] selected
    by (simp add: nth_append take_append drop_append)
qed


theorem q19_six_phase_physical_at:
  assumes valid: "valid_pair source" and positive: "0 < i"
      and bound: "Suc i < length source"
      and phase: "s \<in> {2,4,8,10,14,16}"
      and same: "source ! (i-1) = s" "source ! i = s" "source ! Suc i = s"
  shows "step source ! i = (2 * s) mod 18"
proof -
  let ?before = "take (i-1) source"
  let ?after = "drop (Suc (Suc i)) source"
  have ibound: "i < length source" using bound by arith
  have prior: "i-1 < length source" using positive ibound by arith
  have take1: "take i source = ?before @ [source ! (i-1)]"
    using take_Suc_conv_app_nth[OF prior] positive by simp
  have take2: "take (Suc i) source = ?before @ [source ! (i-1), source ! i]"
    using take_Suc_conv_app_nth[OF ibound] take1 by simp
  have split: "source = ?before @ [s,s,s] @ ?after"
    using id_take_nth_drop[OF bound] take2 same by simp
  have len: "length ?before + 1 = i" using positive ibound by simp
  have valid': "valid_pair (?before @ [s,s,s] @ ?after)" using valid split by simp
  show ?thesis using q19_six_phase_physical_cell[OF valid' phase] split len by simp
qed

theorem q19_six_phase_one_tick_interval:
  assumes valid: "valid_pair source" and phase: "s \<in> {2,4,8,10,14,16}"
      and bounds: "hi \<le> length source" "lo + 2 < hi"
      and uniform: "\<And>j. lo \<le> j \<Longrightarrow> j < hi \<Longrightarrow> source ! j = s"
  shows "\<forall>j. lo+1 \<le> j \<and> j+1 < hi \<longrightarrow> step source ! j = (2*s) mod 18"
proof (intro allI impI)
  fix j assume inside: "lo+1 \<le> j \<and> j+1 < hi"
  have positive: "0 < j" and bound: "Suc j < length source" using inside bounds by arith+
  have same: "source ! (j-1) = s" "source ! j = s" "source ! Suc j = s"
    using inside by (intro uniform; arith)+
  show "step source ! j = (2*s) mod 18"
    by (rule q19_six_phase_physical_at[OF valid positive bound phase same])
qed

ML \<open>
  val checked = @{thms q19_six_phase_reset q19_six_phase_selected_emission
    q19_six_phase_physical_cell q19_six_phase_physical_at
    q19_six_phase_one_tick_interval};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 uniform erosion proof depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Q19 uniform erosion proof" else ();
\<close>

end
