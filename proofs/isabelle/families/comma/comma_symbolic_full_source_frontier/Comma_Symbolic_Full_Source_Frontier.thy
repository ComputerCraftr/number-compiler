theory Comma_Symbolic_Full_Source_Frontier
  imports Comma_Symbolic_B32_Frontier.Comma_Symbolic_B32_Frontier
    Comma_Symbolic_Boundary_Raw_Branches.Comma_Symbolic_Boundary_Raw_Branches
begin

unbundle bit_operations_syntax

definition comma_guarded_full_round_rows where
  "comma_guarded_full_round_rows program shift support =
    map (\<lambda>(guard,out). (guard,comma_guard_round_result out))
      (comma_guarded_round_rows program shift support)"

lemma comma_full_round_bad_projection:
  "comma_guarded_bad_rows (comma_guarded_full_round_rows program shift support) =
    comma_guarded_bad_round_rows program shift support"
  by (simp add: comma_guarded_full_round_rows_def comma_guarded_bad_round_rows_def)

lemma comma_full_round_rows_point:
  assumes phase: "phase < 924"
  shows "(\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift support) \<and> bit g phase) =
    (bit support phase \<and> out = comma_guard_round_result
      (comma_semantic_phase_program_round phase program shift))"
proof -
  have mapped: "(\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift support) \<and> bit g phase) =
    (\<exists>raw. comma_guard_round_result raw = out \<and>
      (\<exists>g. (g,raw) \<in> set (comma_guarded_round_rows program shift support) \<and> bit g phase))"
    by (auto simp: comma_guarded_full_round_rows_def image_iff split: prod.splits)
  show ?thesis unfolding mapped
    using comma_guarded_round_rows_point[OF phase, of _ program shift support] by auto
qed

lemma comma_full_round_support_union:
  "comma_guarded_phase_equiv (comma_guarded_full_round_rows program shift (a OR b))
    (comma_guarded_full_round_rows program shift a @ comma_guarded_full_round_rows program shift b)"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have append: "(\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift a @
      comma_guarded_full_round_rows program shift b) \<and> bit g phase) =
    ((\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift a) \<and> bit g phase) \<or>
     (\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift b) \<and> bit g phase))"
    by auto
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift (a OR b)) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift a @
      comma_guarded_full_round_rows program shift b) \<and> bit g phase)"
    unfolding append comma_full_round_rows_point[OF phase] bit_or_iff by blast
qed

definition comma_full_clock_branch where
  "comma_full_clock_branch program shift support slot =
    map (\<lambda>(guard,out). (guard,comma_guard_round_result out))
      (comma_boundary_raw_clock_branch program shift support slot)"

lemma comma_full_round_branches:
  "comma_guarded_full_round_rows program shift support =
    concat (map (comma_full_clock_branch program shift support)
      [0..<comma_guard_program_period program])"
  unfolding comma_guarded_full_round_rows_def comma_full_clock_branch_def
  by (simp only: comma_boundary_raw_round_branches map_concat map_map comp_def)

lemma comma_full_branch_empty:
  assumes "support AND comma_guard_residue (comma_guard_program_period program) slot = 0"
  shows "comma_full_clock_branch program shift support slot = []"
  using comma_boundary_raw_branch_empty[OF assms, of shift]
  by (simp add: comma_full_clock_branch_def)

lemma comma_full_branch_goto:
  assumes "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    "bits \<noteq> 0"
    "comma_phase_program_step_at program slot shift = Comma_Program_Goto child child_shift"
  shows "comma_full_clock_branch program shift support slot =
    comma_guarded_full_round_rows child child_shift bits"
  using comma_boundary_raw_branch_goto[OF assms]
  by (simp add: comma_full_clock_branch_def comma_guarded_full_round_rows_def)

lemma comma_full_branch_terminal:
  assumes "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    "bits \<noteq> 0"
    "comma_phase_program_step_at program slot shift = terminal"
    "\<And>child child_shift. terminal \<noteq> Comma_Program_Goto child child_shift"
  shows "comma_full_clock_branch program shift support slot =
    [(bits,comma_guard_round_result (comma_guard_terminal terminal))]"
proof (cases terminal)
  case (Comma_Program_Goto child child_shift)
  have impossible: False using assms(4)[of child child_shift] Comma_Program_Goto by simp
  show ?thesis by (rule FalseE[OF impossible])
next
  case (Comma_Program_Exit target target_shift)
  then show ?thesis using assms(1-3)
    by (simp add: comma_full_clock_branch_def comma_boundary_raw_clock_branch_def)
next
  case (Comma_Program_Fork digit target_shift)
  then show ?thesis using assms(1-3)
    by (simp add: comma_full_clock_branch_def comma_boundary_raw_clock_branch_def)
next
  case (Comma_Program_Landmine target_shift)
  then show ?thesis using assms(1-3)
    by (simp add: comma_full_clock_branch_def comma_boundary_raw_clock_branch_def)
next
  case Comma_Program_Invalid
  then show ?thesis using assms(1-3)
    by (simp add: comma_full_clock_branch_def comma_boundary_raw_clock_branch_def)
qed

fun comma_full_fragment_rows where
  "comma_full_fragment_rows (Comma_Source_Goto program shift support) =
    comma_guarded_full_round_rows program shift support"
| "comma_full_fragment_rows (Comma_Source_Decided rows) = rows"

fun comma_full_fragment_select where
  "comma_full_fragment_select phase out (Comma_Source_Goto program shift support) =
    (bit support phase \<and> out = comma_guard_round_result
      (comma_semantic_phase_program_round phase program shift))"
| "comma_full_fragment_select phase out (Comma_Source_Decided rows) = comma_source_select phase out rows"

lemma comma_full_fragment_select_exact:
  assumes "phase < 924"
  shows "comma_source_select phase out (comma_full_fragment_rows item) =
    comma_full_fragment_select phase out item"
  using assms by (cases item) (auto simp: comma_source_select_def comma_full_round_rows_point)

lemma comma_full_insert_select:
  "(comma_full_fragment_select phase out item \<or>
    list_ex (comma_full_fragment_select phase out) items) =
   list_ex (comma_full_fragment_select phase out) (comma_source_insert item items)"
proof (induction items arbitrary: item)
  case Nil then show ?case by (cases item) simp_all
next
  case (Cons a items)
  show ?case by (cases item; cases a)
    (simp_all add: Cons.IH[symmetric] bit_or_iff conj_disj_distribR conj_disj_distribL
      disj_assoc disj_commute disj_left_commute split: if_splits)
qed

lemma comma_full_insert_phase_equiv:
  "comma_guarded_phase_equiv
    (comma_full_fragment_rows item @ concat (map comma_full_fragment_rows items))
    (concat (map comma_full_fragment_rows (comma_source_insert item items)))"
  unfolding comma_guarded_phase_equiv_def
proof (intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have select_nil [simp]: "\<not> comma_source_select phase out []"
    by (simp add: comma_source_select_def)
  have select_list: "comma_source_select phase out (concat (map comma_full_fragment_rows xs)) =
      list_ex (comma_full_fragment_select phase out) xs" for xs
    by (induction xs) (simp_all add: comma_full_fragment_select_exact[OF phase])
  show "(\<exists>g. (g,out) \<in> set (comma_full_fragment_rows item @ concat (map comma_full_fragment_rows items)) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (concat (map comma_full_fragment_rows (comma_source_insert item items))) \<and> bit g phase)"
    using comma_full_insert_select[of phase out item items]
    by (simp only: comma_source_select_def[symmetric] comma_source_select_append select_list
      comma_full_fragment_select_exact[OF phase])
qed

ML \<open>
  val checked = @{thms comma_full_round_bad_projection comma_full_round_rows_point
    comma_full_round_support_union comma_full_round_branches comma_full_branch_empty
    comma_full_branch_goto comma_full_branch_terminal comma_full_fragment_select_exact
    comma_full_insert_select comma_full_insert_phase_equiv};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full source grouped frontier"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "full source frontier uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "full source frontier skips proof" else ();
\<close>
end
