theory Comma_Symbolic_Boundary_Raw_Branches
  imports Comma_Symbolic_Boundary_Round_Guards.Comma_Symbolic_Boundary_Round_Guards
    Comma_Symbolic_B32_Clock.Comma_Symbolic_B32_Clock
begin

unbundle bit_operations_syntax

definition comma_boundary_raw_clock_branch ::
  "comma_semantic_port_program \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> comma_round_result) list" where
  "comma_boundary_raw_clock_branch program shift support slot =
    (let guard = support AND comma_guard_residue (comma_guard_program_period program) slot
     in if guard = 0 then [] else
       (case comma_phase_program_step_at program slot shift of
         Comma_Program_Goto child child_shift \<Rightarrow> comma_guarded_round_rows child child_shift guard
       | terminal \<Rightarrow> [(guard,comma_guard_terminal terminal)]))"

lemma comma_boundary_raw_round_branches:
  "comma_guarded_round_rows program shift support =
    concat (map (comma_boundary_raw_clock_branch program shift support)
      [0..<comma_guard_program_period program])"
  apply (subst comma_guarded_round_rows.simps)
  apply (rule arg_cong[where f=concat])
  apply (rule map_cong[OF refl])
  apply (simp only: comma_boundary_raw_clock_branch_def)
  done

lemma comma_boundary_raw_branch_empty:
  assumes "support AND comma_guard_residue (comma_guard_program_period program) slot = 0"
  shows "comma_boundary_raw_clock_branch program shift support slot = []"
  using assms by (simp add: comma_boundary_raw_clock_branch_def)

lemma comma_boundary_raw_branch_goto:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Goto child child_shift"
  shows "comma_boundary_raw_clock_branch program shift support slot = comma_guarded_round_rows child child_shift bits"
  using assms by (simp add: comma_boundary_raw_clock_branch_def)

lemma comma_boundary_raw_branch_exit:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Exit target target_shift"
  shows "comma_boundary_raw_clock_branch program shift support slot =
    [(bits,Comma_Round_Cross (comma_shift_position target_shift target))]"
  using assms by (simp add: comma_boundary_raw_clock_branch_def)

lemma comma_boundary_raw_branch_fork:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Fork digit target_shift"
  shows "comma_boundary_raw_clock_branch program shift support slot = [(bits,Comma_Round_Fork digit target_shift)]"
  using assms by (simp add: comma_boundary_raw_clock_branch_def)

lemma comma_boundary_raw_branch_landmine:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Landmine target_shift"
  shows "comma_boundary_raw_clock_branch program shift support slot = [(bits,Comma_Round_Landmine target_shift)]"
  using assms by (simp add: comma_boundary_raw_clock_branch_def)

lemma comma_boundary_raw_branch_invalid:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Invalid"
  shows "comma_boundary_raw_clock_branch program shift support slot = [(bits,Comma_Round_Invalid)]"
  using assms by (simp add: comma_boundary_raw_clock_branch_def)

ML \<open>
  val checked = @{thms comma_boundary_raw_round_branches comma_boundary_raw_branch_empty
    comma_boundary_raw_branch_goto comma_boundary_raw_branch_exit comma_boundary_raw_branch_fork
    comma_boundary_raw_branch_landmine comma_boundary_raw_branch_invalid};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary raw source branches"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "boundary raw branches use oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "boundary raw branches skip proof" else ();
\<close>
end
