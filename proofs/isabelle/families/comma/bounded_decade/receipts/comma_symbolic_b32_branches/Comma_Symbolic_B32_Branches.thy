theory Comma_Symbolic_B32_Branches
  imports Comma_Symbolic_B32_Atoms.Comma_Symbolic_B32_Atoms
    Comma_Symbolic_B32_Clock.Comma_Symbolic_B32_Clock
begin

unbundle bit_operations_syntax

text \<open>A guarded source row is assembled from local-clock branches. Each
branch consumes its own exact guard intersection and typed source step. These
rules preserve source identity and require no whole-row evaluation.\<close>

definition comma_guarded_bad_clock_branch ::
  "comma_semantic_port_program \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> comma_guarded_decade) list" where
  "comma_guarded_bad_clock_branch program shift support slot =
    (let guard = support AND comma_guard_residue (comma_guard_program_period program) slot
     in if guard=0 then [] else
       (case comma_phase_program_step_at program slot shift of
         Comma_Program_Goto child child_shift \<Rightarrow>
           comma_guarded_bad_round_rows child child_shift guard
       | terminal \<Rightarrow>
           (let result = comma_guard_round_result (comma_guard_terminal terminal)
            in if comma_guarded_bad result then [(guard,result)] else [])))"

lemma comma_guarded_bad_round_branches:
  "comma_guarded_bad_round_rows program shift support =
    concat (map (comma_guarded_bad_clock_branch program shift support)
      [0..<comma_guard_program_period program])"
  apply (subst comma_guarded_bad_round_rows_unfold)
  apply (rule arg_cong[where f=concat])
  apply (rule map_cong[OF refl])
  apply (simp only: comma_guarded_bad_clock_branch_def)
  done

lemma comma_guarded_bad_branch_empty:
  assumes "support AND comma_guard_residue (comma_guard_program_period program) slot = 0"
  shows "comma_guarded_bad_clock_branch program shift support slot = []"
  using assms by (simp add: comma_guarded_bad_clock_branch_def)

lemma comma_guarded_bad_branch_goto:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Goto child child_shift"
  shows "comma_guarded_bad_clock_branch program shift support slot =
    comma_guarded_bad_round_rows child child_shift bits"
  using assms by (simp add: comma_guarded_bad_clock_branch_def)

lemma comma_guarded_bad_branch_exit:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Exit target target_shift"
  shows "comma_guarded_bad_clock_branch program shift support slot =
    (let result = comma_guard_round_result (comma_guard_terminal (Comma_Program_Exit target target_shift))
     in if comma_guarded_bad result then [(bits,result)] else [])"
  using assms by (simp add: comma_guarded_bad_clock_branch_def)

lemma comma_guarded_bad_branch_fork:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Fork digit target_shift"
  shows "comma_guarded_bad_clock_branch program shift support slot =
    (let result = comma_guard_round_result (comma_guard_terminal (Comma_Program_Fork digit target_shift))
     in if comma_guarded_bad result then [(bits,result)] else [])"
  using assms by (simp add: comma_guarded_bad_clock_branch_def)

lemma comma_guarded_bad_branch_landmine:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Landmine target_shift"
  shows "comma_guarded_bad_clock_branch program shift support slot =
    (let result = comma_guard_round_result (comma_guard_terminal (Comma_Program_Landmine target_shift))
     in if comma_guarded_bad result then [(bits,result)] else [])"
  using assms by (simp add: comma_guarded_bad_clock_branch_def)

lemma comma_guarded_bad_branch_invalid:
  assumes guard: "support AND comma_guard_residue (comma_guard_program_period program) slot = bits"
    and active: "bits \<noteq> 0"
    and source: "comma_phase_program_step_at program slot shift = Comma_Program_Invalid"
  shows "comma_guarded_bad_clock_branch program shift support slot = [(bits,Comma_Guarded_Invalid)]"
  using assms by (simp add: comma_guarded_bad_clock_branch_def comma_guard_round_result_def)

ML \<open>
  val checked = @{thms comma_guarded_bad_round_branches comma_guarded_bad_branch_empty
    comma_guarded_bad_branch_goto
    comma_guarded_bad_branch_exit comma_guarded_bad_branch_fork
    comma_guarded_bad_branch_landmine comma_guarded_bad_branch_invalid};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Guarded local source branches"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "guarded source branches depend on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "guarded source branches contain skipped proofs" else ();
\<close>
end
