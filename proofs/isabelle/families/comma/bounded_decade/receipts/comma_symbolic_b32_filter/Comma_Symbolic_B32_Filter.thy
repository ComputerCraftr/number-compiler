theory Comma_Symbolic_B32_Filter
  imports Comma_Symbolic_B32_Contract.Comma_Symbolic_B32_Contract
begin

unbundle bit_operations_syntax

text \<open>This projection discards completed Stop rows as soon as a local
clock branch issues its typed source action. Live and Invalid remain exact,
including their phase support. The unprojected source rows continue to own
terminal labels and elapsed output.\<close>

definition comma_guarded_bad_round_rows ::
  "comma_semantic_port_program \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> comma_guarded_decade) list" where
  "comma_guarded_bad_round_rows program shift support =
    comma_guarded_bad_rows
      (map (\<lambda>(guard,out). (guard,comma_guard_round_result out))
        (comma_guarded_round_rows program shift support))"

lemma comma_guarded_bad_round_rows_unfold:
  "comma_guarded_bad_round_rows program shift support =
    concat (map (\<lambda>slot.
      let guard = support AND comma_guard_residue (comma_guard_program_period program) slot
      in if guard=0 then [] else
        (case comma_phase_program_step_at program slot shift of
          Comma_Program_Goto child child_shift \<Rightarrow>
            comma_guarded_bad_round_rows child child_shift guard
        | terminal \<Rightarrow>
            (let result = comma_guard_round_result (comma_guard_terminal terminal)
             in if comma_guarded_bad result then [(guard,result)] else [])))
      [0..<comma_guard_program_period program])"
  unfolding comma_guarded_bad_round_rows_def comma_guarded_bad_rows_def
  apply (subst comma_guarded_round_rows.simps)
  apply (simp only: map_concat filter_concat map_map)
  apply (rule arg_cong[where f=concat])
  apply (rule map_cong[OF refl])
  apply (simp add: Let_def split: comma_phase_program_step.splits prod.splits if_splits)
  done

lemma comma_guarded_bad_atom_from_round:
  "comma_guarded_bad_rows (comma_guarded_decade_atom cid) =
    (case comma_semantic_phase_program_for_class cid of
      None \<Rightarrow> comma_guarded_invalid_rows
    | Some program \<Rightarrow> comma_guarded_bad_round_rows program 0 (mask 924))"
  by (cases "comma_semantic_phase_program_for_class cid")
    (simp_all add: comma_guarded_decade_atom_def comma_guarded_bad_round_rows_def
      comma_guarded_invalid_rows_def comma_guarded_bad_rows_def)

ML \<open>
  val checked = @{thms comma_guarded_bad_round_rows_unfold comma_guarded_bad_atom_from_round};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Filtered source bad guards" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in bad guard filter";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped bad guard filter" else ();
\<close>
end
