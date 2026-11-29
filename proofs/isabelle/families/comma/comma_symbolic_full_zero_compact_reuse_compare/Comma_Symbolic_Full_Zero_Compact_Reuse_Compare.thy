theory Comma_Symbolic_Full_Zero_Compact_Reuse_Compare
  imports Comma_Symbolic_Full_Zero_Compact_Reuse_Pilot.Comma_Symbolic_Full_Zero_Compact_Reuse_Pilot
    Comma_Symbolic_Full_Source_Zero_Compact_Pilot.Comma_Symbolic_Full_Source_Zero_Compact_Pilot
begin

ML \<open>
  val old = List.last @{thms comma_guarded_full_class_zero_compact_pilot};
  val reused = List.last @{thms comma_guarded_full_zero_compact_reuse};
  val _ = if Thm.term_of (Thm.lhs_of old) aconv Thm.term_of (Thm.lhs_of reused) andalso
      Thm.term_of (Thm.rhs_of old) aconv Thm.term_of (Thm.rhs_of reused) then ()
    else error "reused full zero compact differs from full checked compaction";
  val checked = @{thms comma_guarded_full_class_zero_compact_pilot comma_guarded_full_zero_compact_reuse};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full zero compact comparison"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "full zero compact comparison uses oracle or skipped proof";
\<close>
end
