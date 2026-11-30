theory Comma_Symbolic_B32_Level1_Publisher
  imports Comma_Symbolic_B32_Level1_Rotations_1.Comma_Symbolic_B32_Level1_Rotations_1
    Comma_Symbolic_B32_Factored_Row2_Pilot.Comma_Symbolic_B32_Factored_Row2_Pilot
begin

ML_file "level1_publisher.ML"

ML \<open>
  val checked = @{thms comma_guarded_b32_factored_row2_pilot};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Level1 publisher authorities"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
