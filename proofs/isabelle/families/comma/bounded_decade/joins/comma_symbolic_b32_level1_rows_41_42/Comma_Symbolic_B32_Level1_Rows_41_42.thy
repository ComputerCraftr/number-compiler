theory Comma_Symbolic_B32_Level1_Rows_41_42
  imports Comma_Symbolic_B32_Level1_Rows_39_40.Comma_Symbolic_B32_Level1_Rows_39_40
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_41_42" 41 "comma_guarded_b32_level1_row_41"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_41_42" 42 "comma_guarded_b32_level1_row_42"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_41};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_41_42" "sparse-dyadic"
    "row41-audit" NONE "row-dependency-audit" (SOME 41) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 41"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_41_42" "sparse-dyadic"
    "row41-audit" NONE "row-dependency-audit" (SOME 41) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_42};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_41_42" "sparse-dyadic"
    "row42-audit" NONE "row-dependency-audit" (SOME 42) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 42"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_41_42" "sparse-dyadic"
    "row42-audit" NONE "row-dependency-audit" (SOME 42) "done";
\<close>

end
