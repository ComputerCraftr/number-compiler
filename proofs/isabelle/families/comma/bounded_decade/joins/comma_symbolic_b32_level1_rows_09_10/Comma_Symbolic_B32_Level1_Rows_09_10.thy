theory Comma_Symbolic_B32_Level1_Rows_09_10
  imports Comma_Symbolic_B32_Level1_Rows_07_08.Comma_Symbolic_B32_Level1_Rows_07_08
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_09_10" 9 "comma_guarded_b32_level1_row_09"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_09_10" 10 "comma_guarded_b32_level1_row_10"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_09};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_09_10" "sparse-dyadic"
    "row09-audit" NONE "row-dependency-audit" (SOME 9) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 9"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_09_10" "sparse-dyadic"
    "row09-audit" NONE "row-dependency-audit" (SOME 9) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_10};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_09_10" "sparse-dyadic"
    "row10-audit" NONE "row-dependency-audit" (SOME 10) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 10"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_09_10" "sparse-dyadic"
    "row10-audit" NONE "row-dependency-audit" (SOME 10) "done";
\<close>

end
