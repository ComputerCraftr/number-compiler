theory Comma_Symbolic_B32_Level1_Rows_07_08
  imports Comma_Symbolic_B32_Level1_Rows_05_06.Comma_Symbolic_B32_Level1_Rows_05_06
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_07_08" 7 "comma_guarded_b32_level1_row_07"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_07_08" 8 "comma_guarded_b32_level1_row_08"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_07};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_07_08" "sparse-dyadic"
    "row07-audit" NONE "row-dependency-audit" (SOME 7) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 7"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_07_08" "sparse-dyadic"
    "row07-audit" NONE "row-dependency-audit" (SOME 7) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_08};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_07_08" "sparse-dyadic"
    "row08-audit" NONE "row-dependency-audit" (SOME 8) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 8"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_07_08" "sparse-dyadic"
    "row08-audit" NONE "row-dependency-audit" (SOME 8) "done";
\<close>

end
