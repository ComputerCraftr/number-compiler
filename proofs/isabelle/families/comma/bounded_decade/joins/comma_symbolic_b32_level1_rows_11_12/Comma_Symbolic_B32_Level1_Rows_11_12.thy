theory Comma_Symbolic_B32_Level1_Rows_11_12
  imports Comma_Symbolic_B32_Level1_Rows_09_10.Comma_Symbolic_B32_Level1_Rows_09_10
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_11_12" 11 "comma_guarded_b32_level1_row_11"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_11_12" 12 "comma_guarded_b32_level1_row_12"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_11};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_11_12" "sparse-dyadic"
    "row11-audit" NONE "row-dependency-audit" (SOME 11) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 11"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_11_12" "sparse-dyadic"
    "row11-audit" NONE "row-dependency-audit" (SOME 11) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_12};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_11_12" "sparse-dyadic"
    "row12-audit" NONE "row-dependency-audit" (SOME 12) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 12"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_11_12" "sparse-dyadic"
    "row12-audit" NONE "row-dependency-audit" (SOME 12) "done";
\<close>

end
