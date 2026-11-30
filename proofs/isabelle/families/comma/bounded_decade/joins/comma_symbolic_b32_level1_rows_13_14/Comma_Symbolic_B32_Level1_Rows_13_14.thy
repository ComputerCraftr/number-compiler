theory Comma_Symbolic_B32_Level1_Rows_13_14
  imports Comma_Symbolic_B32_Level1_Rows_11_12.Comma_Symbolic_B32_Level1_Rows_11_12
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_13_14" 13 "comma_guarded_b32_level1_row_13"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_13_14" 14 "comma_guarded_b32_level1_row_14"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_13};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_13_14" "sparse-dyadic"
    "row13-audit" NONE "row-dependency-audit" (SOME 13) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 13"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_13_14" "sparse-dyadic"
    "row13-audit" NONE "row-dependency-audit" (SOME 13) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_14};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_13_14" "sparse-dyadic"
    "row14-audit" NONE "row-dependency-audit" (SOME 14) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 14"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_13_14" "sparse-dyadic"
    "row14-audit" NONE "row-dependency-audit" (SOME 14) "done";
\<close>

end
