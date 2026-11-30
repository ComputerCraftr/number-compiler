theory Comma_Symbolic_B32_Level1_Rows_35_36
  imports Comma_Symbolic_B32_Level1_Rows_33_34.Comma_Symbolic_B32_Level1_Rows_33_34
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_35_36" 35 "comma_guarded_b32_level1_row_35"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_35_36" 36 "comma_guarded_b32_level1_row_36"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_35};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_35_36" "sparse-dyadic"
    "row35-audit" NONE "row-dependency-audit" (SOME 35) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 35"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_35_36" "sparse-dyadic"
    "row35-audit" NONE "row-dependency-audit" (SOME 35) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_36};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_35_36" "sparse-dyadic"
    "row36-audit" NONE "row-dependency-audit" (SOME 36) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 36"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_35_36" "sparse-dyadic"
    "row36-audit" NONE "row-dependency-audit" (SOME 36) "done";
\<close>

end
