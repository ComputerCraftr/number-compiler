theory Comma_Symbolic_B32_Level1_Rows_15_16
  imports Comma_Symbolic_B32_Level1_Rows_13_14.Comma_Symbolic_B32_Level1_Rows_13_14
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_15_16" 15 "comma_guarded_b32_level1_row_15"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_15_16" 16 "comma_guarded_b32_level1_row_16"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_15};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_15_16" "sparse-dyadic"
    "row15-audit" NONE "row-dependency-audit" (SOME 15) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 15"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_15_16" "sparse-dyadic"
    "row15-audit" NONE "row-dependency-audit" (SOME 15) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_16};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_15_16" "sparse-dyadic"
    "row16-audit" NONE "row-dependency-audit" (SOME 16) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 16"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_15_16" "sparse-dyadic"
    "row16-audit" NONE "row-dependency-audit" (SOME 16) "done";
\<close>

end
