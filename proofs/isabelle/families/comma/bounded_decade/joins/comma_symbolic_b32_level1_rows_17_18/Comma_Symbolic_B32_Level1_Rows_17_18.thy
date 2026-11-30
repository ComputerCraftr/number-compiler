theory Comma_Symbolic_B32_Level1_Rows_17_18
  imports Comma_Symbolic_B32_Level1_Rows_15_16.Comma_Symbolic_B32_Level1_Rows_15_16
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_17_18" 17 "comma_guarded_b32_level1_row_17"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_17_18" 18 "comma_guarded_b32_level1_row_18"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_17};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_17_18" "sparse-dyadic"
    "row17-audit" NONE "row-dependency-audit" (SOME 17) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 17"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_17_18" "sparse-dyadic"
    "row17-audit" NONE "row-dependency-audit" (SOME 17) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_18};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_17_18" "sparse-dyadic"
    "row18-audit" NONE "row-dependency-audit" (SOME 18) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 18"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_17_18" "sparse-dyadic"
    "row18-audit" NONE "row-dependency-audit" (SOME 18) "done";
\<close>

end
