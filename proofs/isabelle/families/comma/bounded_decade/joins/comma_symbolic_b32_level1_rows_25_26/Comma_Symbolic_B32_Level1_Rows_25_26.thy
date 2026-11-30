theory Comma_Symbolic_B32_Level1_Rows_25_26
  imports Comma_Symbolic_B32_Level1_Rows_23_24.Comma_Symbolic_B32_Level1_Rows_23_24
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_25_26" 25 "comma_guarded_b32_level1_row_25"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_25_26" 26 "comma_guarded_b32_level1_row_26"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_25};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_25_26" "sparse-dyadic"
    "row25-audit" NONE "row-dependency-audit" (SOME 25) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 25"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_25_26" "sparse-dyadic"
    "row25-audit" NONE "row-dependency-audit" (SOME 25) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_26};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_25_26" "sparse-dyadic"
    "row26-audit" NONE "row-dependency-audit" (SOME 26) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 26"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_25_26" "sparse-dyadic"
    "row26-audit" NONE "row-dependency-audit" (SOME 26) "done";
\<close>

end
