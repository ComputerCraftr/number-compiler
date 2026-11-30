theory Comma_Symbolic_B32_Level1_Rows_23_24
  imports Comma_Symbolic_B32_Level1_Rows_21_22.Comma_Symbolic_B32_Level1_Rows_21_22
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_23_24" 23 "comma_guarded_b32_level1_row_23"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_23_24" 24 "comma_guarded_b32_level1_row_24"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_23};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_23_24" "sparse-dyadic"
    "row23-audit" NONE "row-dependency-audit" (SOME 23) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 23"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_23_24" "sparse-dyadic"
    "row23-audit" NONE "row-dependency-audit" (SOME 23) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_24};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_23_24" "sparse-dyadic"
    "row24-audit" NONE "row-dependency-audit" (SOME 24) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 24"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_23_24" "sparse-dyadic"
    "row24-audit" NONE "row-dependency-audit" (SOME 24) "done";
\<close>

end
