theory Comma_Symbolic_B32_Level1_Rows_31_32
  imports Comma_Symbolic_B32_Level1_Rows_29_30.Comma_Symbolic_B32_Level1_Rows_29_30
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_31_32" 31 "comma_guarded_b32_level1_row_31"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_31_32" 32 "comma_guarded_b32_level1_row_32"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_31};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_31_32" "sparse-dyadic"
    "row31-audit" NONE "row-dependency-audit" (SOME 31) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 31"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_31_32" "sparse-dyadic"
    "row31-audit" NONE "row-dependency-audit" (SOME 31) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_32};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_31_32" "sparse-dyadic"
    "row32-audit" NONE "row-dependency-audit" (SOME 32) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 32"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_31_32" "sparse-dyadic"
    "row32-audit" NONE "row-dependency-audit" (SOME 32) "done";
\<close>

end
