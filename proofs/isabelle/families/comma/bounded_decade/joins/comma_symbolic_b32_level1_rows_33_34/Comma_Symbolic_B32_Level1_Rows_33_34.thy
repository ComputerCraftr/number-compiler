theory Comma_Symbolic_B32_Level1_Rows_33_34
  imports Comma_Symbolic_B32_Level1_Rows_31_32.Comma_Symbolic_B32_Level1_Rows_31_32
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_33_34" 33 "comma_guarded_b32_level1_row_33"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_33_34" 34 "comma_guarded_b32_level1_row_34"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_33};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_33_34" "sparse-dyadic"
    "row33-audit" NONE "row-dependency-audit" (SOME 33) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 33"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_33_34" "sparse-dyadic"
    "row33-audit" NONE "row-dependency-audit" (SOME 33) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_34};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_33_34" "sparse-dyadic"
    "row34-audit" NONE "row-dependency-audit" (SOME 34) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 34"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_33_34" "sparse-dyadic"
    "row34-audit" NONE "row-dependency-audit" (SOME 34) "done";
\<close>

end
