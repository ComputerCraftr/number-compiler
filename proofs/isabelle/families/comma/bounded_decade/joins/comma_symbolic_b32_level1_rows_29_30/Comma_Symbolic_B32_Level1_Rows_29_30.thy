theory Comma_Symbolic_B32_Level1_Rows_29_30
  imports Comma_Symbolic_B32_Level1_Rows_27_28.Comma_Symbolic_B32_Level1_Rows_27_28
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_29_30" 29 "comma_guarded_b32_level1_row_29"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_29_30" 30 "comma_guarded_b32_level1_row_30"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_29};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_29_30" "sparse-dyadic"
    "row29-audit" NONE "row-dependency-audit" (SOME 29) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 29"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_29_30" "sparse-dyadic"
    "row29-audit" NONE "row-dependency-audit" (SOME 29) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_30};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_29_30" "sparse-dyadic"
    "row30-audit" NONE "row-dependency-audit" (SOME 30) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 30"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_29_30" "sparse-dyadic"
    "row30-audit" NONE "row-dependency-audit" (SOME 30) "done";
\<close>

end
