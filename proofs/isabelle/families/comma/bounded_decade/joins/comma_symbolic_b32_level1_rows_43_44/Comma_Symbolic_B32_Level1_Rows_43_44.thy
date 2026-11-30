theory Comma_Symbolic_B32_Level1_Rows_43_44
  imports Comma_Symbolic_B32_Level1_Rows_41_42.Comma_Symbolic_B32_Level1_Rows_41_42
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_43_44" 43 "comma_guarded_b32_level1_row_43"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_43_44" 44 "comma_guarded_b32_level1_row_44"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_43};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_43_44" "sparse-dyadic"
    "row43-audit" NONE "row-dependency-audit" (SOME 43) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 43"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_43_44" "sparse-dyadic"
    "row43-audit" NONE "row-dependency-audit" (SOME 43) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_44};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_43_44" "sparse-dyadic"
    "row44-audit" NONE "row-dependency-audit" (SOME 44) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 44"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_43_44" "sparse-dyadic"
    "row44-audit" NONE "row-dependency-audit" (SOME 44) "done";
\<close>

end
