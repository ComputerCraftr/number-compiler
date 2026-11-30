theory Comma_Symbolic_B32_Level1_Rows_01
  imports Comma_Symbolic_B32_Level1_Rows_00.Comma_Symbolic_B32_Level1_Rows_00
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_01" 1 "comma_guarded_b32_level1_row_01"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_01};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_01" "sparse-dyadic"
    "row01-audit" NONE "row-dependency-audit" (SOME 1) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 1"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_01" "sparse-dyadic"
    "row01-audit" NONE "row-dependency-audit" (SOME 1) "done";
\<close>

end
