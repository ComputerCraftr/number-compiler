theory Comma_Symbolic_B32_Level1_Rows_00
  imports Comma_Symbolic_B32_Level1_Publisher.Comma_Symbolic_B32_Level1_Publisher
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_00" 0 "comma_guarded_b32_level1_row_00"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_00};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_00" "sparse-dyadic"
    "row00-audit" NONE "row-dependency-audit" (SOME 0) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 0"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_00" "sparse-dyadic"
    "row00-audit" NONE "row-dependency-audit" (SOME 0) "done";
\<close>

end
