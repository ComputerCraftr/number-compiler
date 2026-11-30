theory Comma_Symbolic_B32_Level1_Rows_45
  imports Comma_Symbolic_B32_Level1_Rows_43_44.Comma_Symbolic_B32_Level1_Rows_43_44
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_45" 45 "comma_guarded_b32_level1_row_45"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_45};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_45" "sparse-dyadic"
    "row45-audit" NONE "row-dependency-audit" (SOME 45) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 45"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_45" "sparse-dyadic"
    "row45-audit" NONE "row-dependency-audit" (SOME 45) "done";
\<close>

end
