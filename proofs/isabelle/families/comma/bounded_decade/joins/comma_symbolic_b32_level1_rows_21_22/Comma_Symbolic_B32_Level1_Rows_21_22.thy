theory Comma_Symbolic_B32_Level1_Rows_21_22
  imports Comma_Symbolic_B32_Level1_Rows_19_20.Comma_Symbolic_B32_Level1_Rows_19_20
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_21_22" 21 "comma_guarded_b32_level1_row_21"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_21_22" 22 "comma_guarded_b32_level1_row_22"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_21};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_21_22" "sparse-dyadic"
    "row21-audit" NONE "row-dependency-audit" (SOME 21) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 21"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_21_22" "sparse-dyadic"
    "row21-audit" NONE "row-dependency-audit" (SOME 21) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_22};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_21_22" "sparse-dyadic"
    "row22-audit" NONE "row-dependency-audit" (SOME 22) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 22"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_21_22" "sparse-dyadic"
    "row22-audit" NONE "row-dependency-audit" (SOME 22) "done";
\<close>

end
