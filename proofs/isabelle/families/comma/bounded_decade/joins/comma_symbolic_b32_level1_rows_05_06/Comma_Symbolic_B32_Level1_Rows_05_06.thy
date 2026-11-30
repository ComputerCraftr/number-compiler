theory Comma_Symbolic_B32_Level1_Rows_05_06
  imports Comma_Symbolic_B32_Level1_Row_04.Comma_Symbolic_B32_Level1_Row_04
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_05_06" 5 "comma_guarded_b32_level1_row_05"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_05_06" 6 "comma_guarded_b32_level1_row_06"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_05};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_05_06"
    "sparse-dyadic" "row05-audit" NONE "row-dependency-audit" (SOME 5) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 5"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_05_06"
    "sparse-dyadic" "row05-audit" NONE "row-dependency-audit" (SOME 5) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_06};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_05_06"
    "sparse-dyadic" "row06-audit" NONE "row-dependency-audit" (SOME 6) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 6"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_05_06"
    "sparse-dyadic" "row06-audit" NONE "row-dependency-audit" (SOME 6) "done";
\<close>
end
