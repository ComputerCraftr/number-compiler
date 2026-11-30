theory Comma_Symbolic_B32_Level1_Rows_27_28
  imports Comma_Symbolic_B32_Level1_Rows_25_26.Comma_Symbolic_B32_Level1_Rows_25_26
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_27_28" 27 "comma_guarded_b32_level1_row_27"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_27_28" 28 "comma_guarded_b32_level1_row_28"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_27};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_27_28" "sparse-dyadic"
    "row27-audit" NONE "row-dependency-audit" (SOME 27) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 27"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_27_28" "sparse-dyadic"
    "row27-audit" NONE "row-dependency-audit" (SOME 27) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_28};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_27_28" "sparse-dyadic"
    "row28-audit" NONE "row-dependency-audit" (SOME 28) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 28"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_27_28" "sparse-dyadic"
    "row28-audit" NONE "row-dependency-audit" (SOME 28) "done";
\<close>

end
