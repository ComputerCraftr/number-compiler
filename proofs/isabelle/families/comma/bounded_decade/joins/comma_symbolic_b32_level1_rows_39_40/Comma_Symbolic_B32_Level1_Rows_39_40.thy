theory Comma_Symbolic_B32_Level1_Rows_39_40
  imports Comma_Symbolic_B32_Level1_Rows_37_38.Comma_Symbolic_B32_Level1_Rows_37_38
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_39_40" 39 "comma_guarded_b32_level1_row_39"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_39_40" 40 "comma_guarded_b32_level1_row_40"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_39};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_39_40" "sparse-dyadic"
    "row39-audit" NONE "row-dependency-audit" (SOME 39) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 39"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_39_40" "sparse-dyadic"
    "row39-audit" NONE "row-dependency-audit" (SOME 39) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_40};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_39_40" "sparse-dyadic"
    "row40-audit" NONE "row-dependency-audit" (SOME 40) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 40"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_39_40" "sparse-dyadic"
    "row40-audit" NONE "row-dependency-audit" (SOME 40) "done";
\<close>

end
