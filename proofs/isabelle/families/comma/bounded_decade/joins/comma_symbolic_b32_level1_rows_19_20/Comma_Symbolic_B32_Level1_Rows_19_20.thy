theory Comma_Symbolic_B32_Level1_Rows_19_20
  imports Comma_Symbolic_B32_Level1_Rows_17_18.Comma_Symbolic_B32_Level1_Rows_17_18
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_19_20" 19 "comma_guarded_b32_level1_row_19"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_19_20" 20 "comma_guarded_b32_level1_row_20"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_19};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_19_20" "sparse-dyadic"
    "row19-audit" NONE "row-dependency-audit" (SOME 19) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 19"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_19_20" "sparse-dyadic"
    "row19-audit" NONE "row-dependency-audit" (SOME 19) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_20};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_19_20" "sparse-dyadic"
    "row20-audit" NONE "row-dependency-audit" (SOME 20) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 20"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_19_20" "sparse-dyadic"
    "row20-audit" NONE "row-dependency-audit" (SOME 20) "done";
\<close>

end
