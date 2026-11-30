theory Comma_Symbolic_B32_Level1_Rows_37_38
  imports Comma_Symbolic_B32_Level1_Rows_35_36.Comma_Symbolic_B32_Level1_Rows_35_36
begin

local_setup \<open>fn lthy =>
  lthy
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_37_38" 37 "comma_guarded_b32_level1_row_37"
    |> Comma_B32_Level1_Publisher.publish "Comma_Symbolic_B32_Level1_Rows_37_38" 38 "comma_guarded_b32_level1_row_38"
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_37};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_37_38" "sparse-dyadic"
    "row37-audit" NONE "row-dependency-audit" (SOME 37) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 37"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_37_38" "sparse-dyadic"
    "row37-audit" NONE "row-dependency-audit" (SOME 37) "done";
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_38};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_37_38" "sparse-dyadic"
    "row38-audit" NONE "row-dependency-audit" (SOME 38) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 38"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rows_37_38" "sparse-dyadic"
    "row38-audit" NONE "row-dependency-audit" (SOME 38) "done";
\<close>

end
