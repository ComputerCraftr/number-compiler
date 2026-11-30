theory Comma_Symbolic_B32_Base_Row_One_Pilot
  imports Comma_Symbolic_B32_Seed_One.Comma_Symbolic_B32_Seed_One
    Comma_Symbolic_B32_Base_Row_Issuer.Comma_Symbolic_B32_Base_Row_Issuer
begin

text \<open>The source is the original checked class-one seed; no later
Bad class or source portfolio is imported by this pilot.\<close>

local_setup \<open>Comma_B32_Base_Row_Issuer.publish "Comma_Symbolic_B32_Base_Row_One_Pilot" 1
  @{thm comma_guarded_seed_one} NONE\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_1};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 class-one base pilot" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 class-one base pilot"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
