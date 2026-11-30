theory Comma_Symbolic_B32_Level1_Row_03
  imports Comma_Symbolic_B32_Level1_Rows_01.Comma_Symbolic_B32_Level1_Rows_01
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val owner = Comma_B32_Level1_Issuer.make ctxt "Comma_Symbolic_B32_Level1_Row_03"
    @{thm comma_guarded_b32_seed_level_zero} @{thm comma_guarded_b32_level_0}
    @{thm comma_b32_level0_receiver_vector_def};
  val result = #row owner
    @{thms comma_guarded_b32_level1_all_lookups comma_guarded_b32_level1_rotations_0 comma_guarded_b32_level1_rotations_1} 3;
  val (_,next) = Local_Theory.note ((Binding.name "comma_guarded_b32_level1_row_03",[]),[result]) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_row_03};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row 3"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
