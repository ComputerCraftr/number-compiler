theory Comma_Symbolic_B32_Level2_Lookups
  imports Comma_Symbolic_B32_Level2_Vector.Comma_Symbolic_B32_Level2_Vector
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val owner = Comma_B32_Level_Generic.make ctxt "Comma_Symbolic_B32_Level2_Lookups"
    @{thm comma_guarded_b32_seed_level_zero} @{thm comma_guarded_b32_level_1}
    @{thm comma_b32_level1_receiver_vector_def} 1;
  val results = #lookups owner ();
  val _ = if length results = 46 then () else error "Level2 lookup width is not 46";
  val (_,next) = Local_Theory.note ((Binding.name "comma_guarded_b32_level2_lookups",[]),results) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level2_lookups};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level2 receiver lookups"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
