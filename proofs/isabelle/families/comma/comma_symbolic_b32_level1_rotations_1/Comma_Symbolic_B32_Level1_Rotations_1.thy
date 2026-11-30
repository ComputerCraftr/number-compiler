theory Comma_Symbolic_B32_Level1_Rotations_1
  imports Comma_Symbolic_B32_Level1_Rotations_0.Comma_Symbolic_B32_Level1_Rotations_0
    Comma_Symbolic_B32_Level1_Issuer.Comma_Symbolic_B32_Level1_Issuer
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val facts = Comma_B32_Level1_Issuer.rotation_shard ctxt "Comma_Symbolic_B32_Level1_Rotations_1"
    @{thms comma_guarded_b32_level1_all_lookups}
    @{thms comma_guarded_b32_row2_rotations_0 comma_guarded_b32_row2_rotations_1} 1 2;
  val (_,next) = Local_Theory.note ((Binding.name "comma_guarded_b32_level1_rotations_1",[]),facts) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_rotations_1};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rotations_1"
    "sparse-ledger" "rotation-audit-1" NONE "rotation-dependency-audit" (SOME 0) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "All Level1 exact rotation shard 1"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Rotations_1"
    "sparse-ledger" "rotation-audit-1" NONE "rotation-dependency-audit" (SOME 0) "done";
\<close>
end
