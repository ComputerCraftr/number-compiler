theory Comma_Symbolic_B32_Level1_Issuer
  imports Comma_Symbolic_B32_Factored_Lookups.Comma_Symbolic_B32_Factored_Lookups
    Comma_Symbolic_B32_Row_Checkpoint.Comma_Symbolic_B32_Row_Checkpoint
begin

ML_file "level1_issuer.ML"

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val owner = Comma_B32_Level1_Issuer.make ctxt "Comma_Symbolic_B32_Level1_Issuer"
    @{thm comma_guarded_b32_seed_level_zero} @{thm comma_guarded_b32_level_0}
    @{thm comma_b32_level0_receiver_vector_def};
  val started = Time.now ();
  val all = #lookups owner @{thms comma_guarded_b32_factored_row2_lookups};
  val _ = if length all = 46 then () else error "all receiver lookup width changed";
  val _ = Comma_Proof_Profile.report ("all Level1 receiver lookups=" ^ Int.toString (length all) ^
    " issue_seconds=" ^ Time.toString (Time.- (Time.now (),started)));
  val noted = Time.now ();
  val (_,next) = Local_Theory.note ((Binding.name "comma_guarded_b32_level1_all_lookups",[]),all) lthy;
  val _ = Comma_Proof_Profile.report ("all Level1 lookup note_seconds=" ^ Time.toString (Time.- (Time.now (),noted)));
in next end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level1_all_lookups};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Issuer"
    "sparse-ledger" "all-lookup-audit" NONE "lookup-dependency-audit" (SOME 0) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "All Level1 exact receiver lookups"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Level1_Issuer"
    "sparse-ledger" "all-lookup-audit" NONE "lookup-dependency-audit" (SOME 0) "done";
\<close>
end
