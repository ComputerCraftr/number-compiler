theory Comma_Symbolic_B32_Row2_Rotations_1
  imports Comma_Symbolic_B32_Row2_Rotations_0.Comma_Symbolic_B32_Row2_Rotations_0
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val session = "Comma_Symbolic_B32_Row2_Rotations_1";
  val issuer = Comma_B32_Raw_Join_Cells.make_shared ctxt session;
  val lookups = @{thms comma_guarded_b32_factored_row2_lookups};
  fun guards fact = map (fst o HOLogic.dest_prod) (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact)));
  val words = Termtab.dest (fold (fn t => Termtab.update (t,())) (maps guards lookups) Termtab.empty) |> map fst;
  val halfway = (length words + 1) div 2;
  val chosen = drop halfway words;
  val stages = Comma_Proof_Profile.make_stage_totals "row2_rotation_1" ["issue"];
  val rotations = Comma_Proof_Profile.semantic_scope session "sparse-ledger" (SOME 2) NONE
    "rotation-precompute" (fn _ => Comma_Proof_Profile.time_stage stages "issue" (fn () =>
      map (#rotation_fact issuer 1) chosen));
  val _ = Comma_Proof_Profile.report ("row2 rotation shard=1 words=" ^ Int.toString (length rotations) ^
    " total_words=" ^ Int.toString (length words) ^ " " ^ Comma_Proof_Profile.stage_profile_stats stages);
  val begun = Time.now ();
  val (_,lthy') = Local_Theory.note ((Binding.name "comma_guarded_b32_row2_rotations_1",[]),rotations) lthy;
  val _ = Comma_Proof_Profile.report ("row2 rotation shard=1 note_seconds=" ^ Time.toString (Time.- (Time.now (), begun)));
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_row2_rotations_1};
  val begun = Time.now ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 row2 ledger shard"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.report ("row2 shard audit_seconds=" ^ Time.toString (Time.- (Time.now (), begun)));
\<close>
end
