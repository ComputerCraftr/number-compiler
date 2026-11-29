theory Comma_Symbolic_B32_Sparse_Join
  imports Comma_Source_Guarded_Join.Comma_Source_Bad_Guard
begin

unbundle bit_operations_syntax

text \<open>Small source-join receipts for literal bad rows. These equations preserve
ordered cells and obtain every guard from the existing checked mask operators.\<close>

lemma comma_sparse_receiver_nil:
  "comma_guarded_receiver n incoming [] = []"
  by (simp add: comma_guarded_receiver_def)

lemma comma_sparse_receiver_cons:
  "comma_guarded_receiver n incoming ((guard,result) # rest) =
    (if incoming AND comma_rotate_phase n guard = 0 then []
     else [(incoming AND comma_rotate_phase n guard, comma_guard_lift_stop n result)]) @
    comma_guarded_receiver n incoming rest"
  by (simp add: comma_guarded_receiver_def)

lemma comma_sparse_join_nil:
  "comma_guarded_decade_join n [] right = []"
  by (simp add: comma_guarded_decade_join_def)

lemma comma_sparse_join_live:
  "comma_guarded_decade_join n ((guard,Comma_Guarded_Live child) # rest) right =
    comma_guarded_receiver n guard (right child) @ comma_guarded_decade_join n rest right"
  by (simp add: comma_guarded_decade_join_def)

lemma comma_sparse_join_invalid:
  "comma_guarded_decade_join n ((guard,Comma_Guarded_Invalid) # rest) right =
    (guard,Comma_Guarded_Invalid) # comma_guarded_decade_join n rest right"
  by (simp add: comma_guarded_decade_join_def)

ML \<open>
  val checked = @{thms comma_sparse_receiver_nil comma_sparse_receiver_cons
    comma_sparse_join_nil comma_sparse_join_live comma_sparse_join_invalid};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse source join receipts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths @
      ["Comma_C1_", "comma_c1_", "comma_round_close"]) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "sparse source join depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "sparse source join contains skipped proofs" else ();
\<close>
end
