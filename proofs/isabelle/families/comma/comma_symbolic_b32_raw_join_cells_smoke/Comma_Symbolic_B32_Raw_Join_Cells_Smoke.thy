theory Comma_Symbolic_B32_Raw_Join_Cells_Smoke
  imports Comma_Symbolic_B32_Raw_Join_Cells.Comma_Symbolic_B32_Raw_Join_Cells
begin

ML \<open>
  val ctxt = @{context};
  val session = "Comma_Symbolic_B32_Raw_Join_Cells_Smoke";
  val empty = @{term "[]::comma_guarded_row"};
  val left = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1),(4,Comma_Guarded_Invalid)]::comma_guarded_row"};
  val target = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(8,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val receiver = HOLogic.mk_list @{typ comma_guarded_row} (empty::target::replicate 44 empty);
  val old = #compact_join (Comma_Sparse_Levels.make_full ctxt session) 1 left receiver;
  val candidate = #issue (Comma_B32_Raw_Join_Cells.make ctxt session 0) 1 left receiver;
  val _ = if Thm.term_of (Thm.lhs_of candidate) aconv Thm.term_of (Thm.lhs_of old) andalso
      Thm.term_of (Thm.rhs_of candidate) aconv Thm.term_of (Thm.rhs_of old) then ()
    else error "per-cell raw join changed exact compact output";
  val _ = if null (Thm_Deps.all_oracles [old,candidate]) andalso not (Thm_Deps.has_skip_proof [old,candidate])
    then () else error "raw join fixture uses oracle or skipped proof";
  val checked = @{thms comma_guarded_decade_join_cons_single};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Raw per-cell join fixture"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
