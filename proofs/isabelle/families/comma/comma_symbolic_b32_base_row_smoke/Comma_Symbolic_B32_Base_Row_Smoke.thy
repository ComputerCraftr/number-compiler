theory Comma_Symbolic_B32_Base_Row_Smoke
  imports Comma_Symbolic_B32_Dyadic.Comma_Symbolic_B32_Dyadic
begin

ML \<open>
  val ctxt = @{context};
  val empty = @{term "[]::comma_guarded_row"};
  val distinct = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val repeated = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(8,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val seeds = HOLogic.mk_list @{typ comma_guarded_row} (distinct :: repeated :: replicate 44 empty);
  val result = #base (Comma_Sparse_Levels.make_full ctxt "Comma_Symbolic_B32_Base_Row_Smoke") seeds;
  val rows = HOLogic.dest_list (Thm.term_of (Thm.rhs_of result));
  val first = @{term "[(2,Comma_Guarded_Live 1),(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2))]::comma_guarded_row"};
  val second = @{term "[(12,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val _ = if length rows = 46 andalso hd rows aconv first andalso nth rows 1 aconv second
      andalso forall (fn row => row aconv empty) (drop 2 rows) then ()
    else error "row-compacted base changed merge or class order";
  val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
    then () else error "row-compacted base uses oracle or skipped proof";
  val checked = @{thms comma_sparse_compact_equiv comma_sparse_levels.simps};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse base input rules"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
