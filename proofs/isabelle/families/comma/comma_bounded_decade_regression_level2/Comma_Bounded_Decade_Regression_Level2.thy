theory Comma_Bounded_Decade_Regression_Level2
  imports Comma_Symbolic_B32_Level2_Lookups.Comma_Symbolic_B32_Level2_Lookups
begin

text \<open>Local diagnostics for already issued Level2 receiver lookups. This
fixture does not publish a level, prove termination, or admit an artifact.\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level2_lookups};
  val _ = if length checked = 46 then () else error "bounded Level2 lookup width differs";
  fun check_lookup (index, receipt) =
    let
      val expected = @{term comma_sparse_receive} $ @{term comma_b32_level1_receiver_vector} $
        HOLogic.mk_number @{typ nat} (IntInf.fromInt index);
      val actual = Thm.term_of (Thm.lhs_of receipt);
      val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of receipt)));
    in if actual aconv expected then () else error "bounded Level2 lookup order differs" end;
  val _ = List.app check_lookup (map_index I checked);
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Bounded Level2 diagnostics"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
