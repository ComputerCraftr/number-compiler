theory Comma_Bounded_Decade_Regression
  imports Comma_Symbolic_B32_Level1_Assembly.Comma_Symbolic_B32_Level1_Assembly
begin

text \<open>Bounded-decade regression evidence only. These checked rows and
first-stop semantics are not a production liveness or export authority.\<close>

lemma comma_bounded_decade_regression_first_stop:
  assumes phase: "phase < 924"
    and stop: "comma_guarded_source_action 1 cid phase = Comma_Guarded_Stop elapsed terminal"
  shows "elapsed < 2 \<and> (\<exists>c. comma_guarded_source_prefix elapsed cid phase = Some c \<and>
    comma_guarded_source_action 0 c ((phase+elapsed) mod 924) = Comma_Guarded_Stop 0 terminal)"
  using comma_guarded_source_prefix_exact[where k=1 and cid=cid, OF phase] stop by simp

ML \<open>
  val seed = @{thm comma_guarded_b32_seed_level_zero};
  val level0 = @{thm comma_guarded_b32_level_0};
  val level1 = @{thm comma_guarded_b32_level_1};
  val seeds = (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of seed)) of
      (head,[relation,rows,actual]) =>
        if head aconv @{term "list_all2 :: (comma_guarded_row \<Rightarrow> comma_guarded_row \<Rightarrow> bool)
          \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list \<Rightarrow> bool"}
          andalso relation aconv @{term comma_guarded_phase_equiv}
          andalso actual aconv @{term "comma_guarded_bad_levels 0"}
        then rows else error "foreign bounded seed relation"
    | _ => error "foreign bounded seed shape");
  val _ = if length (HOLogic.dest_list seeds) = 46 then () else error "bounded seed width differs";
  fun check_level (level, receipt) =
    let
      val expected = @{term comma_sparse_levels} $ HOLogic.mk_number @{typ nat} level $ seeds;
      val actual = Thm.term_of (Thm.lhs_of receipt);
      val rows = HOLogic.dest_list (Thm.term_of (Thm.rhs_of receipt));
    in
      if actual aconv expected andalso length rows = 46 then ()
      else error "bounded decade level differs from its checked seed or width"
    end;
  val _ = List.app check_level [(0,level0),(1,level1)];
  val checked = @{thms comma_guarded_b32_seed_level_zero comma_guarded_b32_level_0
    comma_guarded_b32_level_1 comma_bounded_decade_regression_first_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Bounded decade regression"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
