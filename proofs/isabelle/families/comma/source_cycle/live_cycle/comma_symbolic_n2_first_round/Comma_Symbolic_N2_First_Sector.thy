theory Comma_Symbolic_N2_First_Sector
  imports Comma_Source_Action_Writer_Bridge.Comma_Source_Action_Writer_Bridge
begin

ML_file "n2_packet.ML"

text \<open>Check only the first complete sector after the North inlet at
a=2 and phase 10. The arithmetic and continuation are source-issued.\<close>

lemma comma_symbolic_n2_first_sector:
  "comma_source_first_sector 2 10 0 91 =
    (192307691,17,Comma_Next (Comma_Entry 3 0 16))"
proof -
  have headroom: "comma_finite_headroom 2 10 0 91 = 29"
  proof -
    have "comma_finite_headroom_fast 2 10 0 91 = 29"
      by (tactic \<open>Comma_N2_Packet.scope "writer" 2 (simp_tac
        (Comma_Entry_Arithmetic.signed_context @{context} |> Simplifier.add_simps
          @{thms comma_finite_headroom_fast_def comma_finite_period_fast_def
            comma_power_residue_fast_def comma_power_table_def
            comma_compiled_short_period_facts nth_Cons'}) 1)\<close>)
    then show ?thesis using comma_finite_headroom_fast_correct[of 2 10 0 91] by simp
  qed
  have period: "comma_finite_period 2 1 = 260"
  proof -
    have "comma_finite_period_fast 2 1 = 260"
      by (tactic \<open>Comma_N2_Packet.scope "writer" 2 (simp_tac
        (Comma_Entry_Arithmetic.natural_context @{context} |> Simplifier.add_simps
          @{thms comma_finite_period_fast_def nth_Cons'}) 1)\<close>)
    then show ?thesis using comma_finite_period_fast_correct[of 2 1] by simp
  qed
  have cycle: "comma_cycle_length 2 = 5"
    using comma_cycle_length_fast_correct[of 2]
    by (simp add: comma_cycle_length_fast_def)
  have residual: "comma_near_residual_count 4 2 1 27 = (1,15)"
    by (tactic \<open>Comma_N2_Packet.scope "writer" 2 (
      let
        val ctxt = @{context};
        val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt;
        fun residual_step n = Simplifier.simplify arithmetic
          (Drule.infer_instantiate ctxt
            [(("k",0), Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} n))]
            @{thm comma_near_residual_count.simps(2)});
      in simp_tac (arithmetic |> Simplifier.add_simps (map residual_step [2,3])) 1 end)
    \<close>)
  have near: "comma_near_closed_germ 2 29 = (1,17)"
    by (tactic \<open>Comma_N2_Packet.scope "writer" 2 (simp_tac
      (Comma_Entry_Arithmetic.natural_context @{context} |> Simplifier.add_simps
        @{thms comma_near_closed_germ_def comma_cycle_length_fast_def
          comma_finite_period_fast_def nth_Cons' residual}) 1)\<close>)
  show ?thesis
    by (tactic \<open>Comma_N2_Packet.scope "writer" 2 (simp_tac
      (Comma_Entry_Arithmetic.natural_context @{context} |> Simplifier.add_simps
        @{thms comma_source_first_sector_def comma_near_control_formula
          headroom period cycle near power_numeral_even power_numeral_odd power_one_right}) 1)\<close>)
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_first_sector};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "N2 first source sector" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 sector";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 sector" else ();
\<close>

end
