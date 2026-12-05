structure Comma_Representative_Summary_Checker =
struct
  fun range ctxt (engine: Comma_Decade_Summary_Kernel.engine) height terminal (lo,hi) =
    let
      val _ = if 0 <= lo andalso lo < hi andalso hi <= 924 then ()
        else error "Representative summary phase range is outside its admitted domain"
      fun nat n = HOLogic.mk_number @{typ nat} n
      val proposition = HOLogic.mk_Trueprop
        (@{term comma_representative_summary_range} $ height $ terminal $ nat lo $ nat hi)
      val evaluation = #context engine |> Simplifier.add_simps
        @{thms comma_representative_summary_range_def comma_summary_orbit_state.simps
          comma_offset_representative_def comma_offset_representatives_def
          comma_offset_orbit_def comma_digit_orbit_sum_def comp_apply
          power2_eq_square list_all_Nil_iff list_all_Cons_iff upt_rec nth_Cons'
          of_nat_numeral of_nat_0 of_nat_1 zmod_zminus1_eq_if zmod_zminus2_eq_if}
      val theorem = Goal.prove ctxt [] [] proposition (fn _ => simp_tac evaluation 1)
      val audited = #certify engine theorem
      val _ = if Thm.nprems_of audited = 0 andalso null (Thm.hyps_of audited) andalso
          Thm.prop_of audited aconv proposition andalso null (Thm_Deps.all_oracles [audited]) andalso
          not (Thm_Deps.has_skip_proof [audited]) then ()
        else error "Representative summary checker returned an open or untrusted theorem"
    in audited end
end
