(* Authenticate candidate source traces before any path or rejection claim. *)
structure Comma_P5_Competing_Trace_Protocol =
struct
  fun publish session binding proposals lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val nat = HOLogic.mk_number @{typ nat} o IntInf.fromInt
      val issuer = Comma_Source_Point_Trace_Issuer.make ctxt session
      fun issue (north, digit, phase, expected_count, expected_digit) =
        let
          val boundary = HOLogic.mk_prod
            ((if north then @{term Comma_N} else @{term Comma_Z}),
             HOLogic.mk_prod (nat digit, nat phase))
          val phase_at = @{term "snd :: comma_boundary_state \<Rightarrow> nat \<times> nat"} $ boundary
            |> (fn t => @{term "snd :: nat \<times> nat \<Rightarrow> nat"} $ t)
          val expected_terminal = @{term Comma_Terminal_Fork} $ nat expected_digit
          val (count, terminal, receipt) = #issue issuer phase (north, digit, phase)
          val expected = HOLogic.mk_Trueprop (@{term comma_source_point_trace} $ phase_at $
            (@{term comma_finite_initial} $ boundary) $ nat expected_count $ expected_terminal)
          val _ = if count = expected_count andalso terminal aconv expected_terminal andalso
              Thm.prop_of receipt aconv expected andalso null (Thm.hyps_of receipt) andalso
              Thm.nprems_of receipt = 0 andalso null (Thm.tpairs_of receipt) andalso
              null (Thm_Deps.all_oracles [receipt]) andalso not (Thm_Deps.has_skip_proof [receipt])
            then () else error ("P5 competing trace mismatch at phase " ^ Int.toString phase)
        in receipt end
      val facts = map issue proposals
      val _ = if length facts = length proposals andalso not (null facts) then ()
        else error "P5 competing trace packet is empty or incomplete"
      val (_, next) = Local_Theory.note ((Binding.name binding, []), facts) lthy
    in next end
end
