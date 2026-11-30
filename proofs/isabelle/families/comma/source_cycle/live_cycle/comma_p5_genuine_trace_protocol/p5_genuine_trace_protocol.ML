(* Check each untrusted candidate against its exact physical source point. *)
structure Comma_P5_Genuine_Trace_Protocol =
struct
  fun publish session binding proposals lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val nat = HOLogic.mk_number @{typ nat} o IntInf.fromInt
      val issuer = Comma_Source_Point_Trace_Issuer.make ctxt session
      val trace = @{term comma_source_point_trace}
      val entry = @{term "Comma_Entry 1 0"}
      fun issue (offset, expected_count, expected_digit) =
        let
          val expected_terminal = (case expected_digit of
              NONE => @{term Comma_Terminal_Landmine}
            | SOME digit => @{term Comma_Terminal_Fork} $ nat digit)
          val (count, terminal, receipt) = #issue_entry issuer offset (offset,5)
          val expected = HOLogic.mk_Trueprop
            (trace $ nat 5 $ (entry $ nat offset) $ nat expected_count $ expected_terminal)
          val _ = if count = expected_count andalso terminal aconv expected_terminal andalso
              Thm.prop_of receipt aconv expected andalso null (Thm.hyps_of receipt) andalso
              Thm.nprems_of receipt = 0 andalso null (Thm.tpairs_of receipt) andalso
              null (Thm_Deps.all_oracles [receipt]) andalso not (Thm_Deps.has_skip_proof [receipt])
            then () else error ("P5 source point disagrees with candidate offset " ^ Int.toString offset)
        in receipt end
      val facts = map issue proposals
      val _ = if length facts = length proposals andalso not (null facts) then ()
        else error "P5 source trace packet is empty or incomplete"
      val (_,next) = Local_Theory.note ((Binding.name binding,[]),facts) lthy
    in next end
end
