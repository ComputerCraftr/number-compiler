(* The proposal is untrusted. Only a complete closed source trace theorem
   with the requested phase, source, crossing count and terminal is retained. *)
structure Comma_Source_Live_Cycle_Issuer =
struct
  fun make ctxt session =
    let
      val proposal = HOLogic.dest_eq (HOLogic.dest_Trueprop
        (Thm.prop_of @{thm comma_source_live_cycle_candidate_def})) |> snd |> HOLogic.dest_list
      val _ = if length proposal = 314 then () else error "source cycle proposal length changed"
      val issuer = Comma_Source_Point_Trace_Issuer.make ctxt session
      val simplify = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms snd_conv}
      fun natural label value = (case try HOLogic.dest_number value of
        SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then IntInf.toInt n
          else error (label ^ " is not a natural numeral")
        | NONE => error (label ^ " is not a numeral"))
      fun issue index =
        let
          val _ = if index >= 0 andalso index < length proposal then () else error "cycle index out of bounds"
          val row = nth proposal index
          val following = nth proposal ((index+1) mod length proposal)
          val (q,rest) = HOLogic.dest_prod row
          val (crossings,digit) = HOLogic.dest_prod rest
          val (kind,coords) = HOLogic.dest_prod q
          val (source_digit,phase) = HOLogic.dest_prod coords
          val north = if kind aconv @{term Comma_N} then true
            else if kind aconv @{term Comma_Z} then false else error "foreign boundary kind"
          val a = natural "source digit" source_digit
          val r = natural "source phase" phase
          val count = natural "crossing count" crossings
          val expected_terminal = @{term Comma_Terminal_Fork} $ digit
          val _ = if 2 <= a andalso a <= 9 andalso r < 924 then () else error "invalid source point"
          val (actual_count,actual_terminal,raw) = Comma_Proof_Profile.semantic_scope session "source-cycle"
            (SOME index) NONE "point-trace" (fn _ => #issue issuer index (north,a,r))
          val _ = if actual_count = count andalso actual_terminal aconv expected_terminal then ()
            else error "source point trace differs from proposed crossings or terminal"
          val fact = Conv.fconv_rule (Simplifier.rewrite simplify) raw
          val expected = HOLogic.mk_Trueprop (@{term comma_source_point_trace} $ phase $
            (@{term comma_finite_initial} $ q) $ crossings $ expected_terminal)
          val _ = if Thm.prop_of fact aconv expected andalso null (Thm.hyps_of fact) andalso
              Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then ()
            else error "source point trace is not the exact proposed closed theorem"
          val edge_request = HOLogic.mk_Trueprop (@{term comma_point_cycle_step} $ row $ following)
          val edge_context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
            (@{thms comma_point_cycle_step_def comma_boundary_valid_def Let_def} @ [fact])
          val edge = Goal.prove ctxt [] [] edge_request (fn _ => simp_tac edge_context 1)
          val _ = if Thm.prop_of edge aconv edge_request andalso null (Thm.hyps_of edge) andalso
              Thm.nprems_of edge = 0 andalso null (Thm.tpairs_of edge) then ()
            else error "source point edge changed exact proposed adjacency"
        in edge end
    in {issue=issue} end
  fun publish session first count name lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val _ = if count > 0 andalso first >= 0 andalso first + count <= 314 then ()
        else error "invalid source cycle batch"
      val owner = make ctxt session
      val facts = map (#issue owner) (first upto (first+count-1))
      val _ = if length facts = count then () else error "source cycle batch changed size"
      val (_,next) = Local_Theory.note ((Binding.name name,[]),facts) lthy
    in next end
end
