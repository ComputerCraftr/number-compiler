(* Only closed source control equations may reduce a point's request list.
   No candidate terminal or unproved runtime walk is accepted as input. *)
structure Comma_Cycle_Request_Literal =
struct
  fun issue ctxt session phase source crossings controls =
    let
      val _ = if forall (fn th => null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
        null (Thm.tpairs_of th)) controls then () else error "Conditional source control in request batch"
      val request = @{term comma_point_round_requests} $ phase $ source $ crossings
      val (crossing_type,count) = HOLogic.dest_number crossings
      val _ = if crossing_type = @{typ nat} andalso 0 <= count then ()
        else error "Nonliteral crossing count"
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      fun step n = Drule.infer_instantiate ctxt
        [(("n",0),Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} n))]
        @{thm comma_point_round_requests.simps(2)} |> Simplifier.full_simplify arithmetic
      val step_rules = if count = 0 then [] else map step (0 upto (count-1))
      val context = arithmetic |> Simplifier.add_simps
        (@{thms comma_point_round_requests.simps comma_round_result.case comma_finite_position.case
          prod.case} @ step_rules @ controls)
      val fact = Comma_Proof_Profile.semantic_scope session "writer" NONE NONE "literal-round-requests"
        (fn _ => Simplifier.rewrite context (Thm.cterm_of ctxt request))
      val _ = if Thm.term_of (Thm.lhs_of fact) aconv request andalso null (Thm.hyps_of fact) andalso
        Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then ()
        else error "Literal request equation changed input or has premises"
      val rows = HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact))
      val (_,n) = HOLogic.dest_number crossings
      val _ = if length rows = n+1 then () else error "Source controls did not cover every expected round"
      fun check row =
        let
          val (r,position) = HOLogic.dest_prod row
          val (typ,phase_value) = HOLogic.dest_number r
          val _ = if typ = @{typ nat} andalso 0 <= phase_value andalso phase_value < 924 then ()
            else error "Nonliteral request phase"
          val (constructor,arguments) = strip_comb position
          val _ = if member (op =) [@{term Comma_Entry},@{term Comma_Near}] constructor andalso
              length arguments = 3 andalso forall (can HOLogic.dest_number) arguments
            then () else error "Nonliteral request position"
        in () end
      val _ = List.app check rows
    in fact RS @{thm meta_eq_to_obj_eq} end
  fun publish session phase source crossings controls name lthy =
    let
      val fact = issue (Local_Theory.target_of lthy) session phase source crossings controls
      val (_,next) = Local_Theory.note ((Binding.name name,[]),[fact]) lthy
    in next end
end
