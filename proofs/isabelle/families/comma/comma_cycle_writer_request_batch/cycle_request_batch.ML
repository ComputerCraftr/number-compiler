(* Input edge theorems are already closed exact source traces. Reconstruct only
   their reusable chart-program controls, then issue a kernel-checked literal
   request list for each point. The saved crossing count is a theorem field,
   never a runtime search budget or semantic key. *)
structure Comma_Cycle_Request_Batch =
struct
  fun publish session first edges name lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val issuer = Comma_Cycle_Control_Issuer.make ctxt session
      val nat = HOLogic.mk_number @{typ nat}
      val rows = Thm.prop_of @{thm comma_source_live_cycle_candidate_def} |>
        HOLogic.dest_Trueprop |> HOLogic.dest_eq |> snd |> HOLogic.dest_list
      val _ = if length rows = 314 andalso not (null edges) andalso first >= 0 andalso
          first + length edges <= length rows then () else error "Invalid actual cycle request batch"
      fun number label value =
        (case try HOLogic.dest_number value of
          SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then n
            else error (label ^ " is not natural")
        | NONE => error (label ^ " is not literal"))
      fun issue (offset,edge) =
        let
          val _ = if null (Thm.hyps_of edge) andalso Thm.nprems_of edge = 0 andalso null (Thm.tpairs_of edge)
            then () else error "Cycle point theorem must be closed"
          val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of edge))
          val row = (case args of [row,_] =>
              if head aconv @{term comma_point_cycle_step} then row else error "Wrong cycle point theorem"
            | _ => error "Malformed cycle point theorem")
          val expected_row = nth rows (first+offset)
          val following = nth rows ((first+offset+1) mod length rows)
          val expected = HOLogic.mk_Trueprop (@{term comma_point_cycle_step} $ expected_row $ following)
          val _ = if Thm.prop_of edge aconv expected then ()
            else error "Cycle edge does not match actual checked cycle position"
          val (q,rest) = HOLogic.dest_prod row
          val (count,fork) = HOLogic.dest_prod rest
          val (kind,coordinates) = HOLogic.dest_prod q
          val (digit,phase) = HOLogic.dest_prod coordinates
          val north = if kind aconv @{term Comma_N} then true
            else if kind aconv @{term Comma_Z} then false else error "Invalid cycle kind"
          val digit_value = number "digit" digit
          val phase_value = number "phase" phase
          val count_value = number "crossings" count
          val fork_value = number "fork" fork
          val source = if north then @{term Comma_Near} $ nat (digit_value-1) $ nat 0 $ nat 1
            else @{term Comma_Entry} $ digit $ nat 0 $ nat 0
          val controls = #controls issuer (first+offset)
            (north,digit_value,phase_value,count_value,fork_value)
          val expected_control = @{term comma_decisive_endpoint_round} $ phase $ source
          val first_control = Thm.term_of (Thm.lhs_of (hd controls))
          val _ = if first_control aconv expected_control then () else
            let
              fun render term = Syntax.string_of_term ctxt term |> YXML.parse_body |> XML.content_of
              val message = "Cycle control source mismatch at row " ^ Int.toString (first+offset) ^
                "; actual " ^ render first_control ^ "; expected " ^ render expected_control
            in error (String.substring (message,0,Int.min (size message,1000))) end
          val fact = Comma_Cycle_Request_Literal.issue ctxt session phase source count controls
          val expected = @{term comma_point_round_requests} $ phase $ source $ count
          val (left,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
          val _ = if left aconv expected then () else error "Cycle literal request changed source"
        in fact end
      val facts = map_index issue edges
      val (_,next) = Local_Theory.note ((Binding.name name,[]),facts) lthy
    in next end
end
