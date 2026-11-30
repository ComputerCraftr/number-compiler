(* Only a closed literal source request is accepted. Sector programs and each
   chart packet are derived as kernel theorems; recursion is guarded by actual
   strict increase of the leading sector, and ends at a real crossing/stop. *)
structure Comma_Round_Program_Compiler =
struct
  fun publish request_fact descriptor_name program_name lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val owner = Comma_Finite_Sector_Auto_Issuer.make ctxt
      val nat = HOLogic.mk_number @{typ nat}
      fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso null (Thm.tpairs_of th)
        andalso null (Thm_Deps.all_oracles [th]) andalso not (Thm_Deps.has_skip_proof [th])
      val _ = if closed request_fact then () else error "Round requests must be certified"
      val (request,items) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of request_fact))
      val (head,request_args) = strip_comb request
      val _ = if head aconv @{term comma_point_round_requests} andalso length request_args = 3 then ()
        else error "Not a checked point round request theorem"
      val rows = HOLogic.dest_list items
      val _ = if not (null rows) then () else error "A point must have at least one round request"
      fun num t = (case try HOLogic.dest_number t of SOME (typ,v) =>
        if typ = @{typ nat} andalso v >= 0 then v else error "Not a natural literal"
        | NONE => error "Nonliteral chart coordinate")
      fun position source =
        (case strip_comb source of
          (Const (name,_),[f,d,x]) => if name = @{const_name Comma_Entry} then (true,num f,num d,num x)
            else if name = @{const_name Comma_Near} then (false,num f,num d,num x)
            else error "Unknown source chart"
        | _ => error "Source chart is not literal")
      fun residual label term =
        let val message = Syntax.string_of_term ctxt term |> YXML.parse_body |> XML.content_of
        in error (label ^ ": " ^ String.substring (message,0,Int.min (size message,750))) end
      fun round (index,row) =
        let
          val (phase_term,initial) = HOLogic.dest_prod row
          val phase = num phase_term
          val _ = if phase < 924 then () else error "Round request phase outside period"
          val phase_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (@{term "(mod) :: nat \<Rightarrow> nat \<Rightarrow> nat"} $ phase_term $ nat 924,phase_term))
          val phase_fact = Goal.prove ctxt [] [] phase_goal (fn _ => simp_tac arithmetic 1)
          fun one source previous =
            let
              val (entry,f,delta,x) = position source
              val _ = if 1 <= f andalso f <= 9 andalso (case previous of NONE => true | SOME prior => prior < f)
                then () else error "Source sectors do not increase strictly"
              val (program,ingredients) = if entry then
                  #entry_details owner {phase=phase,leading=f,delta=delta,offset=x}
                else let val (program,germ) = #near_details owner
                    {phase=phase,leading=f,delta=delta,headroom=x}
                  in (program,[germ]) end
              val admitted_goal = HOLogic.mk_Trueprop (@{term comma_round_admitted} $ source)
              val admitted = Goal.prove ctxt [] [] admitted_goal
                (fn _ => simp_tac (arithmetic |> Simplifier.add_simps @{thms comma_round_admitted.simps}) 1)
              val refines = @{thm comma_decisive_sector_target_refines_fast} OF [admitted]
              val packet_request = @{term comma_decisive_endpoint_packet} $ phase_term $ source
              val context = arithmetic |> Simplifier.add_simps
                (@{thms comma_decisive_endpoint_packet_def comma_fast_sector_target.simps
                  comma_fast_step_correct comma_entry_control_formula comma_near_control_formula
                  comma_round_admitted.simps comma_finite_position.case comma_finite_move.case
                  prod.case if_True if_False Let_def} @
                  [admitted,phase_fact,refines] @ ingredients)
              val packet = Simplifier.rewrite context (Thm.cterm_of ctxt packet_request)
              val _ = if Thm.term_of (Thm.lhs_of packet) aconv packet_request andalso closed packet then ()
                else error "Chart packet changed its requested source"
              val (target,event) = HOLogic.dest_prod (Thm.term_of (Thm.rhs_of packet))
            in
              (case strip_comb event of
                (Const (name,_),[successor]) =>
                  if name = @{const_name Comma_Next} then
                    let
                      val cross_term = @{term comma_round_crossing} $ target $ successor
                      val cross_context = arithmetic |> Simplifier.add_simps
                        @{thms comma_round_crossing_def comma_finite_position.case}
                      val cross = Simplifier.rewrite cross_context
                        (Thm.cterm_of ctxt cross_term)
                      val result = Thm.term_of (Thm.rhs_of cross)
                    in if result aconv @{term True} then ([packet],[program])
                       else if result aconv @{term False} then
                         let val (packets,programs) = one successor (SOME f)
                         in (packet::packets,program::programs) end
                       else residual "Nonliteral round crossing" result
                    end
                  else if name = @{const_name Comma_Landmine} then ([packet],[program])
                  else residual ("Unexpected chart event at phase " ^ Int.toString phase) event
              | (Const (name,_),_) =>
                  if name = @{const_name Comma_Fork} then ([packet],[program])
                  else residual ("Invalid round terminal at phase " ^ Int.toString phase) event
              | _ => residual ("Nonliteral chart packet event at phase " ^ Int.toString phase) event)
            end
          val (packets,programs) = one initial NONE
          val descriptor_request = @{term comma_source_round_descriptor} $ phase_term $ initial
          val descriptor_context = arithmetic |> Simplifier.add_simps
            (@{thms comma_source_round_descriptor.simps comma_round_crossing_def comma_round_admitted.simps
              comma_finite_position.case comma_finite_move.case prod.case if_True if_False Let_def} @
              phase_fact :: packets)
          val descriptor = Simplifier.rewrite descriptor_context (Thm.cterm_of ctxt descriptor_request)
          val _ = if Thm.term_of (Thm.lhs_of descriptor) aconv descriptor_request andalso closed descriptor then ()
            else error "Compiled round descriptor changed its exact source"
          val proof = descriptor RS @{thm meta_eq_to_obj_eq}
          val _ = if forall closed programs then () else error "Compiled round program is conditional"
        in (index,proof,programs) end
      val compiled = map_index round rows
      val descriptors = map #2 compiled
      val programs = maps #3 compiled
      val (_,next) = Local_Theory.note ((Binding.name descriptor_name,[]),descriptors) lthy
      val (_,finished) = Local_Theory.note ((Binding.name program_name,[]),programs) next
    in finished end
end
