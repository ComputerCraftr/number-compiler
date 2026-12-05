(* Only a closed literal source request is accepted. Sector programs and each
   chart packet are derived as kernel theorems; recursion is guarded by actual
   strict increase of the leading sector, and ends at a real crossing/stop. *)
structure Comma_Round_Program_Compiler =
struct
  fun publish request_fact descriptor_name program_name lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val session = Context.theory_name {long=false} (Proof_Context.theory_of ctxt)
      val owner = Comma_Finite_Sector_Auto_Issuer.make ctxt
      val nat = HOLogic.mk_number @{typ nat}
      val audited_facts = Unsynchronized.ref ([] : thm list)
      fun closed th =
        if null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso null (Thm.tpairs_of th)
        then (audited_facts := th :: !audited_facts; true) else false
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
        Comma_Proof_Profile.semantic_scope session "writer" (SOME index) NONE "compiled-round"
        (fn parent => let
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
              val (program,ingredients) = Comma_Proof_Profile.detail_scope session "writer"
                (SOME f) parent "sector-program" (fn _ =>
                  if entry then #entry_details owner {phase=phase,leading=f,delta=delta,offset=x}
                  else let val (program,germ) = #near_details owner
                      {phase=phase,leading=f,delta=delta,headroom=x}
                    in (program,[germ]) end)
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
          val descriptor = Comma_Proof_Profile.detail_scope session "writer" (SOME index) parent "descriptor"
            (fn _ => Simplifier.rewrite descriptor_context (Thm.cterm_of ctxt descriptor_request))
          val _ = if Thm.term_of (Thm.lhs_of descriptor) aconv descriptor_request andalso closed descriptor then ()
            else error "Compiled round descriptor changed its exact source"
          val proof = descriptor RS @{thm meta_eq_to_obj_eq}
          val _ = if forall closed programs then () else error "Compiled round program is conditional"
          fun sources term =
            (case strip_comb term of
              (Const (name,_),[s,_,tail]) =>
                if name = @{const_name Comma_Descriptor_Next} then s :: sources tail else error "Invalid descriptor continuation"
            | (Const (name,_),[s,_]) =>
                if name = @{const_name Comma_Descriptor_Cross} then [s] else error "Invalid descriptor crossing"
            | (Const (name,_),[s]) =>
                if name = @{const_name Comma_Descriptor_Stop} then [s] else error "Invalid descriptor stop"
            | _ => error "Descriptor is not a closed constructor tree")
          fun program_value (source,fact) =
            let
              val (chart,coordinates) = strip_comb source
              val (kind,fields) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact))
            in
              (case (chart,coordinates,fields) of
                (Const (name,_),[f,d,x],[r,f',d',x',h,p,w,g,entry,near]) =>
                  if name = @{const_name Comma_Entry} andalso kind aconv @{term comma_entry_program_checked} andalso
                    r aconv phase_term andalso f aconv f' andalso d aconv d' andalso x aconv x'
                  then @{term Comma_Entry_Program} $ h $ p $ w $ g $ entry $ near
                  else error "Entry program theorem differs from descriptor key"
              | (Const (name,_),[f,_,h],[f',h',g,near]) =>
                  if name = @{const_name Comma_Near} andalso kind aconv @{term comma_near_program_checked} andalso
                    f aconv f' andalso h aconv h'
                  then @{term Comma_Near_Program} $ g $ near
                  else error "Near program theorem differs from descriptor key"
              | _ => error "Program theorem has unexpected literal shape")
            end
          val keys = sources (Thm.term_of (Thm.rhs_of descriptor))
          val _ = if length keys = length programs then () else error "Descriptor and program counts differ"
          val program_values = map program_value (keys ~~ programs)
          val pair_type = HOLogic.mk_prodT (@{typ comma_finite_position},@{typ comma_finite_sector_program})
          val table = HOLogic.mk_list pair_type (map HOLogic.mk_prod (keys ~~ program_values))
          val checked_term = @{term comma_compiled_round_checked} $ phase_term $ initial $
            Thm.term_of (Thm.rhs_of descriptor) $ table
          val expected_checked = HOLogic.mk_Trueprop checked_term
          val checked_context = arithmetic |> Simplifier.add_simps
            (@{thms comma_compiled_round_checked_def comma_program_descriptor_sources.simps
              comma_sector_program_checked.simps map_of_Cons_code list_all_Nil_iff list_all_Cons_iff
              option.case prod.case comma_round_admitted.simps comma_finite_position.distinct
              comma_finite_position.inject} @ proof :: programs)
          val checked = Comma_Proof_Profile.detail_scope session "writer" (SOME index) parent
            "compiled-round-certificate" (fn _ =>
              Goal.prove ctxt [] [] expected_checked (fn _ => simp_tac checked_context 1))
          val _ = if Thm.prop_of checked aconv expected_checked andalso closed checked then ()
            else error "Compiled round certificate changed proposition"
        in (index,proof,programs,checked,HOLogic.mk_prod (Thm.term_of (Thm.rhs_of descriptor),table)) end)
      val compiled = map_index round rows
      val (entry_programs_issued,entry_programs_reused) = #entry_stats owner ()
      val _ = Comma_Proof_Profile.report
        ("writer_entry_program_cache session=" ^ session ^
          " issued=" ^ Int.toString entry_programs_issued ^
          " reused=" ^ Int.toString entry_programs_reused)
      val descriptors = map #2 compiled
      val programs = maps #3 compiled
      val checked = map #4 compiled
      val output_rows = map #5 compiled
      val requestT = fastype_of (hd rows)
      val programT = fastype_of (hd output_rows)
      fun prepend ((row,output),fact) (request_tail,program_tail,proof) =
        let
          val (phase,source) = HOLogic.dest_prod row
          val (descriptor,table) = HOLogic.dest_prod output
          val rule = Drule.infer_instantiate ctxt
            [(("phase",0),Thm.cterm_of ctxt phase),(("source",0),Thm.cterm_of ctxt source),
             (("descriptor",0),Thm.cterm_of ctxt descriptor),(("table",0),Thm.cterm_of ctxt table),
             (("requests",0),Thm.cterm_of ctxt request_tail),(("programs",0),Thm.cterm_of ctxt program_tail)]
            @{thm comma_compiled_point_cons}
          val next_request = HOLogic.cons_const requestT $ row $ request_tail
          val next_program = HOLogic.cons_const programT $ output $ program_tail
        in (next_request,next_program,Thm.implies_elim (Thm.implies_elim rule fact) proof) end
      val (requests,outputs,point) = Comma_Proof_Profile.detail_scope session "writer" NONE NONE
        "point-map-aggregation" (fn _ => fold_rev prepend ((rows ~~ output_rows) ~~ checked)
          (HOLogic.mk_list requestT [],HOLogic.mk_list programT [],@{thm comma_compiled_point_nil}))
      val expected_point = HOLogic.mk_Trueprop (@{term comma_compiled_point_checked} $ requests $ outputs)
      val _ = if requests aconv items andalso Thm.prop_of point aconv expected_point andalso closed point
        then () else error "Compiled point aggregate changed its exact request or program order"
      val _ = Comma_Proof_Profile.detail_scope session "writer" NONE NONE
        "compiler-dependency-audit" (fn _ =>
          let val facts = !audited_facts
          in if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
            then () else error "Compiled round evidence contains an oracle or skipped proof" end)
      val (_,next) = Local_Theory.note ((Binding.name descriptor_name,[]),descriptors) lthy
      val (_,middle) = Local_Theory.note ((Binding.name program_name,[]),programs) next
      val (_,after_checked) = Local_Theory.note ((Binding.name (descriptor_name ^ "_checked"),[]),checked) middle
      val (_,finished) = Local_Theory.note ((Binding.name (descriptor_name ^ "_point_checked"),[]),[point]) after_checked
    in finished end
end
