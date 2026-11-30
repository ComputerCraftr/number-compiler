(* Consume only the accepted literal-request aggregate and checked per-point
   program maps. Exact order and the six-round prelude are kernel checked. *)
structure Comma_Source_Cycle_Compiled_Writer_Assembly =
struct
  fun one ctxt name =
    (case Proof_Context.get_thms ctxt name of [fact] => fact
    | _ => error ("Expected one theorem for " ^ name))
  fun closed fact = null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso
    null (Thm.tpairs_of fact) andalso null (Thm_Deps.all_oracles [fact]) andalso
    not (Thm_Deps.has_skip_proof [fact])
  fun point_parts fact =
    (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact)) of
      (head,[requests,programs]) => if head aconv @{term comma_compiled_point_checked} andalso closed fact
        then (requests,programs) else error "Invalid compiled point theorem"
    | _ => error "Malformed compiled point theorem")
  fun request_facts ctxt =
    let
      val tags = ["000","004","028","052","076","100","124","148","172","196","220","244","268","292","308"]
      val facts = maps (fn tag => Proof_Context.get_thms ctxt ("comma_cycle_writer_requests_batch_" ^ tag)) tags
      val _ = if length facts = 314 andalso forall closed facts then () else error "Incomplete checked cycle request facts"
    in facts end
  (* The compact renderer consumes the same descriptor and sector facts.  Check
     their literal values against the exact outputs of the closed point theorem
     before accepting any rendered bytes. *)
  fun check_output_tables point_outputs descriptors programs =
    let
      fun sources term =
        (case strip_comb term of
          (Const (name,_),[source,_,tail]) =>
            if name = @{const_name Comma_Descriptor_Next} then source :: sources tail
            else error "Invalid checked descriptor continuation"
        | (Const (name,_),[source,_]) =>
            if name = @{const_name Comma_Descriptor_Cross} then [source]
            else error "Invalid checked descriptor crossing"
        | (Const (name,_),[source]) =>
            if name = @{const_name Comma_Descriptor_Stop} then [source]
            else error "Invalid checked descriptor stop"
        | _ => error "Nonliteral checked descriptor")
      fun value source fact =
        (case (strip_comb source, strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact))) of
          ((Const (name,_),[f,d,x]),(kind,[_,f',d',x',h,p,w,g,entry,near])) =>
            if name = @{const_name Comma_Entry} andalso kind aconv @{term comma_entry_program_checked}
              andalso f aconv f' andalso d aconv d' andalso x aconv x'
            then @{term Comma_Entry_Program} $ h $ p $ w $ g $ entry $ near
            else error "Entry sector does not match certified table"
        | ((Const (name,_),[f,_,h]),(kind,[f',h',g,near])) =>
            if name = @{const_name Comma_Near} andalso kind aconv @{term comma_near_program_checked}
              andalso f aconv f' andalso h aconv h'
            then @{term Comma_Near_Program} $ g $ near
            else error "Near sector does not match certified table"
        | _ => error "Malformed certified sector program")
      fun one (output,descriptor) remaining =
        let
          val (checked_descriptor,checked_table) = HOLogic.dest_prod output
          val (_,rendered_descriptor) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of descriptor))
          val _ = if checked_descriptor aconv rendered_descriptor then ()
            else error "Rendered descriptor differs from compiled point theorem"
          val keys = sources checked_descriptor
          val (selected,rest) = chop (length keys) remaining
          val _ = if length keys = length selected then () else error "Missing checked table sector facts"
          val expected = map (fn (key,fact) => HOLogic.mk_prod (key,value key fact)) (keys ~~ selected)
          val actual = HOLogic.dest_list checked_table
          val _ = if ListPair.allEq (fn (a,b) => a aconv b) (actual,expected) then ()
            else error "Rendered programs differ from compiled point table"
        in rest end
      val outputs = HOLogic.dest_list point_outputs
      val _ = if length outputs = length descriptors then () else error "Compiled descriptor count differs"
      val remaining = fold one (outputs ~~ descriptors) programs
      val _ = if null remaining then () else error "Unexpected checked table sector facts"
    in () end
  fun cycle_rows ctxt =
    let
      val requests = request_facts ctxt
      fun one_point (index,request) =
        let
          val suffix = Int.toString index
          val descriptors = Proof_Context.get_thms ctxt ("comma_cycle_round_descriptors_" ^ suffix)
          val programs = Proof_Context.get_thms ctxt ("comma_cycle_round_programs_" ^ suffix)
          val point = one ctxt ("comma_cycle_round_descriptors_" ^ suffix ^ "_point_checked")
          val (left,literal) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of request))
          val (point_requests,point_outputs) = point_parts point
          val _ = if point_requests aconv literal then () else error "Compiled point differs from checked request"
          val _ = check_output_tables point_outputs descriptors programs
        in #rows (Comma_Compact_Round_Recipe.prepare ctxt left request descriptors programs) end
      val result = maps one_point (map_index I requests)
      val _ = if length result = 1238 then () else error "Compiled cycle must contain exactly 1238 actual rounds"
    in result end
  fun publish lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val request_aggregate = @{thm comma_actual_cycle_writer_lists_checked}
      val (aggregate_head,aggregate_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of request_aggregate))
      val request_lists = (case aggregate_args of [candidate,lists] =>
        if aggregate_head aconv @{term comma_cycle_writer_lists_checked} andalso
          candidate aconv @{term comma_source_live_cycle_candidate} then lists
        else error "Unexpected checked request aggregate"
        | _ => error "Malformed checked request aggregate")
      val request_rows = HOLogic.dest_list request_lists
      val _ = if length request_rows = 314 then () else error "Expected 314 checked cycle points"
      val points = map (fn i => one ctxt ("comma_cycle_round_descriptors_" ^ Int.toString i ^ "_point_checked")) (0 upto 313)
      val point_data = map point_parts points
      val _ = if ListPair.allEq (fn (expected,(actual,_)) => expected aconv actual) (request_rows,point_data)
        then () else error "Compiled point sequence differs from checked request aggregate"
      val reqT = fastype_of (hd request_rows)
      val progT = fastype_of (#2 (hd point_data))
      fun prepend ((requests,(_,programs)),fact) (rest_requests,rest_programs,tail) =
        let
          val rule = Drule.infer_instantiate ctxt
            [(("request",0),Thm.cterm_of ctxt requests),(("programs",0),Thm.cterm_of ctxt programs),
             (("requests",0),Thm.cterm_of ctxt rest_requests),(("rest",0),Thm.cterm_of ctxt rest_programs)]
            @{thm comma_compiled_points_cons}
        in (HOLogic.cons_const reqT $ requests $ rest_requests,
            HOLogic.cons_const progT $ programs $ rest_programs,
            Thm.implies_elim (Thm.implies_elim rule fact) tail) end
      val (assembled_requests,cycle_programs,cycle_proof) = fold_rev prepend ((request_rows ~~ point_data) ~~ points)
        (HOLogic.mk_list reqT [],HOLogic.mk_list progT [],@{thm comma_compiled_points_nil})
      val _ = if assembled_requests aconv request_lists andalso closed cycle_proof then ()
        else error "Compiled cycle evidence changed order"
      val prelude_request = @{thm comma_source20_issued_prelude_round_requests}
      val prelude_point = @{thm comma_source20_auto_round_descriptors_point_checked}
      val (prelude_original,prelude_literal) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of prelude_request))
      val (checked_prelude,prelude_programs) = point_parts prelude_point
      val expected_prelude = @{term "comma_point_round_requests 5 (Comma_Entry 1 0 3) 5"}
      val _ = if prelude_original aconv expected_prelude andalso prelude_literal aconv checked_prelude andalso
        closed prelude_request then () else error "Prelude program point differs from its checked requests"
      val lift = Thm.combination
        (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt @{term comma_compiled_point_checked})) (mk_meta_eq prelude_request))
        (Thm.reflexive (Thm.cterm_of ctxt prelude_programs))
      val trueprop = Thm.reflexive (Thm.cterm_of ctxt (Term.head_of @{prop True}))
      val prelude_proof = Thm.equal_elim (Thm.symmetric (Thm.combination trueprop lift)) prelude_point
      val rule = Drule.infer_instantiate ctxt
        [(("requests",0),Thm.cterm_of ctxt request_lists),(("cycle",0),Thm.cterm_of ctxt cycle_programs),
         (("prelude",0),Thm.cterm_of ctxt prelude_programs)] @{thm comma_compiled_writer_claim_from_evidence}
      val result = Thm.implies_elim (Thm.implies_elim (Thm.implies_elim rule request_aggregate)
        cycle_proof) prelude_proof
      val _ = if Thm.prop_of result aconv @{prop comma_source_cycle_compiled_writer_claim} andalso closed result
        then () else error "Compiled writer aggregate changed its exact proposition"
      val (_,next) = Local_Theory.note ((Binding.name "comma_source_cycle_compiled_writer_checked",[]),[result]) lthy
    in next end
end
