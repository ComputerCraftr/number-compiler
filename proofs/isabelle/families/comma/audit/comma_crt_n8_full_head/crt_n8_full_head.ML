(* Join the four already checked CRT source guards, preserving their readers. *)
structure Comma_CRT_N8_Full_Head =
struct
  open Comma_CRT_Proposals
  structure Classes = Comma_CRT_Class_Readers
  structure Source = Comma_CRT_Source_Partition
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val registry = Classes.require thy
      val {graph,read=receiving,...} = registry
      val current = Classes.select registry Source.North 8
      val rows = #rows (Comma_CRT_Indexed_Future_Payloads.require thy)
      val selector = Thm.term_of (#read (get graph (#root current)))
      val clock = Compare.clock
      fun instantiate pairs theorem = Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) pairs) theorem
      fun at_clock theorem = instantiate [("crt_clock",clock)] theorem
      val lanes = map at_clock @{thms comma_crt_n8_lane0_guarded_receipt
        comma_crt_n8_lane1_guarded_receipt comma_crt_n8_lane2_guarded_receipt
        comma_crt_n8_lane3_guarded_receipt}
      val first = HOLogic.dest_Trueprop (Thm.concl_of (hd lanes))
      val (head,args) = Term.strip_comb first
      val output = (case (head,args) of
          (Const (name,_),[found_rows,found_selector,found_receiving,output,kind,digit,c]) =>
            if name = @{const_name comma_crt_guarded_row_receipt} andalso
                found_rows aconv rows andalso found_selector aconv selector andalso
                found_receiving aconv receiving andalso kind aconv @{term Comma_N} andalso
                digit aconv nat 8 andalso c aconv clock then output
            else error "N8 lane receipt names a foreign source or selector"
        | _ => error "N8 lane receipt has a malformed proposition")
      val _ = if forall (fn lane => HOLogic.dest_Trueprop (Thm.concl_of lane) aconv first) lanes
        then () else error "N8 lanes do not issue the same ordered action"
      val property = lambda clock first
      val full = [15,7,127,2047]
      val joined = Cofactor.join ctxt full 0 ([1,2,4,8] ~~ lanes) property
      val phase = Free ("phase",@{typ nat})
      val physical_clock = @{term comma_summary_clock_of} $ phase
      val joined_at = instantiate [("crt_clock",physical_clock)] joined
      val admitted = instantiate [("p",phase)] @{thm comma_summary_clock_of_admitted}
      val in_full = @{thm comma_crt_full_box_admitted[THEN iffD2]} OF [admitted]
      val receipt = joined_at OF [in_full]
      val binding = instantiate [("rows",rows),("selector",selector),("receiving",receiving),
        ("output",output),("kind",@{term Comma_N}),("digit",nat 8),("phase",phase)]
        @{thm comma_crt_guarded_row_binding}
      val current_at = instantiate [("c",physical_clock)] (#lookup current)
      val bound = binding OF [@{thm sym} OF [current_at],receipt]
      val result = Goal.prove ctxt ["phase"] [] (Thm.concl_of bound)
        (fn {context,...} => SOLVED' (resolve_tac context [bound]) 1)
      val physical_q = HOLogic.mk_prod (@{term Comma_N},HOLogic.mk_prod (nat 8,phase))
      val projection_rule = instantiate [("q",physical_q)] @{thm comma_crt_complete_source_output_projection}
      val projection = Goal.prove ctxt ["phase"] (Thm.prems_of projection_rule)
        (Thm.concl_of projection_rule)
        (fn {context,prems,...} => resolve_tac context [projection_rule OF prems] 1)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "N8 guarded source join"
        (result :: projection :: lanes)
      val (_,next) = Local_Theory.note ((Binding.name "comma_crt_n8_source_output_projection",[]),
        [projection]) lthy
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n8_full_head_binding",[]),[result]) next) end
end
