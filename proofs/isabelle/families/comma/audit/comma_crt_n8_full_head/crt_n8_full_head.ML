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
      fun exact_lane (mask,lane) =
        let
          val expected = HOLogic.mk_Trueprop (HOLogic.mk_mem
            (clock,@{term comma_crt_box} $ Cofactor.guard [mask,7,127,2047]))
        in (case Thm.prems_of lane of [premise] => premise aconv expected | _ => false) end
      val _ = if forall exact_lane ([1,2,4,8] ~~ lanes) then ()
        else error "N8 lane does not carry its exact source cofactor"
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
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "N8 guarded source join" (joined :: lanes)
    in Comma_CRT_N7_Full_Head.publish_full Source.North 8 "n8"
      rows receiving output selector current joined lthy end
end
