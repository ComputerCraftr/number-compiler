(* Assemble only the exact closed per-row literal request equations. *)
structure Comma_Cycle_Request_Assembly =
struct
  fun publish facts lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val candidate = mk_meta_eq @{thm comma_source_live_cycle_candidate_def}
      val rows_term = Thm.term_of (Thm.rhs_of candidate)
      val rows = HOLogic.dest_list rows_term
      val _ = if length rows = 314 andalso length facts = 314 then ()
        else error "Expected 314 actual source cycle request lists"
      val literal_context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms comma_finite_initial_def fst_conv snd_conv comma_boundary_kind.distinct if_True if_False}
      fun brief t = Syntax.string_of_term ctxt t |> YXML.parse_body |> XML.content_of |> (fn s => String.substring (s,0,Int.min(size s,1024)))
      fun check (index,(row,fact)) =
        let
          val _ = if null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact)
            then () else error "Conditional cycle request equation"
          val (q,rest) = HOLogic.dest_prod row
          val (crossings,_) = HOLogic.dest_prod rest
          val (_,coordinates) = HOLogic.dest_prod q
          val (_,phase) = HOLogic.dest_prod coordinates
          val original = @{term comma_finite_initial} $ q
          val source = Thm.term_of (Thm.rhs_of (Simplifier.rewrite literal_context (Thm.cterm_of ctxt original)))
          val expected = @{term comma_point_round_requests} $ phase $ source $ crossings
          val (left,right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
          val _ = if left aconv expected then () else
            error ("Cycle request changed at row " ^ Int.toString index ^
              "; actual " ^ brief left ^ "; expected " ^ brief expected)
          val items = HOLogic.dest_list right
          val (_,count) = HOLogic.dest_number crossings
          val _ = if length items = count+1 then () else error "Cycle request row is incomplete"
          val request = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (right,@{term comma_point_round_requests} $ phase $ original $ crossings))
          val context = literal_context |> Simplifier.add_simps [fact]
          val exact = Goal.prove ctxt [] [] request (fn _ => simp_tac context 1)
        in (q,crossings,row,right,exact) end
      val checked = map_index check (rows ~~ facts)
      val rowT = fastype_of (hd rows)
      val itemT = fastype_of (#4 (hd checked))
      val empty_rows = HOLogic.mk_list rowT []
      val empty_lists = HOLogic.mk_list itemT []
      val projection_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms fst_conv snd_conv}
      fun prepend (q,crossings,row,items,fact) (tail_rows,tail_lists,proof) =
        let
          val (_,rest) = HOLogic.dest_prod row
          val (_,digit) = HOLogic.dest_prod rest
          val rule = Drule.infer_instantiate ctxt
            [(("q",0),Thm.cterm_of ctxt q),(("crossings",0),Thm.cterm_of ctxt crossings),
             (("digit",0),Thm.cterm_of ctxt digit),(("requests",0),Thm.cterm_of ctxt items),
             (("rows",0),Thm.cterm_of ctxt tail_rows),(("request_rows",0),Thm.cterm_of ctxt tail_lists)]
            @{thm comma_cycle_writer_lists_cons}
            |> Simplifier.full_simplify projection_context
          val row_cons = HOLogic.cons_const rowT $ row $ tail_rows
          val list_cons = HOLogic.cons_const itemT $ items $ tail_lists
        in (row_cons,list_cons,rule OF [fact,proof]) end
      val (literal_rows,literal_lists,raw) = fold_rev prepend checked
        (empty_rows,empty_lists,@{thm comma_cycle_writer_lists_nil})
      val _ = if literal_rows aconv rows_term then () else error "Cycle row assembly changed order"
      val checked_op = @{term comma_cycle_writer_lists_checked}
      val application = Thm.combination (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt checked_op)) candidate)
        (Thm.reflexive (Thm.cterm_of ctxt literal_lists))
      val trueprop = Thm.reflexive (Thm.cterm_of ctxt (Term.head_of @{prop True}))
      val result = Thm.equal_elim (Thm.symmetric (Thm.combination trueprop application)) raw
      val expected = HOLogic.mk_Trueprop (checked_op $ @{term comma_source_live_cycle_candidate} $ literal_lists)
      val _ = if Thm.prop_of result aconv expected andalso null (Thm.hyps_of result) andalso
        Thm.nprems_of result = 0 andalso null (Thm.tpairs_of result) then ()
        else error "Cycle writer request aggregate changed its exact proposition"
      val (_,next) = Local_Theory.note ((Binding.name "comma_actual_cycle_writer_lists_checked",[]),[result]) lthy
    in next end
end
