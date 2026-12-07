(* One physical head over its source-issued decision graph, never a phase scan. *)
structure Comma_CRT_N7_Full_Head =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Partition
  structure Compare = Comma_CRT_Summary_Compare
  structure Classes = Comma_CRT_Class_Readers
  structure Payloads = Comma_CRT_Indexed_Future_Payloads
  structure Output = Comma_CRT_Future_Head_Outcomes
  structure Pair_Key = Table (type key = int * int val ord = prod_ord int_ord int_ord)

  fun publish_full side digit tag rows receiving output selector (current: Classes.head) proof lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val registry = Classes.require thy
      val actual = Classes.select registry side digit
      val owner_rows = #rows (Payloads.require thy)
      val owner_selector = Thm.term_of (#read (get (#graph registry) (#root actual)))
      val _ = if rows aconv owner_rows andalso receiving aconv #read registry andalso
          selector aconv owner_selector andalso #root current = #root actual andalso
          Thm.eq_thm_prop (#lookup current,#lookup actual) then ()
        else error "Full-head publication names a foreign source or dispatcher"
      val kind = (case side of Source.North => @{term Comma_N} | Source.Zero => @{term Comma_Z})
      val phase = Free ("phase",@{typ nat})
      val clock = @{term comma_summary_clock_of} $ phase
      fun instantiate bindings theorem = Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
      val at_source_clock = instantiate [("crt_clock",Compare.clock)] proof
      val full_guard = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (Compare.clock,@{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard [15,7,127,2047]))
      val expected = HOLogic.mk_Trueprop (@{term "comma_crt_guarded_row_receipt ::
        nat comma_future_labeled_class_row list \<Rightarrow>
        (comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
          (nat \<times> comma_decade_terminal) option) \<Rightarrow>
        comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> bool"} $
          rows $ selector $ receiving $ output $ kind $ nat digit $ Compare.clock)
      val exact_guard = (case Thm.prems_of at_source_clock of
          [premise] => premise aconv full_guard | _ => false)
      val _ = if exact_guard andalso Thm.concl_of at_source_clock aconv expected then ()
        else error "Full-head publication requires the exact full guard and source receipt"
      val receipt_at = instantiate [("crt_clock",clock)] proof
      val admitted = instantiate [("p",phase)] @{thm comma_summary_clock_of_admitted}
      val in_full = @{thm comma_crt_full_box_admitted[THEN iffD2]} OF [admitted]
      val receipt = receipt_at OF [in_full]
      val binding = instantiate [("rows",rows),("selector",selector),("receiving",receiving),
        ("output",output),("kind",kind),("digit",nat digit),("phase",phase)]
        @{thm comma_crt_guarded_row_binding}
      val current_at = instantiate [("c",clock)] (#lookup current)
      val bound = binding OF [@{thm sym} OF [current_at],receipt]
      val result = Goal.prove ctxt ["phase"] [] (Thm.concl_of bound)
        (fn {context,...} => SOLVED' (resolve_tac context [bound]) 1)
      val physical_q = HOLogic.mk_prod (kind,HOLogic.mk_prod (nat digit,phase))
      val projection_rule = instantiate [("q",physical_q)] @{thm comma_crt_complete_source_output_projection}
      val (projection_head,projection_args) = Term.strip_comb
        (HOLogic.dest_Trueprop (Thm.concl_of projection_rule))
      val _ = (case (projection_head,projection_args) of
          (Const (name,_),[_,_,physical_output,_]) =>
            if name = @{const_name comma_crt_projected_head_readout} andalso
                physical_output aconv output then ()
            else error "Full-head receipt uses a different source output reader"
        | _ => error "Full-head source output projection has a malformed conclusion")
      val projection = Goal.prove ctxt ["phase"] (Thm.prems_of projection_rule)
        (Thm.concl_of projection_rule)
        (fn {context,prems,...} => resolve_tac context [projection_rule OF prems] 1)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "whole-head class binding"
        [result,projection]
      val (_,projected) = Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_source_output_projection"),[]),
        [projection]) lthy
    in #2 (Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_full_head_binding"),[]),[result]) projected) end

  fun issue_scope side digit tag scope lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val registry = Classes.require thy
      val {graph,read=receiving,...} = registry
      val kind = (case side of Source.North => @{term Comma_N} | Source.Zero => @{term Comma_Z})
      val current = Classes.select registry side digit
      val {graph=output_graph,root=output_root,proof=output_source} = Output.require thy side digit
      val payloads = Payloads.require thy
      val rows = #rows payloads
      fun matching_dispatch fact =
        let
          val (lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
        in (case Term.strip_comb lhs of
            (Const (name,_),[_,actual_kind,actual_digit,_]) =>
              name = @{const_name comma_crt_registered_head_reader} andalso
                actual_kind aconv kind andalso actual_digit aconv nat digit
          | _ => false) end
      val dispatch = (case filter matching_dispatch @{thms comma_crt_source_output_dispatch} of
          [fact] => fact | _ => error "Head output dispatch is missing or ambiguous")
      val (dispatch_lhs,dispatch_rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of dispatch))
      val (output_head,_) = Term.dest_comb dispatch_lhs
      val (source_output,_) = Term.dest_comb dispatch_rhs
      val (source_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of output_source))
      val (registered_source,_) = Term.dest_comb source_lhs
      val _ = if source_output aconv registered_source then ()
        else error "Head output dispatcher belongs to a foreign source arena"
      val output = (case Term.strip_comb output_head of
          (head,[table,_,_]) => head $ table
        | _ => error "Head output dispatcher has a malformed head")
      val node_read = Thm.term_of (#read (get output_graph output_root))
      val _ = if node_read aconv source_output then ()
        else error "Head output graph does not match the checked source output"
      val row_cache = Unsynchronized.ref (Inttab.empty: Payloads.row_receipt Inttab.table)
      val wrong_output = Unsynchronized.ref (NONE: thm option)
      val wrong_ports = Unsynchronized.ref (NONE: thm option)
      fun some value = Const (@{const_name Some}, fastype_of value -->
        Type (@{type_name option},[fastype_of value])) $ value
      fun reject_equality label lhs wrong =
        Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (HOLogic.mk_not (HOLogic.mk_eq (lhs,wrong))))
          (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simp label)) 1)
      fun get_row key =
        let
          val receipt = (case Inttab.lookup (!row_cache) key of
              SOME cached => cached
            | NONE => let val checked = #get_row payloads ctxt key
                val _ = row_cache := Inttab.update_new (key,checked) (!row_cache)
              in checked end)
          val row = #row receipt
          val projection_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
            @{thms fst_conv snd_conv}
          val exact_label = Simplifier.simplify projection_context (#label receipt)
          val label_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (Comma_CRT_Future_Class_Graph_Verifier.output_at $ rows $ nat key,
             some (HOLogic.mk_prod (nat (#height row),
               Comma_CRT_Future_Class_Graph_Verifier.terminal (#terminal row)))))
          val _ = if Thm.prop_of exact_label aconv label_goal then ()
            else error ("Head indexed label does not match its exact payload at class " ^ Int.toString key)
          val exact_slots = #children receipt
          val slots_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (@{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
               nat \<Rightarrow> nat option \<times> nat option"} $
               (Comma_CRT_Future_Class_Graph_Verifier.graph_rows_of $ rows) $ nat key,
             Payloads.child_slots (#children row)))
          val _ = if Thm.prop_of exact_slots aconv slots_goal then ()
            else error ("Head indexed slots do not match exact ordered payload at class " ^ Int.toString key)
          val _ = if is_some (!wrong_output) then () else
            let
              val actual = Comma_CRT_Future_Class_Graph_Verifier.output_at $ rows $ nat key
              val wrong = some (HOLogic.mk_prod (nat (#height row+1),
                Comma_CRT_Future_Class_Graph_Verifier.terminal (#terminal row)))
            in wrong_output := SOME (reject_equality exact_label actual wrong) end
          val _ = (case (Payloads.Graph.slots (#children row),!wrong_ports) of
              ([n,z],NONE) =>
                if n=z then () else
                  let
                    val graph_rows = Comma_CRT_Future_Class_Graph_Verifier.graph_rows_of $ rows
                    val lhs = @{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
                      nat \<Rightarrow> nat option \<times> nat option"} $ graph_rows $ nat key
                    val wrong = HOLogic.mk_prod
                      (Comma_CRT_Future_Class_Graph_Verifier.nat_option (SOME z),
                       Comma_CRT_Future_Class_Graph_Verifier.nat_option (SOME n))
                  in wrong_ports := SOME (reject_equality exact_slots lhs wrong) end
            | _ => ())
        in {key= #key row,height= #height row,terminal= #terminal row,
          children=Payloads.Graph.slots (#children row),label=exact_label,slots=exact_slots}:
          Comma_CRT_Full_Head_Compiler.checked_row end
      val work = Unsynchronized.ref 0
      fun reserve () =
        if !work >= 20000 then error "Head guarded output and ports exceed the checked work budget"
        else (work := !work + 1;
          if !work mod 256 = 0 then Comma_Proof_Profile.report
            (tag ^ " guarded comparisons=" ^ Int.toString (!work) ^
              " checked_rows=" ^ Int.toString (Inttab.size (!row_cache)))
          else ())
      val output_checks = Unsynchronized.ref (Pair_Key.empty: (int list -> {proof: thm, issued: int, reused: int}) Pair_Key.table)
      fun output_check height terminal =
        (case Pair_Key.lookup (!output_checks) (height,terminal) of
          SOME check => check
        | NONE =>
            let
              val literal = materialize ctxt 1 [Items [String "summary",Number height,Number terminal]]
              val check = Compare.make_counted reserve ctxt I
                {arena=output_graph,id=output_root,receiving=false}
                {arena=literal,id=0,receiving=false}
              val _ = output_checks := Pair_Key.update_new ((height,terminal),check) (!output_checks)
            in check end)
      fun at clock theorem = Drule.infer_instantiate ctxt
        [( ("c",0), Thm.cterm_of ctxt clock)] theorem
      fun get_output box height terminal =
        let
          val comparison = #proof (output_check height terminal box)
          val dispatch_at = at Compare.clock dispatch
        in @{thm trans} OF [dispatch_at,comparison] end
      val ports = Comma_CRT_Ordered_Future_Ports.make ctxt graph reserve
      fun get_ports box height digit north zero =
        let
          val n = Classes.select registry Source.North digit
          val z = Classes.select registry Source.Zero digit
          val found = ports box height (#root n,north) (#root z,zero)
          val shifted = @{term comma_crt_shifted_clock} $
            HOLogic.mk_number @{typ int} height $ Compare.clock
          fun join dispatch fact = @{thm trans} OF [at shifted dispatch,fact]
        in {north=join (#lookup n) (#1 (#north found)),
            zero=join (#lookup z) (#1 (#zero found))} end
      val compile = Comma_CRT_Full_Head_Compiler.make ctxt graph rows receiving output
        kind digit (#root current) 2000 get_row get_output get_ports
      val full = [15,7,127,2047]
      val {proof,issued,reused} = compile scope
      val _ = (case Exn.capture compile [0,7,127,2047] of
          Exn.Exn (ERROR message) => if message = "Empty or foreign mask in a CRT cofactor" then ()
            else error "Head empty guard refused for a different reason"
        | _ => error "Head accepted an empty source guard")
      val negatives = (case (!wrong_output,!wrong_ports) of
          (SOME a,SOME b) => [a,b]
        | _ => error "Head did not check changed output and ordered port controls")
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "guarded head receipts"
        (proof :: negatives)
      val _ = writeln (tag ^ " guarded selector nodes=" ^ Int.toString issued ^
        " reused=" ^ Int.toString reused ^ " checked_rows=" ^ Int.toString (Inttab.size (!row_cache)) ^
        " compare_work=" ^ Int.toString (!work))
      val (_,audited) = Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_changed_receipts_refused"),[]),
        negatives) lthy
    in
      if scope <> full then
        #2 (Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_guarded_receipt"),[]),[proof]) audited)
      else
        let val selector = Thm.term_of (#read (get graph (#root current)))
        in publish_full side digit tag rows receiving output selector current proof audited end
    end

  fun issue_head side digit tag lthy = issue_scope side digit tag [15,7,127,2047] lthy
  fun issue lthy = issue_head Source.North 7 "n7" lthy
end
