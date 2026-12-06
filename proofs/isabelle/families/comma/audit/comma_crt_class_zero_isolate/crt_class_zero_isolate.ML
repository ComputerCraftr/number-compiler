(* A bounded real-input join for the N2 class-zero Stop. This deliberately
   materializes only the reader arena and certifies one emitted class row. *)
structure Comma_CRT_Class_Zero_Isolate =
struct
  open Comma_CRT_Proposals
  structure Compare = Comma_CRT_Summary_Compare
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  structure Source = Comma_CRT_Source_Partition
  structure Heads = Comma_CRT_Future_Head_Registry
  structure Adapter = Comma_CRT_Boundary_Head_Adapter

  fun list_field name fields =
    (case field name fields of Items rows => rows
      | _ => error ("Class-zero isolate field is not a list: " ^ name))

  fun one_head side digit heads =
    (case find_first (fn ({side=actual_side,digit=actual_digit,...}: Adapter.head) =>
        actual_side = side andalso actual_digit = digit) heads of
      SOME head => head
    | NONE => error "Class-zero isolate cannot find its physical N2 head")

  fun run ctxt proposal =
    let
      val fields = (case proposal of Object fields => fields
        | _ => error "Class-zero isolate needs the typed real-head proposal")
      val heads = list_field "readers" fields
      val declarations = list_field "nodes" fields
      val classes = list_field "classes" fields
      val {graph=source_graph,heads=source_heads} = Heads.require (Proof_Context.theory_of ctxt)
      val physical_n2 = one_head Source.North 2 source_heads
      val _ = if #control physical_n2 = 7073 then ()
        else error "N2 physical control reader root changed"
      val n2 = (case map_filter (fn
          (Items [String side,Number digit,source,Number summary,Number selector]) =>
            if side = "N" andalso digit = 2 then
              SOME {source=source,summary=summary,selector=selector}
            else NONE
        | _ => NONE) heads of
          [head] => head
        | _ => error "Class-zero isolate needs exactly one N2 head")
      val _ = if #summary n2 = 178 andalso #selector n2 = 793 then ()
        else error "N2 full-label reader roots changed"
      val row0 = (case classes of first::_ => first
        | [] => error "Class-zero isolate has an empty class table")
      val _ = (case row0 of
          Items [Number 0,Number 0,Number 0,Items [Items [String "none"]]] => ()
        | _ => error "Actual class zero no longer has its checked terminal shape")
      val (reader_graph,_) = materialize_in false ctxt 10000 declarations
      val _ = if #kind (get reader_graph (#summary n2)) = Summary andalso
          #kind (get reader_graph (#selector n2)) = Selector then ()
        else error "N2 full-label readers have the wrong packet kinds"
      val masks = [10,2,2,2]
      val _ = Comma_CRT_Guarded_Cofactor.guard masks
      val work = Unsynchronized.ref 0
      fun reserve () =
        if !work < 1000 then work := !work + 1
        else error "Class-zero isolate exceeded its checked reader budget"
      fun compare_reader root expected =
        let
          val actual: Compare.reader =
            {arena=reader_graph,id=root,receiving=false}
          val expected_graph = materialize ctxt 1 [expected]
          val reference: Compare.reader =
            {arena=expected_graph,id=0,receiving=false}
        in Compare.compare_counted reserve ctxt masks I actual reference end
      val summary = compare_reader (#summary n2)
        (Items [String "summary",Number 0,Number 0])
      val selector = compare_reader (#selector n2) (Items [String "residue",Number 0])
      val actual_control: Compare.reader =
        {arena=source_graph,id= #control physical_n2,receiving=false}
      val stop_graph = materialize ctxt 1 [Items [String "stop",Number 0]]
      val expected_control: Compare.reader =
        {arena=stop_graph,id=0,receiving=false}
      val control = Compare.compare_counted reserve ctxt masks I
        actual_control expected_control
      val control_match = control
      fun checkpoint stage = Comma_Proof_Profile.report ("N2 exact class zero stage=" ^ stage)
      val _ = checkpoint "checked-readers-ready"
      val _ = Graph.check_negative_controls ()
      val (rows,_,_) = Graph.typed_rows [row0]
      val labeled_rows = Graph.record_terms rows
      val (label,slots) = Graph.demand_facts ctxt labeled_rows
        (0,0,0,false,Graph.No_Children)
      val children = @{term "comma_future_ordered_children ::
        (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> nat list"} $
        (@{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
          nat \<Rightarrow> nat option \<times> nat option"} $ (Graph.graph_rows_of $ labeled_rows))
      val empty_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (children $ nat 0,
        HOLogic.mk_list @{typ nat} []))
      val empty = Goal.prove ctxt [] [] empty_goal (fn {context,...} =>
        let val ss = context |> Simplifier.add_simps
          @{thms comma_future_labeled_graph_rows_def comma_future_class_children_def
            comma_future_class_lookup_def comma_future_ordered_children_def comma_future_edge_def
            list.map map_filter_simps map_of_Cons_code option.case prod.case simp_thms}
        in SOLVED' (simp_tac ss) 1 end)
      val terminal_rule = Drule.infer_instantiate ctxt
        [( ("children",0), Thm.cterm_of ctxt children), (("q",0), Thm.cterm_of ctxt (nat 0))]
        @{thm comma_all_branches_terminate.terminal}
      val terminal = terminal_rule OF [empty]
      val _ = checkpoint "checked-terminal-ready"
      val source = @{thm comma_crt_n2_class_guard_source}
      val phase = Free ("n2_phase",@{typ nat})
      val range = HOLogic.mk_Trueprop
        (HOLogic.mk_binrel @{const_name less} (phase,nat 924))
      val clock = @{term comma_summary_clock_of} $ phase
      val box = @{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard masks
      val in_box = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,box))
      val source_clock = @{term comma_summary_clock_of} $
        (HOLogic.mk_binop @{const_name modulo} (phase,nat 924))
      val source_in_box = HOLogic.mk_Trueprop (HOLogic.mk_mem (source_clock,box))
      val source_condition = Goal.prove ctxt ["n2_phase"] [range,in_box] source_in_box
        (fn {context,prems,...} =>
          let val ss = put_simpset HOL_basic_ss context |> Simplifier.add_simps
            [@{thm comma_summary_clock_924},nth prems 1]
          in SOLVED' (simp_tac ss) 1 end)
      val source_at_phase = Drule.infer_instantiate ctxt
        [(("crt_phase",0),Thm.cterm_of ctxt phase)] source
      val control_at_clock = Drule.infer_instantiate ctxt
        [(("crt_clock",0),Thm.cterm_of ctxt source_clock)] (#proof control_match)
      val boundary = HOLogic.mk_prod (@{term Comma_N},HOLogic.mk_prod (nat 2,phase))
      val initial = @{term comma_finite_initial} $ boundary
      val chart = @{term comma_summary_chart_control} $ phase $ initial
      val projected = @{term comma_crt_chart_projection} $ phase $ chart
      val stop = @{term Comma_Summary_Stop} $ @{term Comma_Terminal_Landmine}
      val source_projection = Goal.prove ctxt ["n2_phase"] [range,in_box]
        (HOLogic.mk_Trueprop (HOLogic.mk_eq (projected,stop)))
        (fn {context,prems,...} =>
          let
            val phase_guard = source_condition OF prems
            val source_fact = source_at_phase OF [phase_guard]
            val clock_fact = control_at_clock OF [phase_guard]
            val source_eq = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of source_fact))
            val clock_eq = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of clock_fact))
            val _ = if #1 source_eq aconv #1 clock_eq then ()
              else error "N2 source and reader controls are not the same read"
            val joined = @{thm trans} OF [@{thm sym} OF [source_fact],clock_fact]
          in
            resolve_tac context @{thms option.inject[THEN iffD1]} 1 THEN
            resolve_tac context [joined] 1
          end)
      val semantic_rule = Drule.infer_instantiate ctxt
        [(("r",0),Thm.cterm_of ctxt phase)]
        @{thm comma_crt_n2_stop_semantics_from_projection}
      val semantics_goal = @{term comma_boundary_summary_semantics} $
        (HOLogic.mk_prod (@{term Comma_N},HOLogic.mk_prod (nat 2,phase))) $
        (@{term Comma_Landmine_At} $ nat 0)
      val semantics = Goal.prove ctxt ["n2_phase"] [range,in_box]
        (HOLogic.mk_Trueprop semantics_goal)
        (fn {context,prems,...} =>
          let val phase_fact = List.nth (prems,0)
              val projection_fact = source_projection OF prems
          in resolve_tac context [semantic_rule OF [phase_fact,projection_fact]] 1 end)
      (* Compose the source and typed row receipts without simplifying the
         bodies of the guarded selector and output graphs. *)
      val phase_clock = @{term comma_summary_clock_of} $ phase
      val physical_read = Thm.term_of (#read (get source_graph (#control physical_n2)))
      val summary_read = Thm.term_of (#read (get reader_graph (#summary n2)))
      val selector_read = Thm.term_of (#read (get reader_graph (#selector n2)))
      val source_summary = Free ("n2_summary",@{typ "comma_summary_clock \<Rightarrow>
        nat \<Rightarrow> nat \<times> comma_decade_terminal"})
      fun specialize context pairs theorem =
        Drule.infer_instantiate context
          (map (fn (name,t) => ((name,0),Thm.cterm_of context t)) pairs) theorem
      fun gated read = specialize ctxt [("read",read),("c",phase_clock)] @{thm comma_crt_n2_head_selected}
      fun guarded read =
        let val func = fastype_of read
            val scope = @{typ comma_boundary_kind} --> @{typ nat} --> func
        in Const (@{const_name comma_crt_n2_head_gate},func --> scope) $ read end
      val projected_rule = specialize ctxt [("summary",source_summary),("p",phase),
        ("control",guarded physical_read),("emit",guarded summary_read)]
        @{thm comma_crt_n2_checked_stop_projection}
      val row_rule = specialize ctxt [("rows",labeled_rows),("p",phase),
        ("read",guarded selector_read),("emit",guarded summary_read)]
        @{thm comma_crt_n2_checked_terminal_row}
      fun witnessed context assumptions read raw =
        let
          val selected = specialize context [("crt_clock",phase_clock)] raw OF [nth assumptions 1]
        in @{thm trans} OF [gated read,selected] end
      val _ = checkpoint "projected-head-start"
      val projected_readout_fact = Goal.prove ctxt ["n2_phase","n2_summary"] [range,in_box]
        (Thm.concl_of projected_rule) (fn {context,prems,...} =>
          let val observed = witnessed context prems physical_read (#proof control_match)
              val emit = witnessed context prems summary_read (#proof summary)
          in resolve_tac context [projected_rule OF [observed,source_projection OF prems,emit]] 1 end)
      val _ = checkpoint "projected-head-complete"
      val row_binding_fact = Goal.prove ctxt ["n2_phase"] [range,in_box]
        (Thm.concl_of row_rule) (fn {context,prems,...} =>
          let val selected = witnessed context prems selector_read (#proof selector)
              val emit = witnessed context prems summary_read (#proof summary)
          in resolve_tac context [row_rule OF [selected,emit,label,slots]] 1 end)
      val _ = checkpoint "ordered-row-complete"
      val proofs = [source,#proof control_match,#proof summary,#proof selector,
        terminal,label,slots,source_projection,semantics,projected_readout_fact,row_binding_fact]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "N2 full-label class-zero Stop isolate" proofs
      val _ = if null (Thm_Deps.all_oracles proofs) andalso
          not (Thm_Deps.has_skip_proof proofs) then ()
        else error "Class-zero isolate depends on an oracle or skipped proof"
      val _ = writeln ("N2 class-zero isolate comparisons=" ^ Int.toString (!work) ^
        " graph_rows=1 label=(0,Landmine) live=false slots=none" ^
        " physical_control=7073 mask=[10,2,2,2]")
    in proofs end

  (* Exercise the production balanced-table selector on two exact rows. The
     second row only checks ordered slot preservation; it carries no physical
     source authority and makes no whole-graph closure claim. *)
  fun indexed_table_fixture lthy proposal =
    let
      fun checkpoint stage = Comma_Proof_Profile.report
        ("Indexed table fixture stage=" ^ stage)
      val _ = checkpoint "proposal-rows-start"
      val fields = (case proposal of Object fields => fields
        | _ => error "Indexed table fixture needs the typed real-head proposal")
      val source_classes = list_field "classes" fields
      val _ = checkpoint ("proposal-rows-ready count=" ^ Int.toString (length source_classes))
      val real_dead_row = (case source_classes of row::_ => row
        | [] => error "Indexed table fixture received an empty source class table")
      val _ = (case real_dead_row of
          Items [Number 0,Number 0,Number 0,Items [Items [String "none"]]] => ()
        | _ => error "Indexed table fixture source row zero changed")
      val live_ordered_row = Items [Number 0,Number 5,Number 1,
        Items [Items [String "N",Number 1],Items [String "Z",Number 0]]]
      val declarations = [real_dead_row,live_ordered_row]
      val _ = checkpoint "two-demanded-rows-parse-start"
      val (rows,_,_) = Graph.typed_rows declarations
      val labeled_rows = HOLogic.dest_list (Graph.record_terms rows)
      val _ = checkpoint "two-demanded-rows-parse-complete"
      val row_type = fastype_of (hd labeled_rows)
      val _ = checkpoint "balanced-table-build-start"
      val (table,lthy') = Comma_CRT_Balanced_Table.make
        "crt_class_indexed_rows" row_type labeled_rows lthy
      val _ = checkpoint "balanced-table-build-complete"
      val table_term = #table table
      val table_type = fastype_of table_term
      val nat_type = @{typ nat}
      val row_list_type = HOLogic.listT row_type
      val table_nth = Const (@{const_name nth},table_type --> nat_type --> row_type) $
        table_term
      val row_at_zero = #lookup table 0
      val row_at_one = #lookup table 1
      val indices = HOLogic.mk_list nat_type [nat 0,nat 1]
      val indexed_rows = Const (@{const_name map},
        (nat_type --> row_type) --> HOLogic.listT nat_type --> row_list_type) $
        table_nth $ indices
      val literal_rows = HOLogic.mk_list row_type labeled_rows
      val selected_rows_goal = HOLogic.mk_Trueprop
        (HOLogic.mk_eq (indexed_rows,literal_rows))
      val named_ctxt = Local_Theory.target_of lthy'
      val _ = checkpoint "selected-rows-proof-start"
      val selected_rows = Goal.prove named_ctxt [] [] selected_rows_goal
        (fn {context,...} =>
          let val ss = put_simpset HOL_basic_ss context |> Simplifier.add_simps
            ([row_at_zero,row_at_one] @ @{thms list.map})
          in simp_tac ss 1 end)
      val _ = checkpoint "selected-rows-proof-complete"
      val class_row_type = @{typ "nat comma_future_class_row"}
      val class_projection = Const (@{const_name fst},row_type --> class_row_type)
      val row_at = Abs ("class_index",nat_type,
        class_projection $ (table_nth $ Bound 0))
      val class_row_zero = Goal.prove named_ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_eq
          (class_projection $ (table_nth $ nat 0),
            class_projection $ (List.nth (labeled_rows,0)))))
        (fn {context,...} =>
          let val ss = put_simpset HOL_basic_ss context
            |> Simplifier.add_simps [row_at_zero,@{thm fst_conv}]
          in simp_tac ss 1 end)
      val _ = checkpoint "class-row-zero-lookup-complete"
      val class_row_one = Goal.prove named_ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_eq
          (class_projection $ (table_nth $ nat 1),
            class_projection $ (List.nth (labeled_rows,1)))))
        (fn {context,...} =>
          let val ss = put_simpset HOL_basic_ss context
            |> Simplifier.add_simps [row_at_one,@{thm fst_conv}]
          in simp_tac ss 1 end)
      val _ = checkpoint "class-row-one-lookup-complete"
      val key_selector = Const (@{const_name comma_future_class_key},
        class_row_type --> nat_type)
      val live_selector = Const (@{const_name comma_future_class_live},
        class_row_type --> @{typ bool})
      val slots_type = HOLogic.mk_prodT (@{typ "nat option"},@{typ "nat option"})
      val slots_selector = Const (@{const_name comma_future_class_slots},
        class_row_type --> slots_type)
      val none = Const (@{const_name None},@{typ "nat option"})
      fun some value = Const (@{const_name Some},
        nat_type --> @{typ "nat option"}) $ nat value
      val row_zero_slots = HOLogic.mk_prod (none,none)
      val row_one_slots = HOLogic.mk_prod (some 1,some 0)
      val field_selector_simps = @{thms comma_future_class_row.select_convs}
      fun field_fact label index projected selector value =
        let
          val _ = checkpoint ("field-" ^ label ^ "-start")
          val fact = Goal.prove named_ctxt [] []
          (HOLogic.mk_Trueprop (HOLogic.mk_eq
            (selector $ (class_projection $ (table_nth $ nat
              index)),value)))
          (fn {context,...} =>
            let
              val lookup_ss = put_simpset HOL_basic_ss context
                |> Simplifier.add_simps
                  [projected,@{thm fst_conv},@{thm snd_conv}]
              val record_ss = context |> Simplifier.add_simps field_selector_simps
            in simp_tac lookup_ss 1 THEN simp_tac record_ss 1 end)
          val _ = checkpoint ("field-" ^ label ^ "-complete")
        in fact end
      val key_zero = field_fact "row0-key" 0 class_row_zero key_selector (nat 0)
      val live_zero = field_fact "row0-live" 0 class_row_zero live_selector @{term False}
      val slots_zero = field_fact "row0-slots" 0 class_row_zero slots_selector row_zero_slots
      val key_one = field_fact "row1-key" 1 class_row_one key_selector (nat 1)
      val live_one = field_fact "row1-live" 1 class_row_one live_selector @{term True}
      val slots_one = field_fact "row1-slots" 1 class_row_one slots_selector row_one_slots
      val key_cases = Drule.infer_instantiate named_ctxt
        [(("row_at",0),Thm.cterm_of named_ctxt row_at)]
        @{thm comma_crt_indexed_key_two}
      val key_cases_normalized = Conv.fconv_rule
        (Conv.top_sweep_conv (K (Thm.beta_conversion true)) named_ctxt) key_cases
      val key_cases_row_zero = Thm.implies_elim key_cases_normalized key_zero
      val bounded_key = Thm.implies_elim key_cases_row_zero key_one
      val interval = Const (@{const_name upt},nat_type --> nat_type -->
        HOLogic.listT nat_type) $ nat 0 $ nat 2
      val class_row_list_type = HOLogic.listT class_row_type
      val indexed_class_rows = Const (@{const_name map},
        (nat_type --> class_row_type) --> HOLogic.listT nat_type -->
          HOLogic.listT class_row_type) $ row_at $ interval
      val class_read_type = HOLogic.mk_prodT (@{typ bool},slots_type)
      val class_read_option_type = Type (@{type_name option},[class_read_type])
      val class_lookup = Const (@{const_name comma_future_class_lookup},
        class_row_list_type --> nat_type --> class_read_option_type) $ indexed_class_rows
      val lookup_law = @{thm comma_crt_indexed_class_lookup}
      fun lookup_law_at index =
        let
          val raw = Drule.infer_instantiate named_ctxt
            [(("row_at",0),Thm.cterm_of named_ctxt row_at),
             (("bound",0),Thm.cterm_of named_ctxt (nat 2)),
             (("q",0),Thm.cterm_of named_ctxt (nat index))] lookup_law
          val normalized = Conv.fconv_rule
            (Conv.top_sweep_conv (K (Thm.beta_conversion true)) named_ctxt) raw
          val exact = Goal.prove named_ctxt [] [] (Thm.concl_of normalized)
            (fn {context,...} =>
              resolve_tac context [normalized] 1 THEN
              resolve_tac context [bounded_key] 1 THEN
              assume_tac context 1)
        in exact end
      fun expected_read live slots =
        Const (@{const_name Some},class_read_type --> class_read_option_type) $
          HOLogic.mk_prod (live,slots)
      fun exact_indexed_read label index live slots field_facts =
        let
          val _ = checkpoint ("ordered-read-" ^ label ^ "-start")
          val target = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (class_lookup $ nat index,expected_read live slots))
          val law = lookup_law_at index
          val index_bound = Goal.prove named_ctxt [] []
            (HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less}
              (nat index,nat 2)))
            (fn {context,...} => Arith_Data.arith_tac context 1)
          val fact = Goal.prove named_ctxt [] [] target
            (fn {context,...} =>
              let
                val exact = put_simpset HOL_basic_ss context
                  |> Simplifier.add_simps (law::field_facts)
                val conditional = put_simpset HOL_basic_ss context
                  |> Simplifier.add_simps @{thms if_True if_False}
              in
                simp_tac exact 1 THEN
                Method.insert_tac context [index_bound] 1 THEN
                asm_full_simp_tac conditional 1
              end)
          val _ = checkpoint ("ordered-read-" ^ label ^ "-complete")
        in fact end
      val read_zero = exact_indexed_read "row-zero" 0 @{term False}
        row_zero_slots [live_zero,slots_zero]
      val read_one = exact_indexed_read "row-one" 1 @{term True}
        row_one_slots [live_one,slots_one]
      val swapped_declaration =
        [Items [Number 0,Number 0,Number 0,Items [Items [String "none"]]],
         Items [Number 0,Number 5,Number 1,
           Items [Items [String "N",Number 0],Items [String "Z",Number 1]]]]
      val (swapped_rows,_,_) = Graph.typed_rows swapped_declaration
      val swapped_labeled = nth (HOLogic.dest_list (Graph.record_terms swapped_rows)) 1
      val swapped_goal = HOLogic.mk_Trueprop (HOLogic.mk_not
        (HOLogic.mk_eq (table_nth $ nat 1,swapped_labeled)))
      val swapped_mismatch = Goal.prove named_ctxt [] [] swapped_goal
        (fn {context,...} =>
          let val exact = put_simpset HOL_basic_ss context |> Simplifier.add_simps [row_at_one]
          in simp_tac exact 1 THEN SOLVED' (simp_tac context) 1 end)
      val proofs = [row_at_zero,row_at_one,class_row_zero,class_row_one,
        key_zero,live_zero,slots_zero,key_one,live_one,slots_one,bounded_key,
        selected_rows,read_zero,read_one,swapped_mismatch,
        @{thm comma_crt_indexed_key_two},@{thm comma_crt_indexed_class_lookup},
        @{thm comma_crt_indexed_map_of}]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean named_ctxt
        "balanced indexed two-row table and ordered-read fixture" proofs
      val _ = if null (Thm_Deps.all_oracles proofs) andalso
          not (Thm_Deps.has_skip_proof proofs) then ()
        else error "Indexed table and ordered-read fixture depends on an oracle or skip"
      val _ = writeln ("Indexed two-row table reads=2 actual_row0=true " ^
        "ordered_slots=N1/Z0 swapped_order_refused=true")
    in (proofs,lthy') end
end
