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
      val singleton = Graph.certify ctxt [row0]
      val (label,slots) = Graph.demand_facts ctxt singleton
        (0,0,0,false,Graph.No_Children)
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
      val proofs = [source,#proof control_match,#proof summary,#proof selector,
        #theorem singleton,label,slots,source_projection,semantics]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "N2 full-label class-zero Stop isolate" proofs
      val _ = if null (Thm_Deps.all_oracles proofs) andalso
          not (Thm_Deps.has_skip_proof proofs) then ()
        else error "Class-zero isolate depends on an oracle or skipped proof"
      val _ = writeln ("N2 class-zero isolate comparisons=" ^ Int.toString (!work) ^
        " graph_rows=1 label=(0,Landmine) live=false slots=none" ^
        " physical_control=7073 mask=[10,2,2,2]")
    in proofs end
end
