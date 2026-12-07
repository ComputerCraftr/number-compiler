(* Check physical sector readers once, in source chart order. The exact
   Entry selector handles local CRT partitions and each selected successor
   consumes the corresponding source-bound chart receipt. *)
structure Comma_CRT_Physical_Source_Closure =
struct
  open Comma_CRT_Proposals
  open Comma_CRT_Source_Charts
  structure Source = Comma_CRT_Source_Read
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Checked = Table (type key = term * int list
    val ord = prod_ord Term_Ord.fast_term_ord (list_ord int_ord))

  (* The physical Entry/Near facts belong to this fixed theory context.
     A new root gets its own graph-bound proof, budget, and comparisons. *)
  val full = [15,7,127,2047]
  structure Sector_Receipts = Theory_Data
  (
    type T = thm Termtab.table
    val empty = Termtab.empty
    fun merge (left,right) =
      Termtab.merge (fn (x,y) => Thm.prop_of x aconv Thm.prop_of y) (left,right)
  )

  fun prepare_with link ctxt prepared graph bindings =
    let
      val {phase,clock,condition,read,move=physical_move,...} = Source.source ctxt prepared
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms comma_near_closed_germ_def comma_cycle_length_fast_def
          comma_finite_period_fast_def comma_near_residual_count_eval nth_Cons' Let_def}
      fun move masks (chart as Near (f,0,h)) =
            if f < 1 orelse f > 9 orelse h < 1 orelse h > 540 then physical_move masks chart
            else
              let
                val value = @{term comma_near_closed_germ} $ nat f $ nat h
                val computed = Simplifier.rewrite arithmetic (Thm.cterm_of ctxt value)
                val result = try HOLogic.dest_prod (Thm.term_of (Thm.rhs_of computed))
                fun natural term = try (snd o HOLogic.dest_number) term
              in (case result of
                  SOME (n,t) => (case (natural n,natural t) of
                    (SOME steps,SOME target) =>
                      if steps > 0 andalso 0 < target andalso target <= 540 then
                        let
                          val target_chart = Near (f,0,target)
                          val proposition = Source.equality (read $ chart_term chart) (read $ chart_term target_chart)
                          val equality = computed RS @{thm meta_eq_to_obj_eq}
                          val proof = Goal.prove ctxt ["crt_phase"] [] proposition (fn {context,...} =>
                            resolve_tac context @{thms comma_crt_near_closed_control} 1 THEN
                            SOLVED' (simp_tac (context |> Simplifier.add_simps [equality])) 1 THEN
                            resolve_tac context [equality] 1)
                        in Source.Step (SOME target_chart,proof) end
                      else physical_move masks chart
                  | _ => physical_move masks chart)
                | NONE => physical_move masks chart)
              end
        | move masks chart = physical_move masks chart
      val source_segment = Source.make_near_segment ctxt phase move
      fun leaf (id,node: node) known =
        (case (#kind node,#shape node) of
          (Control,Literal label) => Termtab.default (label,id) known | _ => known)
      val labels = fold leaf (Inttab.dest graph) Termtab.empty
      fun binding (Items (String _ :: source :: Number id :: _)) =
            let val pos = chart source
            in if #kind (get graph id) = Control then (chart_term pos,id)
               else error "Physical chart has a foreign reader type" end
        | binding _ = error "Malformed physical chart reader binding"
      val declared = fold (Termtab.update_new o binding) bindings Termtab.empty
      val completed_charts = Unsynchronized.ref (Sector_Receipts.get (Proof_Context.theory_of ctxt))
      val source_comparisons = Compare.control_scope ctxt graph (Inttab.size graph)
      fun chart_reader pos = (case Termtab.lookup declared (chart_term pos) of
        SOME id => id | NONE => error "A physical chart has no proposed reader")
      fun check sector limit root start =
        let
          val _ = if limit > 0 then ()
            else error "Invalid CRT source-partition extent"
          fun reader id: Compare.reader = {arena=graph,id=id,receiving=false}
          val _ = if chart_reader start = root then ()
            else error "Source partition needs its exact head reader"
          val project = @{term comma_crt_chart_projection} $ phase
          val some = Const (@{const_name Some}, label_type Control -->
            Type (@{type_name option}, [label_type Control]))
          fun observe id physical c = HOLogic.mk_eq (Compare.expression (reader id) c,some $ physical)
          fun property chart = lambda Compare.clock
            (observe (chart_reader chart) (project $ (read $ chart_term chart)) Compare.clock)
          val decoded = Source.projection_context ctxt |>
            Simplifier.add_simps @{thms comma_crt_chart_projection_def}
          val checked = Unsynchronized.ref Checked.empty
          val local_work = Unsynchronized.ref 0
          val local_peak = Unsynchronized.ref 0
          val receiving = Unsynchronized.ref 0
          val symbolic_links = Unsynchronized.ref 0
          val weaken = Cofactor.make_weaken ctxt
          val membership = lambda Compare.clock (HOLogic.mk_mem (Compare.clock,
            @{term comma_crt_box} $ Cofactor.guard full))
          val full_box = Compare.prove_here ctxt full membership
            (fn {context,prems,...} => resolve_tac context prems 1)
          val issued = Unsynchronized.ref 0
          val current_chart = Unsynchronized.ref "not-entered"
          val current_guard = Unsynchronized.ref "not-entered"
          val operation = Unsynchronized.ref "not-entered"
          fun charge () =
            if !local_work < limit then
              (issued := !issued+1; local_work := !local_work+1)
            else error ("CRT source chart budget exhausted: operation=" ^ !operation ^
              " chart=" ^ !current_chart ^ " guard=" ^ !current_guard ^
              " checked=" ^ Int.toString (!issued) ^ " local_work=" ^ Int.toString (!local_work))
          fun under box chart tactic =
            Goal.prove ctxt ["crt_phase"] [condition box]
              (HOLogic.mk_Trueprop (Envir.beta_norm (property chart $ clock))) tactic
          fun at_clock proof = Drule.infer_instantiate ctxt
            [(("crt_clock",0),Thm.cterm_of ctxt clock)] proof
          fun compare box (parent,child) =
            at_clock (#proof (#compare source_comparisons charge parent child box))
          fun located op_name chart box =
            (current_chart := Syntax.string_of_term ctxt (chart_term chart);
             current_guard := commas (map Int.toString box);
             operation := op_name)
          fun finish box chart step =
            let
              val physical = Drule.infer_instantiate ctxt
                [(("crt_phase",0),Thm.cterm_of ctxt phase)] step
              val (_,outcome) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of physical))
              val expected = Simplifier.rewrite decoded (Thm.cterm_of ctxt (project $ outcome))
              val label = (case Termtab.lookup labels (Thm.term_of (Thm.rhs_of expected)) of
                SOME id => id | NONE => error "Physical source response is missing from the control arena")
              val _ = located "terminal-reader-comparison" chart box
              val parent = chart_reader chart
              val agreement = if parent = label then NONE else SOME (compare box (parent,label))
            in under box chart (fn {context,prems} =>
              let
                val rewrite = put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps
                    ([Source.guarded_step context phase prems physical,expected] @
                      map Lazy.force (the_list (#definition (get graph label))))
              in (case agreement of
                NONE => SOLVED' (simp_tac rewrite) 1
              | SOME fact => resolve_tac context [@{thm trans} OF [fact OF prems]] 1 THEN
                    SOLVED' (simp_tac rewrite) 1)
              end)
            end
          fun compose box chart next step tail =
            let
              val parent = chart_reader chart
              val child = chart_reader next
              val _ = located "ordered-reader-comparison" chart box
              val agreement =
                if parent = child then NONE
                else (case link (chart,next,box) of
                    SOME proof => (symbolic_links := !symbolic_links + 1; SOME (at_clock proof))
                  | NONE => SOME (compare box (parent,child)))
            in under box chart (fn {context,prems} =>
              let
                val child_fact = tail OF prems
                val linked = (case agreement of NONE => child_fact
                  | SOME proof => @{thm trans} OF [proof OF prems,child_fact])
                val rewrite = put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps [Source.guarded_step context phase prems step]
              in SOLVED' (simp_tac rewrite THEN' (TRY o resolve_tac context [linked])) 1 end)
            end
          fun prove visited box chart =
            let
              val term = chart_term chart
              val leading = (case chart of Entry (f,_,_) => f | Near (f,_,_) => f)
              val key = (term,box)
              val retained = if box = full then
                  Termtab.lookup (!completed_charts) term else Checked.lookup (!checked) key
            in (case retained of
              SOME proof =>
                let
                  val exact = Source.at_phase ctxt phase proof
                  val premise = condition box
                  val wanted = HOLogic.mk_Trueprop (Envir.beta_norm (property chart $ clock))
                  val _ = if Thm.concl_of exact aconv wanted andalso
                      (case Thm.prems_of exact of [p] => p aconv premise | _ => false) andalso null (Thm.hyps_of exact)
                    then () else error "Retained physical chart proof has a different source or guard"
                  val _ = if leading = sector then () else receiving := !receiving+1
                in proof end
            | NONE =>
                let
                  val _ = if leading = sector then ()
                    else error "Receiving source sector lacks a checked chart receipt"
                  val _ = if Termtab.defined visited term
                    then error "Source partition has a cyclic chart action" else ()
                  val _ = located "chart" chart box
                  val _ = charge ()
                  val action = (case chart of Near _ =>
                      let val (target,step) = #issue source_segment
                        (fn () => (operation := "near-segment"; charge ())) chart
                      in Source.Step (target,step) end
                    | _ => move box chart)
                  val proof = (case action of
                    Source.Partition (axis,parts) =>
                      let
                        fun child mask =
                          (mask,prove visited (Compare.select box axis mask) chart)
                      in Cofactor.join_on ctxt ["crt_phase"] clock box axis
                        (map child parts) (property chart) end
                  | Source.Step (NONE,step) => finish box chart step
                  | Source.Step (SOME next,step) =>
                      let val known = Termtab.update_new (term,()) visited
                      val successor =
                            let
                              val prior_work = !local_work
                              val _ = local_work := 0
                              val certificate = prove known full next
                              val _ = local_peak := Int.max (!local_peak,!local_work)
                              val _ = local_work := prior_work
                            in if box = full then certificate
                               else
                                 let
                                   val narrowed = under box next (fn {context,prems} =>
                                     let
                                       val inside = at_clock (weaken box full membership full_box) OF prems
                                     in resolve_tac context [certificate OF [inside]] 1 end)
                                 in narrowed end
                            end
                      in compose box chart next step successor end)
                  val _ = if box = full then
                    completed_charts := Termtab.update_new (term,proof) (!completed_charts)
                    else checked := Checked.update_new (key,proof) (!checked)
                in proof end)
            end
          val proof = prove Termtab.empty full start
          val _ = local_peak := Int.max (!local_peak,!local_work)
        in {proof=proof,issued= !issued,local_peak= !local_peak,receiving= !receiving,
            symbolic_links= !symbolic_links} end

      fun check_candidates limit f candidates =
        let
          val _ = if null candidates then error "Empty physical source sector" else ()
          val prior = Termtab.size (!completed_charts)
          fun check_chart (index,(id,chart)) =
            let val result = check f limit id chart
                val _ = if (index+1) mod 32 = 0 then
                  Comma_Proof_Profile.report ("CRT source sector=" ^ Int.toString f ^
                    " checked_roots=" ^ Int.toString (index+1)) else ()
            in result end
          val results = map_index check_chart candidates
          val proofs = map #proof results
          val uses = fold (fn result => fn n => #symbolic_links result + n) results 0
          val _ = writeln ("CRT physical sector=" ^ Int.toString f ^
            " source_charts=" ^ Int.toString (length candidates) ^
            " new_charts=" ^ Int.toString (Termtab.size (!completed_charts) - prior) ^
            " work=" ^ Int.toString (fold (fn result => fn n => #issued result + n) results 0) ^
            " receiving=" ^ Int.toString (fold (fn result => fn n => #receiving result + n) results 0) ^
            " local_peak=" ^ Int.toString (fold (fn result => fn n => Int.max (#local_peak result,n)) results 0) ^
            " symbolic_links=" ^ Int.toString uses ^
            " cofactor_issued=" ^ Int.toString (#issued source_comparisons ()) ^
            " cofactor_reused=" ^ Int.toString (#reused source_comparisons ()))
        in {proofs=proofs,symbolic_links=uses,
          publish=Local_Theory.background_theory (Sector_Receipts.put (!completed_charts))} end
      fun sector limit f =
        let
          fun decode term =
            let val (kind,args) = strip_comb term
                fun n body = snd (HOLogic.dest_number body)
            in case args of [a,d,h] =>
                 if n a = f andalso n d = 0 then
                   if kind = @{term Comma_Near} then SOME (Near (f,0,n h))
                   else if kind = @{term Comma_Entry} then SOME (Entry (f,0,n h))
                   else error "Unknown declared physical source chart"
                 else NONE
               | _ => error "Malformed declared physical source chart"
            end
          val candidates = map_filter (fn (term,id) => Option.map (pair id) (decode term))
            (Termtab.dest declared)
        in check_candidates limit f candidates end
      fun selected limit f charts =
        check_candidates limit f (map (fn chart => (chart_reader chart,chart)) charts)
    in {sector=sector,selected=selected} end

  fun prepare_current link lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {graph,...} = Comma_CRT_Future_Head_Registry.require thy
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      val top = (case proposal of Object fields => fields
        | _ => error "Malformed future head source")
      val source = (case field "source_control" top of Object fields => fields
        | _ => error "Malformed physical chart source")
      val bindings = (case field "bindings" source of Items rows => rows
        | _ => error "Missing physical chart bindings")
    in prepare_with link ctxt (Comma_CRT_Entry_Guard.prepare ctxt) graph bindings end

  fun publish f lthy =
    let val {sector,...} = prepare_current (K NONE) lthy
        val {proofs,publish=publish_sector,...} = sector 250 f
    in (proofs,publish_sector lthy) end
end
