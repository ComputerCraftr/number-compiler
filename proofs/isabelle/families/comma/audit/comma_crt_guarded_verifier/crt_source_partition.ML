(* Authenticate a control reader under a full product of admitted CRT ports.
   Entry splits only on the source displacement's unresolved coordinates. *)
structure Comma_CRT_Source_Partition =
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
  datatype boundary_side = North | Zero

  fun prepare ctxt prepared graph =
    let
      val {phase,clock,condition,read,move,stats} = Source.source ctxt prepared
      val source_segment = Source.make_near_segment ctxt phase move
      fun leaf (id,node: node) known =
        (case (#kind node,#shape node) of
          (Control,Literal label) => Termtab.default (label,id) known | _ => known)
      val labels = fold leaf (Inttab.dest graph) Termtab.empty
      fun check limit root masks start finish_source =
        let
          val _ = if limit > 0 then ()
            else error "Invalid CRT source-partition extent"
          val _ = Cofactor.guard masks
          fun reader id: Compare.reader = {arena=graph,id=id,receiving=false}
          val control = reader root
          val _ = if #kind (Compare.node control) = Control then ()
            else error "Source partition needs a control reader"
          val project = @{term comma_crt_chart_projection} $ phase
          val some = Const (@{const_name Some}, label_type Control -->
            Type (@{type_name option}, [label_type Control]))
          fun observe physical c = HOLogic.mk_eq (Compare.expression control c,some $ physical)
          fun property chart = lambda Compare.clock (observe (project $ (read $ chart_term chart)) Compare.clock)
          val decoded = Source.projection_context ctxt |>
            Simplifier.add_simps @{thms comma_crt_chart_projection_def}
          val prior = stats ()
          val prior_segment = #stats source_segment ()
          val checked = Unsynchronized.ref Checked.empty
          val issued = Unsynchronized.ref 0
          val reused = Unsynchronized.ref 0
          val comparisons = Unsynchronized.ref Inttab.empty
          val splits = Unsynchronized.ref 0
          fun charge () = if !issued < limit then issued := !issued+1
            else error "CRT source partition exceeds its checked-work budget"
          fun under box chart tactic =
            Goal.prove ctxt ["crt_phase"] [condition box]
              (HOLogic.mk_Trueprop (Envir.beta_norm (property chart $ clock))) tactic
          fun at_clock proof = Drule.infer_instantiate ctxt
            [(("crt_clock",0),Thm.cterm_of ctxt clock)] proof
          fun finish box chart step =
            let
              val physical = Drule.infer_instantiate ctxt
                [(("crt_phase",0),Thm.cterm_of ctxt phase)] step
              val (_,outcome) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of physical))
              val expected = Simplifier.rewrite decoded (Thm.cterm_of ctxt (project $ outcome))
              val label = (case Termtab.lookup labels (Thm.term_of (Thm.rhs_of expected)) of
                SOME id => id | NONE => error "Physical source response is missing from the control arena")
              val compare = (case Inttab.lookup (!comparisons) label of
                SOME existing => existing
              | NONE => let val fresh = Compare.make_counted charge ctxt I control (reader label)
                in comparisons := Inttab.update_new (label,fresh) (!comparisons); fresh end)
              val {proof,...} = compare box
              val agreement = at_clock proof
            in under box chart (fn {context,prems} =>
              let
                val matched = @{thm trans} OF [agreement OF prems]
                val rewrite = put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps [Source.guarded_step context phase prems physical,expected]
              in resolve_tac context [matched] 1 THEN SOLVED' (simp_tac rewrite) 1 end)
            end
          fun compose box chart step tail =
            under box chart (fn {context,prems} =>
              let val rewrite = put_simpset HOL_basic_ss context |>
                Simplifier.add_simps [Source.guarded_step context phase prems step]
              in SOLVED' (simp_tac rewrite THEN'
                (TRY o resolve_tac context [tail OF prems])) 1 end)
          fun prove visited box chart =
            let
              val term = chart_term chart
              val key = (term,box)
            in (case Checked.lookup (!checked) key of
              SOME proof => (reused := !reused+1; proof)
            | NONE =>
                let
                  val _ = if Termtab.defined visited term
                    then error "Source partition has a cyclic chart action" else ()
                  val _ = charge ()
                  val action = (case chart of Near _ =>
                      let val (target,step) = #issue source_segment charge chart
                      in Source.Step (target,step) end
                    | _ => move box chart)
                  val proof = (case action of
                    Source.Partition (axis,parts) =>
                      let
                        val _ = splits := !splits+1
                        fun child mask =
                          (mask,prove visited (Compare.select box axis mask) chart)
                      in Cofactor.join_on ctxt ["crt_phase"] clock box axis
                        (map child parts) (property chart) end
                  | Source.Step (NONE,step) => finish box chart step
                  | Source.Step (SOME next,step) =>
                      let val known = Termtab.update_new (term,()) visited
                      in compose box chart step (prove known box next) end)
                  val _ = checked := Checked.update_new (key,proof) (!checked)
                in proof end)
            end
          val chart = prove Termtab.empty masks start
          val proof = finish_source observe chart
          val spent = stats ()
          val segment_spent = #stats source_segment ()
          val source_work = {segment_issued= #segment_issued segment_spent - #segment_issued prior_segment,
            segment_reused= #segment_reused segment_spent - #segment_reused prior_segment,
            near_issued= #near_issued spent - #near_issued prior,
            near_reused= #near_reused spent - #near_reused prior,
            selector_issued= #selector_issued spent - #selector_issued prior,
            selector_reused= #selector_reused spent - #selector_reused prior}
        in {proof=proof,issued= !issued,splits= !splits,reused= !reused,source_work=source_work} end

      fun transport masks wanted rules observe chart =
        Goal.prove ctxt ["crt_phase"] [condition masks]
          (HOLogic.mk_Trueprop (observe wanted clock)) (fn {context,prems} =>
            let val exact = put_simpset HOL_basic_ss context |> Simplifier.add_simps rules
            in resolve_tac context [Simplifier.simplify exact (chart OF prems)] 1 end)

      fun decade limit root masks offset =
        let
          val _ = if 0 <= offset andalso offset <= 90 then ()
            else error "CRT source offset is outside the admitted decade"
          val wanted = @{term comma_project_summary_control} $
            (@{term comma_decade_control} $ (@{term Comma_Decade} $ phase $ nat offset))
        in check limit root masks (Entry (1,0,offset)) (transport masks wanted
          @{thms comma_crt_chart_projection_def comma_summary_chart_decade_control_def[symmetric]
            comma_summary_chart_decade_control_exact}) end

      fun boundary limit root masks side digit =
        let
          val _ = if 2 <= digit andalso digit <= 9 then ()
            else error "CRT source coefficient is outside the admitted boundary"
          val (kind,start) = (case side of
            North => (@{term Comma_N},Near (digit-1,0,1))
          | Zero => (@{term Comma_Z},Entry (digit,0,0)))
          val source = HOLogic.mk_prod (kind,HOLogic.mk_prod (nat digit,phase))
          val initial = @{term comma_finite_initial} $ source
          val wanted = @{term comma_crt_chart_projection} $ phase $ (read $ initial)
          val rules = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
            @{thms comma_finite_initial_def prod.case comma_boundary_kind.distinct
              simp_thms if_True if_False}
          val exact = Simplifier.rewrite rules (Thm.cterm_of ctxt initial)
          val known = Thm.term_of (Thm.rhs_of exact)
          val expected = chart_term start
          val _ = if known aconv expected then ()
            else error ("CRT initial chart differs from its named boundary: " ^
              Syntax.string_of_term ctxt known ^ " vs " ^ Syntax.string_of_term ctxt expected)
          val target = Thm.symmetric exact
        in check limit root masks start (transport masks wanted [target]) end
    in {boundary=boundary,decade=decade} end

  fun make ctxt prepared graph = #decade (prepare ctxt prepared graph)

  fun check ctxt prepared graph = make ctxt prepared graph
end
