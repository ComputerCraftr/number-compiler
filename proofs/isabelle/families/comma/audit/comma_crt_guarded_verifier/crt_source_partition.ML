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

  fun check ctxt prepared graph limit root masks offset =
    let
      val _ = if 0 <= offset andalso offset <= 90 andalso limit > 0 then ()
        else error "Invalid CRT source-partition extent"
      val _ = Cofactor.guard masks
      fun reader id: Compare.reader = {arena=graph,id=id,receiving=false}
      val control = reader root
      val _ = if #kind (Compare.node control) = Control then ()
        else error "Source partition needs a control reader"
      val {phase,clock,condition,read,move,stats} = Source.source ctxt prepared
      val start = Entry (1,0,offset)
      val project = @{term comma_crt_chart_projection} $ phase
      val some = Const (@{const_name Some}, label_type Control -->
        Type (@{type_name option}, [label_type Control]))
      fun observe physical c = HOLogic.mk_eq (Compare.expression control c,some $ physical)
      fun property chart = lambda Compare.clock (observe (project $ (read $ chart_term chart)) Compare.clock)
      val decoded = Source.projection_context ctxt |>
        Simplifier.add_simps @{thms comma_crt_chart_projection_def}
      fun leaf (id,node: node) known =
        (case (#kind node,#shape node) of
          (Control,Literal label) => Termtab.default (label,id) known | _ => known)
      val labels = fold leaf (Inttab.dest graph) Termtab.empty
      val checked = Unsynchronized.ref Checked.empty
      val issued = Unsynchronized.ref 0
      val reused = Unsynchronized.ref 0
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
          val {proof,...} = Compare.compare_counted charge ctxt box I control (reader label)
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
              val proof = (case move box chart of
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
      val wanted = @{term comma_project_summary_control} $
        (@{term comma_decade_control} $ (@{term Comma_Decade} $ phase $ nat offset))
      val proof = Goal.prove ctxt ["crt_phase"] [condition masks]
        (HOLogic.mk_Trueprop (observe wanted clock)) (fn {context,prems} =>
          let val exact = put_simpset HOL_basic_ss context |>
            Simplifier.add_simps @{thms comma_crt_chart_projection_def
              comma_summary_chart_decade_control_def[symmetric]
              comma_summary_chart_decade_control_exact}
          in resolve_tac context [Simplifier.simplify exact (chart OF prems)] 1 end)
    in {proof=proof,issued= !issued,splits= !splits,reused= !reused,source_work=stats ()} end
end
