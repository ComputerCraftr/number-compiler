(* Compose an exact guarded source read by local Entry/Near arithmetic.
   A rectangle is admitted only when each Entry issues a single residue;
   the finite domains and checked chart descent delimit the work. *)
structure Comma_CRT_Source_Read =
struct
  open Comma_CRT_Proposals
  open Comma_CRT_Source_Charts
  structure Entry_Guard = Comma_CRT_Entry_Guard
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Compare = Comma_CRT_Summary_Compare

  fun equality lhs rhs = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))

  datatype move = Partition of int * int list | Step of chart option * thm

  structure Selector_Facts = Table (type key = int * int list
    val ord = prod_ord int_ord (list_ord int_ord))

  fun at_phase ctxt phase fact = Drule.infer_instantiate ctxt
    [(("crt_phase",0),Thm.cterm_of ctxt phase)] fact

  fun guarded_step ctxt phase premises fact =
    if Thm.nprems_of fact = 0 then at_phase ctxt phase fact else fact OF premises

  fun source ctxt prepared =
    let
      val phase = Free ("crt_phase",@{typ nat})
      val normal = Envir.beta_norm (@{term "\<lambda>r::nat. r mod 924"} $ phase)
      val clock = @{term comma_summary_clock_of} $ normal
      fun condition masks = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock,@{term comma_crt_box} $ Cofactor.guard masks))
      val read = @{term comma_summary_chart_control} $ phase
      val signed = Comma_Entry_Arithmetic.signed_context ctxt
      val arithmetic = signed |> Simplifier.add_simps
        @{thms comma_finite_guard_extra_def comma_near_control_formula Num.inc.simps}
      fun numeral t = snd (HOLogic.dest_number t)
      val orders = Entry_Guard.issued_orders prepared
      fun period displacement =
        (case AList.lookup (op =) orders displacement of
            SOME known => known | NONE => error "No certified short order for the source displacement")
      val near_facts = Unsynchronized.ref Termtab.empty
      val selectors = Unsynchronized.ref Selector_Facts.empty
      val near_hits = Unsynchronized.ref 0
      val selector_hits = Unsynchronized.ref 0
      fun selector displacement order masks normalized residue =
        let
          val key = (displacement,normalized)
          val proof = (case Selector_Facts.lookup (!selectors) key of
              SOME fact => (selector_hits := !selector_hits+1; fact)
            | NONE =>
                let val fact = Entry_Guard.issue ctxt prepared displacement order normalized residue
                in selectors := Selector_Facts.update_new (key,fact) (!selectors); fact end)
          val c = Compare.clock
          val wanted = @{term comma_crt_entry_selector} $ nat displacement $
            (@{term comma_crt_clock_record} $ c) $ nat 0
          val proposition = lambda c (HOLogic.mk_eq (wanted,nat residue))
        in Cofactor.weaken ctxt masks normalized proposition proof end
      fun stats () = {near_issued=Termtab.size (!near_facts),near_reused= !near_hits,
        selector_issued=Selector_Facts.size (!selectors),selector_reused= !selector_hits}
      fun scalar t = numeral (Thm.term_of (Thm.rhs_of
        (Simplifier.rewrite arithmetic (Thm.cterm_of ctxt t))))
      fun entry current f x masks =
        let
          val source_period = @{term comma_finite_period} $ nat f $ nat (x mod 10)
          val local_period = Simplifier.rewrite
            (arithmetic |> Simplifier.add_simps (#periods prepared))
            (Thm.cterm_of ctxt source_period)
          val displacement = numeral (Thm.term_of (Thm.rhs_of local_period))
          val order = period displacement
          fun selected () =
            let
              val rectangle = Cofactor.guard masks
              val normalized = Entry_Guard.selector_scope order masks
              val residue = Entry_Guard.closed_read ctxt (#powers prepared) displacement normalized
              val headroom = scalar
                (@{term "\<lambda>f P residue x :: nat. 1 + comma_finite_guard_extra f + nat
                      ((int residue - int x - int (1 + comma_finite_guard_extra f)) mod int P)"} $
                   nat f $ nat displacement $ nat residue $ nat x |> Envir.beta_norm)
              val target = Near (f,0,headroom)
              val admitted = selector displacement order masks normalized residue
              val rule = Drule.infer_instantiate ctxt
                (map (fn (name,t) => ((name,0), Thm.cterm_of ctxt t))
                  [("r",phase),("masks",rectangle),("P",nat displacement),("f",nat f),
                   ("d",nat 0),("x",nat x),("h",nat headroom),("residue",nat residue)])
                @{thm comma_crt_source_entry_box}
              val proposition = equality (read $ chart_term current) (read $ chart_term target)
              val proof = Goal.prove ctxt ["crt_phase"] [condition masks] proposition (fn {context,prems} =>
                resolve_tac context [rule] 1 THEN resolve_tac context prems 1 THEN
                resolve_tac context [admitted] 1 THEN
                REPEAT (SOLVED' (simp_tac (arithmetic |> Simplifier.add_simps [local_period])) 1))
            in Step (SOME target,proof) end
        in (case Entry_Guard.first_split order masks of
          SOME part => Partition part | NONE => selected ()) end
      fun evaluate_near current =
        let
          val source = chart_term current
          val evaluated = Simplifier.rewrite arithmetic
            (Thm.cterm_of ctxt (@{term comma_finite_step} $ nat 0 $ source))
          val step = evaluated RS @{thm meta_eq_to_obj_eq}
          val move = Thm.term_of (Thm.rhs_of evaluated)
          val (tail,next) = (case strip_comb move of
              (Const (@{const_name Comma_Next},_),[target]) =>
                (case strip_comb target of
                  (Const (@{const_name Comma_Entry},_),[raw_f,raw_d,raw_x]) =>
                    let val f = numeral raw_f and d = numeral raw_d and x = numeral raw_x
                    in if f = 1 andalso d = 1 then (@{term Comma_Round_Cross} $ target,NONE)
                      else (read $ target,SOME (Entry (f,d,x))) end
                | (Const (@{const_name Comma_Near},_),[f,d,h]) =>
                    (read $ target,SOME (Near (numeral f,numeral d,numeral h)))
                | _ => error "Unexpected receiving source chart")
            | (Const (@{const_name Comma_Landmine},_),[delta]) =>
                (@{term Comma_Round_Landmine} $ delta,NONE)
            | (Const (@{const_name Comma_Fork},_),[fork,delta]) =>
                (@{term Comma_Round_Fork} $ fork $ delta,NONE)
            | _ => error "Source chart action is invalid")
          val rule = Drule.infer_instantiate ctxt
            [(("r",0), Thm.cterm_of ctxt phase)] (@{thm comma_crt_source_near} OF [step])
          val proof = Goal.prove ctxt ["crt_phase"] [] (equality (read $ source) tail)
            (fn {context,...} => simp_tac (Comma_Entry_Arithmetic.natural_context context
              |> Simplifier.add_simps (@{thms comma_finite_move.case comma_finite_position.case
                comma_round_crossing_def prod.case if_True if_False simp_thms nat.inject
                nat.distinct Suc_1} @ [rule])) 1)
        in Step (next,proof) end
      fun near current =
        let val source = chart_term current in
          (case Termtab.lookup (!near_facts) source of
            SOME fact => (near_hits := !near_hits+1; fact)
          | NONE => let val fact = evaluate_near current
              in near_facts := Termtab.update_new (source,fact) (!near_facts); fact end)
        end
      fun move masks current =
        (case current of
          Entry (f,0,x) => if 1 <= f andalso f <= 9 andalso x <= 98
            then entry current f x masks else error "Source Entry lies outside the checked chart"
        | Near (f,0,h) => if 1 <= f andalso f <= 9 andalso 1 <= h andalso h <= 540
            then near current else error "Source Near lies outside the checked chart"
        | _ => error "Source chart action has a foreign decade shift")
    in {phase=phase,clock=clock,condition=condition,read=read,move=move,stats=stats} end

  (* Compose checked chart actions without tying them to a reader. *)
  fun compose ctxt phase premises first last =
    let
      fun sides proof = HOLogic.dest_eq
        (HOLogic.dest_Trueprop (Thm.concl_of (at_phase ctxt phase proof)))
      val (left,_) = sides first
      val (_,right) = sides last
    in Goal.prove ctxt ["crt_phase"] premises (equality left right)
      (fn {context,prems} => resolve_tac context
        [@{thm trans} OF [guarded_step ctxt phase prems first,
          guarded_step ctxt phase prems last]] 1) end

  (* A Near segment stops before the next Entry selector. Near steps are
     clock-independent; the exact successor is kept with the theorem. *)
  fun make_near_segment ctxt phase move =
    let
      val facts = Unsynchronized.ref Termtab.empty
      val hits = Unsynchronized.ref 0
      val issued = Unsynchronized.ref 0
      val capacity = 4096
      val full = [15,7,127,2047]
      fun issue reserve start =
        let
          fun compile visited first current =
            let val identity = chart_term current in
              (case Termtab.lookup (!facts) identity of
                SOME result => (hits := !hits + 1; result)
              | NONE =>
                  let
                    val _ = (case current of Near _ => ()
                      | _ => error "CRT Near segment requires a Near source")
                    val _ = if Termtab.defined visited identity
                      then error "Source has a cyclic Near segment" else ()
                    val _ = if first then () else reserve ()
                    val known = Termtab.update_new (identity,()) visited
                    val (target,step) = (case move full current of Step pair => pair
                      | Partition _ => error "A Near action unexpectedly requested an Entry guard")
                    val _ = if Thm.nprems_of step = 0 then ()
                      else error "A Near action unexpectedly depends on an Entry guard"
                    val result = (case target of SOME (next as Near _) =>
                        let val (successor,last) = compile known false next
                        in (successor,compose ctxt phase [] step last) end
                      | _ => (target,step))
                    val _ = if Termtab.size (!facts) < capacity then
                        (facts := Termtab.update_new (identity,result) (!facts); issued := !issued + 1)
                      else ()
                  in result end)
            end
        in issue_guard start; compile Termtab.empty true start end
      and issue_guard (Near _) = ()
        | issue_guard _ = error "CRT Near segment requires a Near source"
      fun stats () = {segment_issued= !issued,segment_reused= !hits}
    in {issue=issue,stats=stats} end

  fun issue ctxt prepared masks start =
    let
      val {phase,condition,move,...} = source ctxt prepared
      fun compile visited current =
        let
          val identity = chart_term current
          val _ = if Termtab.defined visited identity
            then error "Source has a cyclic chart action" else ()
          val known = Termtab.update_new (identity,()) visited
          val (target,first) = (case move masks current of
            Step pair => pair | Partition _ => error "Source guard does not fix its Entry residue")
        in (case target of
            NONE => (first,1)
          | SOME next => let val (last,count) = compile known next
            in (compose ctxt phase [condition masks] first last,count+1) end)
        end
      val (result,chart_actions) = compile Termtab.empty start
      val guarded = if Thm.nprems_of result = 0 then
          Goal.prove ctxt ["crt_phase"] [condition masks]
            (Thm.concl_of (at_phase ctxt phase result))
            (fn {context,...} => resolve_tac context [result] 1)
        else result
    in {action=guarded,chart_actions=chart_actions} end

  fun projection_context ctxt = Comma_Entry_Arithmetic.signed_context ctxt |>
    Simplifier.add_simps @{thms comma_decade_decode.simps
      comma_project_summary_control.simps comma_decade_root_admitted_def
      comma_finite_position.case
      comma_offset_representative_def comma_digit_orbit_sum_def
      comma_offset_orbit_def comma_offset_representatives_def nth_Cons'
      power2_eq_square of_nat_numeral of_nat_0 of_nat_1 zmod_zminus1_eq_if
      zmod_zminus2_eq_if Let_def}

  (* Tie an admitted chart action to the exact Control reader on the same
     physical CRT guard. The proposed literal also has to match both sides. *)
  fun authenticate_control ctxt prepared graph masks root label offset =
    let
      val _ = if 0 <= offset andalso offset <= 90 then ()
        else error "CRT source offset is outside the admitted decade"
      val phase = Free ("crt_phase",@{typ nat})
      val clock = @{term comma_summary_clock_of} $
        Envir.beta_norm (@{term "\<lambda>r::nat. r mod 924"} $ phase)
      val inside = HOLogic.mk_Trueprop
        (HOLogic.mk_mem (clock,@{term comma_crt_box} $ Cofactor.guard masks))
      val source = Entry (1,0,offset)
      val {action,chart_actions} = issue ctxt prepared masks source
      val exact = @{thm comma_crt_chart_readout} OF [action]
      fun reader id: Compare.reader = {arena=graph,id=id,receiving=false}
      val literal = Compare.node (reader label)
      val _ = (case #shape literal of Literal _ => ()
        | _ => error "CRT physical action requires a constant checked control")
      val {proof=agreement,...} = Compare.same_clock ctxt masks (reader root) (reader label)
      fun at variable value = Drule.infer_instantiate ctxt
        [((variable,0),Thm.cterm_of ctxt value)]
      val compare = at "crt_clock" clock agreement
      val physical = at "crt_phase" phase exact
      val projected = @{term comma_project_summary_control} $
        (@{term comma_decade_control} $ (@{term Comma_Decade} $ phase $ nat offset))
      val some = Const (@{const_name Some}, label_type Control -->
        Type (@{type_name option}, [label_type Control]))
      val result = equality (Compare.expression (reader root) clock) (some $ projected)
      val proof = Goal.prove ctxt ["crt_phase"] [inside] result (fn {context,prems} =>
        let
          val matched = @{thm trans} OF [compare OF prems]
          val transfer = put_simpset HOL_basic_ss context |>
            Simplifier.add_simps [physical OF prems]
          val scalar = projection_context context
          fun stage label tactic state =
            (case Seq.pull (tactic state) of SOME (first,rest) => Seq.cons first rest
              | NONE => error ("CRT source " ^ label ^ ": " ^ Thm.string_of_thm context state))
        in stage "match" (resolve_tac context [matched] 1) THEN
          simp_tac transfer 1 THEN simp_tac scalar 1 THEN
          (fn state => if Thm.nprems_of state = 0 then Seq.single state
            else error ("Unresolved physical CRT projection: " ^ Thm.string_of_thm context state))
        end)
    in {proof=proof,chart_actions=chart_actions} end
end
