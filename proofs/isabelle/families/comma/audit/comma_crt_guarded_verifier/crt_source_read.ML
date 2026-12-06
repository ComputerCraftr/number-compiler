(* Compose an exact guarded source read by local Entry/Near arithmetic.
   A rectangle is admitted only when each Entry issues a single residue;
   the finite domains and checked chart descent delimit the work. *)
structure Comma_CRT_Source_Read =
struct
  open Comma_CRT_Proposals
  open Comma_CRT_Source_Charts
  structure Entry_Guard = Comma_CRT_Entry_Guard
  structure Cofactor = Comma_CRT_Guarded_Cofactor

  fun equality lhs rhs = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))

  fun issue ctxt prepared masks start =
    let
      val rectangle = Cofactor.guard masks
      val phase = Free ("crt_phase",@{typ nat})
      val normal = Envir.beta_norm (@{term "\<lambda>r::nat. r mod 924"} $ phase)
      val clock = @{term comma_summary_clock_of} $ normal
      val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock,@{term comma_crt_box} $ rectangle))
      val read = @{term comma_summary_chart_control} $ phase
      val signed = Comma_Entry_Arithmetic.signed_context ctxt
      val arithmetic = signed |> Simplifier.add_simps
        @{thms comma_finite_guard_extra_def comma_near_control_formula}
      fun numeral t = snd (HOLogic.dest_number t)
      fun period displacement =
        (case get_first (fn th =>
          let val (_,arg) = Term.dest_comb (Thm.term_of (Thm.lhs_of th)) in
            if numeral arg = displacement then SOME (numeral (Thm.term_of (Thm.rhs_of th)))
            else NONE
          end) (#short_periods prepared) of
            SOME known => known | NONE => error "No certified short order for the source displacement")
      fun scalar t = numeral (Thm.term_of (Thm.rhs_of
        (Simplifier.rewrite arithmetic (Thm.cterm_of ctxt t))))
      fun entry current f x =
        let
          val source_period = @{term comma_finite_period} $ nat f $ nat (x mod 10)
          val local_period = Simplifier.rewrite
            (arithmetic |> Simplifier.add_simps (#periods prepared))
            (Thm.cterm_of ctxt source_period)
          val displacement = numeral (Thm.term_of (Thm.rhs_of local_period))
          val residue = Entry_Guard.closed_read ctxt (#powers prepared) displacement masks
          val headroom = scalar
            (@{term "\<lambda>f P residue x :: nat. 1 + comma_finite_guard_extra f + nat
                  ((int residue - int x - int (1 + comma_finite_guard_extra f)) mod int P)"} $
               nat f $ nat displacement $ nat residue $ nat x |> Envir.beta_norm)
          val target = Near (f,0,headroom)
          val admitted = Entry_Guard.issue ctxt prepared displacement (period displacement) masks residue
          val rule = Drule.infer_instantiate ctxt
            (map (fn (name,t) => ((name,0), Thm.cterm_of ctxt t))
              [("r",phase),("masks",rectangle),("P",nat displacement),("f",nat f),
               ("d",nat 0),("x",nat x),("h",nat headroom),("residue",nat residue)])
            @{thm comma_crt_source_entry_box}
          val proposition = equality (read $ chart_term current) (read $ chart_term target)
          val proof = Goal.prove ctxt ["crt_phase"] [condition] proposition (fn {context,prems} =>
            resolve_tac context [rule] 1 THEN resolve_tac context prems 1 THEN
            resolve_tac context [admitted] 1 THEN
            REPEAT (SOLVED' (simp_tac (arithmetic |> Simplifier.add_simps [local_period])) 1))
        in (target,proof) end
      fun near current =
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
          val proof = Goal.prove ctxt ["crt_phase"] [condition] (equality (read $ source) tail)
            (fn {context,...} => simp_tac (Comma_Entry_Arithmetic.natural_context context
              |> Simplifier.add_simps (@{thms comma_finite_move.case comma_finite_position.case
                comma_round_crossing_def prod.case if_True if_False simp_thms nat.inject
                nat.distinct Suc_1} @ [rule])) 1)
        in (next,proof) end
      fun combine first last =
        let
          fun bound proof = Drule.infer_instantiate ctxt
            [(("crt_phase",0),Thm.cterm_of ctxt phase)] proof
          fun sides proof = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of (bound proof)))
          val (source,_) = sides first
          val (_,result) = sides last
        in Goal.prove ctxt ["crt_phase"] [condition] (equality source result)
          (fn {context,prems} =>
            resolve_tac context [@{thm trans} OF [first OF prems,last OF prems]] 1) end
      fun compile visited current =
        let
          val identity = chart_term current
          val _ = if Termtab.defined visited identity
            then error "Source has a cyclic chart action" else ()
          val known = Termtab.update_new (identity,()) visited
          val (target,first) = (case current of
            Entry (f,0,x) => if 1 <= f andalso f <= 9 andalso x <= 98
                then apfst SOME (entry current f x)
                else error "Source Entry lies outside the checked chart"
          | Near (f,0,h) => if 1 <= f andalso f <= 9 andalso 1 <= h andalso h <= 540
                then near current else error "Source Near lies outside the checked chart"
          | _ => error "Source chart action has a foreign decade shift")
        in (case target of
            NONE => (first,1)
          | SOME next => let val (last,count) = compile known next
            in (combine first last,count+1) end)
        end
      val (result,chart_actions) = compile Termtab.empty start
    in {action=result,chart_actions=chart_actions} end
end
