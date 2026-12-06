(* Exact source requests use the existing guarded chart issuer.  This helper
   only instantiates admission and materializes the requested readout. *)
structure Comma_Branch_Source_Requests =
struct
  open Comma_CRT_Proposals

  fun make ctxt =
    let
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      val issue = Comma_CRT_Source_Read.issue ctxt prepared
      fun exact phase start masks =
        let
          val {action,chart_actions} = issue masks start
          val instance = Drule.infer_instantiate ctxt
            [(("crt_phase",0),Thm.cterm_of ctxt (nat phase))] action
          val admitted = Goal.prove ctxt [] [] (hd (Thm.prems_of instance))
            (fn {context,...} => simp_tac (context |> Simplifier.add_simps
              @{thms comma_summary_clock_of_def comma_crt_box_def comma_crt_axis_def
                comma_crt_all_four nth_Cons'}) 1)
        in (instance OF [admitted],chart_actions) end
      fun first phase start masks expected =
        let
          val (action,count) = exact phase start masks
          val term = @{term comma_summary_chart_control} $ nat phase $
            Comma_CRT_Source_Charts.chart_term start
          val proposition = HOLogic.mk_Trueprop (HOLogic.mk_eq (term,expected))
          val checked = Goal.prove ctxt [] [] proposition (fn {context,...} =>
            simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps [action]) 1)
        in (checked,count) end
      fun control (phase,offset,masks,expected) =
        let
          val (action,count) = exact phase
            (Comma_CRT_Source_Charts.Entry (1,0,offset)) masks
          val readout = @{thm comma_crt_chart_readout} OF [action]
          val state = @{term Comma_Decade} $ nat phase $ nat offset
          val proposition = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (@{term comma_decade_control} $ state,expected))
          val checked = Goal.prove ctxt [] [] proposition (fn {context,...} =>
            resolve_tac context [@{thm trans} OF [readout]] 1 THEN
            simp_tac (context |> Simplifier.add_simps @{thms comma_decade_root_admitted_def}) 1)
        in (checked,count) end
    in {exact=exact,first=first,control=control} end

  fun next phase offset = @{term Comma_Decade_Continue} $
    (@{term Comma_Decade} $ nat phase $ nat offset)

  fun crossed offset = @{term Comma_Round_Cross} $
    (@{term Comma_Entry} $ nat 1 $ nat 1 $ nat offset)
end
