(* Construct a closed source-sector equation from independently proposed
   headroom, period and residual values. Goal.prove checks every equation in
   Isabelle before it is used to simplify the submitted packet goal. *)
structure Comma_N2_Packet =
struct
  (* Pull the lazy result inside the semantic profiling scope. *)
  fun scope stage root tactic state =
    Seq.make (fn () =>
      Comma_Proof_Profile.semantic_scope "Comma_Symbolic_N2_First_Round"
        "comma" (SOME root) NONE stage (fn _ => Seq.pull (tactic state)))

  type proposal =
    {sector: int, phase: int, offset: int, headroom: int,
     near_steps: int, terminal: int, period: int, cycle: int,
     digit: int, residual: int, remainder: int}

  fun certify ctxt (proposal: proposal) state =
    let
      val {sector,phase,offset,headroom,near_steps,terminal,period,cycle,
        digit,residual,remainder} = proposal
      val root = phase * 10 + sector
      fun numeral n = Int.toString n
      fun app name args = space_implode " " (name :: map numeral args)
      fun equation left right = Syntax.read_prop ctxt (left ^ " = " ^ right)
      fun natural facts = Comma_Entry_Arithmetic.natural_context ctxt |>
        Simplifier.add_simps facts
      fun signed facts = Comma_Entry_Arithmetic.signed_context ctxt |>
        Simplifier.add_simps facts
      fun prove context facts proposition =
        Goal.prove ctxt [] [] proposition (fn _ => simp_tac (context facts) 1)
      fun run () =
        let
          val fast_head = prove signed
            @{thms comma_finite_headroom_fast_def comma_finite_period_fast_def
              comma_power_residue_fast_def comma_power_table_def
              comma_compiled_short_period_facts nth_Cons'}
            (equation (app "comma_finite_headroom_fast" [sector,phase,0,offset])
              (numeral headroom))
          val head = prove natural
            [@{thm sym} OF [@{thm comma_finite_headroom_fast_correct}],fast_head]
            (equation (app "comma_finite_headroom" [sector,phase,0,offset])
              (numeral headroom))
          val d = offset mod 10
          val fast_period = prove natural @{thms comma_finite_period_fast_def nth_Cons'}
            (equation (app "comma_finite_period_fast" [sector,d]) (numeral period))
          val period_theorem = prove natural
            [@{thm sym} OF [@{thm comma_finite_period_fast_correct}],fast_period]
            (equation (app "comma_finite_period" [sector,d]) (numeral period))
          val cycle_theorem = prove natural
            [@{thm sym} OF [@{thm comma_cycle_length_fast_correct}],
              @{thm comma_cycle_length_fast_def}, @{thm nth_Cons'}]
            (equation (app "comma_cycle_length" [sector]) (numeral cycle))
          val arithmetic = natural []
          fun residual_step n = Simplifier.simplify arithmetic
            (Drule.infer_instantiate ctxt
              [(("k",0), Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} n))]
              @{thm comma_near_residual_count.simps(2)})
          val residual_theorem = prove natural
            (@{thms comma_near_residual_count.simps(1)} @ map residual_step (0 upto 8))
            (equation
              (app "comma_near_residual_count" [cycle-1,sector,digit,residual])
              ("(" ^ numeral near_steps ^ "," ^ numeral remainder ^ ")"))
          val near = prove natural
            (@{thms comma_near_closed_germ_def comma_cycle_length_fast_def
              comma_finite_period_fast_def nth_Cons'} @ [residual_theorem])
            (equation (app "comma_near_closed_germ" [sector,headroom])
              ("(" ^ numeral near_steps ^ "," ^ numeral terminal ^ ")"))
          val rules = @{thms comma_source_first_sector_def comma_near_control_formula
            power_numeral_even power_numeral_odd power_one_right} @
            [head,period_theorem,cycle_theorem,near]
        in simp_tac (natural rules) 1 state end
    in scope "writer" root (fn _ => run ()) state end
end
