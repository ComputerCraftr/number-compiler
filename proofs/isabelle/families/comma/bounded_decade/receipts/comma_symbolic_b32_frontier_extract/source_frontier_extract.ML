(* Extract one source-program layer into exact typed frontier fragments.
   The recursive Goto requests remain symbolic for the frontier compiler. *)
structure Comma_Source_Frontier_Extract =
struct
  fun make ctxt =
    let
      val clock = Comma_Guarded_Clock_Conversion.make ctxt {max_nodes=8192}
      val guards = #guards clock
      val endpoint = Comma_Semantic_Program_Arithmetic.make ctxt
      val step_cache = Unsynchronized.ref (Termtab.empty : thm Termtab.table)
      val step_hits = Unsynchronized.ref 0
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val periods = arithmetic |> Simplifier.add_simps @{thms
        comma_guard_program_period.simps comma_phase_core_modulus.simps comma_core_period_def}
      val terminals = Comma_Entry_Arithmetic.signed_context ctxt |>
        Simplifier.add_simps @{thms Let_def comma_guard_terminal.simps
          comma_guard_round_result_phase[where phase=0] comma_decade_decode.simps
          comma_decade_root_admitted_def comma_shift_position.simps comma_finite_position.case
          comma_decade_state.case comma_phase_classify_decade_control.simps
          comma_guard_class_result.simps comma_guarded_bad.simps comma_offset_orbit_def
          comma_digit_orbit_sum_def power2_eq_square}
      val assembly = arithmetic |> Simplifier.add_simps
        @{thms list.map concat.simps append.simps upt_rec comma_source_fragment_rows.simps}
      fun nat n = HOLogic.mk_number @{typ nat} n
      fun natural term = (case try HOLogic.dest_number term of
          SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then n
            else error "source frontier expected a natural numeral"
        | NONE => error "source frontier expected a natural numeral")
      fun rewrite context request =
        let val eq = Simplifier.rewrite context (Thm.cterm_of ctxt request)
            val _ = if Thm.term_of (Thm.lhs_of eq) aconv request then ()
              else error "source frontier conversion changed request"
        in eq end
      fun source_step request =
        (case Termtab.lookup (!step_cache) request of
          SOME theorem =>
            let
              val _ = if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
                  null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
                  null (Thm.tpairs_of theorem) then () else error "cached source step changed request"
              val _ = step_hits := !step_hits + 1
            in theorem end
        | NONE =>
            let
              val theorem = rewrite (#context endpoint) request
              val _ = if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
                  null (Thm.tpairs_of theorem) then () else error "source step is conditional"
              val _ = step_cache := Termtab.update (request,theorem) (!step_cache)
            in theorem end)
      fun nonzero bits = Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_not (HOLogic.mk_eq (bits,nat 0))))
        (fn {context,...} => simp_tac (Comma_Entry_Arithmetic.natural_context context) 1)
      fun issue program shift support =
        let
          val period_eq = rewrite periods (@{term comma_guard_program_period} $ program)
          val period_term = Thm.term_of (Thm.rhs_of period_eq)
          val period = natural period_term
          val _ = if period > 0 andalso 924 mod period = 0 then () else error "invalid source period"
          fun branch number =
            let
              val slot = nat number
              val residue_head = @{term comma_guard_residue}
              val source_residue = Thm.combination
                (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt residue_head)) period_eq)
                (Thm.reflexive (Thm.cterm_of ctxt slot))
              val residue = Thm.transitive source_residue (#convert clock
                (Thm.cterm_of ctxt (residue_head $ period_term $ slot)))
              val conjunction = Term.head_of @{term "a AND b :: nat"}
              val source_guard = Thm.combination
                (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt conjunction))
                  (Thm.reflexive (Thm.cterm_of ctxt support))) residue
              val guard = Thm.transitive source_guard
                (#theorem (#mask_and guards support (Thm.term_of (Thm.rhs_of residue))))
              val bits = Thm.term_of (Thm.rhs_of guard)
              val guard_fact = guard RS @{thm meta_eq_to_obj_eq}
              fun decided theorem =
                let
                  val normalized = Conv.fconv_rule (Simplifier.rewrite terminals) theorem
                  val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of normalized))
                  val _ = ignore (HOLogic.dest_list rhs)
                in (normalized, @{term Comma_Source_Decided} $ rhs) end
              fun terminal rule step = decided (rule OF [guard_fact,nonzero bits,
                step RS @{thm meta_eq_to_obj_eq}])
            in
              if natural bits = 0 then
                let val rule = Drule.infer_instantiate ctxt
                      [(("shift",0),Thm.cterm_of ctxt shift)] @{thm comma_guarded_bad_branch_empty}
                in decided (rule OF [guard_fact]) end
              else
                let
                  val step = source_step
                    (@{term comma_phase_program_step_at} $ program $ slot $ shift)
                  val (head,args) = strip_comb (Thm.term_of (Thm.rhs_of step))
                in
                  (case (head,args) of
                    (Const (name,_),[child,child_shift]) =>
                      if name = @{const_name Comma_Program_Goto} then
                        (@{thm comma_guarded_bad_branch_goto} OF [guard_fact,nonzero bits,
                          step RS @{thm meta_eq_to_obj_eq}],
                         @{term Comma_Source_Goto} $ child $ child_shift $ bits)
                      else if name = @{const_name Comma_Program_Exit} then
                        terminal @{thm comma_guarded_bad_branch_exit} step
                      else if name = @{const_name Comma_Program_Fork} then
                        terminal @{thm comma_guarded_bad_branch_fork} step
                      else error "foreign source action"
                  | (Const (name,_),[_]) =>
                      if name = @{const_name Comma_Program_Landmine} then
                        terminal @{thm comma_guarded_bad_branch_landmine} step
                      else error "foreign source action"
                  | (Const (name,_),[]) =>
                      if name = @{const_name Comma_Program_Invalid} then
                        terminal @{thm comma_guarded_bad_branch_invalid} step
                      else error "foreign source action"
                  | _ => error "unreduced source action")
                end
            end
          val parts = map branch (0 upto (period-1))
          val empty_decided = @{term "Comma_Source_Decided []"}
          val fragments = HOLogic.mk_list @{typ comma_source_fragment}
            (filter (fn fragment => not (fragment aconv empty_decided)) (map #2 parts))
          val outer = Drule.infer_instantiate ctxt
            [(("program",0),Thm.cterm_of ctxt program),(("shift",0),Thm.cterm_of ctxt shift),
             (("support",0),Thm.cterm_of ctxt support)] @{thm comma_guarded_bad_round_branches}
          val eq = Conv.fconv_rule
            (Simplifier.rewrite (assembly |> Simplifier.add_simps (period_eq :: map #1 parts))) outer
          val desired = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (@{term comma_guarded_bad_round_rows} $ program $ shift $ support,
             @{term "concat :: (nat \<times> comma_guarded_decade) list list \<Rightarrow> (nat \<times> comma_guarded_decade) list"} $
               (@{term "map comma_source_fragment_rows"} $ fragments)))
          val theorem = Goal.prove ctxt [] [] desired
            (fn {context,...} => simp_tac (context |> put_simpset HOL_basic_ss |>
              Simplifier.add_simps @{thms list.map concat.simps append.simps comma_source_fragment_rows.simps} |>
              Simplifier.add_simp eq) 1)
        in {fragments=fragments, theorem=theorem} end
      fun counts () = "source_step_cache_hits=" ^ Int.toString (!step_hits)
    in {issue=issue,counts=counts,hits=fn () => !step_hits} end
end
