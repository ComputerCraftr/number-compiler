(* Each conversion proves its own equality. Compose those equalities under
   the guard, pair and append constructors before joining the run theorem. *)
structure Rail_Tick_Parts =
struct
  (* Compute each ordered decimal pair once in the first split session.
     Descendant checkpoints inherit the same kernel-checked equations. *)
  fun prepare lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val cell = @{term aperture_carry}
      fun numeral n = HOLogic.mk_number @{typ nat} n
      val evaluate = Code_Simp.static_conv
        {ctxt = ctxt, simpset = NONE, consts = [@{const_name aperture_carry}]} ctxt
      fun fact (d,e) =
        Timeout.apply_physical (Time.fromSeconds 2) evaluate
          (Thm.cterm_of ctxt (cell $ numeral d $ numeral e))
      val digits = 0 upto 9
      val equations = maps (fn d => map (fn e => fact (d,e)) digits) digits
      val _ = if length equations = 100 andalso
          forall (fn th => can HOLogic.dest_number (Thm.term_of (Thm.rhs_of th))) equations
        then () else error "Incomplete decimal rail cell normalization"
      val _ = if null (Thm_Deps.all_oracles equations) andalso not (Thm_Deps.has_skip_proof equations)
        then () else error "Untrusted rail cell equations"
    in snd (Local_Theory.note ((Binding.name "rail_tick_cell_equations", []), equations) lthy) end

  fun issue (SOME (prior, start)) stop name lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val run = @{term "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow"}
      val initial = @{term rail_188_compact_initial}
      val plus = @{term "(+) :: nat \<Rightarrow> nat \<Rightarrow> nat"}
      fun numeral n = HOLogic.mk_number @{typ nat} n
      val zero = numeral 0
      val one = numeral 1
      val digit_rules = put_simpset HOL_basic_ss ctxt
        |> Simplifier.add_cong @{thm conj_left_cong}
        |> Simplifier.add_cong @{thm disj_left_cong}
        |> Simplifier.add_simps (Proof_Context.get_thms ctxt "rail_tick_cell_equations")
        |> simpset_of
      val convert = Code_Simp.static_conv
        {ctxt = ctxt, simpset = SOME digit_rules, consts = [@{const_name rail_tick_prefix}, @{const_name rail_tick_windows},
          @{const_name rail_compact_ready}, @{const_name rail_tick_source},
          @{const_name seed37_rail_right}, @{const_name seed37_rail_grow},
          @{const_name append}, @{const_name Groups.plus}]} ctxt
      fun pair left right = Conv.combination_conv (Conv.arg_conv left) right
      fun step index (state, fact) =
        let
          fun check part ct =
            Timeout.apply_physical (Time.fromSeconds 2) convert ct
            handle Timeout.TIMEOUT elapsed =>
              error ("Rail clock " ^ Int.toString index ^ " " ^ part ^ " exceeded budget in " ^
                Time.toString elapsed ^ "s")
          val (lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
          val _ = if lhs aconv (run $ zero $ numeral index $ initial) then ()
            else error "Rail checkpoint has the wrong source or clock"
          val input = run $ (plus $ zero $ numeral index) $ one $ state
          val windows = pair (check "windows 0-8")
            (pair (check "windows 9-14") (pair (check "window 15") (check "window 16")))
          val result = Conv.every_conv [
            Conv.rewr_conv (mk_meta_eq @{thm rail_tick_parts}),
            Conv.fun_conv (Conv.fun_conv (Conv.arg_conv (check "guard"))),
            Conv.rewr_conv (mk_meta_eq @{thm if_True}),
            Conv.arg_conv (pair (check "prefix") windows),
            check "append"] (Thm.cterm_of ctxt input)
          val next = @{thm meta_eq_to_obj_eq} OF [result]
          val next_state = Seed37_Compact_Checkpoint.state_from next
          val _ = Seed37_Compact_Checkpoint.check_state next_state
          val joined = @{thm rail_188_compact_run_join} OF [fact,next]
          val clock = check "clock" (Thm.cterm_of ctxt (plus $ numeral index $ one))
          val _ = if Thm.term_of (Thm.rhs_of clock) aconv numeral (index+1) then ()
            else error "Rail clock mismatch"
          val ss = put_simpset HOL_basic_ss ctxt
            |> Simplifier.add_simp (@{thm meta_eq_to_obj_eq} OF [clock])
        in
          if index mod 16 = 15 then
            writeln ("Rail checkpoint reached " ^ Int.toString (index + 1))
          else ();
          (next_state, Simplifier.full_simplify ss joined)
        end
      val _ = if 0 < start andalso start < stop andalso stop <= 1152 then ()
        else error "Invalid rail checkpoint interval"
      val first = Proof_Context.get_thm ctxt prior
      val prior_state = Seed37_Compact_Checkpoint.state_from first
      val _ = Seed37_Compact_Checkpoint.check_state prior_state
      val (_, result) = fold step (start upto (stop-1)) (prior_state, first)
      val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
        then () else error "Untrusted rail checkpoint"
    in snd (Local_Theory.note ((Binding.name name, []), [result]) lthy) end
    | issue NONE _ _ _ = error "Missing prior rail checkpoint"
end
