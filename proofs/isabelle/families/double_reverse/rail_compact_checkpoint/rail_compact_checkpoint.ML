(* One source-bound conversion for all compact rail checkpoint callers. *)
structure Rail_Compact_Checkpoint =
struct
  fun checked_digit t =
    let val (ty, n) = HOLogic.dest_number t
    in ty = @{typ nat} andalso 0 <= n andalso n < 10 end
  fun checked_window t =
    let val ds = HOLogic.dest_list t
    in length ds = 5 andalso forall checked_digit ds end
  fun checked_bucket t =
    let val words = HOLogic.dest_list t
    in not (null words) andalso length words <= 64 andalso forall checked_window words end
  fun check_state cut count state =
    let
      val (prefix, buckets) = HOLogic.dest_prod state
      val ds = HOLogic.dest_list prefix
      val rows = HOLogic.dest_list buckets
    in
      if length ds = cut andalso forall checked_digit ds andalso
          length rows = count andalso forall checked_bucket rows
      then () else error "Compact rail state exceeds its checked aperture"
    end

  fun state_from fact =
    (case Thm.term_of (Thm.rhs_of (fact RS @{thm eq_reflection})) of
      Const (@{const_name Some}, _) $ value => value
    | _ => error "Compact rail checkpoint did not produce a state")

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

  type config = {run: term, initial: term, parts: thm, consts: string list,
    cut: int, count: int, period: int, segments: int, label: string}

  fun issue ({run, initial, parts, consts, cut, count, period, segments, label}: config)
      (SOME (prior, start)) stop name lthy =
    let
      val ctxt = Local_Theory.target_of lthy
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
        {ctxt = ctxt, simpset = SOME digit_rules, consts = consts @ [@{const_name rail_compact_ready},
          @{const_name append}, @{const_name Groups.plus}]} ctxt
      fun pair left right = Conv.combination_conv (Conv.arg_conv left) right
      fun step index (state, fact) =
        let
          fun check part ct =
            Timeout.apply_physical (Time.fromSeconds 2) convert ct
            handle Timeout.TIMEOUT elapsed =>
              error (label ^ " rail clock " ^ Int.toString index ^ " " ^ part ^ " exceeded budget in " ^
                Time.toString elapsed ^ "s")
          val (lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
          val _ = if lhs aconv (run $ zero $ numeral index $ initial) then ()
            else error (label ^ " checkpoint has the wrong source or clock")
          val input = run $ (plus $ zero $ numeral index) $ one $ state
          fun windows 1 = check "window segment"
            | windows n = pair (check "window segment") (windows (n-1))
          val result = Conv.every_conv [
            Conv.rewr_conv (mk_meta_eq parts),
            Conv.fun_conv (Conv.fun_conv (Conv.arg_conv (check "guard"))),
            Conv.rewr_conv (mk_meta_eq @{thm if_True}),
            Conv.arg_conv (pair (check "prefix") (windows segments)),
            check "append"] (Thm.cterm_of ctxt input)
          val next = @{thm meta_eq_to_obj_eq} OF [result]
          val next_state = state_from next
          val _ = check_state cut count next_state
          val joined = @{thm rail_compact_run_join} OF [fact,next]
          val clock = check "clock" (Thm.cterm_of ctxt (plus $ numeral index $ one))
          val _ = if Thm.term_of (Thm.rhs_of clock) aconv numeral (index+1) then ()
            else error (label ^ " clock mismatch")
          val ss = put_simpset HOL_basic_ss ctxt
            |> Simplifier.add_simp (@{thm meta_eq_to_obj_eq} OF [clock])
        in
          if index mod 16 = 15 then
            writeln (label ^ " checkpoint reached " ^ Int.toString (index + 1))
          else ();
          (next_state, Simplifier.full_simplify ss joined)
        end
      val _ = if 0 < cut andalso 0 < count andalso 0 < segments andalso
          0 <= start andalso start < stop andalso stop <= period then ()
        else error "Invalid rail checkpoint interval"
      val first = Proof_Context.get_thm ctxt prior
      val prior_state = state_from first
      val _ = check_state cut count prior_state
      val (_, result) = fold step (start upto (stop-1)) (prior_state, first)
      val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
        then () else error (label ^ " untrusted checkpoint")
    in snd (Local_Theory.note ((Binding.name name, []), [result]) lthy) end
    | issue _ NONE _ _ _ = error "Missing prior rail checkpoint"

  (* Normalize the exact configured initial term once, and prove the empty
     run against that term. No supplied literal or guessed seed is accepted. *)
  fun start ({run, initial, parts = _, consts, cut, count, period, segments, label}: config)
      name lthy =
    let
      val _ = if 0 < cut andalso 0 < count andalso 0 < period andalso 0 < segments
        then () else error "Invalid initial rail checkpoint geometry"
      val ctxt = Local_Theory.target_of lthy
      val convert = Code_Simp.static_conv {ctxt = ctxt, simpset = NONE,
        consts = consts @ [@{const_name rail_compact_ready},
          @{const_name append}, @{const_name Groups.plus}]} ctxt
      val normalized = Timeout.apply_physical (Time.fromSeconds 15) convert
        (Thm.cterm_of ctxt initial)
      val value = Thm.term_of (Thm.rhs_of normalized)
      val _ = check_state cut count value
      val zero = HOLogic.mk_number @{typ nat} 0
      val optionT = Type (@{type_name option}, [fastype_of value])
      val some = Const (@{const_name Some}, fastype_of value --> optionT) $ value
      val proposition = HOLogic.mk_Trueprop
        (HOLogic.mk_eq (run $ zero $ zero $ initial, some))
      val fact = Goal.prove ctxt [] [] proposition (fn {context, ...} =>
        simp_tac (put_simpset HOL_basic_ss context
          |> Simplifier.add_simp @{thm rail_compact_run.simps(1)}
          |> Simplifier.add_simp normalized) 1)
      val (lhs, _) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
      val _ = if lhs aconv (run $ zero $ zero $ initial) then ()
        else error (label ^ " initial source or clock mismatch")
      val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
        then () else error (label ^ " untrusted initial checkpoint")
    in snd (Local_Theory.note ((Binding.name name, []), [fact]) lthy) end

end
