structure Comma_Source_Point_Trace_Issuer =
struct
  fun make ctxt session =
    let
      val nat = HOLogic.mk_number @{typ nat}
      val cterm = Thm.cterm_of ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val compact = arithmetic |> Simplifier.add_simps @{thms snd_conv comma_finite_initial_def}
      val refl = Thm.reflexive o cterm
      val trueprop = refl (Term.head_of @{prop True})
      val entry_constructor = arithmetic |> Simplifier.add_simps
        @{thms comma_semantic_port_program_of_entry comma_sector_entry_bound_def
          comma_entry_control_program_def comma_finite_period_fast_def comma_core_lift_parameters
          comma_phase_core_of_modulus_def nth_Cons' nth_Cons_0 gcd_nat.simps option.map}
      val boundary_bindings = Vector.fromList @{thms comma_boundary_source_programs}
      val trace_at = @{term comma_source_point_trace}
      val entry_one = @{term "Comma_Entry 1 0"}
      val constructor = Comma_Source_Point_Round.make ctxt session 0
      val result_cache = Unsynchronized.ref (Termtab.empty: (int * term * thm) Termtab.table)
      val entry_cache = Unsynchronized.ref (Termtab.empty: thm Termtab.table)

      fun rhs theorem = Thm.term_of (Thm.rhs_of theorem)
      fun equate theorem = theorem RS @{thm meta_eq_to_obj_eq}
      fun exact proposition theorem =
        if Thm.prop_of theorem aconv proposition andalso null (Thm.hyps_of theorem) andalso
          Thm.nprems_of theorem = 0 andalso null (Thm.tpairs_of theorem) then theorem
        else error ("Unexpected source trace result: " ^ Syntax.string_of_term ctxt (Thm.prop_of theorem))
      fun prove context goal =
        let val proposition = HOLogic.mk_Trueprop goal
        in exact proposition (Goal.prove ctxt [] [] proposition (fn _ => simp_tac context 1)) end
      fun instantiate rule name value =
        Drule.infer_instantiate ctxt [((name, 0), cterm value)] rule
      fun program_of binding =
        (case HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of binding)) of
          (_, Const (name, _) $ program) =>
            if name = @{const_name Some} then program else error "Missing source point program"
        | _ => error "Source point program did not reduce")
      fun numeral value =
        (case HOLogic.dest_number value of
          (typ, result) => if typ = @{typ nat} then result else raise TERM ("Expected a natural", [value]))
      fun phase_bound phase = prove arithmetic (@{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ phase $ nat 924)
      fun offset_bound x = prove arithmetic (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ x $ nat 90)
      fun entry_binding offset =
        (case Termtab.lookup (!entry_cache) offset of
          SOME theorem => theorem
        | NONE =>
            let
              val request = @{term comma_semantic_port_program_of_source} $ (entry_one $ offset)
              val binding = equate (Simplifier.rewrite entry_constructor (cterm request))
              val _ = ignore (program_of binding)
              val _ = entry_cache := Termtab.update (offset, binding) (!entry_cache)
            in binding end)

      fun entry_round root parent phase offset =
        let
          val binding = entry_binding offset
          val exact_round = @{thm comma_point_entry_program_exact} OF [offset_bound offset, binding]
          val bridge = instantiate exact_round "phase" phase |> mk_meta_eq
          val checked_program = #issue_at constructor root parent phase (program_of binding) (nat 0)
        in Thm.transitive (Thm.symmetric bridge) checked_program end
      fun boundary_round root parent phase boundary family =
        let
          val valid = prove (arithmetic |> Simplifier.add_simps @{thms comma_boundary_valid_def})
            (@{term comma_boundary_valid} $ boundary)
          val binding = instantiate (Vector.sub (boundary_bindings, family)) "phase" phase
          val bridge = (@{thm comma_point_boundary_program_exact} OF [valid, binding])
            |> Conv.fconv_rule (Simplifier.rewrite compact) |> mk_meta_eq
          val checked_program = #issue_at constructor root parent phase (program_of binding) (nat 0)
        in Thm.transitive (Thm.symmetric bridge) checked_program end

      fun follow root parent seen phase position control =
        let
          val request = @{term comma_decisive_endpoint_round} $ phase $ position
          val _ = if Thm.term_of (Thm.lhs_of control) aconv request then ()
            else error "Point compiler returned control for a different source"
          val _ = if Termtab.defined seen request then error "A source point repeats before its first stop" else ()
          val bounded = phase_bound phase
          fun finish count terminal proof =
            (count, terminal, exact (HOLogic.mk_Trueprop (trace_at $ phase $ position $ nat count $ terminal)) proof)
        in
          (case strip_comb (rhs control) of
            (Const (name, _), [a, delta]) =>
              if name = @{const_name Comma_Round_Fork} andalso numeral delta = 0 then
                finish 0 (@{term Comma_Terminal_Fork} $ a)
                  (@{thm comma_source_point_trace.fork} OF [bounded, equate control])
              else error "Unexpected fork control in source point trace"
          | (Const (name, _), [value]) =>
              if name = @{const_name Comma_Round_Landmine} andalso numeral value = 0 then
                finish 0 @{term Comma_Terminal_Landmine}
                  (@{thm comma_source_point_trace.landmine} OF [bounded, equate control])
              else if name = @{const_name Comma_Round_Cross} then
                let
                  val (f, delta, offset) =
                    (case strip_comb value of
                      (Const (entry, _), [f, delta, offset]) =>
                        if entry = @{const_name Comma_Entry} then (f, delta, offset)
                        else error "Crossing does not start at a new entry"
                    | _ => error "Crossing target is not concrete")
                  val _ = if numeral f = 1 andalso numeral delta = 1 then ()
                    else error "Crossing target does not increment one decade"
                  val next_phase = nat ((numeral phase + 1) mod 924)
                  val next_position = entry_one $ offset
                  val next_control = entry_round root parent next_phase offset
                  val (count, terminal, tail) = follow root parent (Termtab.update (request, ()) seen)
                    next_phase next_position next_control
                  val rule = instantiate
                    (instantiate @{thm comma_source_point_trace.cross} "prior_crossings" (nat count))
                    "terminal" terminal
                  val crossing = rule OF [bounded, offset_bound offset, equate control]
                  fun set_phase expression =
                    let
                      val equation = prove ctxt (HOLogic.mk_eq (Thm.term_of expression, next_phase))
                        |> mk_meta_eq
                    in Conv.rewr_conv equation expression end
                  val wrap_phase = Conv.arg_conv (Conv.fun_conv (Conv.fun_conv
                    (Conv.fun_conv (Conv.arg_conv set_phase))))
                  val wrapped_tail = Thm.equal_elim
                    (Thm.symmetric (wrap_phase (Thm.cprem_of crossing 1))) tail
                  val joined = crossing OF [wrapped_tail]
                  val count_eq = prove ctxt (HOLogic.mk_eq (@{term Suc} $ nat count, nat (count + 1)))
                    |> mk_meta_eq
                  val normalize_count = Conv.arg_conv (Conv.fun_conv (Conv.arg_conv (Conv.rewr_conv count_eq)))
                in finish (count + 1) terminal (Conv.fconv_rule normalize_count joined) end
              else error "Source point did not reach a typed first stop"
          | _ => error "Source point compiler returned a nonterminal control")
        end

      fun issue root (north, digit, phase) =
        let
          val _ = if 2 <= digit andalso digit <= 9 andalso 0 <= phase andalso phase < 924
            then () else error "Source point outside admitted boundary"
          val family = (if north then 0 else 8) + digit - 2
          val boundary = HOLogic.mk_prod ((if north then @{term Comma_N} else @{term Comma_Z}),
            HOLogic.mk_prod (nat digit, nat phase))
        in
          (case Termtab.lookup (!result_cache) boundary of
            SOME answer => answer
          | NONE =>
              let
                val initial = @{term comma_finite_initial} $ boundary
                val answer =
                  Comma_Proof_Profile.semantic_scope session "source-point" (SOME root) NONE "first-stop"
                    (fn parent => let
                      val control = boundary_round root parent (nat phase) boundary family
                      val position = rhs (Simplifier.rewrite compact (cterm initial))
                      val (count, terminal, checked) = follow root parent Termtab.empty (nat phase) position control
                      val phase_at = @{term "snd :: comma_boundary_state \<Rightarrow> nat \<times> nat"} $ boundary
                        |> (fn t => @{term "snd :: nat \<times> nat \<Rightarrow> nat"} $ t)
                      val phase_eq = Simplifier.rewrite compact (cterm phase_at)
                      val initial_eq = Simplifier.rewrite compact (cterm initial)
                      val formula_eq = Thm.combination
                        (Thm.combination (Thm.combination
                          (Thm.combination (refl trace_at) phase_eq) initial_eq) (refl (nat count))) (refl terminal)
                      val fact = Thm.equal_elim (Thm.symmetric (Thm.combination trueprop formula_eq)) checked
                    in (count, terminal, fact) end)
                val _ = result_cache := Termtab.update (boundary, answer) (!result_cache)
              in answer end)
        end
      fun issue_entry root (offset, phase) =
        let
          val _ = if 0 <= offset andalso offset <= 90 andalso 0 <= phase andalso phase < 924
            then () else error "Source entry point outside admitted chart"
          val phase_term = nat phase
          val offset_term = nat offset
        in Comma_Proof_Profile.semantic_scope session "source-point" (SOME root) NONE "entry-first-stop"
          (fn parent => follow root parent Termtab.empty phase_term (entry_one $ offset_term)
            (entry_round root parent phase_term offset_term))
        end
    in {issue=issue, issue_entry=issue_entry} end
end
