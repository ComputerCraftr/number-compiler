(* This writer-local driver uses the same checked source-program compiler as
   the trace issuer. Its controls are regenerated without rebuilding any
   checked trace theorem or changing the established source-session heaps. *)
structure Comma_Cycle_Control_Issuer =
struct
  fun make ctxt session =
    let
      val nat = HOLogic.mk_number @{typ nat}
      val cterm = Thm.cterm_of ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val compact = arithmetic |> Simplifier.add_simps
        @{thms fst_conv snd_conv comma_finite_initial_def comma_boundary_kind.distinct if_True if_False}
      val entry_constructor = arithmetic |> Simplifier.add_simps
        @{thms comma_semantic_port_program_of_entry comma_sector_entry_bound_def
          comma_entry_control_program_def comma_finite_period_fast_def comma_core_lift_parameters
          comma_phase_core_of_modulus_def nth_Cons' nth_Cons_0 gcd_nat.simps option.map}
      val boundary_bindings = Vector.fromList @{thms comma_boundary_source_programs}
      val constructor = Comma_Source_Point_Round.make ctxt session 0
      val cache = Unsynchronized.ref (Termtab.empty: thm Termtab.table)
      fun rhs theorem = Thm.term_of (Thm.rhs_of theorem)
      fun instantiate rule name value = Drule.infer_instantiate ctxt [((name,0),cterm value)] rule
      fun program_of binding =
        (case HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of binding)) of
          (_,Const (name,_) $ program) => if name = @{const_name Some} then program
            else error "Missing checked source program"
        | _ => error "Source program binding is not a closed equation")
      fun numeral value =
        (case HOLogic.dest_number value of (typ,n) => if typ = @{typ nat} then n
          else raise TERM ("Expected natural",[value]))
      fun prove goal = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop goal) (fn _ => simp_tac arithmetic 1)
      fun entry_binding offset =
        (case Termtab.lookup (!cache) offset of SOME fact => fact | NONE =>
          let
            val request = @{term comma_semantic_port_program_of_source} $ (@{term "Comma_Entry 1 0"} $ offset)
            val fact = Simplifier.rewrite entry_constructor (cterm request) RS @{thm meta_eq_to_obj_eq}
            val _ = ignore (program_of fact)
            val _ = cache := Termtab.update (offset,fact) (!cache)
          in fact end)
      fun entry_round root phase offset =
        let
          val bound = prove (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ offset $ nat 90)
          val binding = entry_binding offset
          val bridge = instantiate (@{thm comma_point_entry_program_exact} OF [bound,binding]) "phase" phase |> mk_meta_eq
          val program = #issue_at constructor root NONE phase (program_of binding) (nat 0)
        in Thm.transitive (Thm.symmetric bridge) program end
      fun boundary_round root phase boundary family =
        let
          val valid = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ boundary))
            (fn _ => simp_tac (arithmetic |> Simplifier.add_simps @{thms comma_boundary_valid_def}) 1)
          val binding = instantiate (Vector.sub (boundary_bindings,family)) "phase" phase
          val bridge = (@{thm comma_point_boundary_program_exact} OF [valid,binding])
            |> Conv.fconv_rule (Simplifier.rewrite compact) |> mk_meta_eq
          val program = #issue_at constructor root NONE phase (program_of binding) (nat 0)
        in Thm.transitive (Thm.symmetric bridge) program end
      fun controls root (north,digit,phase,crossings,expected_digit) =
        let
          val _ = if 2 <= digit andalso digit <= 9 andalso 0 <= phase andalso phase < 924 andalso
            0 <= crossings andalso 2 <= expected_digit andalso expected_digit <= 9 then ()
            else error "Invalid checked cycle request coordinates"
          val family = (if north then 0 else 8) + digit - 2
          val boundary = HOLogic.mk_prod ((if north then @{term Comma_N} else @{term Comma_Z}),
            HOLogic.mk_prod (nat digit,nat phase))
          fun walk remaining current_phase control =
            if remaining = 0 then
              (case strip_comb (rhs control) of
                (Const (name,_),[a,delta]) =>
                  if name = @{const_name Comma_Round_Fork} andalso numeral a = expected_digit andalso numeral delta = 0
                  then [control] else error "Checked cycle terminal control differs"
              | _ => error "Checked cycle did not end in a fork")
            else
              (case strip_comb (rhs control) of
                (Const (name,_),[position]) =>
                  if name = @{const_name Comma_Round_Cross} then
                    (case strip_comb position of
                      (Const (entry,_),[f,delta,offset]) =>
                        if entry = @{const_name Comma_Entry} andalso numeral f = 1 andalso numeral delta = 1
                        then let
                          val next_phase = nat ((numeral current_phase + 1) mod 924)
                          val next = entry_round root next_phase offset
                        in control :: walk (remaining-1) next_phase next end
                        else error "Cycle crossing is not a normalized Entry"
                    | _ => error "Cycle crossing position is not literal")
                  else error "Checked cycle stopped before its certified crossing count"
              | _ => error "Checked cycle control is not a crossing")
          val first = boundary_round root (nat phase) boundary family
        in walk crossings (nat phase) first end
    in {controls=controls} end
end
