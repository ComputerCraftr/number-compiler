(* Checked source-program construction. Each certificate names the complete
   class request and its exact typed program, without a proposed program table. *)
structure Comma_Guarded_Source_Programs =
struct
  fun make ctxt =
    let
      val source_context = Comma_Entry_Arithmetic.natural_context ctxt
        |> Simplifier.add_simps @{thms
          comma_semantic_phase_program_for_class_def
          comma_offset_representatives_def comma_entry_control_program_def
          comma_finite_period_fast_def comma_core_lift_parameters
          comma_phase_core_of_modulus_def nth_Cons' gcd_nat.simps option.map}
      val cores = [@{const_name Comma_Core_1}, @{const_name Comma_Core_3},
        @{const_name Comma_Core_7}, @{const_name Comma_Core_11},
        @{const_name Comma_Core_13}, @{const_name Comma_Core_21},
        @{const_name Comma_Core_23}, @{const_name Comma_Core_27},
        @{const_name Comma_Core_29}]
      fun natural label value =
        (case try HOLogic.dest_number value of
          SOME (typ, n) => if typ = @{typ nat} andalso n >= 0 then ()
            else error (label ^ " is not a natural numeral")
        | NONE => error (label ^ " is not a natural numeral"))
      fun validate_program program =
        (case strip_comb program of
          (Const (name, _), [f, d, r, Const (core, _)]) =>
            if name = @{const_name Comma_Entry_Core_Program} andalso
              member (op =) cores core then
              (natural "sector" f; natural "digit" d; natural "residue" r)
            else error "source class did not produce an Entry program"
        | _ => error "source program is not fully reduced")
      fun build class_id =
        Comma_Proof_Profile.progress_scope "Comma_Symbolic_B32_Programs"
          "source-program" (SOME class_id) NONE "constructor" (fn _ =>
          let
            val _ = if 0 <= class_id andalso class_id < 46 then ()
              else error "source class is outside the admitted range"
            val request = @{term comma_semantic_phase_program_for_class} $
              HOLogic.mk_number @{typ nat} class_id
            val theorem = Simplifier.rewrite source_context (Thm.cterm_of ctxt request)
            val _ = if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
                null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
                null (Thm.tpairs_of theorem) then ()
              else error "source program theorem changed its request"
            val program = (case Thm.term_of (Thm.rhs_of theorem) of
                Const (name, _) $ value =>
                  if name = @{const_name Some} then value
                  else error "source class has no Entry program"
              | _ => error "source program option is not fully reduced")
            val _ = validate_program program
          in theorem RS @{thm meta_eq_to_obj_eq} end)
    in build end

  fun publish lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val build = make ctxt
      val facts = map build (0 upto 45)
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt
        "Guarded source program table"
        (Comma_Proof_Dependency_Audit.native_paths @
          Comma_Proof_Dependency_Audit.symbolic_release_paths) facts
      val _ = if null (Thm_Deps.all_oracles facts) then ()
        else error "source program table depends on an oracle"
      val _ = if Thm_Deps.has_skip_proof facts then
          error "source program table contains skipped proofs" else ()
      val (_, lthy') = Local_Theory.note
        ((Binding.name "comma_guarded_source_programs", []), facts) lthy
    in lthy' end
end
