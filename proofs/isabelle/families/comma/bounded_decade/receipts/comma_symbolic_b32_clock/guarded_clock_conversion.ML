(* Closed local-clock residue conversion. Every result is a kernel equality
   between the exact requested source guard and its computed 924-bit numeral. *)
structure Comma_Guarded_Clock_Conversion =
struct
  fun make ctxt {max_nodes} =
    let
      val guards = Comma_Sector_Guards.make ctxt {max_nodes=max_nodes}
      val guard_head = @{term comma_guard_residue}
      fun natural label term =
        (case try HOLogic.dest_number term of
          SOME (typ, n) => if typ = @{typ nat} andalso n >= 0 then n
            else error (label ^ " is not a natural numeral")
        | NONE => error (label ^ " is not a natural numeral"))
      fun premise proposition = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop proposition)
        (fn {context, ...} => simp_tac
          (Comma_Entry_Arithmetic.natural_context context |>
            Simplifier.add_simps @{thms dvd_eq_mod_eq_0}) 1)
      fun convert cterm =
        let
          val request = Thm.term_of cterm
          val (head, arguments) = strip_comb request
          val (period_term, slot_term) =
            (case arguments of [period,slot] => (period,slot)
             | _ => error "clock guard requires two natural arguments")
          val _ = if head = guard_head then () else error "foreign clock guard"
          val period = natural "clock period" period_term
          val slot = natural "clock slot" slot_term
          val _ = if period > 0 andalso 924 mod period = 0 andalso slot < period
            then () else error "clock guard arguments are outside the admitted clock"
          val zero = HOLogic.mk_number @{typ nat} 0
          val cycle = HOLogic.mk_number @{typ nat} 924
          val less = @{term "(<) :: nat => nat => bool"}
          val divides = @{term "(dvd) :: nat => nat => bool"}
          val positive = premise (less $ zero $ period_term)
          val divisor = premise (divides $ period_term $ cycle)
          val admitted_slot = premise (less $ slot_term $ period_term)
          val rule = Drule.infer_instantiate ctxt
            [(("period",0),Thm.cterm_of ctxt period_term),
             (("slot",0),Thm.cterm_of ctxt slot_term)]
            @{thm comma_guard_residue_phase_class}
          val phase_class = (rule OF [positive,divisor,admitted_slot]) RS @{thm eq_reflection}
          val computed = #guard guards period 0 slot
          val theorem = Thm.transitive phase_class computed
          val _ = if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
              null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
              null (Thm.tpairs_of theorem)
            then () else error "clock guard conversion lost its request"
          val _ = natural "clock guard result" (Thm.term_of (Thm.rhs_of theorem))
        in theorem end
    in {convert=convert, guards=guards} end
end
