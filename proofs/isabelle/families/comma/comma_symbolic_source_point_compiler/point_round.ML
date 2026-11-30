(* Follow the authenticated source program at one fixed phase. Each local
   step is a kernel equation; an exact repeated request fails closed. *)
structure Comma_Source_Point_Round =
struct
  fun make ctxt session root =
    let
      val endpoint = Comma_Semantic_Program_Arithmetic.make ctxt
      val arithmetic = Comma_Entry_Arithmetic.signed_context ctxt
      val branch_context = arithmetic |> Simplifier.add_simps
        @{thms comma_phase_program_step.case comma_shift_position.simps}
      val active = Unsynchronized.ref (Termtab.empty : unit Termtab.table)
      val cache = Unsynchronized.ref (Termtab.empty : thm Termtab.table)
      val round = @{term comma_semantic_phase_program_round}
      val step = @{term comma_phase_program_step_at}
      fun request phase program shift = round $ phase $ program $ shift
      fun exact req fact =
        if Thm.term_of (Thm.lhs_of fact) aconv req andalso null (Thm.hyps_of fact) andalso
          Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then fact
        else error "source point compiler changed exact request"
      fun issue point parent phase program shift =
        let val req = request phase program shift
        in case Termtab.lookup (!cache) req of SOME fact => exact req fact
          | NONE =>
            let
              val _ = if Termtab.defined (!active) req then error "cyclic point source program" else ()
              val _ = active := Termtab.update (req,()) (!active)
              val result = Exn.capture (fn () =>
                Comma_Proof_Profile.detail_scope session "source-point" (SOME point) parent "program-step"
                  (fn _ => let
                    val selected = Simplifier.rewrite (#context endpoint)
                      (Thm.cterm_of ctxt (step $ program $ phase $ shift))
                    val _ = exact (step $ program $ phase $ shift) selected
                    val unfolded = Conv.rewr_conv (mk_meta_eq @{thm comma_semantic_phase_program_round_unfold})
                      (Thm.cterm_of ctxt req)
                    val reduced = Simplifier.rewrite
                      (branch_context |> Simplifier.add_simp selected) (Thm.rhs_of unfolded)
                    val first = Thm.transitive unfolded reduced
                    val rhs = Thm.term_of (Thm.rhs_of first)
                    val result = (case strip_comb rhs of
                        (head,[next_phase,next_program,next_shift]) =>
                          if head aconv round then Thm.transitive first (issue point parent next_phase next_program next_shift)
                          else error "foreign point result"
                      | (Const (name,_),_) =>
                          if member (op =) [@{const_name Comma_Round_Cross}, @{const_name Comma_Round_Fork},
                              @{const_name Comma_Round_Landmine}, @{const_name Comma_Round_Invalid}] name
                          then first else error "unreduced point source result"
                      | _ => error "unreduced point source result")
                  in exact req result end)) ()
              val _ = active := Termtab.delete_safe req (!active)
              val fact = Exn.release result
              val _ = cache := Termtab.update (req,fact) (!cache)
            in fact end end
    in {issue=issue root NONE, issue_at=issue} end
end
