(* Import exact source-issued boundary results. Missing results refuse without
   evaluating a round or constructing a replacement trajectory. *)
structure Comma_Source_Boundary_Receipts =
struct
  fun make_engine ctxt =
    let
      val (certify, _) = Comma_Entry_Arithmetic.make_certifier ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms comma_boundary_valid_def comma_semantic_total_children_def
          comma_boundary_kind.case comma_boundary_kind.distinct
          comma_finite_outcome.case list.set insert_iff empty_iff}
      fun nat n = HOLogic.mk_number @{typ nat} n
      fun canonical_natural t =
        (case try HOLogic.dest_number t of
          SOME (typ,n) => typ = @{typ nat} andalso n >= 0 andalso t aconv nat n
        | NONE => false)
      fun receipt_data theorem =
        let
          val proposition = Thm.prop_of theorem
          val _ = if Thm.nprems_of theorem = 0 andalso null (Thm.hyps_of theorem)
              andalso null (Term.add_frees proposition [])
              andalso null (Term.add_vars proposition [])
              andalso null (Thm_Deps.all_oracles [theorem])
              andalso not (Thm_Deps.has_skip_proof [theorem])
            then () else error "Imported comma boundary trace is not a closed instance"
          val (head,args) = Term.strip_comb (HOLogic.dest_Trueprop proposition)
          val _ = if head = @{term comma_boundary_summary_semantics} andalso length args = 2
            then () else error "Imported comma boundary trace has the wrong semantic theorem head"
          val q = hd args
          val outcome = nth args 1
          val (kind,coordinates) = HOLogic.dest_prod q
          val (digit,phase) = HOLogic.dest_prod coordinates
          val a = snd (HOLogic.dest_number digit)
          val r = snd (HOLogic.dest_number phase)
          val _ = if (kind = @{term Comma_N} orelse kind = @{term Comma_Z})
              andalso 2 <= a andalso a <= 9 andalso 0 <= r andalso r < 924
              andalso digit aconv nat a andalso phase aconv nat r
            then () else error "Imported comma boundary trace has a noncanonical source"
          val (terminal,values) = Term.strip_comb outcome
          val _ = if ((terminal = @{term Comma_Fork_At} andalso length values = 2)
              orelse (terminal = @{term Comma_Landmine_At} andalso length values = 1))
              andalso List.all canonical_natural values
            then () else error "Imported comma boundary trace has a noncanonical outcome"
        in (q,outcome,certify theorem) end
      fun add theorem table =
        let
          val (q,outcome,checked) = receipt_data theorem
        in case Termtab.lookup table q of
          NONE => Termtab.update_new (q,(outcome,checked)) table
        | SOME (prior,_) =>
            if outcome aconv prior then table
            else error "Conflicting checked outcomes for one comma boundary source"
        end
      val boundaries = fold add (Named_Theorems.get ctxt
        @{named_theorems comma_completed_boundary_semantics}) Termtab.empty
      val hits = Unsynchronized.ref 0
      fun prove proposition facts = certify (Goal.prove ctxt [] [] proposition
        (fn _ => simp_tac (arithmetic |> Simplifier.add_simps facts) 1))
      fun boundary q =
        let
          val (outcome,theorem) = (case Termtab.lookup boundaries q of
              SOME receipt => receipt
            | NONE => error "No source-issued comma boundary receipt for this source")
          val valid = prove (HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q)) []
          val defined = @{thm comma_source_boundary_receipt(1)} OF [theorem]
          val macro = @{thm comma_source_boundary_receipt(2)} OF [theorem]
          val (_,coordinates) = HOLogic.dest_prod q
          val (_,phase) = HOLogic.dest_prod coordinates
          val _ = hits := !hits + 1
        in {valid=valid,defined=defined,macro=macro,finite_outcome=outcome,
          phase=snd (HOLogic.dest_number phase)} end
    in {boundary=boundary,prove=prove,arithmetic=arithmetic,certify=certify,
      boundary_work=fn () => (!hits,0,0)} end
end
