(* Replay the finite dyadic recurrence with certified packed operations. The
   host reads only closed literal rows and never supplies a semantic premise. *)
structure Comma_Sparse_Levels =
struct
  fun make_mode ctxt session allow_stops =
    let
      val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val natT = @{typ nat}
      fun nat value = HOLogic.mk_number natT value
      fun number t =
        (case try HOLogic.dest_number t of
          SOME (typ, value) => if typ = natT andalso value >= 0 then SOME value else NONE
        | NONE => NONE)
      val and_head = Term.head_of @{term "a AND b :: nat"}
      val or_head = Term.head_of @{term "a OR b :: nat"}
      val rotate_head = @{term comma_rotate_phase}
      val packed = Simplifier.make_simproc ctxt
        {name="comma_sparse_dyadic_masks",kind=Simplifier.Simproc,
         lhss=map (Term.map_aterms
           (fn Free (name, typ) => Var ((name,0),typ) | atom => atom))
           [@{term "a AND b :: nat"}, @{term "a OR b :: nat"}, @{term "comma_rotate_phase a b"}],
         proc=fn _ => fn _ => fn ct =>
           (case strip_comb (Thm.term_of ct) of
             (head, [a,b]) =>
               (case (number a,number b) of
                 (SOME shift,SOME _) =>
                   if head = and_head then SOME (#theorem (#mask_and guards a b))
                   else if head = or_head then SOME (#theorem (#mask_or guards a b))
                   else if head = rotate_head then SOME (#theorem (#mask_rotate guards shift b))
                   else NONE
               | _ => NONE)
           | _ => NONE), identifier=[]}
      val replay = arithmetic |> Simplifier.add_proc packed |> Simplifier.add_simps
        @{thms comma_sparse_compact_def comma_sparse_insert.simps comma_sparse_receive_def
          comma_sparse_square_def comma_sparse_receiver_nil comma_sparse_receiver_cons
          comma_sparse_join_nil comma_sparse_join_live comma_sparse_join_invalid comma_sparse_full_join_stop
          comma_guard_lift_stop.simps comma_guarded_decade.inject comma_guarded_decade.distinct
          comma_decade_terminal.inject comma_decade_terminal.distinct
          list.map list.size append.simps foldr_Nil foldr_Cons comp_apply id_apply nth_Cons' nth_Cons_0
          comma_guarded_invalid_rows_def}
      val full = Thm.transitive (Thm.symmetric (mk_meta_eq @{thm comma_guard_full_phase}))
        (#guard guards 1 0 0)
      val replay = replay |> Simplifier.add_simps [full]
      val levels = @{term comma_sparse_levels}
      val empty_row = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} []
      val expected_empty = HOLogic.mk_list @{typ comma_guarded_row} (replicate 46 empty_row)
      fun check_cell cell =
        let
          val (bits,result) = HOLogic.dest_prod cell
          val _ =
            (case number bits of
              SOME n => if n > 0 andalso n < Integer.pow 924 2 then ()
                else error "Sparse source guard outside its nonzero 924-bit support"
            | NONE => error "Sparse source guard is not a closed numeral")
        in
          (case strip_comb result of
            (Const (name, _), [target]) =>
              if name = @{const_name Comma_Guarded_Live} andalso is_some (number target)
              then () else error "Sparse source row has a foreign continuation"
          | (Const (name, _), [elapsed,terminal]) =>
              if allow_stops andalso name = @{const_name Comma_Guarded_Stop} andalso is_some (number elapsed)
              then (case strip_comb terminal of
                (Const (kind,_),[digit]) =>
                  if kind = @{const_name Comma_Terminal_Fork} andalso is_some (number digit) then ()
                  else error "Sparse source row has a foreign stop terminal"
              | (Const (kind,_),[]) =>
                  if kind = @{const_name Comma_Terminal_Landmine} then ()
                  else error "Sparse source row has a foreign stop terminal"
              | _ => error "Sparse source stop terminal is not fully reduced")
              else error "Sparse source row is not fully reduced"
          | (Const (name, _), []) =>
              if name = @{const_name Comma_Guarded_Invalid}
              then () else error "Sparse source row has a foreign terminal"
          | _ => error "Sparse source row is not fully reduced")
        end
      fun checked_row term =
        let val cells = HOLogic.dest_list term
          val _ = List.app check_cell cells
        in cells end
      fun checked_rows term =
        let
          val rows = HOLogic.dest_list term
          val _ = if length rows = 46 then () else error "Sparse levels require 46 source rows"
          val _ = List.app (ignore o checked_row) rows
        in rows end
      fun output expected eq =
        let
          val _ = if Thm.term_of (Thm.lhs_of eq) aconv expected andalso
            Thm.nprems_of eq = 0 andalso null (Thm.hyps_of eq) andalso null (Thm.tpairs_of eq)
            then () else error "Sparse dyadic replay lost the exact level request"
          val _ = checked_rows (Thm.term_of (Thm.rhs_of eq))
        in eq end
      fun level_request seeds k = levels $ nat k $ seeds

      fun base_with compact_row seeds =
        Comma_Proof_Profile.semantic_scope session "sparse-dyadic" (SOME 0) NONE
          "dyadic-level" (fn parent => let
            val rows = checked_rows seeds
            val request = level_request seeds 0
            val compact = @{term comma_sparse_compact}
            val map_compact = @{term "map comma_sparse_compact"}
            val rowT = @{typ comma_guarded_row}
            val listT = HOLogic.listT rowT
            val cons = Const (@{const_name Cons},rowT --> listT --> listT)
            fun loop _ [] =
                  Conv.rewr_conv (@{thm list.map(1)} RS @{thm eq_reflection})
                    (Thm.cterm_of ctxt (map_compact $ HOLogic.mk_list rowT []))
              | loop cid (row::rest) =
                  let
                    val suffix = HOLogic.mk_list rowT (row::rest)
                    val step = Conv.rewr_conv (@{thm list.map(2)} RS @{thm eq_reflection})
                      (Thm.cterm_of ctxt (map_compact $ suffix))
                    val row_request = compact $ row
                    val row_eq = Comma_Proof_Profile.detail_scope session "sparse-dyadic" (SOME cid)
                      parent "base-row-compact" (fn _ =>
                        compact_row row)
                    val _ = if Thm.term_of (Thm.lhs_of row_eq) aconv row_request andalso
                      null (Thm.hyps_of row_eq) andalso Thm.nprems_of row_eq = 0 andalso
                      null (Thm.tpairs_of row_eq) then () else error "base row compact changed request"
                    val _ = ignore (checked_row (Thm.term_of (Thm.rhs_of row_eq)))
                    val tail_eq = loop (cid+1) rest
                    val combined = Thm.combination
                      (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt cons)) row_eq) tail_eq
                  in Thm.transitive step combined end
            val step = Drule.infer_instantiate ctxt
              [(("rows",0),Thm.cterm_of ctxt seeds)] @{thm comma_sparse_levels.simps(1)} |> mk_meta_eq
            val result = Comma_Proof_Profile.detail_scope session "sparse-dyadic" (SOME 0)
              parent "base-map-assembly" (fn _ => Thm.transitive step (loop 0 rows))
          in output request result end)

      fun base seeds = base_with
        (fn row => Simplifier.rewrite replay (Thm.cterm_of ctxt (@{term comma_sparse_compact} $ row))) seeds

      fun square seeds level previous =
        Comma_Proof_Profile.semantic_scope session "sparse-dyadic" (SOME (level+1)) NONE
          "dyadic-level" (fn parent => let
            val _ = if level >= 0 andalso level < 5 then () else error "Invalid B32 dyadic level"
            val _ = output (level_request seeds level) previous
            val step = Drule.infer_instantiate ctxt
              [(("k",0),Thm.cterm_of ctxt (nat level)),(("rows",0),Thm.cterm_of ctxt seeds)]
              @{thm comma_sparse_levels.simps(2)}
            val rules = replay |> Simplifier.add_simps
              @{thms power_numeral_even power_numeral_odd power_one_right power_0}
            val explicit = rules |> Simplifier.add_simps [previous]
            val expanded = mk_meta_eq step
            val index = Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite arithmetic))
              (Thm.lhs_of expanded)
            val prefix = Thm.transitive (Thm.symmetric index) expanded
            val next = Comma_Proof_Profile.detail_scope session "sparse-dyadic" (SOME (level+1))
              parent "square-replay" (fn _ =>
                Simplifier.rewrite explicit (Thm.rhs_of expanded))
          in output (level_request seeds (level+1)) (Thm.transitive prefix next) end)

      fun compile seeds =
        let fun extend k acc = square seeds k (hd acc) :: acc
        in rev (fold extend (0 upto 4) [base seeds]) end

      fun compact_join span left right =
        Comma_Proof_Profile.semantic_scope session "sparse-dyadic" NONE NONE
          "single-receiver-join" (fn _ =>
          let
            val _ = checked_row left
            val _ = checked_rows right
            val receiver = @{term comma_sparse_receive} $ right
            val joined = @{term comma_guarded_decade_join} $ nat span $ left $ receiver
            val request = @{term comma_sparse_compact} $ joined
            val exact = Simplifier.rewrite replay (Thm.cterm_of ctxt request)
            val _ = if Thm.term_of (Thm.lhs_of exact) aconv request andalso
              Thm.nprems_of exact = 0 andalso null (Thm.hyps_of exact) andalso
              null (Thm.tpairs_of exact) then ()
              else error "Sparse dyadic replay lost the single receiver request"
            val _ = checked_row (Thm.term_of (Thm.rhs_of exact))
          in exact end)
      fun close last =
        Comma_Proof_Profile.semantic_scope session "sparse-dyadic" (SOME 5) NONE "b32-closure"
          (fn _ =>
            let
              val value = Thm.term_of (Thm.rhs_of last)
              val _ = if value aconv expected_empty then () else error "Live or Invalid support survives B32"
              val statement = HOLogic.mk_Trueprop
                (HOLogic.mk_eq (value,@{term "replicate 46 ([]::comma_guarded_row)"}))
              val certified = Goal.prove ctxt [] [] statement
                (fn {context,...} => resolve_tac context [@{thm replicate_eqI}] 1 THEN
                  ALLGOALS (asm_full_simp_tac (Comma_Entry_Arithmetic.natural_context context
                    |> Simplifier.add_simps @{thms list.size list.set insert_iff empty_iff})))
            in Thm.transitive last (mk_meta_eq certified) RS @{thm meta_eq_to_obj_eq} end)
      fun seed_equivalence source_facts =
        let
          val _ = if length source_facts = 46 then ()
            else error "Sparse B32 source publication requires 46 class receipts"
          val phase_equiv = @{term comma_guarded_phase_equiv}
          val source = @{term comma_guarded_bad_rows}
          val atom = @{term comma_guarded_decade_atom}
          fun class_row (cid, fact) =
            let
              val expected = source $ (atom $ nat cid)
              val (head, arguments) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact))
              val _ = if head aconv phase_equiv andalso Thm.nprems_of fact = 0 andalso
                  null (Thm.hyps_of fact) andalso null (Thm.tpairs_of fact)
                then () else error "Sparse B32 seed theorem is not a closed source equivalence"
            in
              (case arguments of
                [row, actual] => if actual aconv expected then row
                  else error "Sparse B32 seed theorem has a foreign class source"
              | _ => error "Sparse B32 seed theorem has foreign arguments")
            end
          val seeds = HOLogic.mk_list @{typ comma_guarded_row} (map_index class_row source_facts)
          val empty_relation = @{lemma "list_all2 comma_guarded_phase_equiv [] []" by simp}
          val cons = @{lemma "comma_guarded_phase_equiv row actual \<Longrightarrow>
            list_all2 comma_guarded_phase_equiv rows actuals \<Longrightarrow>
            list_all2 comma_guarded_phase_equiv (row # rows) (actual # actuals)" by simp}
          val literal = fold_rev (fn fact => fn tail => cons OF [fact,tail]) source_facts empty_relation
          val expanding = arithmetic |> Simplifier.add_simps
            @{thms comma_guarded_bad_levels.simps(1) list.map upt_rec comp_apply}
          val actuals = Simplifier.rewrite expanding
            (Thm.cterm_of ctxt (@{term "comma_guarded_bad_levels 0"}))
          val seed = Conv.fconv_rule
            (Conv.arg_conv (Conv.arg_conv (Conv.rewr_conv (Thm.symmetric actuals)))) literal
        in {seeds=seeds,seed=seed} end

      fun certify source_facts =
        let
          val {seeds,seed} = seed_equivalence source_facts
          val levels = compile seeds
          val closed = close (List.last levels)
          val provider = @{thm comma_sparse_level_closes} OF [seed,closed]
          val checked = [provider, seed, closed]
          val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Concrete sparse B32 source"
            (Comma_Proof_Dependency_Audit.native_paths @
              Comma_Proof_Dependency_Audit.symbolic_release_paths) checked
          val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
            then () else error "Concrete sparse B32 source used an oracle or skipped proof"
        in {provider=provider,seed=seed,levels=levels,closure=closed} end
    in {base=base,base_with=base_with,square=square,compile=compile,compact_join=compact_join,close=close,
      seed_equivalence=seed_equivalence,certify=certify} end
  fun make ctxt session = make_mode ctxt session false
  fun make_full ctxt session = make_mode ctxt session true
end
