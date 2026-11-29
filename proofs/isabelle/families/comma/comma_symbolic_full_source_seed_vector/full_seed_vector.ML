(* Assemble only kernel-proven source receipts; the host neither evaluates
   source rows nor supplies phase-selection assumptions. *)
structure Comma_Full_Source_Seed_Vector =
struct
  fun normalize_receipt ctxt fact =
    let
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact))
      val (row,source) = (case args of [r,s] => if head aconv @{term comma_guarded_phase_equiv} then (r,s)
          else error "full source receipt is not a phase equivalence"
        | _ => error "full source receipt has foreign arguments")
      val _ = if null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso
        null (Thm.tpairs_of fact) then () else error "full source receipt is conditional"
      val result = (case try HOLogic.dest_list row of
          SOME _ => fact
        | NONE => let
            val (row_head,row_args) = strip_comb row
            val suffix = (case (row_head,row_args) of
                (Const (name,_),[_,value]) => if name = @{const_name append} then value
                  else error "full source row is not a literal append"
              | _ => error "full source row is not a literal append")
            val _ = ignore (HOLogic.dest_list suffix)
            val eq = Comma_Sparse_Insert_Prefix.literal_append (Thm.cterm_of ctxt row)
          in Conv.fconv_rule (Conv.arg_conv (Conv.fun_conv (Conv.arg_conv (Conv.rewr_conv eq)))) fact end)
      val (new_head,new_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of result))
      val _ = (case new_args of [literal,actual] =>
          if new_head aconv head andalso actual aconv source andalso is_some (try HOLogic.dest_list literal)
          then () else error "full source row normalization changed its authority"
        | _ => error "normalized full source receipt has foreign arguments")
      val _ = if null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
        null (Thm.tpairs_of result) then () else error "full source normalization is conditional"
    in result end

  fun assemble ctxt facts =
    let
      val _ = if length facts = 46 then () else error "Full source vector requires 46 receipts"
      val relation = @{term comma_guarded_phase_equiv}
      fun decode fact =
        let
          val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact))
          val _ = if head aconv relation andalso null (Thm.hyps_of fact) andalso
            Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then ()
            else error "Full source receipt is not a closed phase equivalence"
        in case args of [row,source] => (row,source)
          | _ => error "Full source receipt has foreign arguments" end
      val decoded = map decode facts
      val empty_receipt = @{lemma "list_all2 comma_guarded_phase_equiv [] []" by simp}
      val cons = @{lemma "comma_guarded_phase_equiv row source \<Longrightarrow>
        list_all2 comma_guarded_phase_equiv rows sources \<Longrightarrow>
        list_all2 comma_guarded_phase_equiv (row # rows) (source # sources)" by simp}
      val theorem = fold_rev (fn fact => fn tail => cons OF [fact,tail]) facts empty_receipt
    in {decoded=decoded,theorem=theorem} end

  fun seed_equivalence ctxt facts =
    let
      val normalized = map (normalize_receipt ctxt) facts
      val {decoded,theorem} = assemble ctxt normalized
      val atom = @{term comma_guarded_decade_atom}
      fun check (cid,(row,actual)) =
        let
          val expected = atom $ HOLogic.mk_number @{typ nat} cid
          val _ = if actual aconv expected then () else error "Full source seed has wrong class or order"
          fun number t = (case HOLogic.dest_number t of (typ,n) =>
            if typ = @{typ nat} andalso n >= 0 then n else error "Full source value is not natural")
          fun cell t =
            let val (guard,out) = HOLogic.dest_prod t
                val g = number guard
                val _ = if g > 0 andalso g < Integer.pow 924 2 then ()
                  else error "Full source guard is outside 924-bit support"
            in case strip_comb out of
              (Const (name,_),[child]) => if name = @{const_name Comma_Guarded_Live}
                then ignore (number child) else error "Foreign full source continuation"
            | (Const (name,_),[]) => if name = @{const_name Comma_Guarded_Invalid} then ()
                else error "Foreign full source nullary outcome"
            | (Const (name,_),[elapsed,terminal]) =>
                if name = @{const_name Comma_Guarded_Stop} then
                  (ignore (number elapsed);
                   case strip_comb terminal of
                     (Const (kind,_),[]) => if kind = @{const_name Comma_Terminal_Landmine}
                       then () else error "Foreign full source terminal"
                   | (Const (kind,_),[digit]) => if kind = @{const_name Comma_Terminal_Fork}
                       then ignore (number digit) else error "Foreign full source fork"
                   | _ => error "Full source terminal is not literal")
                else error "Foreign full source binary outcome"
            | _ => error "Full source outcome is not literal" end
          val _ = List.app cell (HOLogic.dest_list row)
        in row end
      val seeds = HOLogic.mk_list @{typ comma_guarded_row} (map_index check decoded)
      val expanding = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms comma_guarded_source_levels.simps(1) list.map upt_rec comp_apply}
      val actuals = Simplifier.rewrite expanding
        (Thm.cterm_of ctxt @{term "comma_guarded_source_levels 0"})
      val seed = Conv.fconv_rule
        (Conv.arg_conv (Conv.arg_conv (Conv.rewr_conv (Thm.symmetric actuals)))) theorem
      val expected = @{term "list_all2 comma_guarded_phase_equiv"} $ seeds $
        @{term "comma_guarded_source_levels 0"}
      val _ = if HOLogic.dest_Trueprop (Thm.prop_of seed) aconv expected andalso
        null (Thm.hyps_of seed) andalso Thm.nprems_of seed = 0 andalso null (Thm.tpairs_of seed)
        then () else error "Full source seed relation changed"
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Full source seed vector"
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [seed]
      val _ = if null (Thm_Deps.all_oracles [seed]) andalso not (Thm_Deps.has_skip_proof [seed])
        then () else error "Full source seed uses oracle or skipped proof"
    in {seeds=seeds,seed=seed} end
end
