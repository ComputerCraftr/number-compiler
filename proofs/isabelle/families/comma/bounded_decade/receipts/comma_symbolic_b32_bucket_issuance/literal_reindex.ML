(* Exact checked list-index ledger. Only the selected map subterm is rebuilt;
   source-fragment numerals and the surrounding proposition are not simplified. *)
structure Comma_Literal_Frontier_Reindex =
struct
  fun make_scoped ctxt session root parent input =
    let
      val item_type = @{typ comma_source_fragment}
      val list_type = HOLogic.listT item_type
      val nat_type = @{typ nat}
      val count = length (HOLogic.dest_list input)
      val _ = if count > 0 then () else error "empty frontier has no reindexing"
      val nth_head = Const (@{const_name nth}, list_type --> nat_type --> item_type)
      val concrete_nth = nth_head $ input
      val table = Free ("comma_frontier_table",list_type)
      val nth_function = nth_head $ table
      val assumed_term = Thm.cterm_of ctxt (Logic.mk_equals (table,input))
      val assumed = Thm.assume assumed_term
      val successor = Comma_Selected_List_Conversion.make_successor_cache ctxt count
      val drop_head = Const (@{const_name drop},nat_type --> list_type --> list_type)
      val tl_head = Const (@{const_name tl},list_type --> list_type)
      val zero = HOLogic.mk_number nat_type 0
      val initial_drop = Drule.infer_instantiate ctxt
        [(("xs",0),Thm.cterm_of ctxt table)] @{thm drop_0} RS @{thm eq_reflection}
      val initial = Thm.transitive initial_drop assumed
      val times = Comma_Proof_Profile.make_stage_totals "source_reindex"
        ["selected_cells", "map_assembly", "finalize"]
      fun timed stage work = Comma_Proof_Profile.time_stage times stage work
      fun scoped stage work = Comma_Proof_Profile.detail_scope session "source-row" root parent stage
        (fn _ => work ())
      fun ledger () =
        let
          fun build index suffix drop_eq acc =
            (case suffix of
              Const (name,_) $ head $ tail =>
                if name <> @{const_name Cons} then error "frontier ledger expected literal Cons"
                else
                  let
                    val i = HOLogic.mk_number nat_type index
                    val nth_rule = Drule.infer_instantiate ctxt
                      [(("n",0),Thm.cterm_of ctxt i),(("xs",0),Thm.cterm_of ctxt table),
                       (("y",0),Thm.cterm_of ctxt head),(("ys",0),Thm.cterm_of ctxt tail)]
                      @{thm nth_via_drop}
                    val cell = nth_rule OF [drop_eq RS @{thm meta_eq_to_obj_eq}] RS @{thm eq_reflection}
                    val next_acc = cell :: acc
                  in
                    if index + 1 = count then Vector.fromList (rev next_acc)
                    else
                      let
                        val step = Drule.infer_instantiate ctxt
                          [(("n",0),Thm.cterm_of ctxt i),(("xs",0),Thm.cterm_of ctxt table)]
                          @{thm comma_source_literal_drop_suc} RS @{thm eq_reflection}
                        val lifted = Thm.combination (Thm.reflexive (Thm.cterm_of ctxt tl_head)) drop_eq
                        val tail_eq = Conv.rewr_conv (@{thm list.sel(3)} RS @{thm eq_reflection})
                          (Thm.cterm_of ctxt (tl_head $ suffix))
                        val succ_eq = #equation successor index
                        val left = Thm.combination
                          (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt drop_head)) succ_eq)
                          (Thm.reflexive (Thm.cterm_of ctxt table))
                        val next = Thm.transitive (Thm.symmetric left)
                          (Thm.transitive step (Thm.transitive lifted tail_eq))
                      in build (index+1) tail next next_acc end
                  end
            | _ => error "frontier ledger length mismatch")
        in build 0 input initial [] end
      val cons = Const (@{const_name Cons},item_type --> list_type --> list_type)
      val map_head = Const (@{const_name map},(nat_type --> item_type) -->
        HOLogic.listT nat_type --> list_type)
      fun convert indices =
        let
          val values = HOLogic.dest_list indices
          val cells = scoped "index-selected-cells" (fn () => timed "selected_cells" ledger)
          val _ = Comma_Proof_Profile.report ("source_reindex count=" ^ Int.toString count ^
            " " ^ #stats successor () ^ " " ^ Comma_Proof_Profile.stage_profile_stats times)
          fun selected index =
            (case HOLogic.dest_number index of
              (typ,n) => if typ = nat_type andalso n >= 0 andalso n < count then Vector.sub (cells,n)
                else error "frontier index outside literal ledger")
          val selected_cells = map selected values
          fun loop ([],[]) =
                let val request = map_head $ nth_function $ HOLogic.mk_list nat_type []
                in Conv.rewr_conv (@{thm list.map(1)} RS @{thm eq_reflection})
                    (Thm.cterm_of ctxt request) end
            | loop (index::rest,selected::more) =
                let
                  val request = map_head $ nth_function $ HOLogic.mk_list nat_type (index::rest)
                  val step = Conv.rewr_conv (@{thm list.map(2)} RS @{thm eq_reflection})
                    (Thm.cterm_of ctxt request)
                  val tail = loop (rest,more)
                  val combined = Thm.combination
                    (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt cons)) selected) tail
                in Thm.transitive step combined end
            | loop _ = error "frontier reindex ledger length mismatch"
          val abstract = scoped "index-map-assembly" (fn () => timed "map_assembly"
            (fn () => loop (values,selected_cells)))
          val result = scoped "index-finalize" (fn () => timed "finalize" (fn () =>
            let
              val discharged = Thm.implies_intr assumed_term abstract
              val quantified = Thm.forall_intr (Thm.cterm_of ctxt table) discharged
              val instantiated = Thm.forall_elim (Thm.cterm_of ctxt input) quantified
            in Thm.implies_elim instantiated (Thm.reflexive (Thm.cterm_of ctxt input)) end))
          val expected = map_head $ concrete_nth $ indices
          val _ = if Thm.term_of (Thm.lhs_of result) aconv expected andalso
              null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
              null (Thm.tpairs_of result) then () else error "frontier reindex changed its request"
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
        in result end
    in {convert=convert,stats=fn () => #stats successor () ^ " " ^
      Comma_Proof_Profile.stage_profile_stats times} end
  fun make ctxt input = make_scoped ctxt "Comma_Symbolic_B32_Reindex_Smoke" (SOME 0) NONE input
end
