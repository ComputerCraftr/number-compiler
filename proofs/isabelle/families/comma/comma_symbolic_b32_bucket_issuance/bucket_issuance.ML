(* Bucket closed source requests by complete typed key. The host proposes only
   indices and unions; each cover, union and bucket relation is kernel checked. *)
structure Comma_Source_Bucket_Issuance =
struct
  fun make ctxt session cid =
    let
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val index_mask = Comma_Source_Index_Mask.make ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val stats = Comma_Proof_Profile.make_stage_totals "source_bucket"
        ["index_cover", "bucket_union", "reindex_selection", "reindex_rewrite", "bucket_assembly"]
      fun time name work = Comma_Proof_Profile.time_stage stats name work
      val item_type = @{typ comma_source_fragment}
      val nat_type = @{typ nat}
      val row_type = @{typ "(nat \<times> comma_guarded_decade) list"}
      val empty_row = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} []
      val norm = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
        @{thms list.map concat.simps append.simps append_Nil2 append_assoc
          comma_source_fragment_rows.simps}
      fun normalize th = Conv.fconv_rule (Simplifier.rewrite norm) th
      fun goto item =
        (case strip_comb item of
          (Const (name,_),[program,shift,support]) =>
            if name = @{const_name Comma_Source_Goto} then SOME (program,shift,support)
            else NONE
        | _ => NONE)
      datatype bucket = Decided of int * term | Pending of term * term * (int * term) list Unsynchronized.ref
      fun interpret rows =
        @{term "concat :: (nat \<times> comma_guarded_decade) list list \<Rightarrow> (nat \<times> comma_guarded_decade) list"} $
          (@{term "map comma_source_fragment_rows"} $ rows)
      fun group input parent =
        let
          fun scoped stage work = Comma_Proof_Profile.detail_scope
            session "source-row" (SOME cid) parent stage (fn _ => work ())
          val values = HOLogic.dest_list input
          val by_key = Unsynchronized.ref Termtab.empty
          val ordered = Unsynchronized.ref ([] : bucket list)
          fun add (index,item) =
            (case goto item of
              NONE => ordered := Decided (index,item) :: !ordered
            | SOME (program,shift,support) =>
                let val key = HOLogic.mk_prod (program,shift)
                in case Termtab.lookup (!by_key) key of
                    SOME entries => entries := (index,support) :: !entries
                  | NONE => let val entries = Unsynchronized.ref [(index,support)]
                      val _ = by_key := Termtab.update (key,entries) (!by_key)
                      in ordered := Pending (program,shift,entries) :: !ordered end
                end)
          val _ = List.app add (map_index I values)
          val buckets = rev (!ordered)
          val _ = Comma_Proof_Profile.report
            ("source_bucket class=" ^ Int.toString cid ^ " input_count=" ^ Int.toString (length values) ^
              " bucket_count=" ^ Int.toString (length buckets))
          val result = if length buckets = length values then
            let val theorem = Drule.infer_instantiate ctxt
              [(("rows",0),Thm.cterm_of ctxt (interpret input))] @{thm comma_source_phase_refl}
            in {frontier=input,theorem=theorem} end
          else let
          fun indices (Decided (i,_)) = [i]
            | indices (Pending (_,_,entries)) = map #1 (rev (!entries))
          val index_values = maps indices buckets
          val index_terms = map (HOLogic.mk_number nat_type) index_values
          val index_list = HOLogic.mk_list nat_type index_terms
          val identity = index_values = (0 upto (length values - 1))
          val reordered =
            if identity then
              Drule.infer_instantiate ctxt
                [(("rows",0),Thm.cterm_of ctxt (interpret input))] @{thm comma_source_phase_refl}
            else
              let
                val length_request = @{term "length :: comma_source_fragment list \<Rightarrow> nat"} $ input
                val length_context = arithmetic |> Simplifier.add_simps @{thms list.size}
                val length_eq = Simplifier.rewrite length_context (Thm.cterm_of ctxt length_request)
                val numeric_length = Thm.term_of (Thm.rhs_of length_eq)
                val numeric_cover = scoped "index-certification" (fn () => time "index_cover"
                  (fn () => #certify index_mask index_list numeric_length))
                val range_function = Term.head_of @{term "{0..<n::nat}"} $ HOLogic.mk_number nat_type 0
                val range_eq = Thm.combination (Thm.reflexive (Thm.cterm_of ctxt range_function)) length_eq
                val cover = Conv.fconv_rule (Conv.arg_conv (Conv.arg_conv
                  (Conv.rewr_conv (Thm.symmetric range_eq)))) numeric_cover
                val index_rule = Drule.infer_instantiate ctxt
                  [(("indices",0),Thm.cterm_of ctxt index_list),(("items",0),Thm.cterm_of ctxt input)]
                  @{thm comma_source_frontier_index_equiv} OF [cover]
                val reindexer = Comma_Literal_Frontier_Reindex.make_scoped ctxt session (SOME cid) parent input
                val reindex_eq = scoped "literal-reindexing" (fn () => time "reindex_selection" (fn () =>
                  #convert reindexer index_list))
                val targeted = Conv.arg_conv (Conv.arg_conv (Conv.arg_conv
                  (Conv.arg_conv (Conv.rewr_conv reindex_eq))))
              in time "reindex_rewrite" (fn () => Conv.fconv_rule targeted index_rule) end
          fun union guards =
            (case guards of
              [] => let val eq = @{thm comma_source_support_union.simps(1)} RS @{thm eq_reflection}
                    in (HOLogic.mk_number nat_type 0,eq) end
            | first :: rest =>
                let
                  val (tail,tail_eq) = union rest
                  val step = Drule.infer_instantiate ctxt
                    [(("guard",0),Thm.cterm_of ctxt first),
                     (("guards",0),Thm.cterm_of ctxt (HOLogic.mk_list nat_type rest))]
                    @{thm comma_source_support_union.simps(2)} RS @{thm eq_reflection}
                  val or_head = Term.head_of @{term "a OR b :: nat"}
                  val lifted = Thm.combination
                    (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt or_head))
                      (Thm.reflexive (Thm.cterm_of ctxt first))) tail_eq
                  val checked = #theorem (#mask_or masks first tail)
                  val eq = Thm.transitive step (Thm.transitive lifted checked)
                in (Thm.term_of (Thm.rhs_of checked),eq) end)
          fun compile (Decided (_,item)) =
                let val rows = @{term comma_source_fragment_rows} $ item
                    val theorem = Drule.infer_instantiate ctxt
                      [(("rows",0),Thm.cterm_of ctxt rows)] @{thm comma_source_phase_refl}
                in (item,normalize theorem) end
            | compile (Pending (program,shift,entries)) =
                let
                  val supports = map #2 (rev (!entries))
                  val (sum,union_eq) = scoped "bucket-union" (fn () => time "bucket_union" (fn () => union supports))
                  val guards = HOLogic.mk_list nat_type supports
                  val bucket = Drule.infer_instantiate ctxt
                    [(("program",0),Thm.cterm_of ctxt program),(("shift",0),Thm.cterm_of ctxt shift),
                     (("guards",0),Thm.cterm_of ctxt guards)] @{thm comma_source_bucket_equiv}
                  val theorem = Conv.fconv_rule
                    (Simplifier.rewrite (norm |> Simplifier.add_simp union_eq)) bucket
                in (@{term Comma_Source_Goto} $ program $ shift $ sum,theorem) end
          val compiled = map compile buckets
          fun assemble [] = Drule.infer_instantiate ctxt
                [(("rows",0),Thm.cterm_of ctxt empty_row)] @{thm comma_source_phase_refl}
            | assemble ((_,head)::rest) =
                @{thm comma_source_phase_append2} OF [head,assemble rest]
          val grouped = HOLogic.mk_list item_type (map #1 compiled)
          val theorem = scoped "bucket-assembly" (fn () => time "bucket_assembly" (fn () =>
            let val relation = normalize (assemble compiled)
                val result = @{thm comma_source_phase_trans} OF [normalize reordered,relation]
            in result end))
          val _ = if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
              null (Thm.tpairs_of theorem) then () else error "bucket grouping is conditional"
          in {frontier=grouped,theorem=theorem} end
        in result end
      fun counts () = Comma_Proof_Profile.stage_profile_stats stats
    in {group=group,counts=counts} end
end
