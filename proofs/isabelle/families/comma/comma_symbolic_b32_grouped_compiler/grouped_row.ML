(* Expand the complete pending frontier one layer, then group the entire next
   frontier before the following expansion. Every step has a kernel receipt. *)
structure Comma_Grouped_Source_Row =
struct
  fun make session ctxt cid parent
      (extract: {issue: term -> term -> term -> {fragments: term, theorem: thm},
                 counts: unit -> string, hits: unit -> int}) =
    let
      val initial_step_hits = #hits extract ()
      fun class_step_hits () = "source_step_cache_hits=" ^ Int.toString (#hits extract () - initial_step_hits)
      val grouping = Comma_Source_Bucket_Issuance.make ctxt session cid
      val cache = Unsynchronized.ref (Termtab.empty : thm Termtab.table)
      val active = Unsynchronized.ref Termtab.empty
      val layers = Unsynchronized.ref 0
      val rounds = Unsynchronized.ref 0
      val grouped = Unsynchronized.ref 0
      val timings = Comma_Proof_Profile.make_stage_totals "grouped_source"
        ["extraction", "grouping", "composition"]
      fun time stage work = Comma_Proof_Profile.time_stage timings stage work
      val fragment_type = @{typ comma_source_fragment}
      val row_element_type = @{typ "nat \<times> comma_guarded_decade"}
      val empty_row = HOLogic.mk_list row_element_type []
      val norm = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
        @{thms list.map concat.simps append.simps append_Nil2 append_assoc comma_source_fragment_rows.simps}
      fun normalize th = Conv.fconv_rule (Simplifier.rewrite norm) th
      fun select th =
        (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of th)) of
          (head,[left,right]) => if head = @{term comma_guarded_phase_equiv} then (left,right)
            else error "foreign grouped source relation"
        | _ => error "foreign grouped source theorem")
      fun interpret frontier =
        @{term "concat :: (nat \<times> comma_guarded_decade) list list \<Rightarrow> (nat \<times> comma_guarded_decade) list"} $
          (@{term "map comma_source_fragment_rows"} $ frontier)
      fun validate rows =
        let
          fun cell entry =
            let val (bits,out) = HOLogic.dest_prod entry
                val (typ,n) = HOLogic.dest_number bits
                val _ = if typ = @{typ nat} andalso n > 0 then ()
                  else error "grouped source guard is not a positive numeral"
            in (case strip_comb out of
                (Const (name,_),[child]) =>
                  if name = @{const_name Comma_Guarded_Live} then
                    let val (kind,value) = HOLogic.dest_number child
                    in if kind = @{typ nat} andalso value >= 0 then ()
                      else error "grouped live child is not a natural numeral" end
                  else error "foreign grouped source result"
              | (Const (name,_),[]) =>
                  if name = @{const_name Comma_Guarded_Invalid} then ()
                  else error "foreign grouped source result"
              | _ => error "grouped source result is not closed") end
        in List.app cell (HOLogic.dest_list rows) end
      fun decode item =
        (case strip_comb item of
          (Const (name,_),[p,s,b]) =>
            if name = @{const_name Comma_Source_Goto} then SOME (p,s,b)
            else error "foreign source frontier constructor"
        | (Const (name,_),[rows]) =>
            if name = @{const_name Comma_Source_Decided} then (validate rows; NONE)
            else error "foreign source frontier constructor"
        | _ => error "source frontier contains a nonliteral fragment")
      fun check frontier theorem =
        let val (lhs,rhs) = select theorem
            val lhs_expected = Thm.term_of (Thm.rhs_of
              (Simplifier.rewrite norm (Thm.cterm_of ctxt (interpret frontier))))
            val _ = if lhs aconv lhs_expected andalso null (Thm.hyps_of theorem) andalso
                Thm.nprems_of theorem = 0 andalso null (Thm.tpairs_of theorem) then ()
              else error "grouped source theorem changed frontier"
            val _ = validate rhs
        in theorem end
      fun pending_key frontier =
        HOLogic.mk_list fragment_type
          (sort Term_Ord.fast_term_ord (filter (is_some o decode) (HOLogic.dest_list frontier)))
      fun compile frontier =
        (case Termtab.lookup (!cache) frontier of
          SOME theorem => check frontier theorem
        | NONE =>
          let
            val key = pending_key frontier
            val _ = if Termtab.defined (!active) key then error "repeated grouped pending frontier" else ()
            val _ = active := Termtab.update (key,()) (!active)
            val outcome = Exn.capture (fn () => let
              val items = HOLogic.dest_list frontier
              val _ = layers := !layers + 1
              fun expand item =
                (case decode item of
                  NONE =>
                    let val rows = (case strip_comb item of (_, [r]) => r | _ => raise Match)
                        val th = Drule.infer_instantiate ctxt
                          [(("rows",0),Thm.cterm_of ctxt rows)] @{thm comma_source_phase_refl}
                    in ([item], normalize th) end
                | SOME (program,shift,support) =>
                    let
                      val _ = rounds := !rounds + 1
                      val {fragments,theorem} = Comma_Proof_Profile.detail_scope
                        session "source-row" (SOME cid) parent
                        "source-extraction" (fn _ => time "extraction"
                          (fn () => #issue extract program shift support))
                      val relation = normalize (@{thm comma_source_phase_from_eq} OF [theorem])
                    in (HOLogic.dest_list fragments,relation) end)
              val expansions = map expand items
              fun combine [] =
                    Drule.infer_instantiate ctxt [(("rows",0),Thm.cterm_of ctxt empty_row)]
                      @{thm comma_source_phase_refl}
                | combine ((_,head) :: rest) =
                    @{thm comma_source_phase_append2} OF [head,combine rest]
              val expanded = HOLogic.mk_list fragment_type (maps #1 expansions)
              val expansion = time "composition" (fn () => normalize (combine expansions))
              val {frontier=next,theorem=group_theorem} = Comma_Proof_Profile.detail_scope
                session "source-row" (SOME cid) parent
                "frontier-grouping" (fn invocation => time "grouping" (fn () => #group grouping expanded invocation))
              val _ = grouped := !grouped + length (HOLogic.dest_list expanded) -
                length (HOLogic.dest_list next)
              val _ = Comma_Proof_Profile.report
                ("grouped_source class=" ^ Int.toString cid ^ " layers=" ^ Int.toString (!layers) ^
                 " source_rounds=" ^ Int.toString (!rounds) ^ " merged_gotos=" ^ Int.toString (!grouped) ^
                 " " ^ class_step_hits () ^ " " ^ Comma_Proof_Profile.stage_profile_stats timings ^
        " " ^ #counts grouping ())
              val step = time "composition" (fn () =>
                @{thm comma_source_phase_trans} OF [expansion,normalize group_theorem])
              val pending = exists (is_some o decode) (HOLogic.dest_list next)
              val finish = if pending then Comma_Proof_Profile.detail_scope
                session "source-row" (SOME cid) parent
                "frontier-replay" (fn _ => compile next) else
                let
                  val interpreted = Thm.term_of (Thm.rhs_of
                    (Simplifier.rewrite norm (Thm.cterm_of ctxt (interpret next))))
                  val _ = validate interpreted
                in Drule.infer_instantiate ctxt [(("rows",0),Thm.cterm_of ctxt interpreted)]
                    @{thm comma_source_phase_refl} end
              val theorem = time "composition" (fn () =>
                check frontier (@{thm comma_source_phase_trans} OF [step,finish]))
            in theorem end) ()
            val _ = active := Termtab.delete key (!active)
            val result = Exn.release outcome
            val _ = cache := Termtab.update (frontier,result) (!cache)
          in result end)
      fun issue program shift support =
        let
          val item = @{term Comma_Source_Goto} $ program $ shift $ support
          val frontier = HOLogic.mk_list fragment_type [item]
          val theorem = compile frontier
          val (left,_) = select theorem
          val request = @{term comma_guarded_bad_round_rows} $ program $ shift $ support
          val _ = if left aconv request then () else error "grouped compiler lost source request"
        in theorem end
      fun counts () = "source_layers=" ^ Int.toString (!layers) ^
        " source_rounds=" ^ Int.toString (!rounds) ^ " merged_gotos=" ^ Int.toString (!grouped) ^
        " " ^ class_step_hits () ^ " " ^ Comma_Proof_Profile.stage_profile_stats timings ^
        " " ^ #counts grouping ()
    in {issue=issue,counts=counts} end
end
