(* Bound a typed Summary graph by checked output propagation. Each canonical
   reader is proved once. Presence and the source meaning come from the exact
   summary theorem consumed below. *)
structure Comma_CRT_Readout_Height =
struct
  open Comma_CRT_Proposals
  val clock = Free ("crt_clock",clockT)
  val offset = Free ("crt_offset",@{typ nat})

  fun make ctxt graph upper =
    let
      val cache = Unsynchronized.ref Inttab.empty
      val predicate = @{term comma_crt_bound_height} $ nat upper
      fun prove id =
        (case Inttab.lookup (!cache) id of
          SOME thm => thm
        | NONE =>
            let
              val node = get graph id
              val _ = if #kind node = Summary then () else error "Foreign B32 summary reader"
              val statement = HOLogic.mk_Trueprop (predicate $ (Thm.term_of (#read node) $ clock))
              val thm = Goal.prove ctxt ["crt_clock"] [] (Envir.beta_norm statement)
                (fn {context,...} => solve context node)
              val _ = cache := Inttab.update_new (id,thm) (!cache)
            in thm end)
      and solve ctxt node =
        (case #shape node of
          Literal _ => SOLVED' (simp_tac ctxt) 1
        | Decision (_,links) =>
            let
              val children = map (prove o snd) links
              val rules = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
                @{thms list_all_Nil_iff list_all_Cons_iff snd_conv}
              fun join [] = resolve_tac ctxt @{thms TrueI} 1
                | join (child::rest) =
                    resolve_tac ctxt @{thms conjI} 1 THEN
                    resolve_tac ctxt [child] 1 THEN join rest
            in Local_Defs.unfold0_tac ctxt (map Lazy.force (the_list (#definition node))) THEN
              resolve_tac ctxt @{thms comma_crt_bound_height_choose} 1 THEN
              simp_tac rules 1 THEN join children
            end)
    in {read=prove,used=fn () => Inttab.size (!cache)} end

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val {control,summary,roots,...} =
        (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
          SOME arena => arena | NONE => error "Missing CRT arena publication")
      val {summaries,...} = Comma_CRT_Summary_Region_Consumer.functions control summary roots
      val root68 = (case find_first (fn (root: Comma_CRT_Guard_Batch.root) => #offset root = 68) roots of
          SOME root => root | NONE => error "Missing CRT root 68")
      val wrong = make ctxt summary 25
      val _ = (case Exn.capture (#read wrong) (#summary root68) of
          Exn.Exn (ERROR _) => () | _ => error "CRT bound accepted a reachable height above 25")
      val issuer = make ctxt summary 26
      val rows = map (#read issuer o #summary) roots
      val _ = writeln ("CRT height proof passed on " ^ Int.toString (#used issuer ()) ^ " canonical readers")
      val goal = HOLogic.mk_Trueprop
        (@{term "comma_crt_bound_height 26"} $ (summaries $ offset $ clock))
      val checked_read = Goal.prove ctxt ["crt_clock","crt_offset"] [] (Envir.beta_norm goal)
        (fn {context,...} =>
          let
            val choose = resolve_tac context @{thms comma_crt_bound_height_if}
            val row = resolve_tac context rows
            val empty = SOLVED' (simp_tac (put_simpset HOL_basic_ss context |>
              Simplifier.add_simps @{thms comma_crt_bound_height.simps(1)}))
          in REPEAT_DETERM (FIRST' [choose,row,empty] 1) end)
      val reader = Term.lambda clock (Term.lambda offset (summaries $ offset $ clock))
      val height_rule = Drule.infer_instantiate ctxt
        [(("read",0),Thm.cterm_of ctxt reader),(("upper",0),Thm.cterm_of ctxt (nat 26))]
          @{thm comma_crt_graph_height_from_reads}
      val height = (height_rule OF [checked_read])
        |> Conv.fconv_rule Drule.beta_eta_conversion
    in #2 (Local_Theory.note ((Binding.name "comma_crt_readout_height",[]),[height]) lthy) end
end
