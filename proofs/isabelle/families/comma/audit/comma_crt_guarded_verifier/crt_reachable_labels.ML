(* Bottom-up range certificates for the typed Control arena. The returned
   labels are structural candidates; source/summary authority is separate. *)
structure Comma_CRT_Reachable_Labels =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  type certificate = {labels: term list, theorem: thm}
  val full = [15,7,127,2047]

  fun make ctxt graph =
    let
      val cache = Unsynchronized.ref (Inttab.empty: certificate Inttab.table)
      val clock = Free ("crt_clock",clockT)
      val optionT = Type (@{type_name option}, [label_type Control])
      val some = Const (@{const_name Some}, label_type Control --> optionT)
      fun output_set labels = HOLogic.mk_set optionT (map (fn t => some $ t) labels)
      fun property (node: node) labels =
        lambda clock (HOLogic.mk_mem (Thm.term_of (#read node) $ clock,output_set labels))
      fun condition masks = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock,@{term comma_crt_box} $ Cofactor.guard masks))
      fun proposition prop = HOLogic.mk_Trueprop (Envir.beta_norm (prop $ clock))
      fun replace axis mask xs = map_index (fn (i,x) => if i = axis then mask else x) xs
      fun collect id = (case Inttab.lookup (!cache) id of
          SOME result => result
        | NONE =>
            let
              val node: node = get graph id
              val _ = if #kind node = Control then () else error "CRT range requires a Control node"
              val result = (case #shape node of
                  Literal label =>
                    let
                      val labels = [label]
                      val theorem = Goal.prove ctxt ["crt_clock"] [condition full]
                        (proposition (property node labels)) (fn {context,...} =>
                          SOLVED' (simp_tac context) 1)
                    in {labels=labels,theorem=theorem}: certificate end
                | Decision (axis,edges) =>
                    let
                      val _ = if not (null edges) then () else error "Empty CRT range decision"
                      val children = map (fn (mask,child) => (mask,child,collect child)) edges
                      val labels = distinct (op aconv) (maps (fn (_,_,{labels,...}) => labels) children)
                      val _ = if not (null labels) then () else error "Empty CRT Control range"
                      val prop = property node labels
                      fun part (mask,child,{theorem,...}: certificate) =
                        let
                          val lane = replace axis mask full
                          val selected = Cofactor.selected_edge ctxt graph lane id child
                          val proved = Goal.prove ctxt ["crt_clock"] [condition lane]
                            (proposition prop) (fn {context,prems} =>
                              Method.insert_tac context (selected :: theorem :: prems) 1 THEN
                              auto_tac (context |> Simplifier.add_simps
                                @{thms comma_crt_box_def comma_crt_all_four comma_crt_axis_def
                                  nth_Cons' list.set insert_iff empty_iff Let_def} ))
                        in (mask,proved) end
                      val theorem = Cofactor.join ctxt full axis (map part children) prop
                    in {labels=labels,theorem=theorem}: certificate end)
              val _ = cache := Inttab.update_new (id,result) (!cache)
            in result end)
    in collect end

  fun compile ctxt graph root: certificate = make ctxt graph root
end
