(* Exact Control ranges, composed from checked edge and set inclusion facts.
   Caches are invocation-local and keyed by actual arena nodes and guards. *)
structure Comma_CRT_Reachable_Labels =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Pairs = Table (type key = int * int val ord = prod_ord int_ord int_ord)
  structure Guards = Table (type key = int * (int * int)
    val ord = prod_ord int_ord (prod_ord int_ord int_ord))
  type certificate = {labels: term list, theorem: thm}
  val full = [15,7,127,2047]

  fun make_bounded ctxt graph limit =
    let
      val _ = if limit > 0 then () else error "CRT range limit must be positive"
      val cache = Unsynchronized.ref (Inttab.empty: certificate Inttab.table)
      val subsets = Unsynchronized.ref Pairs.empty
      val narrowed = Unsynchronized.ref Guards.empty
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
      fun inclusion parent child child_labels parent_labels =
        (case Pairs.lookup (!subsets) (parent,child) of SOME th => th
        | NONE =>
            let
              val goal = @{term "(\<subseteq>) :: comma_summary_control option set \<Rightarrow>
                comma_summary_control option set \<Rightarrow> bool"} $
                output_set child_labels $ output_set parent_labels
              val th = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop goal)
                (fn {context,...} => auto_tac context)
              val _ = subsets := Pairs.update_new ((parent,child),th) (!subsets)
            in th end)
      fun lane_fact child axis mask labels theorem =
        (case Guards.lookup (!narrowed) (child,(axis,mask)) of SOME th => th
        | NONE =>
            let
              val node: node = get graph child
              val lane = replace axis mask full
              val th = Cofactor.weaken ctxt lane full (property node labels) theorem
              val _ = narrowed := Guards.update_new ((child,(axis,mask)),th) (!narrowed)
            in th end)
      fun collect id = (case Inttab.lookup (!cache) id of SOME result => result
        | NONE =>
            let
              val node: node = get graph id
              val _ = if #kind node = Control then () else error "CRT range requires Control"
              val result = (case #shape node of
                Literal label =>
                  let val labels = [label]
                      val theorem = Goal.prove ctxt ["crt_clock"] [condition full]
                        (proposition (property node labels))
                        (fn {context,...} => SOLVED' (simp_tac context) 1)
                  in {labels=labels,theorem=theorem}: certificate end
              | Decision (axis,edges) =>
                  let
                    val _ = if not (null edges) then () else error "Empty CRT range decision"
                    val children = map (fn (mask,child) => (mask,child,collect child)) edges
                    val labels = distinct (op aconv) (maps (fn (_,_,{labels,...}) => labels) children)
                    val prop = property node labels
                    fun part (mask,child,{labels=child_labels,theorem}: certificate) =
                      let
                        val child_node: node = get graph child
                        val lane = replace axis mask full
                        val selected = Cofactor.selected_edge ctxt graph lane id child
                        val child_fact = lane_fact child axis mask child_labels theorem
                        val sub = inclusion id child child_labels labels
                        val input = [("x",Thm.term_of (#read node) $ clock),
                          ("y",Thm.term_of (#read child_node) $ clock),
                          ("child",output_set child_labels),("parent",output_set labels)]
                        val bridge = Drule.infer_instantiate ctxt
                          (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t)) input)
                          @{thm comma_crt_range_lift}
                        val checked = Goal.prove ctxt ["crt_clock"] [condition lane]
                          (proposition prop) (fn {context,prems} =>
                            resolve_tac context [bridge] 1 THEN
                            resolve_tac context [selected OF prems] 1 THEN
                            resolve_tac context [child_fact OF prems] 1 THEN
                            resolve_tac context [sub] 1)
                      in (mask,checked) end
                    val theorem = Cofactor.join ctxt full axis (map part children) prop
                  in {labels=labels,theorem=theorem}: certificate end)
              val _ = if Inttab.size (!cache) < limit then ()
                else error "CRT range exceeds its node budget"
              val _ = cache := Inttab.update_new (id,result) (!cache)
            in result end)
    in collect end

  fun make ctxt graph = make_bounded ctxt graph 100000
  fun compile ctxt graph root: certificate = make ctxt graph root
end
