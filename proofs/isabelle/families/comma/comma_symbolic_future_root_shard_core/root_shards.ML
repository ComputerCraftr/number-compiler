(* Exact indexed kernel receipts, retained across chained Isabelle heaps.
   No source outcome, graph, or runtime authority is inferred here. *)
structure Comma_M204_Root_Shard_Receipts =
struct
  type receipt = Comma_M204_Root_Table_Publisher.receipt
  val entries = Synchronized.var "comma_m204_indexed_root_receipts" (Inttab.empty : receipt Inttab.table)
  fun store index receipt = Synchronized.change entries (Inttab.update (index,receipt))
  fun get index = Inttab.lookup (Synchronized.value entries) index
end

structure Comma_M204_Root_Shards =
struct
  fun name index = if index < 10 then "0" ^ Int.toString index else Int.toString index
  fun issue_child index lthy =
    Comma_Proof_Profile.semantic_scope
      ("Comma_Symbolic_Future_N2_Child_" ^ Int.toString index) "future" (SOME index) NONE
      "mdd-child-issuance" (fn parent =>
    let
      val ctxt = Local_Theory.target_of lthy
      val issuer = Comma_MDD_Root_Issuer.make_profiled ctxt
        ("Comma_Symbolic_Future_N2_Child_" ^ Int.toString index) (SOME index) parent
      val {rows=_,exact} = #issue issuer index
      val _ = if null (Thm.hyps_of exact) andalso Thm.nprems_of exact = 0 andalso
          null (Thm.tpairs_of exact) andalso null (Thm_Deps.all_oracles [exact]) andalso
          not (Thm_Deps.has_skip_proof [exact]) then () else error "Child MDD receipt is not kernel-clean"
      val (_,lthy1) = Local_Theory.note
        ((Binding.name ("comma_m204_shard_child_" ^ Int.toString index ^ "_exact"), []),[exact]) lthy
    in lthy1 end)
  fun issue_index index lthy =
    let
      val roots = Comma_M204_Root_Table_Publisher.root_ids
      val _ = if 0 <= index andalso index < length roots then ()
        else error "Root shard index must be in the canonical 0..15 range"
      val node_id = nth roots index
      val session = "Comma_Symbolic_Future_Root_" ^ name index
    in Comma_Proof_Profile.semantic_scope session "future" (SOME node_id) NONE
      "mdd-root-issuance" (fn parent =>
    let
      val ctxt = Local_Theory.target_of lthy
      val issuer = Comma_MDD_Root_Issuer.make_profiled ctxt session (SOME node_id) parent
      val {rows,exact} = #issue issuer node_id
      val candidate : Comma_M204_Root_Table_Publisher.receipt =
        {node_id=node_id,rows=rows,exact=exact}
      val _ = Comma_M204_Root_Table_Publisher.validate (node_id,candidate)
      val sorted_prop = HOLogic.mk_Trueprop (@{term "sorted_wrt ((<) :: nat \<Rightarrow> nat \<Rightarrow> bool)"} $
        (@{term "map :: (nat \<times> nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list"} $
          @{term "fst :: nat \<times> nat \<Rightarrow> nat"} $ rows))
      val sorted = Goal.prove ctxt [] [] sorted_prop
        (fn _ => simp_tac (Comma_Entry_Arithmetic.natural_context ctxt |>
          Simplifier.add_simps @{thms sorted_wrt.simps list.map list.set ball_simps}) 1)
      val row_rule = Drule.infer_instantiate ctxt
        [(("node_id",0),Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} node_id)),
         (("rows",0),Thm.cterm_of ctxt rows)] @{thm comma_m204_root_row_checkedI}
      val checked_row = row_rule OF [sorted,exact]
      val suffix = name index
      val ((_,(_,definition)),lthy1) = Local_Theory.define
        ((Binding.name ("comma_m204_root_rows_" ^ suffix),NoSyn),
         ((Binding.name ("comma_m204_root_rows_" ^ suffix ^ "_def"),[]),rows)) lthy
      val ctxt1 = Local_Theory.target_of lthy1
      val converted = Conv.fconv_rule
        (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt1 |>
          Simplifier.add_simp (Thm.symmetric definition))) exact
      val (_,lthy2) = Local_Theory.note
        ((Binding.name ("comma_m204_root_receipt_" ^ suffix ^ "_exact"),[]),[converted]) lthy1
      val checked_converted = Conv.fconv_rule
        (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt1 |>
          Simplifier.add_simp (Thm.symmetric definition))) checked_row
      val (_,lthy3) = Local_Theory.note
        ((Binding.name ("comma_m204_root_receipt_" ^ suffix ^ "_checked"),[]),[checked_converted]) lthy2
      val _ = Comma_M204_Root_Shard_Receipts.store index candidate
    in lthy3 end) end
  fun publish_family table_name lthy =
    let
      fun require index =
        (case Comma_M204_Root_Shard_Receipts.get index of
          SOME receipt => receipt
        | NONE => error ("Missing checked root shard " ^ name index))
      val receipts = map require (0 upto 15)
    in Comma_M204_Root_Table_Publisher.publish table_name receipts lthy end
end
