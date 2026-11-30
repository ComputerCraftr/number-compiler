theory Comma_M204_Root00_Coverage_Benchmark
  imports Comma_Symbolic_Future_Root_00.Comma_M204_Root_00
    Comma_Symbolic_Future_MDD_Coverage_Helper.Comma_M204_MDD_Coverage_Helper
begin

text \<open>Benchmark only: use the already certified root, node, and child
receipts. No source correspondence or release authority is asserted.\<close>

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_Root00_Coverage_Benchmark"
    "future" (SOME 4815) NONE "root00-ordered-coverage" (fn _ =>
  let
    val ctxt = Local_Theory.target_of lthy
    val natT = @{typ nat}
    val nat = HOLogic.mk_number natT
    val rowT = HOLogic.mk_prodT (natT,natT)
    val childT = HOLogic.mk_prodT (natT,HOLogic.listT rowT)
    val children = [4748,4781,4814]
    val (table,_,lookup) = (case !Comma_M204_Table_Lookup.state of SOME data => data
      | NONE => error "Root00 candidate table ledger missing")
    val request = @{term "(!) :: nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat comma_crt_mdd_node"} $
      table $ nat 4815
    val node = Comma_Selected_List_Conversion.validate_equation request (lookup 4815)
    val expected_node = @{term "Comma_CRT_MDD_Branch :: nat \<Rightarrow> nat list \<Rightarrow> nat comma_crt_mdd_node"} $
      nat 0 $ HOLogic.mk_list natT (map nat children)
    val _ = if Thm.term_of (Thm.rhs_of node) aconv expected_node then ()
      else error "Root00 ordered node slots differ from checked candidate table"
    val root = (case Comma_M204_Root_Shard_Receipts.get 0 of SOME value => value
      | NONE => error "Root00 published receipt missing")
    val (_,root_rows,root_exact) = Comma_M204_Root_Table_Publisher.validate (4815,root)
    fun number t = (case HOLogic.dest_number t of (typ,n) =>
      if typ = natT andalso n >= 0 then n else error "Root00 invalid class label")
    fun ids rows = map (number o fst o HOLogic.dest_prod) (HOLogic.dest_list rows)
    val labels = ids root_rows
    val issuer = Comma_MDD_Root_Issuer.make ctxt
    fun child id =
      let
        val _ = (case Comma_MDD_Root_Receipt_Cache.get table id of SOME _ => ()
          | NONE => error ("Root00 cached child receipt missing: " ^ Int.toString id))
        val {rows,exact} = #issue issuer id
      in (id,(rows,exact)) end
    val results = map child children
    val _ = if sort_distinct int_ord (maps (ids o #1 o #2) results) = labels then ()
      else error "Root00 published class labels differ from actual child union"
    val table_rows = HOLogic.mk_list childT
      (map (fn (id,(rows,_)) => HOLogic.mk_prod (nat id,rows)) results)
    val child_function = @{term comma_mdd_child_rows_lookup} $ table_rows
    val coverage = Comma_MDD_Coverage_Helper.issue ctxt children results labels child_function
    val checked = coverage :: (node RS @{thm meta_eq_to_obj_eq}) :: root_exact :: map (#2 o #2) results
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "Actual Root00 child coverage" checked
    val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Actual Root00 child coverage"
      (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked
    val (_,lthy1) = Local_Theory.note ((Binding.name "comma_m204_root00_actual_child_coverage",[]),[coverage]) lthy
  in lthy1 end)
\<close>

ML \<open>
  val checked = @{thms comma_m204_root00_actual_child_coverage comma_m204_root_receipt_00_checked
    comma_m204_shard_child_4748_exact comma_m204_shard_child_4781_exact
    comma_m204_shard_child_4814_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Named Root00 coverage benchmark" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Named Root00 coverage benchmark"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
