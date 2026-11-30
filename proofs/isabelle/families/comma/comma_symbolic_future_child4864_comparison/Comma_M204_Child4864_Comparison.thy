theory Comma_M204_Child4864_Comparison
  imports Comma_Symbolic_Future_N2_Child_4864.Comma_M204_N2_Child_4864
begin

text \<open>Compare two kernel conversions of the exact cached candidate branch.
This benchmark supplies no physical source correspondence or release claim.\<close>

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_Child4864_Comparison"
    "future" (SOME 4864) NONE "child4864-comparison" (fn parent =>
  let
    val ctxt = Local_Theory.target_of lthy
    val session = "Comma_Symbolic_Future_Child4864_Comparison"
    fun stage name work =
      Comma_Proof_Profile.semantic_scope session "future" (SOME 4864) parent name (fn _ =>
        let
          val started = Time.now ()
          val result = work ()
          val _ = Comma_Proof_Profile.report ("Child4864 " ^ name ^
            " elapsed_ms=" ^ Comma_Proof_Profile.elapsed_ms started)
        in result end)
    val natT = @{typ nat}
    val nat = HOLogic.mk_number natT
    val rowT = HOLogic.mk_prodT (natT,natT)
    val childT = HOLogic.mk_prodT (natT,HOLogic.listT rowT)
    val children = [4857,4858,4859,4860,4861,4862,4863]
    val (table,_,lookup) = (case !Comma_M204_Table_Lookup.state of SOME data => data
      | NONE => error "Child4864 candidate ledger missing")
    val node_request = @{term "(!) :: nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat comma_crt_mdd_node"} $
      table $ nat 4864
    val node = Comma_Selected_List_Conversion.validate_equation node_request (lookup 4864)
    val expected_node = @{term "Comma_CRT_MDD_Branch :: nat \<Rightarrow> nat list \<Rightarrow> nat comma_crt_mdd_node"} $
      nat 2 $ HOLogic.mk_list natT (map nat children)
    val _ = if Thm.term_of (Thm.rhs_of node) aconv expected_node then ()
      else error "Child4864 actual ordered slots differ from its node receipt"
    val issuer = Comma_MDD_Root_Issuer.make ctxt
    fun cached id =
      let
        val _ = (case Comma_MDD_Root_Receipt_Cache.get table id of SOME _ => ()
          | NONE => error ("Child4864 cached receipt missing " ^ Int.toString id))
        val {rows,exact} = #issue issuer id
      in (id,(rows,exact)) end
    val children_exact = map cached children
    val (_, (actual_rows,actual_exact)) = cached 4864
    fun number value = (case HOLogic.dest_number value of (typ,n) =>
      if typ = natT andalso n >= 0 then n else error "Child4864 invalid label")
    fun entries rows = map (fn entry => let val (cid,bits) = HOLogic.dest_prod entry
      in (number cid,bits) end) (HOLogic.dest_list rows)
    val labels = map fst (entries actual_rows)
    val _ = if labels = sort_distinct int_ord (maps (map fst o entries o #1 o #2) children_exact) then ()
      else error "Child4864 labels differ from exact child rows"
    val child_rows = map (fn (id,(rows,_)) => (id,entries rows)) children_exact
    val table_rows = HOLogic.mk_list childT
      (map (fn (id,(rows,_)) => HOLogic.mk_prod (nat id,rows)) children_exact)
    val expected = @{term comma_mdd_sparse_parent} $ nat 7 $
      HOLogic.mk_list natT (map nat children) $ HOLogic.mk_list natT (map nat labels) $
      (@{term comma_mdd_child_rows_lookup} $ table_rows)
    val direct = stage "child4864-direct-conversion" (fn () =>
      #issue (Comma_MDD_Sparse_Parent_Issuer.make ctxt)
        {period=7,children=children,labels=labels,child_rows=child_rows})
    val vector = stage "child4864-vector-conversion" (fn () =>
      Comma_MDD_Vector_Parent.issue ctxt
        {period=7,children=children,labels=labels,child_rows=child_rows})
    val _ = if Thm.term_of (Thm.lhs_of direct) aconv expected andalso
        Thm.term_of (Thm.lhs_of vector) aconv expected andalso
        Thm.prop_of direct aconv Thm.prop_of vector andalso
        Thm.term_of (Thm.rhs_of direct) aconv actual_rows then ()
      else error "Child4864 converter results differ from each other or the checked receipt"
    val direct_fact = direct RS @{thm meta_eq_to_obj_eq}
    val vector_fact = vector RS @{thm meta_eq_to_obj_eq}
    val checked = direct_fact :: vector_fact :: (node RS @{thm meta_eq_to_obj_eq}) :: actual_exact :: map (#2 o #2) children_exact
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "Child4864 exact converter comparison" checked
    val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Child4864 exact converter comparison"
      (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked
    val (_,lthy1) = Local_Theory.note ((Binding.name "comma_m204_child4864_direct_masks",[]),[direct_fact]) lthy
    val (_,lthy2) = Local_Theory.note ((Binding.name "comma_m204_child4864_vector_masks",[]),[vector_fact]) lthy1
  in lthy2 end)
\<close>

ML \<open>
  val checked = @{thms comma_m204_child4864_direct_masks comma_m204_child4864_vector_masks
    comma_m204_shard_child_4864_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Named Child4864 comparison" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Named Child4864 comparison"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
