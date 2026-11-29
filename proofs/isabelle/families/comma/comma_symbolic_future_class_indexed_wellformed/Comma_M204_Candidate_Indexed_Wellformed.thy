theory Comma_M204_Candidate_Indexed_Wellformed
  imports Comma_Symbolic_Future_Class_Branch_Receipts.Comma_M204_Candidate_Branch_Receipts
begin

text \<open>This separate native obligation issues one orderedness proof per
actual node against the already published table, then combines the exact
bounded prefix. It does not authenticate physical source correspondence,
liveness, or any exported production artifact.\<close>

ML \<open>tracing "M204 indexed wellformedness: 6202 ordered node checks start"\<close>
local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val (table, size, _) =
      (case !Comma_M204_Table_Lookup.state of
        SOME handle_data => handle_data
      | NONE => error "Published candidate table lookup is unavailable")
    val _ = if table aconv @{term comma_m204_candidate_nodes} then ()
      else error "Candidate orderedness handle names a different table"
    val nat = HOLogic.mk_number @{typ nat}
    val nodesT = @{typ "nat comma_crt_mdd_node list"}
    val radices = @{term "[3,4,7,11] :: nat list"}
    val predicate = Const (@{const_name comma_crt_mdd_node_ordered},
      @{typ "nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> bool"}) $
      radices $ table
    val length_term = Const (@{const_name size}, nodesT --> @{typ nat}) $ table
    val size_expected = HOLogic.mk_Trueprop (HOLogic.mk_eq (length_term, nat 6202))
    val _ = if Thm.prop_of size aconv size_expected andalso Thm.nprems_of size = 0
        andalso null (Thm.hyps_of size) andalso null (Thm.tpairs_of size)
      then () else error "Candidate orderedness table extent does not match"
    val started = Time.now ()
    fun prove_item i =
      let
        val _ = if i mod 128 = 0 then
          tracing ("M204 indexed wellformedness: node=" ^ Int.toString i ^
            " elapsed_ms=" ^ LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (), started))))
          else ()
      in Comma_M204_Branch_Receipts.issue ctxt i end
    val successors = Comma_Selected_List_Conversion.make_successor_cache ctxt 6202
    val all_nodes = Comma_Selected_List_Conversion.prove_indexed_list_all
      {ctxt=ctxt, predicate=predicate, bound=6202, prove_item=prove_item,
       zero_fact= @{thm comma_indexed_all_zero}, step_fact= @{thm comma_indexed_all_Suc},
       successor_equation= #equation successors}
    val rule = Drule.infer_instantiate ctxt
      [(("radices",0), Thm.cterm_of ctxt radices), (("nodes",0), Thm.cterm_of ctxt table)]
      @{thm comma_symbolic_future_mdd_wellformed_list}
    val length_context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps [size]
    val normalized_rule = Simplifier.full_simplify length_context rule
    val wellformed = @{thm iffD2} OF [normalized_rule, all_nodes]
    val goal = HOLogic.mk_Trueprop
      (Const (@{const_name comma_crt_mdd_table_wellformed},
        @{typ "nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> bool"}) $ radices $ table)
    val _ = if Thm.prop_of wellformed aconv goal andalso Thm.nprems_of wellformed = 0
        andalso null (Thm.hyps_of wellformed) andalso null (Thm.tpairs_of wellformed)
      then () else error "Candidate orderedness proof has an unexpected proposition"
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_candidate_table_indexed_wellformed", []), [wellformed]) lthy
  in lthy' end\<close>
ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 complete candidate orderedness" @{thms comma_m204_candidate_table_indexed_wellformed};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "M204 candidate orderedness excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"]
    @{thms comma_m204_candidate_table_indexed_wellformed};
  val _ = tracing "M204 indexed wellformedness: 6202 ordered node checks complete";
\<close>

end
