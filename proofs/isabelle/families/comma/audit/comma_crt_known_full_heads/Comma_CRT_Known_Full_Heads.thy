theory Comma_CRT_Known_Full_Heads
  imports Comma_CRT_N8_Full_Head.Comma_CRT_N8_Full_Head
    Comma_CRT_Z8_Authority_Bridge.Comma_CRT_Z8_Authority_Bridge
begin

text \<open>Join the four source-issued full heads without expanding their CRT
clocks or asserting coverage for the remaining boundary heads.\<close>

lemma comma_crt_four_head_cover:
  assumes n7: "\<And>p. P (Comma_N,7,p)"
    and n8: "\<And>p. P (Comma_N,8,p)"
    and z7: "\<And>p. P (Comma_Z,7,p)"
    and z8: "\<And>p. P (Comma_Z,8,p)"
    and selected: "(kind,digit) \<in> {(Comma_N,7),(Comma_N,8),(Comma_Z,7),(Comma_Z,8)}"
  shows "P (kind,digit,phase)"
  using assms by auto

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val registry = Comma_CRT_Class_Readers.require thy
    val expected_rows = #rows (Comma_CRT_Indexed_Future_Payloads.require thy)
    val expected_reader = #read registry
    val z8 = @{thm conjunct1} OF [@{thm comma_crt_z8_complete_ordered_physical}]
    val facts = [@{thm comma_crt_n7_full_head_binding},
      @{thm comma_crt_n8_full_head_binding}, @{thm comma_crt_z7_full_head_binding}, z8]
    fun unpack fact =
      (case Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of fact)) of
        (Const (name,_),[rows,reader,output,_]) =>
          if name = @{const_name comma_future_head_row_binding} then (rows,reader,output)
          else error "Full-head cover received a foreign proposition"
      | _ => error "Full-head cover received a malformed binding")
    val (rows,reader,output) = unpack (hd facts)
    fun require_owner fact =
      let val (r,c,o') = unpack fact
      in if r aconv expected_rows andalso c aconv expected_reader andalso
          r aconv rows andalso c aconv reader andalso o' aconv output then ()
        else error "Full-head cover received a foreign source or output" end
    val _ = List.app require_owner facts
    val projection = @{thm comma_crt_z8_complete_source_projection}
    val projection_args = Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of projection))
    val _ = (case projection_args of
        (Const (name,_),[_,_,physical_output,_]) =>
          if name = @{const_name comma_crt_projected_head_readout} andalso
              physical_output aconv output then ()
          else error "Full-head cover output is not the checked physical source"
      | _ => error "Full-head cover source projection is malformed")
    val q = Free ("q", @{typ comma_boundary_state})
    val binding = @{term "comma_future_head_row_binding ::
      nat comma_future_labeled_class_row list \<Rightarrow>
      (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
      (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
        (nat \<times> comma_decade_terminal) option) \<Rightarrow>
      comma_boundary_state \<Rightarrow> bool"} $ rows $ reader $ output $ q
    val property = lambda q binding
    val cover = Drule.infer_instantiate ctxt
      [(("P",0), Thm.cterm_of ctxt property)] @{thm comma_crt_four_head_cover}
    val result = cover OF facts
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "registered four-head source binding" (result :: projection :: facts)
    val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
      then () else error "Four-head cover depends on an oracle or skipped proof"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_known_full_head_binding",[]),[result]) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_known_full_head_binding
    comma_crt_z8_complete_ordered_physical comma_crt_z8_guarded_physical_join};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "registered full-head source cover and foreign-lane checks" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Full-head cover depends on an oracle or skipped proof";
\<close>
end
