theory Comma_CRT_Indexed_Future_Payloads
  imports Comma_CRT_Class_Zero_Isolate.Comma_CRT_Class_Zero_Isolate
begin

text \<open>The checked source-class array is published once as key-free
payloads. A demanded class index reads one bounded payload and transports its
label and ordered slots to the established mathematical receiver contracts.
The class index remains only a reference; source authority comes from the
separate physical selector receipts.\<close>

ML_file "crt_indexed_future_payloads.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val {digests,proposal} = Comma_CRT_Real_Head_Inputs.require thy
    val (api,updated) = Comma_CRT_Indexed_Future_Payloads.publish lthy digests proposal
    val read_ctxt = Local_Theory.target_of updated
    val n2 = #get_row api read_ctxt 0
    val n3_phase10 = #get_row api read_ctxt 39
    val n3_phase25 = #get_row api read_ctxt 8
    val n3_height_one = #get_row api read_ctxt 798
    val n3_fork_three = #get_row api read_ctxt 4355
    fun require_row id (row: Comma_CRT_Future_Class_Graph_Verifier.row)
        (height,terminal,live,children) =
      let
        val actual_children = Comma_CRT_Future_Class_Graph_Verifier.slots (#children row)
      in
        if #key row = id andalso #height row = height andalso #terminal row = terminal
            andalso #live row = live andalso actual_children = children then ()
        else error ("Indexed source payload changed at class " ^ Int.toString id)
      end
    val _ = require_row 0 (#row n2) (0,0,false,[])
    val _ = require_row 39 (#row n3_phase10) (0,5,false,[798,4355])
    val _ = require_row 8 (#row n3_phase25) (0,5,false,[0,3645])
    val _ = require_row 798 (#row n3_height_one) (1,0,false,[])
    val _ = require_row 4355 (#row n3_fork_three) (3,7,false,[5718,0])
    val checked = #size api :: maps (fn receipt =>
      [#indexed receipt,#label receipt,#class receipt,#children receipt])
      [n2,n3_phase10,n3_phase25,n3_height_one,n3_fork_three]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean read_ctxt
      "key-free indexed class payload publication and selected receipts" checked
    val _ = if null (Thm_Deps.all_oracles checked) andalso
        not (Thm_Deps.has_skip_proof checked) then ()
      else error "Indexed future payload receipts depend on an oracle or skip"
  in #2 (Local_Theory.note
      ((Binding.name "comma_crt_indexed_future_payload_rows",[]),checked) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_indexed_future_payload_rows};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "key-free indexed class payload publication and selected receipts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Indexed future payload receipts depend on an oracle or skip";
\<close>

end
