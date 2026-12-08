theory Comma_CRT_Z8_Guarded_Lane1
  imports Comma_CRT_Z8_Guarded_Lane.Comma_CRT_Z8_Guarded_Lane
begin

text \<open>This disjoint lane reuses the checked zero-eight dispatcher and physical source.
Its receipt keeps the ordered class payload and both successor ports. It does
not issue a complete sixteen-head dispatcher or a full-domain head binding.\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Proposals
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val {graph,root,proof=source} =
      Comma_CRT_Future_Head_Outcomes.require thy Comma_CRT_Source_Partition.Zero 8
    val read = Thm.term_of (#read (get graph root))
    val (left,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of source))
    val (source_read,_) = Term.dest_comb left
    val _ = if read aconv source_read then ()
      else error "Z8 dispatcher has a foreign source output root"
    fun instantiate bindings theorem = Drule.infer_instantiate ctxt
      (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
    val dispatch = @{thm comma_crt_z8_lane0_dispatch}
    val {proof,negatives,...} = Comma_CRT_Guarded_Head_Issuer.compile_scope
      Comma_CRT_Source_Partition.Zero 8 "z8_lane1" [2,7,127,2047] dispatch lthy
    val phase = Free ("crt_phase",@{typ nat})
    val source_at = instantiate [("crt_phase",phase)] @{thm comma_crt_z8_source_outcome}
    val (physical_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of source_at))
    val (physical_reader,clock) = Term.dest_comb physical_lhs
    val _ = if physical_reader aconv read then ()
      else error "Z8 physical outcome uses a foreign registered output"
    val dispatch_at = instantiate [("c",clock)] dispatch
    val physical_output = @{thm trans} OF [dispatch_at,source_at]
    val receipt_at = instantiate [("crt_clock",clock)] proof
    val joined = @{thm conjI} OF [receipt_at,physical_output]
    val physical_receipt = Goal.prove ctxt ["crt_phase"] (Thm.prems_of joined)
      (Thm.concl_of joined) (fn {context,prems,...} =>
        SOLVED' (resolve_tac context [joined OF prems]) 1)
    val (_,with_controls) = Local_Theory.note
      ((Binding.name "comma_crt_z8_lane1_changed_receipts_refused",[]),negatives) lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_z8_lane1_guarded_receipt",[]),[physical_receipt]) with_controls) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_z8_lane1_guarded_receipt comma_crt_z8_lane0_dispatch
    comma_crt_z8_lane1_changed_receipts_refused comma_crt_z8_source_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Z8 lane one physical receipt, dispatch, and refusal controls" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Z8 lane one depends on an oracle or skip";
\<close>

end
