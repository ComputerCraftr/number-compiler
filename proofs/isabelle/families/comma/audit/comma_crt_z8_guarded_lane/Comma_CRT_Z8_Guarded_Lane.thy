theory Comma_CRT_Z8_Guarded_Lane
  imports Comma_CRT_Guarded_Head_Issuer.Comma_CRT_Guarded_Head_Issuer
begin

text \<open>This demand-scoped lane uses only the registered zero-eight output.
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
    val row = HOLogic.mk_prod (HOLogic.mk_prod (@{term Comma_Z},nat 8),read)
    val rows = HOLogic.mk_list (fastype_of row) [row]
    fun instantiate bindings theorem = Drule.infer_instantiate ctxt
      (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
    val lookup = instantiate [("rows",rows),("kind",@{term Comma_Z}),
      ("digit",nat 8),("read",read)] @{thm comma_crt_registered_head_reader_on_row}
    val member = Goal.prove ctxt [] [] (hd (Thm.prems_of lookup))
      (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
        @{thms map_of_Cons_code})) 1)
    val dispatch = lookup OF [member]
    val {proof,negatives,...} = Comma_CRT_Guarded_Head_Issuer.compile_scope
      Comma_CRT_Source_Partition.Zero 8 "z8_lane0" [1,7,127,2047] dispatch lthy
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
    val (_,with_dispatch) = Local_Theory.note ((Binding.name "comma_crt_z8_lane0_dispatch",[]),
      [dispatch]) lthy
    val (_,with_controls) = Local_Theory.note
      ((Binding.name "comma_crt_z8_lane0_changed_receipts_refused",[]),negatives) with_dispatch
  in #2 (Local_Theory.note ((Binding.name "comma_crt_z8_lane0_guarded_receipt",[]),[physical_receipt]) with_controls) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_z8_lane0_guarded_receipt comma_crt_z8_lane0_dispatch
    comma_crt_z8_lane0_changed_receipts_refused comma_crt_z8_source_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Z8 lane zero physical receipt, dispatch, and refusal controls" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Z8 lane zero depends on an oracle or skip";
\<close>

end
