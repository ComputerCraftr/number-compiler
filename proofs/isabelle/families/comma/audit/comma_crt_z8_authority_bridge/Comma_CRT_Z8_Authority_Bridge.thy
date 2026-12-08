theory Comma_CRT_Z8_Authority_Bridge
  imports Comma_CRT_Z8_Output_Transport.Comma_CRT_Z8_Output_Transport
    Comma_CRT_Complete_Source_Outputs.Comma_CRT_Complete_Source_Outputs
begin

text \<open>Transport the already joined physical receipt to the complete
source-owned output dispatcher. Both ordered successor ports remain fixed.\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Proposals
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val registry = Comma_CRT_Class_Readers.require thy
    val current = Comma_CRT_Class_Readers.select registry Comma_CRT_Source_Partition.Zero 8
    val rows = #rows (Comma_CRT_Indexed_Future_Payloads.require thy)
    val selector = Thm.term_of (#read (get (#graph registry) (#root current)))
    val receiving = #read registry
    val phase = Free ("crt_phase",@{typ nat})
    fun instantiate bindings theorem = Drule.infer_instantiate ctxt
      (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
    val source = instantiate [("crt_phase",phase)] @{thm comma_crt_z8_source_outcome}
    val (source_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of source))
    val (_,clock) = Term.dest_comb source_lhs
    val joined = instantiate [("crt_phase",phase)] @{thm comma_crt_z8_guarded_physical_join}
    val guarded = (case HOLogic.dest_conj (HOLogic.dest_Trueprop (Thm.concl_of joined)) of
        [receipt,_] => receipt
      | _ => error "Z8 joined result must contain exactly the ordered receipt and physical output")
    val (head,args) = Term.strip_comb guarded
    val first = (case (head,args) of
        (Const (name,_),[r,s,recv,out,k,d,c]) =>
          if name = @{const_name comma_crt_guarded_row_receipt} andalso r aconv rows andalso
              s aconv selector andalso recv aconv receiving andalso k aconv @{term Comma_Z} andalso
              d aconv nat 8 andalso c aconv clock then out
          else error "Z8 joined receipt has a foreign source, guard, or ordered ports"
      | _ => error "Z8 joined receipt has a malformed conclusion")
    fun matches fact =
      let val (lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
      in (case Term.strip_comb lhs of
          (Const (name,_),[_,kind,digit,_]) =>
            name = @{const_name comma_crt_registered_head_reader} andalso
              kind aconv @{term Comma_Z} andalso digit aconv nat 8
        | _ => false) end
    val complete_dispatch = (case filter matches @{thms comma_crt_source_output_dispatch} of
        [fact] => fact | _ => error "Complete Z8 dispatcher is missing or ambiguous")
    val singleton_at = instantiate [("c",clock)] @{thm comma_crt_z8_lane0_dispatch}
    val complete_at = instantiate [("c",clock)] complete_dispatch
    val (single_lhs,single_rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of singleton_at))
    val (complete_lhs,complete_rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of complete_at))
    val _ = if single_rhs aconv source_lhs andalso complete_rhs aconv source_lhs then ()
      else error "Z8 dispatchers do not share the authenticated source output"
    val (single_head,_) = Term.dest_comb single_lhs
    val (single_head,_) = Term.dest_comb single_head
    val (single_output,_) = Term.dest_comb single_head
    val (complete_head,_) = Term.dest_comb complete_lhs
    val (complete_head,_) = Term.dest_comb complete_head
    val (second,_) = Term.dest_comb complete_head
    val _ = if first aconv single_output then () else error "Z8 receipt uses another dispatcher"
    val equivalent = @{thm trans} OF [singleton_at,@{thm sym} OF [complete_at]]
    val admitted = instantiate [("p",HOLogic.mk_binop @{const_name modulo}
      (phase,nat 924))] @{thm comma_summary_clock_of_admitted}
    val in_full = @{thm comma_crt_full_box_admitted[THEN iffD2]} OF [admitted]
    val receipt = @{thm conjunct1} OF [joined OF [in_full]]
    val substitution = instantiate [("first",first),("second",second),("kind",@{term Comma_Z}),
      ("digit",nat 8),("c",clock),("rows",rows),("selector",selector),("receiving",receiving)]
      @{thm comma_crt_guarded_row_replace_output}
    val transported = substitution OF [equivalent,receipt]
    val normalize = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm comma_summary_clock_924}
    val ordinary = Simplifier.simplify normalize transported
    val physical = Simplifier.simplify normalize (@{thm trans} OF [complete_at,source])
    val ordinary_clock = @{term comma_summary_clock_of} $ phase
    val binding = instantiate [("rows",rows),("selector",selector),("receiving",receiving),
      ("output",second),("kind",@{term Comma_Z}),("digit",nat 8),("phase",phase)]
      @{thm comma_crt_guarded_row_binding}
    val selected = instantiate [("c",ordinary_clock)] (#lookup current)
    val bound = binding OF [@{thm sym} OF [selected],ordinary]
    val combined = @{thm conjI} OF [bound,physical]
    val exact = Goal.prove ctxt ["crt_phase"] [] (Thm.concl_of combined)
      (fn {context,...} => SOLVED' (resolve_tac context [combined]) 1)
    val q = HOLogic.mk_prod (@{term Comma_Z},HOLogic.mk_prod (nat 8,phase))
    val projection = instantiate [("q",q)] @{thm comma_crt_complete_source_output_projection}
    val (projection_head,projection_args) = Term.strip_comb
      (HOLogic.dest_Trueprop (Thm.concl_of projection))
    val _ = (case (projection_head,projection_args) of
        (Const (name,_),[_,_,physical_output,_]) =>
          if name = @{const_name comma_crt_projected_head_readout} andalso
              physical_output aconv second then ()
          else error "Z8 projection names a different complete output dispatcher"
      | _ => error "Z8 complete source projection is malformed")
    val projected = Goal.prove ctxt ["crt_phase"] (Thm.prems_of projection)
      (Thm.concl_of projection)
      (fn {context,prems,...} => SOLVED' (resolve_tac context [projection OF prems]) 1)
    val checked_equivalent = Goal.prove ctxt ["crt_phase"]
      (Thm.prems_of equivalent) (Thm.concl_of equivalent)
      (fn {context,prems,...} =>
        SOLVED' (resolve_tac context [equivalent OF prems]) 1)
    val (_,with_equivalent) = Local_Theory.note
      ((Binding.name "comma_crt_z8_complete_dispatch_equivalent",[]),[checked_equivalent]) lthy
    val (_,with_physical) = Local_Theory.note
      ((Binding.name "comma_crt_z8_complete_ordered_physical",[]),[exact]) with_equivalent
  in #2 (Local_Theory.note ((Binding.name "comma_crt_z8_complete_source_projection",[]),
    [projected]) with_physical) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_z8_complete_dispatch_equivalent
    comma_crt_z8_complete_ordered_physical comma_crt_z8_complete_source_projection};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Z8 complete authority bridge" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Z8 complete authority bridge depends on an oracle or skip";
\<close>

end
