(* One physical head over its source-issued decision graph, never a phase scan. *)
structure Comma_CRT_N7_Full_Head =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Partition
  structure Compare = Comma_CRT_Summary_Compare
  structure Classes = Comma_CRT_Class_Readers
  structure Payloads = Comma_CRT_Indexed_Future_Payloads
  structure Output = Comma_CRT_Future_Head_Outcomes
  structure Pair_Key = Table (type key = int * int val ord = prod_ord int_ord int_ord)

  fun publish_full side digit tag rows receiving output selector (current: Classes.head) proof lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val registry = Classes.require thy
      val actual = Classes.select registry side digit
      val owner_rows = #rows (Payloads.require thy)
      val owner_selector = Thm.term_of (#read (get (#graph registry) (#root actual)))
      val _ = if rows aconv owner_rows andalso receiving aconv #read registry andalso
          selector aconv owner_selector andalso #root current = #root actual andalso
          Thm.eq_thm_prop (#lookup current,#lookup actual) then ()
        else error "Full-head publication names a foreign source or dispatcher"
      val kind = (case side of Source.North => @{term Comma_N} | Source.Zero => @{term Comma_Z})
      val phase = Free ("phase",@{typ nat})
      val clock = @{term comma_summary_clock_of} $ phase
      fun instantiate bindings theorem = Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
      val at_source_clock = instantiate [("crt_clock",Compare.clock)] proof
      val full_guard = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (Compare.clock,@{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard [15,7,127,2047]))
      val expected = HOLogic.mk_Trueprop (@{term "comma_crt_guarded_row_receipt ::
        nat comma_future_labeled_class_row list \<Rightarrow>
        (comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
          (nat \<times> comma_decade_terminal) option) \<Rightarrow>
        comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> bool"} $
          rows $ selector $ receiving $ output $ kind $ nat digit $ Compare.clock)
      val exact_guard = (case Thm.prems_of at_source_clock of
          [premise] => premise aconv full_guard | _ => false)
      val _ = if exact_guard andalso Thm.concl_of at_source_clock aconv expected then ()
        else error "Full-head publication requires the exact full guard and source receipt"
      val receipt_at = instantiate [("crt_clock",clock)] proof
      val admitted = instantiate [("p",phase)] @{thm comma_summary_clock_of_admitted}
      val in_full = @{thm comma_crt_full_box_admitted[THEN iffD2]} OF [admitted]
      val receipt = receipt_at OF [in_full]
      val binding = instantiate [("rows",rows),("selector",selector),("receiving",receiving),
        ("output",output),("kind",kind),("digit",nat digit),("phase",phase)]
        @{thm comma_crt_guarded_row_binding}
      val current_at = instantiate [("c",clock)] (#lookup current)
      val bound = binding OF [@{thm sym} OF [current_at],receipt]
      val result = Goal.prove ctxt ["phase"] [] (Thm.concl_of bound)
        (fn {context,...} => SOLVED' (resolve_tac context [bound]) 1)
      val physical_q = HOLogic.mk_prod (kind,HOLogic.mk_prod (nat digit,phase))
      val projection_rule = instantiate [("q",physical_q)] @{thm comma_crt_complete_source_output_projection}
      val (projection_head,projection_args) = Term.strip_comb
        (HOLogic.dest_Trueprop (Thm.concl_of projection_rule))
      val _ = (case (projection_head,projection_args) of
          (Const (name,_),[_,_,physical_output,_]) =>
            if name = @{const_name comma_crt_projected_head_readout} andalso
                physical_output aconv output then ()
            else error "Full-head receipt uses a different source output reader"
        | _ => error "Full-head source output projection has a malformed conclusion")
      val projection = Goal.prove ctxt ["phase"] (Thm.prems_of projection_rule)
        (Thm.concl_of projection_rule)
        (fn {context,prems,...} => resolve_tac context [projection_rule OF prems] 1)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "whole-head class binding"
        [result,projection]
      val (_,projected) = Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_source_output_projection"),[]),
        [projection]) lthy
    in #2 (Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_full_head_binding"),[]),[result]) projected) end

  fun issue_scope side digit tag scope lthy =
    let
      val kind = (case side of Source.North => @{term Comma_N} | Source.Zero => @{term Comma_Z})
      fun matching_dispatch fact =
        let
          val (lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
        in (case Term.strip_comb lhs of
            (Const (name,_),[_,actual_kind,actual_digit,_]) =>
              name = @{const_name comma_crt_registered_head_reader} andalso
                actual_kind aconv kind andalso actual_digit aconv nat digit
          | _ => false) end
      val dispatch = (case filter matching_dispatch @{thms comma_crt_source_output_dispatch} of
          [fact] => fact | _ => error "Head output dispatch is missing or ambiguous")
      val {proof,negatives,rows,receiving,output,selector,current} =
        Comma_CRT_Guarded_Head_Issuer.compile_scope side digit tag scope dispatch lthy
      val (_,audited) = Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_changed_receipts_refused"),[]),
        negatives) lthy
    in
      if scope <> [15,7,127,2047] then
        #2 (Local_Theory.note ((Binding.name ("comma_crt_" ^ tag ^ "_guarded_receipt"),[]),[proof]) audited)
      else publish_full side digit tag rows receiving output selector current proof audited
    end

  fun issue_head side digit tag lthy = issue_scope side digit tag [15,7,127,2047] lthy
  fun issue lthy = issue_head Source.North 7 "n7" lthy
end
