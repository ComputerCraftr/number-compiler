theory Comma_CRT_Indexed_Fork_Regression
  imports Comma_CRT_Indexed_Future_Payloads.Comma_CRT_Indexed_Future_Payloads
begin

text \<open>Changing the label or swapping the two ports of a real fork
cannot satisfy its checked indexed receipt. The controls reuse the
published source table and preserve the same receiving class.\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val api = Comma_CRT_Indexed_Future_Payloads.require (Proof_Context.theory_of ctxt)
    val some = @{term "Some :: nat comma_future_labeled_class_row
      \<Rightarrow> nat comma_future_labeled_class_row option"}
    fun check_fork key expected_terminal expected_slots check_height =
      let
        val fork = #get_row api ctxt key
        val row = #row fork
        val (north,zero) = (case #children row of
            Comma_CRT_Future_Class_Graph_Verifier.Ordered_Children (north,zero) => (north,zero)
          | _ => error "Indexed fixture did not reach a fork")
        val _ = if #key row = key andalso #terminal row = expected_terminal andalso
            (north,zero) = expected_slots andalso north <> zero then ()
          else error "Indexed fork label or ordered ports changed"
        fun with_response height children: Comma_CRT_Future_Class_Graph_Verifier.row =
          {key= #key row, height=height, terminal= #terminal row, live= #live row,
           children=children}
        val indexed = #indexed fork
        val (request,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of indexed))
        val action_at_key = @{term comma_future_indexed_action_row} $
          Comma_CRT_Proposals.nat key
        fun reject label changed =
          let
            val claimed = some $ (action_at_key $
              Comma_CRT_Indexed_Future_Payloads.payload_term changed)
            val proposition = HOLogic.mk_Trueprop (HOLogic.mk_not (HOLogic.mk_eq (request,claimed)))
          in
            Comma_CRT_MDD_Proof_Utils.prove_exact ctxt label proposition
              (fn proof_ctxt => simp_tac (Simplifier.add_simps
                [indexed,@{thm comma_future_indexed_action_row_def}] proof_ctxt) 1)
          end
        val changed_height = if check_height then SOME
          (reject "changed indexed fork height"
            (with_response (#height row + 1) (#children row))) else NONE
        val swapped_ports = reject "swapped indexed fork ports"
          (with_response (#height row)
            (Comma_CRT_Future_Class_Graph_Verifier.Ordered_Children (zero,north)))
      in (changed_height,swapped_ports) end
    (* Both use the same checked indexed owner; key 628 is a distinct fork. *)
    val (changed_height_option,swapped_ports) = check_fork 39 5 (798,4355) true
    val changed_height = the changed_height_option
    val (_,swapped_628) = check_fork 628 8 (6784,2912) false
    val (_,with_height) = Local_Theory.note
      ((Binding.name "comma_crt_indexed_fork_wrong_height_refused",[]),[changed_height]) lthy
    val (_,with_swap) = Local_Theory.note
      ((Binding.name "comma_crt_indexed_fork_swapped_ports_refused",[]),[swapped_ports]) with_height
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_indexed_fork_628_swapped_ports_refused",[]),[swapped_628]) with_swap) end
\<close>

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "same-source indexed fork label and ordered port mutations"
    @{thms comma_crt_indexed_fork_wrong_height_refused comma_crt_indexed_fork_swapped_ports_refused
      comma_crt_indexed_fork_628_swapped_ports_refused};
\<close>

end
