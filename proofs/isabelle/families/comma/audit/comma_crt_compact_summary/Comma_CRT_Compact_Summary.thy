theory Comma_CRT_Compact_Summary
  imports Comma_CRT_All_Representatives.Comma_CRT_All_Representatives
    Comma_CRT_Height_Bounds.Comma_CRT_Height_Bounds
begin

text \<open>The checked summary and its height bound share one named reader.
The definition is folded into the checked statements before any consumer
instantiates a generic theorem with that reader.\<close>

local_setup \<open>fn lthy =>
  let
    val exact = @{thm comma_crt_all_representatives}
    val (partial,terminal) = dest_comb (HOLogic.dest_Trueprop (Thm.concl_of exact))
    val (_,height) = dest_comb partial
    val (height_fn,summary) = dest_comb height
    val (terminal_fn,terminal_summary) = dest_comb terminal
    val _ = if height_fn aconv @{term comma_graph_summary_height} andalso
        terminal_fn aconv @{term comma_graph_summary_terminal} andalso summary aconv terminal_summary
      then () else error "CRT summary conclusions name different readers"
    val ((local_reader,(_,local_definition)),defined) = Local_Theory.define
      ((Binding.name "comma_crt_checked_summary_reader",NoSyn),
       ((Binding.empty,[]),summary)) lthy
    val target = Local_Theory.target_morphism defined
    val reader = Morphism.term target local_reader
    val definition = Morphism.thm target local_definition
    val ctxt = Local_Theory.target_of defined
    val rewrite_reader = Conv.arg_conv (Conv.rewr_conv (Thm.symmetric definition))
    val name_both = Conv.combination_conv (Conv.arg_conv rewrite_reader) rewrite_reader
    val checked = Conv.fconv_rule (Conv.arg_conv name_both) (Thm.transfer' ctxt exact)
    val bounds = Drule.infer_instantiate ctxt
      [(("fallback",0),@{cterm "Comma_Terminal_Fork 4"})] @{thm comma_crt_readout_height}
      |> Conv.fconv_rule Drule.beta_eta_conversion
      |> Local_Defs.fold ctxt [definition]
    val requested_height = height_fn $ reader
    val requested_terminal = terminal_fn $ reader
    val mismatch = "CRT named summary did not retain its exact checked statement"
    fun require_summary height terminal theorem =
      let
        val expected = @{term comma_semantic_summary_checked} $ height $ terminal
      in
        if Thm.prop_of theorem aconv HOLogic.mk_Trueprop expected andalso
            null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 then ()
        else error mismatch
      end
    val state = Free ("s",@{typ comma_decade_state})
    val expected_bound = @{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $
      (height_fn $ reader $ state) $ HOLogic.mk_number @{typ nat} 26
    val bounded = Goal.prove ctxt ["s"] [] (HOLogic.mk_Trueprop expected_bound)
      (fn {context,...} => SOLVED' (resolve_tac context [bounds]) 1)
    val _ = require_summary requested_height requested_terminal checked
    fun refuse label action =
      (case Exn.capture action () of
        Exn.Exn (ERROR message) =>
          if message = mismatch then () else error ("Unexpected summary refusal: " ^ message)
      | Exn.Exn failure => Exn.reraise failure
      | Exn.Res () => error ("CRT named summary accepted " ^ label))
    val _ = refuse "a different height" (fn () =>
      require_summary @{term "\<lambda>_::comma_decade_state. 0::nat"} requested_terminal checked)
    val _ = refuse "a different terminal" (fn () =>
      require_summary requested_height
        @{term "\<lambda>_::comma_decade_state. Comma_Terminal_Landmine"} checked)
    val _ = refuse "an unrelated theorem" (fn () =>
      require_summary requested_height requested_terminal (Thm.reflexive @{cterm "0::nat"}))
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "compact checked CRT summary" [checked,bounded]
    val (_,next) = Local_Theory.note ((Binding.name "comma_crt_named_summary_checked",[]),[checked]) defined
  in #2 (Local_Theory.note ((Binding.name "comma_crt_named_summary_height",[]),[bounded]) next) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_named_summary_checked comma_crt_named_summary_height};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT compact summary depends on an oracle or skipped proof";
\<close>

end
