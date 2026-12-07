theory Comma_CRT_Future_Head_Upper_Zero
  imports Comma_CRT_Future_Head_North_Nine.Comma_CRT_Future_Head_North_Nine
begin

text \<open>Both upper zero heads use the same receiving summary. Their
physical controls and their output readers are checked independently.\<close>

local_setup \<open>fn lthy =>
  let
    val demands = [(Comma_CRT_Source_Partition.Zero,8),(Comma_CRT_Source_Partition.Zero,9)]
    val (pairs,registered) = Comma_CRT_Future_Head_Outcomes.issue demands lthy
    val checked = maps (fn (view,outcome) => [view,outcome]) pairs
    val ctxt = Local_Theory.target_of registered
    val thy = Proof_Context.theory_of ctxt
    val phase = Free ("crt_phase",@{typ nat})
    val remainder = HOLogic.mk_binop @{const_name modulo}
      (phase,Comma_CRT_Proposals.nat 924)
    val clock = @{term comma_summary_clock_of} $ remainder
    val physical = (case Comma_CRT_Physical_Head_Readout.issue ctxt
      [(Comma_CRT_Source_Partition.Zero,8)] of
        [fact] => Comma_CRT_Source_Read.at_phase ctxt phase fact
      | _ => error "Zero-eight source did not issue one exact physical readout")
    val output = #proof (Comma_CRT_Future_Head_Outcomes.require thy Comma_CRT_Source_Partition.Zero 8)
    val admitted = Drule.infer_instantiate ctxt
      [(( "p",0),Thm.cterm_of ctxt remainder)] @{thm comma_summary_clock_of_admitted}
    val in_full = @{thm comma_crt_full_box_admitted[THEN iffD2]} OF [admitted]
    val readout = Drule.infer_instantiate ctxt
      [(( "crt_clock",0),Thm.cterm_of ctxt clock)] output OF [in_full]
    val (left,readout_body) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of readout))
    val (physical_reader,source) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of physical))
    val _ = if Term.exists_subterm (fn term => term aconv physical_reader) readout_body then ()
      else error "Z8 outcome has a foreign physical control reader"
    val action = (case Term.strip_comb source of
        (Const (name,_),[value]) =>
          if name = @{const_name Some} then value else error "Z8 physical source is not present"
      | _ => error "Z8 physical source is not a single action")
    fun source_action digit =
      let
        val boundary = HOLogic.mk_prod (@{term Comma_Z},
          HOLogic.mk_prod (Comma_CRT_Proposals.nat digit,phase))
      in @{term comma_crt_chart_projection} $ phase $
        (@{term comma_summary_chart_control} $ phase $ (@{term comma_finite_initial} $ boundary)) end
    val _ = if action aconv source_action 8 andalso not (action aconv source_action 9) then ()
      else error "Z8 output used a different physical source"
    val publication = (case Comma_CRT_Arena_Registry.get thy of SOME value => value
      | NONE => error "Missing checked Z8 summary arena")
    val {summary,...} = Comma_CRT_Summary_Region_Consumer.functions
      (#control publication) (#summary publication) (#roots publication)
    val result = HOLogic.mk_Trueprop (HOLogic.mk_eq
      (left,@{term comma_crt_boundary_summary} $ summary $ clock $ action))
    val source_output = Goal.prove ctxt ["crt_phase"] [] result (fn {context,...} =>
      SOLVED' (simp_tac (put_simpset HOL_basic_ss context |>
        Simplifier.add_simps [readout,physical] |>
        Simplifier.add_simps @{thms option.case})) 1)
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Z8 source-bound exact output" [source_output]
    val (_,with_outcomes) = Local_Theory.note
      ((Binding.name "comma_crt_future_upper_zero_outcomes",[]),checked) registered
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_z8_source_outcome",[]),[source_output]) with_outcomes) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_future_upper_zero_outcomes comma_crt_z8_source_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "upper zero physical outcomes" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Upper zero physical outcomes depend on an oracle or skipped proof";
\<close>

end
