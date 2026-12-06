(* Issue only the source charts demanded by the admitted zero child. *)
fun comma_issue_zero_child lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val prepared = Comma_CRT_Entry_Guard.prepare ctxt
    val issue = Comma_CRT_Source_Read.issue ctxt prepared
    fun exact phase start masks =
      let
        val {action,chart_actions} = issue masks start
        val instance = Drule.infer_instantiate ctxt
          [(("crt_phase",0), Thm.cterm_of ctxt (nat phase))] action
        val admitted = Goal.prove ctxt [] [] (hd (Thm.prems_of instance))
          (fn {context,...} => simp_tac (context |> Simplifier.add_simps
            @{thms comma_summary_clock_of_def comma_crt_box_def comma_crt_axis_def
              comma_crt_all_four nth_Cons'}) 1)
      in (instance OF [admitted],chart_actions) end
    fun control phase offset masks expected =
      let
        val (action,count) = exact phase
          (Comma_CRT_Source_Charts.Entry (1,0,offset)) masks
        val readout = @{thm comma_crt_chart_readout} OF [action]
        val state = @{term Comma_Decade} $ nat phase $ nat offset
        val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
          (@{term comma_decade_control} $ state,expected))
        val checked = Goal.prove ctxt [] [] goal (fn {context,...} =>
          resolve_tac context [@{thm trans} OF [readout]] 1 THEN
          simp_tac (context |> Simplifier.add_simps
            @{thms comma_decade_root_admitted_def}) 1)
      in (checked,count) end
    val (initial,initial_count) = exact 12
      (Comma_CRT_Source_Charts.Entry (4,0,0)) [1,1,32,2]
    val (cross,cross_count) = control 13 30 [2,2,64,4]
      (@{term Comma_Decade_Continue} $ (@{term Comma_Decade} $ nat 14 $ nat 24))
    val (stop,stop_count) = control 14 24 [4,4,1,8]
      (@{term Comma_Decade_Landmine} $ nat 0)
    val summary = @{thm comma_decade_exact_summary.crossing} OF
      [cross, @{thm comma_decade_exact_summary.landmine} OF [stop]]
    val expected = @{prop "comma_summary_chart_control 12 (Comma_Entry 4 0 0) =
      Comma_Round_Cross (Comma_Entry 1 1 30)"}
    val first = Goal.prove ctxt [] [] expected (fn {context,...} =>
      simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps [initial]) 1)
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued zero child crossing and exact summary" [first,cross,stop,summary]
    val _ = writeln ("Zero child issued " ^
      Int.toString (initial_count+cross_count+stop_count) ^ " source chart actions")
  in #2 (Local_Theory.note
    ((Binding.name "comma_zero_child_source_actions", []), [first,summary]) lthy) end
