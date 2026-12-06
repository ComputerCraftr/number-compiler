(* Fold the already checked head equalities into one typed output reader. *)
structure Comma_CRT_Complete_Source_Outputs =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Head_Projection
  structure Head = Comma_CRT_Boundary_Head_Adapter

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val theory = Proof_Context.theory_of ctxt
      val {graph,heads} = Comma_CRT_Future_Head_Registry.require theory
      val {control,summary,roots,...} = (case Comma_CRT_Arena_Registry.get theory of
          SOME arena => arena | NONE => error "Complete output scope needs the checked summary arena")
      val {summary=underlying,...} =
        Comma_CRT_Summary_Region_Consumer.functions control summary roots
      val receipts = [
        nth @{thms comma_crt_future_north_two_outcomes} 1,
        @{thm Comma_CRT_Future_Head_Outcomes.comma_crt_future_head_outcome_named},
        nth @{thms comma_crt_future_four_outcomes} 1,
        nth @{thms comma_crt_future_five_outcomes} 1,
        nth @{thms comma_crt_future_north_six_eight_outcomes} 1,
        nth @{thms comma_crt_future_seven_outcomes} 1,
        nth @{thms comma_crt_future_north_six_eight_outcomes} 3,
        nth @{thms comma_crt_future_north_nine_outcome} 1,
        nth @{thms comma_crt_future_zero_two_three_outcomes} 1,
        nth @{thms comma_crt_future_zero_two_three_outcomes} 3,
        nth @{thms comma_crt_future_four_outcomes} 3,
        nth @{thms comma_crt_future_five_outcomes} 3,
        nth @{thms comma_crt_future_zero_six_outcomes} 1,
        nth @{thms comma_crt_future_seven_outcomes} 3,
        nth @{thms comma_crt_future_upper_zero_outcomes} 1,
        nth @{thms comma_crt_future_upper_zero_outcomes} 3]
      val head_controls = @{term comma_crt_checked_head_controls}
      val old = @{term comma_crt_source_output_reader} $ underlying $ head_controls
      val read_control = @{term comma_crt_source_control_reader} $ head_controls
      val _ = if length heads = length receipts then ()
        else error "Incomplete checked physical output inventory"
      val physical = Comma_CRT_Physical_Head_Readout.issue ctxt
        (map (fn ({side,digit,...}: Head.head) => (side,digit)) heads)
      fun target ((({side,digit,control}: Head.head),fact),source_fact) =
        let
          val kind = Source.kind_term side
          val original = Thm.term_of (#read (get graph control))
          val (left,right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
          val (output,clock) = Term.dest_comb left
          val source = @{term "\<lambda>read summary c. case read c of None \<Rightarrow> None
            | Some action \<Rightarrow> comma_crt_boundary_summary summary c action"} $
            original $ underlying $ clock |> Envir.beta_norm
          val _ = if right aconv source then ()
            else error "Boundary output certificate has a foreign physical reader or summary"
          val row = HOLogic.mk_prod (HOLogic.mk_prod (kind,nat digit),output)
        in (kind,nat digit,fact,source_fact,row) end
      val targets = map target ((heads ~~ receipts) ~~ physical)
      val row_type = (case @{typ comma_crt_head_outputs} of
          Type (@{type_name list},[element]) => element
        | _ => error "Physical output rows must be a list")
      val rows = HOLogic.mk_list row_type (map #5 targets)
      val ((local_rows,(_,local_def)),defined) = Local_Theory.define
        ((Binding.name "comma_crt_checked_head_output_rows",NoSyn),
         ((Binding.empty,[]),rows)) lthy
      val transform = Local_Theory.target_morphism defined
      val registered = @{term comma_crt_registered_output} $ Morphism.term transform local_rows
      val definition = Morphism.thm transform local_def
      val context = Local_Theory.target_of defined
      fun instantiate ctx pairs thm = Drule.infer_instantiate ctx
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctx value)) pairs) thm
      fun one (kind,digit,fact,physical,_) =
        let
          val name = Syntax.string_of_term context kind ^ " " ^ Syntax.string_of_term context digit
          val _ = Comma_Proof_Profile.report ("CRT physical head receipt " ^ name)
          val p = Free ("phase",@{typ nat})
          val clock = @{term comma_summary_clock_of} $ p
          val at_clock = instantiate context [("crt_clock",clock)] fact
          val admitted = instantiate context [("p",p)] @{thm comma_summary_clock_of_admitted}
          val guard = @{thm comma_crt_full_box_admitted[THEN iffD2]} OF [admitted]
          val exact = at_clock OF [guard]
          val (read_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of exact))
          val (read,_) = Term.dest_comb read_lhs
          val lookup = instantiate context [("rows",Morphism.term transform local_rows),
            ("kind",kind),("digit",digit),("c",clock),("read",read)]
            @{thm comma_crt_registered_output_on_row}
          val table = context |> Simplifier.add_simps (definition :: @{thms map_of_Cons_code})
          val member = Goal.prove context [] [] (hd (Thm.prems_of lookup))
            (fn _ => SOLVED' (simp_tac table) 1)
          val binding = @{thm trans} OF [lookup OF [member],exact]
          val q = HOLogic.mk_prod (kind,HOLogic.mk_prod (digit,p))
          val validity = HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q)
          val at_source = instantiate context [("crt_phase",p)] physical
          val rule = instantiate context [("summary",underlying),("control",read_control),
            ("old",old),("new",registered),("kind",kind),("digit",digit),("p",p)]
            @{thm comma_crt_transport_verified_output}
          val proof = Goal.prove context ["phase"] [validity] (Thm.concl_of rule)
            (fn {context,prems} =>
              let val source = instantiate context [("summary",underlying),("q",q)]
                    @{thm comma_crt_source_head_projection} OF prems
              in resolve_tac context [rule OF [source,at_source,binding]] 1 end)
        in proof end
      val selected = map one targets
      val projection = @{term comma_crt_projected_head_readout} $ underlying $
        read_control $ registered
      val q = Free ("q",@{typ comma_boundary_state})
      val valid = HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q)
      val cover = instantiate context [("q",q),("P",projection)]
        @{thm comma_crt_valid_head_cover}
      val complete = Goal.prove context ["q"] [valid]
        (HOLogic.mk_Trueprop (projection $ q))
        (fn {context,prems} =>
          let val scalar = context |> Simplifier.add_simps
            (selected @ @{thms comma_boundary_valid_def})
          in resolve_tac context [cover OF prems] 1 THEN
            ALLGOALS (SOLVED' (SELECT_GOAL (auto_tac scalar))) end)
    in #2 (Local_Theory.note ((Binding.name "comma_crt_complete_source_output_projection",[]),
      [complete]) defined) end
end
