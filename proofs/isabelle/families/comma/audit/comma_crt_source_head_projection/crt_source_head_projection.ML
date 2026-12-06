(* Bind the checked physical heads directly to the summary action. The
   candidate outcome and class tables never define this source readout. *)
structure Comma_CRT_Source_Head_Projection =
struct
  open Comma_CRT_Proposals
  structure Head = Comma_CRT_Boundary_Head_Adapter
  structure Source = Comma_CRT_Source_Partition

  fun kind_term Source.North = @{term Comma_N} | kind_term Source.Zero = @{term Comma_Z}

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val {graph,heads} = Comma_CRT_Future_Head_Registry.require (Proof_Context.theory_of ctxt)
      fun port ({side,digit,...}: Head.head) = (side,digit)
      val ports = map port heads
      val physical = Comma_CRT_Physical_Head_Readout.issue ctxt ports
      fun row (({control,side,digit}: Head.head),fact) =
        let
          val key = HOLogic.mk_prod (kind_term side,nat digit)
          val read = Thm.term_of (#read (get graph control))
        in (key,read,fact) end
      val known = map row (heads ~~ physical)
      val row_type = (case @{typ comma_crt_head_controls} of
        Type (@{type_name list},[element]) => element
      | _ => error "Physical head control rows must be a list")
      val rows = HOLogic.mk_list row_type
        (map (fn (key,read,_) => HOLogic.mk_prod (key,read)) known)
      val ((local_rows,(_,local_definition)),updated) = Local_Theory.define
        ((Binding.name "comma_crt_checked_head_controls",NoSyn),
         ((Binding.empty,[]),rows)) lthy
      val target = Local_Theory.target_morphism updated
      val table = Morphism.term target local_rows
      val definition = Morphism.thm target local_definition
      val context = Local_Theory.target_of updated
      val summary = Free ("summary",@{typ "comma_summary_clock \<Rightarrow> nat \<Rightarrow>
        nat \<times> comma_decade_terminal"})
      val phase = Free ("p",@{typ nat})
      val projection = @{term comma_crt_projected_head_readout} $ summary $
        (@{term comma_crt_source_control_reader} $ table) $
        (@{term comma_crt_source_output_reader} $ summary $ table)
      fun instantiate entries = Drule.infer_instantiate context
        (map (fn (id,t) => ((id,0),Thm.cterm_of context t)) entries)
      fun head (key,read,fact) =
        let
          val (kind,digit) = HOLogic.dest_prod key
          val rule = instantiate [("rows",table),("kind",kind),("digit",digit),
            ("read",read),("summary",summary),("p",phase)] @{thm comma_crt_source_head_registered_projection}
          val binding = Goal.prove context [] [] (hd (Thm.prems_of rule))
            (fn {context,...} =>
              SOLVED' (simp_tac (context |> Simplifier.add_simps [definition])) 1)
          val q = HOLogic.mk_prod (kind,HOLogic.mk_prod (digit,phase))
        in Goal.prove context ["summary","p"] [] (HOLogic.mk_Trueprop (projection $ q))
          (fn {context,...} => resolve_tac context [rule OF [binding,fact]] 1)
        end
      val facts = map head known
      val q = Free ("q",@{typ comma_boundary_state})
      val valid = HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q)
      val cover = instantiate [("P",projection)] @{thm comma_crt_registered_source_head_cover}
      val complete = Goal.prove context ["summary","q"] [valid]
        (HOLogic.mk_Trueprop (projection $ q)) (fn {context,prems,...} =>
          let val simp = context |> Simplifier.add_simps facts
          in resolve_tac context [cover OF prems] 1 THEN
            ALLGOALS (SOLVED' (SELECT_GOAL (auto_tac simp)))
          end)
    in #2 (Local_Theory.note ((Binding.name "comma_crt_source_head_projection", []),
      [complete]) updated) end
end
