structure Comma_M204_Selected_Outcomes =
struct
  fun make ctxt {masks, control, lookup_mask, lookup_control, lookup_children} =
    let
      val nat = HOLogic.mk_number @{typ nat}
      val phase_bound = IntInf.pow (2,924)
      val cell_type = @{typ "nat \<times> comma_guarded_decade"}
      val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val conjunction = Term.head_of @{term "a AND b :: nat"}
      val node_mask = @{term comma_m204_sparse_mask}
      val union = @{term comma_m204_union_guards}
      val pair_ok = @{term comma_m204_sparse_pair_ok} $ masks $ control
      val member = @{term "\<lambda>(rows :: (nat \<times> comma_guarded_decade) list) cell. cell \<in> set rows"}
      val children = @{term comma_m204_graph_children}
      val stop = @{term Comma_Guarded_Stop}
      val fork = @{term Comma_Terminal_Fork}
      val landmine = @{term Comma_Terminal_Landmine}
      val rotate = @{term comma_rotate_phase}
      val cterm = Thm.cterm_of ctxt
      fun rhs fact = Thm.term_of (Thm.rhs_of fact)
      fun number t =
        let val (typ,x) = HOLogic.dest_number t
        in if typ = @{typ nat} andalso 0 <= x then x
          else error "Outcome guard requires a natural numeral" end
      fun guard_value t =
        let val x = number t
        in if x < phase_bound then x else error "Outcome guard exceeds its phase period" end
      fun equality expected fact = Comma_Selected_List_Conversion.validate_equation
        (Envir.beta_norm expected) fact
      fun simplify rules target = Simplifier.rewrite (ctxt |> Simplifier.add_simps rules) (cterm target)
      fun prove label rules target = Comma_CRT_MDD_Proof_Utils.prove_exact ctxt label
        (HOLogic.mk_Trueprop (Envir.beta_norm target))
        (fn context => simp_tac (context |> Simplifier.add_simps rules) 1)
      fun preserved shared elapsed kind digit cid =
        let
          val request = node_mask $ (masks $ kind $ digit) $ cid
          val mask = equality request (lookup_mask kind digit cid)
          val target = rhs mask
          val _ = guard_value target
          val rotation = equality (rotate $ nat elapsed $ target)
            (#theorem (#mask_rotate guards elapsed target))
          val rotated = rhs rotation
          val joint = #theorem (#mask_and guards shared rotated)
          val _ = if rhs joint aconv shared then ()
            else error "Ordered source class does not cover the selected outcome"
        in [mask, rotation, joint] end
      fun check_pair cid source cell =
        let
          val (guard,action) = HOLogic.dest_prod cell
          val intersection = #theorem (#mask_and guards source guard)
          val shared = rhs intersection
          fun stop_rules n terminal =
            let
              val elapsed = number n
              val _ = if elapsed < 33 then () else error "Outcome exceeds the B32 stop span"
              val control_eq = equality (control $ cid) (lookup_control cid)
              val _ = if rhs control_eq aconv terminal then ()
                else error "Source class control differs from the selected terminal"
              val children_eq = equality (children $ cid) (lookup_children cid)
              val pair = HOLogic.dest_list (rhs children_eq)
              val ordered =
                (case (strip_comb terminal,pair) of
                  ((head,[]),[]) => if head = landmine then [] else error "Unknown terminal"
                | ((head,[digit]),[north,zero]) =>
                    if head = fork andalso 2 <= number digit andalso number digit <= 9
                    then preserved shared elapsed @{term Comma_N} digit north @
                      preserved shared elapsed @{term Comma_Z} digit zero
                    else error "Unknown or out-of-range Fork digit"
                | _ => error "Source class has incompatible physical slots")
            in control_eq :: children_eq :: ordered end
          val rules =
            if number shared = 0 then []
            else
              (case strip_comb action of
                (head,[n,terminal]) => if head = stop then stop_rules n terminal
                  else error "Active source cell has a non-Stop action"
              | _ => error "Active source cell has a non-Stop action")
        in prove "M204 selected outcome"
          (@{thms comma_m204_sparse_pair_ok_def Let_def} @ (intersection :: rules))
          (pair_ok $ cid $ source $ cell) end
      fun issue cid source rows =
        let
          val _ = if number cid < 4716 then () else error "Class is outside the physical graph"
          val phase_mask = guard_value source
          val member_pred = Envir.beta_norm (member $ rows)
          val selected = HOLogic.dest_list rows |> filter (fn cell =>
            IntInf.andb (phase_mask,guard_value (fst (HOLogic.dest_prod cell))) <> 0)
          val selection = HOLogic.mk_list cell_type selected
          val coverage_context = #packed_context guards |> Simplifier.add_simps
            @{thms comma_m204_union_guards.simps fst_conv}
          val coverage = Simplifier.rewrite coverage_context (cterm (conjunction $ source $ (union $ selection)))
          val _ = if rhs coverage aconv source then () else error "Selected source outcomes do not cover the class"
          val members = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "Selected outcome membership"
            member_pred selected
            (map (fn cell => prove "Selected source outcome in literal row" [] (member_pred $ cell)) selected)
          val pair_pred = pair_ok $ cid $ source
          val pairs = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "Selected ordered source outcomes"
            pair_pred selected (map (check_pair cid source) selected)
          val parameters = [("masks",masks),("control",control),("rows",rows),
            ("cid",cid),("source",source),("selected",selection)]
          val intro = Drule.infer_instantiate ctxt
            (map (fn (name,value) => ((name,0),cterm value)) parameters)
            @{thm comma_m204_selected_outcomes_okI}
          val fact = intro OF [members, coverage RS @{thm meta_eq_to_obj_eq}, pairs]
          val target = @{term comma_m204_selected_outcomes_ok} $ masks $ control $ rows $ cid $ source $ selection
        in Comma_CRT_MDD_Proof_Utils.exact_prop ctxt "M204 covered source class"
          (HOLogic.mk_Trueprop target) fact end
      fun family rows entries =
        let
          val class_ok = @{term "\<lambda>masks control rows (cid,guard). \<exists>selected.
            comma_m204_selected_outcomes_ok masks control rows cid guard selected"} $
            masks $ control $ rows |> Envir.beta_norm
          fun check entry =
            let
              val (cid,source) = HOLogic.dest_prod entry
              val checked = issue cid source rows
              val (_,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of checked))
              val selected = List.last args
              val intro = Drule.infer_instantiate ctxt [(("x",0),cterm selected)] @{thm exI}
              val goal = HOLogic.mk_Trueprop (Envir.beta_norm (class_ok $ entry))
            in Comma_CRT_MDD_Proof_Utils.prove_exact ctxt "Selected class outcome witness" goal
              (fn context =>
                simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simp @{thm case_prod_conv}) 1
                THEN resolve_tac context [intro] 1
                THEN resolve_tac context [checked] 1)
            end
          val classes = HOLogic.dest_list entries
        in Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "Selected outcomes for source family"
          class_ok classes (map check classes) end
    in {issue=issue, family=family, report= #report guards} end
end
