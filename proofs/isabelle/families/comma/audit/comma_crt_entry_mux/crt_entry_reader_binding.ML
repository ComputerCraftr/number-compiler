(* Tie each numeric root used by an Entry join to its typed source reader. *)
structure Comma_CRT_Entry_Reader_Binding =
struct
  open Comma_CRT_Proposals
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  val full = Comma_CRT_Full_Selector.full

  fun make ctxt graph number {table,radices,lookup,bound,selected_edge}
      control_labels =
    let
      val clock = Compare.clock
      val coordinate = @{term comma_crt_axis} $ clock
      val raw = @{term "comma_crt_mdd_eval_raw :: nat list \<Rightarrow> nat comma_crt_mdd_node list
        \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat option"}
          $ radices $ table
      val code = @{term "\<lambda>residue::nat. 2 * (residue + 1)"}
      val controlT = label_type Control
      val map_option = @{const_name map_option}
      val control_optionT = Type (@{type_name option},[controlT])
      val code_optionT = @{typ "nat option"}
      val owners = HOLogic.mk_list (HOLogic.mk_prodT (@{typ nat},controlT))
        (map (fn (label,id) => HOLogic.mk_prod (nat id,label)) (Termtab.dest control_labels))
      val decoder_arg = Free ("selector_code",@{typ nat})
      val lookup_code = @{term "map_of :: (nat \<times> comma_summary_control) list \<Rightarrow>
        nat \<Rightarrow> comma_summary_control option"} $ owners $ decoder_arg
      val decode = Term.lambda decoder_arg
        (@{term "case_option (Comma_Summary_Stop Comma_Terminal_Landmine) id"} $ lookup_code)
      val known = Unsynchronized.ref Inttab.empty
      val widen = Cofactor.make_weaken ctxt
      val edges = Cofactor.make_edges ctxt graph
      val membership = lambda clock (HOLogic.mk_mem (clock,@{term comma_crt_box} $ Cofactor.guard full))
      val membership_full = Compare.prove_here ctxt full membership
        (fn {context,prems,...} => resolve_tac context prems 1)
      val number_context = Comma_Entry_Arithmetic.natural_context ctxt |>
        Simplifier.add_simps @{thms option.map option.case map_of.simps fun_upd_apply id_apply}
      fun observe id c =
        let
          val {kind,read,...} = get graph id
          val read_value = Thm.term_of read $ c
          val observation = raw $ (@{term comma_crt_axis} $ c) $ nat (number id)
        in case kind of
          Selector => HOLogic.mk_eq (observation,
            Const (map_option,fastype_of code --> code_optionT --> code_optionT) $ code $ read_value)
        | Control => HOLogic.mk_eq
            (Const (map_option,fastype_of decode --> code_optionT --> control_optionT) $
              decode $ observation, read_value)
        | Summary => error "A summary reader cannot bind the Entry control mux"
        end
      fun at_clock proof = Drule.infer_instantiate ctxt
        [(("crt_clock",0),Thm.cterm_of ctxt clock)] proof
      fun proof id =
        (case Inttab.lookup (!known) id of
          SOME result => result
        | NONE =>
            let
              val current = get graph id
              val property = lambda clock (observe id clock)
              val root = number id
              val checked = (case #shape current of Literal _ =>
                let
                  val args = [(("radices",0),Thm.cterm_of ctxt radices),
                    (("coordinate",0),Thm.cterm_of ctxt coordinate)]
                  val row = lookup root RS @{thm meta_eq_to_obj_eq}
                  val equality = Drule.infer_instantiate ctxt args
                    (@{thm comma_crt_mdd_eval_raw_leaf} OF [bound root,row])
                  val ss = number_context |> Simplifier.add_simps [equality]
                  val goal = HOLogic.mk_Trueprop (observe id clock)
                  val leaf = Goal.prove ctxt ["crt_clock"] [] goal
                    (fn _ => SOLVED' (simp_tac ss) 1)
                in Compare.prove_here ctxt full property (fn {context,...} =>
                    resolve_tac context [at_clock leaf] 1) end
              | Decision (axis,choices) =>
                let
                  fun child (mask,target) =
                    let
                      val lane = Compare.select full axis mask
                      val exact = at_clock (proof target)
                      val inside = at_clock (widen lane full membership membership_full)
                      val original = at_clock (#selected edges lane id target)
                      val compact = selected_edge clock lane axis root (number target)
                      val result = Compare.prove_here ctxt lane property (fn {context,prems,...} =>
                        let val rewrites = [original OF prems,compact OF prems,exact OF [inside OF prems]]
                        in SOLVED' (simp_tac (put_simpset HOL_basic_ss context |>
                            Simplifier.add_simps rewrites)) 1 end)
                    in (mask,result) end
                in Cofactor.join ctxt full axis (map child choices) property end)
              val _ = known := Inttab.update_new (id,checked) (!known)
              val size = Inttab.size (!known)
              val _ = if size mod 32 = 0 then Comma_Proof_Profile.report
                    ("CRT typed mux bindings=" ^ Int.toString size)
                else ()
            in checked end)
      fun respond {mux,selector,origin,receiver,clock_selector,selector_value,box,residue} =
        let
          val origin_read = Thm.term_of (#read (get graph origin)) $ clock
          val receiver_read = Thm.term_of (#read (get graph receiver)) $ clock
          val outer = at_clock (widen box full membership membership_full)
          val reader_selector = at_clock (proof selector)
          val arithmetic = at_clock clock_selector
          val guard_residue = at_clock selector_value
          val origin_exact = at_clock (proof origin)
          val receiver_exact = at_clock (proof receiver)
          val specialization =
            [("coordinate",coordinate),("decode",decode),("parent",origin_read),
             ("output",receiver_read),("key",nat (2*(residue+1))),("child",nat (number receiver))]
          val rule = Drule.infer_instantiate ctxt
            (map (fn (arg,term) => ((arg,0),Thm.cterm_of ctxt term)) specialization)
            @{thm comma_crt_mdd_mux_typed_response} OF [mux]
          val equality = lambda clock (HOLogic.mk_eq (origin_read,receiver_read))
        in Compare.prove_here ctxt box equality (fn {context,prems,...} =>
          let val full_guard = outer OF prems
              val selected = number_context |> Simplifier.add_simps
                [reader_selector OF [full_guard],arithmetic OF [full_guard],guard_residue OF prems]
          in resolve_tac context [rule] 1 THEN
             SOLVED' (simp_tac selected) 1 THEN
             SOLVED' (simp_tac number_context) 1 THEN
             resolve_tac context [origin_exact OF [full_guard]] 1 THEN
             resolve_tac context [receiver_exact OF [full_guard]] 1 end)
        end
    in {prove=proof,respond=respond,stats=fn () => Inttab.size (!known)} end
end
