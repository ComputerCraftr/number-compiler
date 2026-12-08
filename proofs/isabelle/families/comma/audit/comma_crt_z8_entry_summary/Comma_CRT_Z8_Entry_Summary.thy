theory Comma_CRT_Z8_Entry_Summary
  imports Comma_CRT_All_Representatives.Comma_CRT_All_Representatives
begin

text \<open>The exact local summary at Entry(1,0,3) is projected from the
source-bound CRT reader. This continuation premise does not depend on the
separate source-prefix writer chain.\<close>

lemma comma_crt_checked_summary_exact:
  fixes height :: "comma_decade_state \<Rightarrow> nat"
    and terminal :: "comma_decade_state \<Rightarrow> comma_decade_terminal"
    and s :: comma_decade_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (height s) (terminal s)"
proof -
  have recurrence: "\<And>s. comma_decade_admitted s \<Longrightarrow>
      comma_decade_summary_step height terminal s"
    using checked by (auto simp: comma_semantic_summary_checked_def)
  show ?thesis by (rule comma_decade_summary_recurrence_sound[OF recurrence valid])
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME value => value | NONE => error "Missing registered CRT arena")
    val {summary,roots,...} = arena
    val root = (case find_first (fn (r: Comma_CRT_Guard_Batch.root) => #offset r = 3) roots of
      SOME r => r | NONE => error "Missing source-bound CRT representative 3")
    val root_id = #summary root
    val all = @{thm comma_crt_all_representatives}
    val (checked_partial,checked_terminal) = dest_comb
      (HOLogic.dest_Trueprop (Thm.concl_of all))
    val (_,checked_height) = dest_comb checked_partial
    val (height_fn,reader) = dest_comb checked_height
    val (terminal_fn,terminal_reader) = dest_comb checked_terminal
    val _ = if height_fn aconv @{term comma_graph_summary_height} andalso
        terminal_fn aconv @{term comma_graph_summary_terminal} andalso
        reader aconv terminal_reader then ()
      else error "CRT all-representatives theorem changed its reader shape"
    fun reachable pending seen =
      (case pending of
        [] => rev (Inttab.keys seen)
      | id::rest => if Inttab.defined seen id then reachable rest seen
        else
          let
            val node: Comma_CRT_Proposals.node = Comma_CRT_Proposals.get summary id
            val children = (case #shape node of
                Comma_CRT_Proposals.Literal _ => []
              | Comma_CRT_Proposals.Decision (_,edges) => map #2 edges)
          in reachable (children @ rest) (Inttab.update (id,()) seen) end)
    val node_ids = reachable [root_id] Inttab.empty
    val _ = writeln ("CRT Entry summary projection: representative=3 root=" ^
      Int.toString root_id ^ " reachable_summary_nodes=" ^ Int.toString (length node_ids))
    val node_rules = map_filter (fn id =>
      let val node: Comma_CRT_Proposals.node = Comma_CRT_Proposals.get summary id
      in Option.map Lazy.force (#definition node) end) node_ids
    val _ = if not (null node_rules) andalso length node_ids <= 20000 then ()
      else error "CRT Entry summary projection exceeded its reachable-node bound"
    val state = @{term "Comma_Decade 5 3"}
    val height_reader = height_fn $ reader
    val terminal_reader = terminal_fn $ reader
    val height = height_reader $ state
    val terminal = terminal_reader $ state
    val readout = node_rules @ @{thms
      comma_graph_summary_height_def comma_graph_summary_terminal_def
      comma_offset_representative_def comma_offset_representatives_def
      comma_offset_orbit_def comma_digit_orbit_sum_def power2_eq_square
      zmod_zminus1_eq_if zmod_zminus2_eq_if comma_summary_clock_of_def
      comma_crt_choose.simps comma_crt_axis_def comma_crt_box_def
      nth_Cons' simp_thms}
    fun read_exact proposition = Goal.prove ctxt [] [] proposition
      (fn {context,...} => SOLVED' (asm_full_simp_tac
        (context |> Simplifier.add_simps readout)) 1)
    fun stage label action =
      (case Exn.capture action () of
        Exn.Res result => result
      | Exn.Exn (ERROR _) => error ("CRT Entry summary failed at " ^ label)
      | Exn.Exn exn => Exn.reraise exn)
    val height_eq = stage "height readout"
      (fn () => read_exact (HOLogic.mk_Trueprop
        (HOLogic.mk_eq (height,HOLogic.mk_number @{typ nat} 5))))
    val terminal_eq = stage "terminal readout"
      (fn () => read_exact (HOLogic.mk_Trueprop
        (HOLogic.mk_eq (terminal,@{term "Comma_Terminal_Fork 2"}))))
    val valid = stage "source admission"
      (fn () => Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (@{term comma_decade_admitted} $ state))
        (fn {context,...} => SOLVED' (simp_tac context) 1))
    val exact_rule = Drule.infer_instantiate ctxt
      [(("height",0),Thm.cterm_of ctxt height_reader),
       (("terminal",0),Thm.cterm_of ctxt terminal_reader),
       (("s",0),Thm.cterm_of ctxt state)] @{thm comma_crt_checked_summary_exact}
    val exact_with_checked = stage "checked-summary rule instantiation"
      (fn () => Thm.implies_elim exact_rule all)
    val exact = stage "source-admitted exact-summary application"
      (fn () => Thm.implies_elim exact_with_checked valid)
    val fixed = stage "readout normalization" (fn () => Simplifier.full_simplify
      (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps [height_eq,terminal_eq]) exact)
    val expected = HOLogic.mk_Trueprop (@{term comma_decade_exact_summary} $ state $
      HOLogic.mk_number @{typ nat} 5 $ @{term "Comma_Terminal_Fork 2"})
    val _ = if Thm.prop_of fixed aconv expected andalso null (Thm.hyps_of fixed) andalso
        Thm.nprems_of fixed = 0 then ()
      else error "CRT Entry(1,0,3) reader did not yield its exact summary"
    val (_,lthy1) = Local_Theory.note
      ((Binding.name "comma_crt_entry_1_0_3_height_readout",[]),[height_eq]) lthy
    val (_,lthy2) = Local_Theory.note
      ((Binding.name "comma_crt_entry_1_0_3_terminal_readout",[]),[terminal_eq]) lthy1
    val (_,lthy3) = Local_Theory.note
      ((Binding.name "comma_crt_entry_1_0_3_exact_summary",[]),[fixed]) lthy2
  in lthy3 end
\<close>

ML \<open>
  val checked = @{thms comma_crt_entry_1_0_3_height_readout
    comma_crt_entry_1_0_3_terminal_readout
    comma_crt_entry_1_0_3_exact_summary};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "source-first CRT Entry(1,0,3) exact summary" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT Entry summary used an oracle or skipped proof";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-first CRT Entry(1,0,3) exact summary"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
