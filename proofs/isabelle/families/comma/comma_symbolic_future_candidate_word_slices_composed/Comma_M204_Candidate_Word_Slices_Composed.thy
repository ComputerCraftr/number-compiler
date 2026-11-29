theory Comma_M204_Candidate_Word_Slices_Composed
  imports Comma_Symbolic_Future_Candidate_Word_Slice_11.Comma_M204_Candidate_Word_Slice_11
    Comma_Symbolic_Future_Candidate_Rows.Comma_M204_Candidate_Rows
begin

text \<open>Compose already checked block receipts, then derive acyclicity for
the exact candidate dead-word graph. Matching this vertex set to the live list
and authenticating physical source edges remain independent obligations.\<close>

ML \<open>tracing "M204 word elimination: balanced receipt composition start"\<close>
local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val receipts = @{thms comma_m204_candidate_word_slice_00_receipts
      comma_m204_candidate_word_slice_01_receipts
      comma_m204_candidate_word_slice_02_receipts
      comma_m204_candidate_word_slice_03_receipts
      comma_m204_candidate_word_slice_04_receipts
      comma_m204_candidate_word_slice_05_receipts
      comma_m204_candidate_word_slice_06_receipts
      comma_m204_candidate_word_slice_07_receipts
      comma_m204_candidate_word_slice_08_receipts
      comma_m204_candidate_word_slice_09_receipts
      comma_m204_candidate_word_slice_10_receipts
      comma_m204_candidate_word_slice_11_receipts}
    val _ = if length receipts = 551 then () else error "Unexpected candidate word receipt count"
    val vertices = @{term "comma_future_word_vertices comma_m204_dead_words"}
    val rule = Drule.infer_instantiate ctxt
      [(("vertices",0), Thm.cterm_of ctxt vertices)] @{thm comma_future_word_prefix_sound}
    val prefixes = map (fn receipt => rule OF [receipt]) receipts
    fun compose (left,right) = @{thm comma_future_elimination_prefix_compose} OF [left,right]
    val combined = Balanced_Tree.make compose prefixes
    val _ = Comma_Proof_Profile.report "M204 word elimination: balanced prefixes combined"
    val zero_words = Comma_M204_Word_Blocks.word_terms ctxt (0: IntInf.int)
    val zero_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
      (@{term "comma_future_word_vertices :: nat list \<Rightarrow> nat set"} $ zero_words,
       @{term "{} :: nat set"}))
    val zero = Goal.prove ctxt [] [] zero_goal (fn _ =>
      resolve_tac ctxt [@{thm comma_future_word_vertices_all_zero}] 1 THEN
      Simplifier.asm_full_simp_tac ctxt 1)
    val children = @{term comma_m204_graph_children}
    val edges = @{term "comma_future_list_edges :: (nat \<Rightarrow> nat list) \<Rightarrow> nat set \<Rightarrow> (nat \<times> nat) set"} $
      children $ vertices
    val prefix = @{term "comma_future_elimination_prefix :: (nat \<times> nat) set \<Rightarrow> nat set \<Rightarrow> nat list \<Rightarrow> nat set \<Rightarrow> bool"}
    val goal = HOLogic.mk_Trueprop
      (prefix $ edges $ vertices $ @{term comma_m204_graph_dead_order} $ @{term "{} :: nat set"})
    val normalize = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
      ([zero, @{thm comma_m204_dead_words_def}, @{thm comma_m204_graph_dead_order_def}] @
       @{thms append_Nil append_Cons})
    val complete = Goal.prove ctxt [] [] goal (fn _ =>
      Method.insert_tac ctxt [combined] 1 THEN Simplifier.asm_full_simp_tac normalize 1)
    val _ = if Thm.prop_of complete aconv goal andalso Thm.nprems_of complete = 0 andalso
        null (Thm.hyps_of complete) andalso null (Thm.tpairs_of complete)
      then () else error "Composed candidate elimination has an unexpected proposition"
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_candidate_sliced_complete_elimination_aux", []), [complete]) lthy
  in lthy' end\<close>
ML \<open>tracing "M204 word elimination: balanced receipt composition complete"\<close>


theorem comma_m204_candidate_sliced_complete_elimination:
  "comma_future_elimination_prefix
    (comma_future_list_edges comma_m204_graph_children (comma_future_word_vertices comma_m204_dead_words))
    (comma_future_word_vertices comma_m204_dead_words) comma_m204_graph_dead_order {}"
  by (rule comma_m204_candidate_sliced_complete_elimination_aux)

lemma comma_m204_candidate_sliced_eliminates:
  "comma_future_eliminates
    (comma_future_list_edges comma_m204_graph_children (comma_future_word_vertices comma_m204_dead_words))
    (comma_future_word_vertices comma_m204_dead_words) comma_m204_graph_dead_order"
  using comma_m204_candidate_sliced_complete_elimination
  by (simp only: comma_future_elimination_prefix_empty)

theorem comma_future_m204_live_native:
  "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
  by (rule comma_m204_graph_from_elimination[OF comma_m204_candidate_sliced_eliminates])

ML \<open>
  val checked = @{thms comma_m204_candidate_sliced_complete_elimination
    comma_m204_candidate_sliced_eliminates comma_future_m204_live_native};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 candidate graph liveness" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "M204 candidate graph liveness excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
