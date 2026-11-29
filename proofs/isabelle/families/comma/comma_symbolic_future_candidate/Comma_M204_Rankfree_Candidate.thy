theory Comma_M204_Rankfree_Candidate
  imports Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Elimination
    Comma_Entry_Arithmetic.Comma_Entry_Arithmetic Comma_CRT_MDD.Comma_CRT_MDD
begin

text \<open>These concrete rows and the proposed live/dead partition are
untrusted inputs. This theory defines them; it does not assert source
correspondence or liveness.\<close>

ML_file "m204_rankfree_graph_proposal.ML"
ML_file "../comma_crt_mdd/crt_mdd_proof_utils.ML"
ML_file "../comma_crt_mdd/crt_balanced_table.ML"

local_setup \<open>fn lthy =>
  let
    val nat = HOLogic.mk_number @{typ nat}
    val nat_listT = HOLogic.listT @{typ nat}
    fun nat_list xs = HOLogic.mk_list @{typ nat} (map nat xs)
    val rows = Comma_M204_Rankfree_Graph_Proposal.children
    val order = Comma_M204_Rankfree_Graph_Proposal.dead_elimination
    val live = Comma_M204_Rankfree_Graph_Proposal.live
    val _ = if length rows = 4716 andalso length order = 4402 andalso length live = 314
      then () else error "Unexpected rank-free graph proposal extent"
    fun define name rhs lthy0 = #2 (Local_Theory.define
      ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), []), rhs)) lthy0)
    val (table, lthy1) = Comma_CRT_Balanced_Table.make
      "comma_m204_graph_rows" nat_listT (map nat_list rows) lthy
    val (_, lthy2) = Local_Theory.note
      ((Binding.name "comma_m204_graph_rows_size", []), [#size table]) lthy1
    val (_, lthy3) = Local_Theory.note
      ((Binding.name "comma_m204_graph_rows_six", []),
       [#lookup table 6 RS @{thm meta_eq_to_obj_eq}]) lthy2
    val (_, lthy3a) = Local_Theory.note
      ((Binding.name "comma_m204_graph_rows_one", []),
       [#lookup table 1 RS @{thm meta_eq_to_obj_eq}]) lthy3
    val lthy4 = define "comma_m204_graph_dead_order" (nat_list order) lthy3a
    val lthy5 = define "comma_m204_graph_live" (nat_list live) lthy4
    val bits = Syntax.read_term (Local_Theory.target_of lthy5)
      (Comma_M204_Rankfree_Graph_Proposal.dead_bits_decimal ^ " :: nat")
    val lthy6 = define "comma_m204_graph_dead_bits" bits lthy5
  in lthy6 end\<close>

declare comma_m204_graph_rows_def [code]
  comma_m204_graph_rows_chunks_def [code]
  comma_m204_graph_dead_order_def [code]
  comma_m204_graph_live_def [code]
  comma_m204_graph_dead_bits_def [code]

definition comma_m204_graph_children :: "nat \<Rightarrow> nat list" where
  "comma_m204_graph_children q =
    (if q < length comma_m204_graph_rows then comma_m204_graph_rows ! q else [])"

lemma comma_m204_graph_row_six:
  "comma_m204_graph_children 6 = [1653,1]"
  using comma_m204_graph_rows_size comma_m204_graph_rows_six
  by (simp add: comma_m204_graph_children_def)

lemma comma_m204_graph_row_one:
  "comma_m204_graph_children 1 = []"
  using comma_m204_graph_rows_size comma_m204_graph_rows_one
  by (simp add: comma_m204_graph_children_def)

ML \<open>
  val checked = @{thms comma_m204_graph_row_six comma_m204_graph_row_one};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Candidate row used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Candidate row contains skipped proofs" else ();
\<close>

end
