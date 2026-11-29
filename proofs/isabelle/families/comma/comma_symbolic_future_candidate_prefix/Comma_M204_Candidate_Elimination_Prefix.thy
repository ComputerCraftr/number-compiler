theory Comma_M204_Candidate_Elimination_Prefix
  imports Comma_Symbolic_Future_Candidate.Comma_M204_Rankfree_Candidate
begin

text \<open>Check only the first deletion clause of the untrusted graph
proposal. The remainder of the deletion order, liveness, and physical source
correspondence are separate obligations.\<close>

lemma comma_m204_graph_dead_first:
  "hd comma_m204_graph_dead_order = 1"
  by (subst comma_m204_graph_dead_order_def) (rule list.sel(1))

ML \<open>tracing "M204 candidate first dead-bit check start"\<close>
lemma comma_m204_graph_dead_bit_one:
  "bit comma_m204_graph_dead_bits 1"
  by (simp only: comma_m204_graph_dead_bits_def One_nat_def bit_numeral_Bit1_Suc_iff bit_numeral_Bit1_0)
ML \<open>tracing "M204 candidate first dead-bit check complete"\<close>

theorem comma_m204_graph_first_elimination_clause:
  "bit comma_m204_graph_dead_bits (hd comma_m204_graph_dead_order) \<and>
    list_all (\<lambda>r. \<not> bit comma_m204_graph_dead_bits r)
      (comma_m204_graph_children (hd comma_m204_graph_dead_order))"
  using comma_m204_graph_dead_first comma_m204_graph_dead_bit_one comma_m204_graph_row_one by simp

lemma comma_m204_graph_first_elimination_remaining:
  "comma_future_mask_vertices (unset_bit 1 comma_m204_graph_dead_bits) =
    comma_future_mask_vertices comma_m204_graph_dead_bits - {1}"
  by (auto simp: comma_future_mask_vertices_def bit_unset_bit_iff)

ML \<open>
  val checked = @{thms comma_m204_graph_dead_first comma_m204_graph_dead_bit_one
    comma_m204_graph_first_elimination_clause comma_m204_graph_first_elimination_remaining};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Graph prefix used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Graph prefix contains skipped proofs" else ();
\<close>

end
