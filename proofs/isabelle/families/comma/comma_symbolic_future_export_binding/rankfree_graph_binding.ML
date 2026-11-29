structure Comma_Rankfree_Graph_Binding =
struct
  structure Encoding = Comma_Rankfree_Graph_Encoding

  (* This binds the graph bytes only. Release publication also requires the
     checked physical writer and a theorem for the unique global root. *)
  fun checked_payload ctxt graph =
    Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_Export_Binding"
      "future" NONE NONE "canonical-graph-bytes" (fn _ =>
    let
      val controls = @{term comma_m204_candidate_controls}
      val expected = HOLogic.mk_Trueprop (@{term comma_m204_export_graph_checked} $ controls)
      val authority = Comma_CRT_MDD_Proof_Utils.exact_prop ctxt
        "Rank-free Future graph encoding" expected graph
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "Rank-free Future export" [authority]
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Rank-free Future export"
        (Comma_Proof_Dependency_Audit.native_paths @
          Comma_Proof_Dependency_Audit.symbolic_release_paths) [authority]
      val nodes = Encoding.literal_table ctxt @{term comma_m204_candidate_nodes}
        @{term comma_m204_candidate_nodes_chunks} @{thm comma_m204_candidate_nodes_def}
        @{thm comma_m204_candidate_nodes_chunks_def}
      val children = Encoding.literal_table ctxt @{term comma_m204_graph_rows}
        @{term comma_m204_graph_rows_chunks} @{thm comma_m204_graph_rows_def}
        @{thm comma_m204_graph_rows_chunks_def}
      fun literal column theorem =
        HOLogic.dest_list (Encoding.definition_rhs ctxt column theorem)
      val roots = literal @{term comma_m204_candidate_roots} @{thm comma_m204_candidate_roots_def}
      val live = literal @{term comma_m204_graph_live} @{thm comma_m204_graph_live_def}
      val terminal_controls = Encoding.literal_table ctxt controls
        @{term comma_m204_candidate_controls_chunks} @{thm comma_m204_candidate_controls_def}
        @{thm comma_m204_candidate_controls_chunks_def}
    in Encoding.render
      {nodes=nodes, roots=roots, controls=terminal_controls, children=children, live=live}
    end)
end
