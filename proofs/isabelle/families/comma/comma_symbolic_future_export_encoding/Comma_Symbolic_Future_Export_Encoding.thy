theory Comma_Symbolic_Future_Export_Encoding
  imports Comma_Symbolic_Future_Class_Table.Comma_M204_Candidate_Table
begin

ML_file "rankfree_graph_encoding.ML"

ML \<open>
  val nodes = @{term "[Comma_CRT_MDD_Leaf 0,Comma_CRT_MDD_Leaf 1] :: nat comma_crt_mdd_node list"};
  val controls = @{term "[Comma_Terminal_Landmine,Comma_Terminal_Fork 2]"};
  val children = @{term "[[],[0,1]] :: nat list list"};
  val roots = @{term "[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :: nat list"};
  val live = @{term "[1] :: nat list"};
  fun fixture controls = Comma_Rankfree_Graph_Encoding.render
    {nodes=HOLogic.dest_list nodes, roots=HOLogic.dest_list roots,
      controls=HOLogic.dest_list controls, children=HOLogic.dest_list children, live=HOLogic.dest_list live};
  val expected = "{\"authority\":\"untrusted-source-derived-candidate\"," ^
    "\"controls\":[[\"landmine\",null],[\"fork\",2]]," ^
    "\"format\":\"comma-semantic-future-graph-v4\",\"live_classes\":[false,true]," ^
    "\"ordered_children\":[[null,null],[0,1]],\"source_nodes\":[[0],[1]]," ^
    "\"source_radices\":[3,4,7,11],\"source_roots\":[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]," ^
    "\"state_universe\":\"kind=N,Z; a=2..9; residue=0..923; nested-order\"}\n";
  val _ = if fixture controls = expected then () else error "Rank-free graph bytes changed";
  val _ = (case Exn.capture fixture @{term "[Comma_Terminal_Fork 2,Comma_Terminal_Landmine]"} of
      Exn.Exn (ERROR "Future graph control disagrees with its ordered row") => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "Rank-free graph encoded mismatched controls");
\<close>

text \<open>Audit the checked kernel inputs to this issuer or encoding; this does not certify its generated data.\<close>
ML \<open>
  val checked = @{thms comma_m204_candidate_paths_if_wellformed};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Kernel inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Kernel inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
