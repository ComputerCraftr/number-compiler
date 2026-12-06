theory Comma_CRT_Semantic_Summary
  imports Comma_CRT_Summary_Interface.Comma_CRT_Summary_Interface
    Comma_Semantic_Boundary.Comma_Semantic_Boundary
begin

text \<open>A single admitted graph supplies both the crossing height and the
ordered terminal to the semantic boundary consumer.  The hypotheses require
source control and recurrence over the same graph; they are not certificates
that a particular graph has been issued.\<close>

theorem comma_crt_graph_semantic_summary_checked:
  assumes control:
      "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and recurrence:
      "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        comma_summary_graph_step control summary c x"
  shows "comma_semantic_summary_checked (comma_graph_summary_height summary)
    (comma_graph_summary_terminal summary)"
  unfolding comma_semantic_summary_checked_def
  using comma_summary_graph_recurrence[OF control recurrence] by blast

theorem comma_crt_graph_exact_summary:
  assumes control:
      "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and recurrence:
      "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        comma_summary_graph_step control summary c x"
    and admitted: "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (comma_graph_summary_height summary s)
    (comma_graph_summary_terminal summary s)"
  by (rule comma_summary_graph_exact[OF control recurrence admitted])

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT semantic summary fuel and legacy dependencies"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_crt_graph_semantic_summary_checked comma_crt_graph_exact_summary};
\<close>

end
