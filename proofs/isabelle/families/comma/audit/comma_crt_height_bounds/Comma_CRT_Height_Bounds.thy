theory Comma_CRT_Height_Bounds
  imports Comma_CRT_Rep35_Publisher.Comma_CRT_Rep35_Publisher
begin

text \<open>Bound the height of each emitted summary at its canonical reader.
The bound only concerns the value of an emission. The separate complete
summary theorem proves the source, presence, and exact stopping semantics.\<close>

fun comma_crt_bound_height ::
    "nat \<Rightarrow> (nat \<times> comma_decade_terminal) option \<Rightarrow> bool" where
  "comma_crt_bound_height upper None = True"
| "comma_crt_bound_height upper (Some row) = (fst row \<le> upper)"

lemma comma_crt_bound_height_choose:
  assumes "list_all (\<lambda>entry. comma_crt_bound_height upper (snd entry c)) edges"
  shows "comma_crt_bound_height upper (comma_crt_choose axis edges c)"
  using assms by (induction edges) (auto split: prod.splits)

lemma comma_crt_bound_height_if:
  assumes "comma_crt_bound_height upper (left clock)" "comma_crt_bound_height upper (right clock)"
  shows "comma_crt_bound_height upper ((if selected then left else right) clock)"
  using assms by (cases selected) simp_all

lemma comma_crt_bound_height_default:
  assumes "comma_crt_bound_height upper current"
  shows "fst (case_option (0, fallback) id current) \<le> upper"
  using assms by (cases current) simp_all

lemma comma_crt_graph_height_from_reads:
  assumes "\<And>c x. comma_crt_bound_height upper (read c x)"
  shows "comma_graph_summary_height (\<lambda>c x. case_option (0, fallback) id (read c x)) s \<le> upper"
proof (cases s)
  case (Comma_Decade phase offset)
  show ?thesis unfolding Comma_Decade comma_graph_summary_height_def comma_decade_state.case
    by (rule comma_crt_bound_height_default[OF assms])
qed

ML_file "crt_readout_height.ML"
local_setup \<open>Comma_CRT_Readout_Height.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_readout_height};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued CRT summary readout height"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT readout height depends on an oracle or skipped proof";
\<close>

end
