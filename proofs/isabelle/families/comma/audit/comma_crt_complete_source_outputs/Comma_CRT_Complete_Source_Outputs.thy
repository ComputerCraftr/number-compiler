theory Comma_CRT_Complete_Source_Outputs
  imports Comma_CRT_Future_Head_Zero_Two_Three.Comma_CRT_Future_Head_Zero_Two_Three
    Comma_CRT_Source_Output_Transport.Comma_CRT_Source_Output_Transport
begin

text \<open>The registered output readers share one source summary and the exact
physical control for each admitted head. Their projection preserves the
complete crossing height and terminal label.\<close>

type_synonym comma_crt_head_outputs =
  "((comma_boundary_kind \<times> nat) \<times>
    (comma_summary_clock \<Rightarrow> (nat \<times> comma_decade_terminal) option)) list"

definition comma_crt_registered_output where
  "comma_crt_registered_output (rows :: comma_crt_head_outputs) kind digit clock =
    (case map_of rows (kind,digit) of None \<Rightarrow> None | Some read \<Rightarrow> read clock)"

lemma comma_crt_registered_output_on_row:
  assumes "map_of rows (kind,digit) = Some read"
  shows "comma_crt_registered_output rows kind digit c = read c"
  using assms by (simp add: comma_crt_registered_output_def)

lemma comma_crt_valid_head_cover:
  assumes valid: "comma_boundary_valid q"
    and north: "\<And>d p. d \<in> {2,3,4,5,6,7,8,9} \<Longrightarrow>
      comma_boundary_valid (Comma_N,d,p) \<Longrightarrow> P (Comma_N,d,p)"
    and zero: "\<And>d p. d \<in> {2,3,4,5,6,7,8,9} \<Longrightarrow>
      comma_boundary_valid (Comma_Z,d,p) \<Longrightarrow> P (Comma_Z,d,p)"
  shows "P q"
proof -
  have "comma_boundary_valid q \<longrightarrow> P q"
  proof (rule comma_crt_registered_source_head_cover[OF valid])
    fix d p :: nat assume "d \<in> {2,3,4,5,6,7,8,9}"
    then show "comma_boundary_valid (Comma_N,d,p) \<longrightarrow> P (Comma_N,d,p)"
      using north by blast
  next
    fix d p :: nat assume "d \<in> {2,3,4,5,6,7,8,9}"
    then show "comma_boundary_valid (Comma_Z,d,p) \<longrightarrow> P (Comma_Z,d,p)"
      using zero by blast
  qed
  then show ?thesis using valid by blast
qed

ML_file "crt_complete_source_outputs.ML"
local_setup \<open>Comma_CRT_Complete_Source_Outputs.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_complete_source_output_projection};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "complete source-guarded boundary outputs" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Complete source outputs use an oracle or skipped proof";
\<close>

end
