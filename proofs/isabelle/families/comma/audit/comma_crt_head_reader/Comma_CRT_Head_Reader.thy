theory Comma_CRT_Head_Reader
  imports Comma_CRT_Future_All_Heads.Comma_CRT_Future_All_Heads
begin

text \<open>A registered head lookup preserves its ordered typed reader.
Physical source authority is supplied separately by the head projection.\<close>

definition comma_crt_registered_head_reader ::
  "((comma_boundary_kind \<times> nat) \<times> (comma_summary_clock \<Rightarrow> 'a option)) list
    \<Rightarrow> comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> 'a option" where
  "comma_crt_registered_head_reader rows kind digit clock =
    (case map_of rows (kind,digit) of None \<Rightarrow> None | Some read \<Rightarrow> read clock)"

lemma comma_crt_registered_head_reader_on_row:
  assumes "map_of rows (kind,digit) = Some read"
  shows "comma_crt_registered_head_reader rows kind digit c = read c"
  using assms by (simp add: comma_crt_registered_head_reader_def)

ML \<open>
structure Comma_CRT_Head_Reader =
struct
  structure Source = Comma_CRT_Source_Partition
  fun kind_term Source.North = @{term Comma_N} | kind_term Source.Zero = @{term Comma_Z}
end

val checked = @{thms comma_crt_registered_head_reader_on_row};
val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "head reader lookup" checked;
val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
  then () else error "Head reader lookup depends on an oracle or skipped proof";
\<close>

end
