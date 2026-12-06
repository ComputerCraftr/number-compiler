theory Comma_CRT_Source_Head_Projection
  imports Comma_CRT_Physical_All_Heads.Comma_CRT_Physical_All_Heads
    Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
begin

text \<open>
A boundary head has one checked typed control reader. Its summary output
is derived from that reader and the chosen decade summary. A class row
must still authenticate its complete output and ordered successor slots.
\<close>

definition comma_crt_registered_head_reader ::
  "((comma_boundary_kind \<times> nat) \<times> (comma_summary_clock \<Rightarrow> 'a option)) list
    \<Rightarrow> comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> 'a option" where
  "comma_crt_registered_head_reader rows kind digit clock =
    (case map_of rows (kind,digit) of None \<Rightarrow> None | Some read \<Rightarrow> read clock)"

lemma comma_crt_registered_head_reader_on_row:
  assumes "map_of rows (kind,digit) = Some read"
  shows "comma_crt_registered_head_reader rows kind digit c = read c"
  using assms by (simp add: comma_crt_registered_head_reader_def)

type_synonym comma_crt_head_controls =
  "((comma_boundary_kind \<times> nat) \<times> (comma_summary_clock \<Rightarrow> comma_summary_control option)) list"

definition comma_crt_source_control_reader where
  "comma_crt_source_control_reader (rows :: comma_crt_head_controls) kind digit clock =
    (case map_of rows (kind,digit) of None \<Rightarrow> None | Some read \<Rightarrow> read clock)"

definition comma_crt_source_output_reader where
  "comma_crt_source_output_reader summary rows kind digit clock =
    (case comma_crt_source_control_reader rows kind digit clock of
      None \<Rightarrow> None | Some control \<Rightarrow> comma_crt_boundary_summary summary clock control)"

lemma comma_crt_source_head_registered_projection:
  assumes row: "map_of rows (kind,digit) = Some read"
    and source: "\<And>p. read (comma_summary_clock_of (p mod 924)) =
      Some (comma_crt_chart_projection p
        (comma_summary_chart_control p (comma_finite_initial (kind,digit,p))))"
  shows "comma_crt_projected_head_readout summary
    (comma_crt_source_control_reader rows) (comma_crt_source_output_reader summary rows)
    (kind,digit,p)"
proof -
  have clock: "comma_summary_clock_of (p mod 924) = comma_summary_clock_of p"
    by (rule comma_summary_clock_924)
  show ?thesis
    using source[of p] row unfolding clock
    by (simp add: comma_crt_projected_head_readout_def comma_crt_source_control_reader_def
      comma_crt_source_output_reader_def)
qed

lemma comma_crt_registered_source_head_cover:
  assumes valid: "comma_boundary_valid q"
    and north: "\<And>a r. a \<in> {2,3,4,5,6,7,8,9} \<Longrightarrow> P (Comma_N,a,r)"
    and zero: "\<And>a r. a \<in> {2,3,4,5,6,7,8,9} \<Longrightarrow> P (Comma_Z,a,r)"
  shows "P q"
proof -
  obtain kind digit phase where q: "q = (kind,digit,phase)" by (cases q) auto
  have digits: "digit \<in> {2,3,4,5,6,7,8,9}"
    using valid unfolding q by (simp add: comma_boundary_valid_def; arith)
  show ?thesis using north[OF digits,of phase] zero[OF digits,of phase]
    unfolding q by (cases kind) auto
qed

ML_file "crt_source_head_projection.ML"

local_setup \<open>Comma_CRT_Source_Head_Projection.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_source_head_projection comma_crt_registered_head_reader_on_row};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "source-defined boundary summary readout" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Source-defined boundary projection depends on an oracle or skipped proof";
\<close>

end
