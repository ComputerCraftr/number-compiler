theory Comma_CRT_Physical_Fork_Ports
  imports Comma_CRT_Source_Head_Projection.Comma_CRT_Source_Head_Projection
    Comma_CRT_Ordered_Real_Future.Comma_CRT_Ordered_Real_Future
begin

text \<open>
A checked immediate fork at an admitted physical source fixes both child
coordinates. The class readers are applied in that physical order.
\<close>

lemma comma_crt_immediate_fork_action:
  assumes valid: "comma_boundary_valid q"
    and read: "comma_crt_chart_projection (snd (snd q))
      (comma_summary_chart_control (snd (snd q)) (comma_finite_initial q)) =
      Comma_Summary_Stop (Comma_Terminal_Fork digit)"
  shows "comma_semantic_total_macro q = Comma_Fork_At digit 0"
    and "comma_semantic_total_children q =
      [(Comma_N,digit,snd (snd q)),(Comma_Z,digit,snd (snd q))]"
proof -
  obtain kind head phase where q: "q = (kind,head,phase)" by (cases q) auto
  have phase_bound: "phase < 924" using valid by (simp add: q comma_boundary_valid_def)
  obtain n tail outcome where close:
    "comma_round_close phase (comma_finite_initial q) = (n,tail,outcome)"
    by (cases "comma_round_close phase (comma_finite_initial q)") auto
  have control: "comma_summary_chart_control phase (comma_finite_initial q) = outcome"
    by (simp only: comma_summary_chart_control_refines close snd_conv)
  have admitted: "comma_sector_base_admitted outcome"
    using comma_crt_boundary_chart_base_admitted[OF valid] q control by simp
  have label: "comma_crt_chart_projection phase outcome =
      Comma_Summary_Stop (Comma_Terminal_Fork digit)"
    using read control q by simp
  have event: "outcome = Comma_Round_Fork digit 0"
  proof (cases outcome)
    case (Comma_Round_Cross position)
    then show ?thesis using label admitted
      by (cases position)
        (simp_all add: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps split: if_splits)
  qed (use label admitted in \<open>simp_all add: comma_crt_chart_projection_def
    comma_decade_decode.simps comma_project_summary_control.simps split: if_splits\<close>)
  have semantics: "comma_boundary_summary_semantics q (Comma_Fork_At digit 0)"
    using valid close event by (simp add: q comma_boundary_summary_semantics_def)
  show macro: "comma_semantic_total_macro q = Comma_Fork_At digit 0"
    by (rule comma_semantic_total_macro_agrees[OF semantics])
  show "comma_semantic_total_children q =
      [(Comma_N,digit,snd (snd q)),(Comma_Z,digit,snd (snd q))]"
    unfolding comma_semantic_total_children_def macro using phase_bound by (simp add: q)
qed

lemma comma_crt_unshifted_physical_read:
  "comma_crt_shifted_clock 0 (comma_summary_clock_of p) = comma_summary_clock_of p"
  using comma_crt_physical_clock_shift[where delta=0, of p]
  by (simp add: comma_summary_clock_924)

lemma comma_crt_physical_fork_ordered_image:
  fixes north zero :: "comma_summary_clock \<Rightarrow> nat option"
  assumes children: "comma_semantic_total_children q = [(Comma_N,a,p),(Comma_Z,a,p)]"
    and north: "north (comma_summary_clock_of p) = n"
    and zero: "zero (comma_summary_clock_of p) = z"
  shows "map (\<lambda>(kind,digit,phase). if digit = a then
     (if kind = Comma_N then north (comma_summary_clock_of phase)
      else zero (comma_summary_clock_of phase)) else None)
    (comma_semantic_total_children q) = [n,z]"
  using children north zero by simp

lemma comma_crt_physical_fork_refuses_swapped_image:
  assumes "ordered_results = [n,z]" "n \<noteq> z"
  shows "ordered_results \<noteq> [z,n]"
  using assms by simp

ML_file "crt_physical_fork_ports.ML"

local_setup \<open>fn lthy =>
  let
    val (proofs,readers) = Comma_CRT_Physical_Fork_Ports.issue (Local_Theory.target_of lthy)
    val (_,updated) = Local_Theory.note
      ((Binding.name "comma_crt_n3_physical_ordered_class_images", []),proofs) lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_n3_exact_readers", []),readers) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_n3_physical_ordered_class_images comma_crt_n3_exact_readers};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "N3 physical ordered class binding" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Ordered physical class binding depends on an oracle or skipped proof";
\<close>

end
