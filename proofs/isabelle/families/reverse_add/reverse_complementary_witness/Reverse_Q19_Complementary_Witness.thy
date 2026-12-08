theory Reverse_Q19_Complementary_Witness
  imports "Reverse_Q19_Uniform_Erosion_Induction.Reverse_Q19_Uniform_Erosion_Induction"
begin

lemma q19_complementary_phase_high:
  assumes "(s::nat) \<in> {2,4,8,10,14,16}"
  shows "s \<in> {10,14,16} \<or> 18-s \<in> {10,14,16}"
  using assms by auto

theorem q19_complementary_runs_high_witness:
  assumes valid: "valid_pair source"
      and phase: "s \<in> {2,4,8,10,14,16}"
      and upper: "hi \<le> length source" "hi' \<le> length source"
      and width: "lo + 2*n < hi" "lo' + 2*n < hi'"
      and first: "\<And>i. lo \<le> i \<Longrightarrow> i < hi \<Longrightarrow> source ! i = s"
      and second: "\<And>i. lo' \<le> i \<Longrightarrow> i < hi' \<Longrightarrow> source ! i = 18-s"
  shows "\<exists>i<length (run step n source). run step n source ! i \<in> {10,14,16}"
proof -
  let ?row = "run step n source"
  let ?phase = "q19_six_phase s n"
  have phase': "18-s \<in> {2,4,8,10,14,16}" using phase by auto
  have first_row: "?row ! (lo+n) = ?phase"
    using q19_six_phase_erosion[OF valid phase upper(1) width(1) first] width(1) by auto
  have second_row: "?row ! (lo'+n) = 18-?phase"
    using q19_six_phase_erosion[OF valid phase' upper(2) width(2) second]
      q19_six_phase_complement[OF phase, of n] width(2) by auto
  have phase_row: "?phase \<in> {2,4,8,10,14,16}"
    by (rule q19_six_phase_closed[OF phase])
  have bounds: "lo+n < length ?row" "lo'+n < length ?row"
    using reverse_add_run_width_bounds[of source n] upper width by arith+
  show ?thesis
  proof (cases "?phase \<in> {10,14,16}")
    case True
    have high: "?row ! (lo+n) \<in> {10,14,16}" using first_row True by simp
    show ?thesis by (rule exI[of _ "lo+n"]) (use bounds(1) high in simp)
  next
    case False
    have high_phase: "18-?phase \<in> {10,14,16}"
      using q19_complementary_phase_high[OF phase_row] False by simp
    have high: "?row ! (lo'+n) \<in> {10,14,16}"
      using second_row high_phase by simp
    show ?thesis by (rule exI[of _ "lo'+n"]) (use bounds(2) high in simp)
  qed
qed

ML \<open>
  val checked = @{thms q19_complementary_phase_high q19_complementary_runs_high_witness};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 complementary witness depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Q19 complementary witness" else ();
\<close>

end
