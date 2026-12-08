theory Reverse_Q19_Complementary_No_Hit_Physical
  imports "Reverse_Q19_Complementary_Witness.Reverse_Q19_Complementary_Witness"
    "Reverse_Growth_Admission.Reverse_Palindrome_Growth_Iff"
begin

lemma q19_nonpalindrome_high_witness:
  assumes valid: "valid_pair source" and bound: "i < length source"
      and witness: "source ! i \<in> {10,14,16}"
  shows "rev (digits source) \<noteq> digits source"
proof (cases "carry_out False source")
  case True
  have member: "source ! i \<in> set source" by (rule nth_mem[OF bound])
  show ?thesis
    using reverse_growth_palindrome_preimage_exact[OF valid True] member witness by auto
next
  case False
  have member: "source ! i \<in> set source" by (rule nth_mem[OF bound])
  show ?thesis
    using reverse_no_growth_palindrome_preimage_exact[OF valid False] member witness by auto
qed

theorem q19_complementary_runs_next_nonpalindrome:
  assumes valid: "valid_pair source"
      and phase: "s \<in> {2,4,8,10,14,16}"
      and upper: "hi \<le> length source" "hi' \<le> length source"
      and width: "lo + 2*n < hi" "lo' + 2*n < hi'"
      and first: "\<And>i. lo \<le> i \<Longrightarrow> i < hi \<Longrightarrow> source ! i = s"
      and second: "\<And>i. lo' \<le> i \<Longrightarrow> i < hi' \<Longrightarrow> source ! i = 18-s"
  shows "rev (digits (run step n source)) \<noteq> digits (run step n source)"
proof -
  have witness: "\<exists>i<length (run step n source). run step n source ! i \<in> {10,14,16}"
    by (rule q19_complementary_runs_high_witness[OF valid phase upper width first second])
  obtain i where bound: "i < length (run step n source)"
      and high: "run step n source ! i \<in> {10,14,16}"
    using witness by blast
  show ?thesis by (rule q19_nonpalindrome_high_witness[OF valid_pair_run[OF valid] bound high])
qed

ML \<open>
  val checked = @{thms q19_nonpalindrome_high_witness
    q19_complementary_runs_next_nonpalindrome};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 physical no-hit proof depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Q19 physical no-hit proof" else ();
\<close>

end
