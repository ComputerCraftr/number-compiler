theory Even_Radix_Chart_Issuer
  imports Even_Radix_Source_Contract.Even_Radix_Source_Contract
begin

text \<open>Construct a bounded finite chart from an already authenticated physical
word.  The issuer pads only the high half-cell.  This is a HOL construction;
it does not itself establish that the Python or native implementation issued
these cells or that its budget was checked.\<close>

fun even_chart_pack :: "nat list \<Rightarrow> (nat \<times> nat) list" where
  "even_chart_pack [] = []"
| "even_chart_pack [a] = [(a,0)]"
| "even_chart_pack (a # b # rest) = (a,b) # even_chart_pack rest"

lemma even_chart_unpack:
  "even_pair_digits (even_chart_pack digits) =
    digits @ replicate (length digits mod 2) 0"
  by (induction digits rule: even_chart_pack.induct) simp_all

lemma even_chart_pack_width:
  "2 * length (even_chart_pack digits) = length digits + length digits mod 2"
  by (induction digits rule: even_chart_pack.induct) simp_all

lemma even_chart_pack_nonempty:
  "digits \<noteq> [] \<Longrightarrow> even_chart_pack digits \<noteq> []"
  by (cases digits rule: even_chart_pack.cases) auto

lemma even_chart_padded_valid:
  assumes "0 < b" "list_all (\<lambda>x. x < b) digits"
  shows "list_all (\<lambda>x. x < b) (even_pair_digits (even_chart_pack digits))"
  using assms by (simp add: even_chart_unpack)

lemma even_chart_constructs_source_contract:
  fixes m d seed :: nat and digits :: "nat list"
  defines "chart \<equiv> even_high_trim (rev digits)"
  assumes "0 < m" "0 < d" "2 \<le> m" "4 \<le> m*d" "m*d \<le> 16"
    "2 dvd m*d" "0 < seed" "even_word_value (m*d) digits = seed"
    "even_high_trim digits = digits" "list_all (\<lambda>x. x < m*d) digits"
    "chart \<noteq> []" "length chart \<le> 64"
    "list_all (\<lambda>x. x < m*d) chart"
  shows "even_physical_source_contract m d seed digits (even_chart_pack chart)"
proof -
  have len: "length (even_chart_pack chart) \<le> 32"
    using even_chart_pack_width[of chart] assms(12)
      mod_less_divisor[of "length chart" 2] by linarith
  have positive: "0 < length (even_chart_pack chart)"
    using even_chart_pack_nonempty[OF assms(11)] by simp
  have valid: "list_all (\<lambda>x. x < m*d) (even_pair_digits (even_chart_pack chart))"
    by (rule even_chart_padded_valid) (use assms in auto)
  have padding: "length chart mod 2 \<le> 1"
    using mod_less_divisor[of "length chart" 2] by linarith
  show ?thesis
    using assms positive len valid padding even_chart_unpack[of chart]
    unfolding even_physical_source_contract_def chart_def by blast
qed

text \<open>Both physical exterior ports are explicit in the trace: the incoming
previous cell is zero, and termination evaluates one final zero cell.  These
facts must not be used for an interior window with an unknown exterior.\<close>

lemma even_chart_near_seam:
  "even_h_pair_trace m d (0,0) (cell # cells) =
    even_h_pair_digits m d (0,0) cell @ even_h_pair_trace m d cell cells"
  by simp

fun even_chart_body ::
    "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list" where
  "even_chart_body m d previous [] = []"
| "even_chart_body m d previous (cell # cells) =
    even_h_pair_digits m d previous cell @ even_chart_body m d cell cells"

lemma even_chart_far_seam:
  "even_h_pair_trace m d previous (cells @ [last]) =
    even_chart_body m d previous (cells @ [last]) @
      even_h_pair_digits m d last (0,0)"
  by (induction cells arbitrary: previous) simp_all

lemma even_chart_terminal_seam:
  "even_h_pair_trace m d last [] = even_h_pair_digits m d last (0,0)"
  by simp

lemma even_issued_chart_three_physical_steps:
  assumes "even_physical_source_contract m d seed digits (even_chart_pack chart)"
  shows "even_word_value (m*d)
    (even_word_reflected_step (m*d) m
      (even_word_reflected_step (m*d) m
        (even_word_reflected_step (m*d) m digits))) =
    m * even_word_value (m*d)
      (even_high_trim (snd (even_low_trim
        (even_h_pair_trace m d (0,0) (even_chart_pack chart)))))"
  by (rule even_physical_source_three_steps[OF assms])

ML \<open>
 val checked = @{thms even_chart_unpack even_chart_pack_width
   even_chart_pack_nonempty even_chart_padded_valid
   even_chart_constructs_source_contract even_chart_near_seam
   even_chart_far_seam even_chart_terminal_seam even_issued_chart_three_physical_steps};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
