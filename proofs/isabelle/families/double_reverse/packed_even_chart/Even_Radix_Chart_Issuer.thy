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
  using assms by (auto simp: even_chart_unpack list_all_iff)

lemma even_chart_trim_valid:
  assumes "list_all P digits"
  shows "list_all P (even_high_trim (rev digits))"
  using even_high_trim_decomposition[of "rev digits"] assms
  by (metis list_all_append list_all_rev)

lemma even_chart_source_nonempty:
  assumes "even_word_value b digits > 0"
  shows "even_high_trim (rev digits) \<noteq> []"
proof
  assume empty: "even_high_trim (rev digits) = []"
  have zeros: "list_all ((=) 0) (rev digits)"
    using even_high_trim_decomposition[of "rev digits"] empty
    by (auto simp: list_all_iff)
  have "list_all ((=) 0) digits" using zeros by simp
  then have "even_word_value b digits = 0"
    by (induction digits) auto
  with assms show False by simp
qed

lemma even_chart_constructs_bounded_source_contract:
  fixes m d seed limit :: nat and digits :: "nat list"
  defines "chart \<equiv> even_high_trim (rev digits)"
  assumes m_pos: "0 < m" and d_pos: "0 < d" and m_min: "2 \<le> m"
    and radix_min: "4 \<le> m*d" and radix_max: "m*d \<le> 16"
    and radix_even: "2 dvd m*d" and seed_pos: "0 < seed"
    and seed_value: "even_word_value (m*d) digits = seed"
    and canonical: "even_high_trim digits = digits"
    and digits_valid: "list_all (\<lambda>x. x < m*d) digits"
    and digits_width: "length digits \<le> 2*limit"
  shows "even_bounded_source_contract limit m d seed digits (even_chart_pack chart)"
proof -
  have chart_width: "length chart \<le> length digits"
    using even_high_trim_width[of "rev digits"] by (simp add: chart_def; linarith)
  have positive_value: "0 < even_word_value (m*d) digits"
    using seed_pos seed_value by simp
  have chart_nonempty: "chart \<noteq> []"
    using even_chart_source_nonempty[OF positive_value] by (simp add: chart_def)
  have chart_valid: "list_all (\<lambda>x. x < m*d) chart"
    using even_chart_trim_valid[OF digits_valid] by (simp add: chart_def)
  have len: "length (even_chart_pack chart) \<le> limit"
    using even_chart_pack_width[of chart] digits_width chart_width
      mod_less_divisor[of "length chart" 2] by linarith
  have positive: "0 < length (even_chart_pack chart)"
    using even_chart_pack_nonempty[OF chart_nonempty] by simp
  have valid: "list_all (\<lambda>x. x < m*d) (even_pair_digits (even_chart_pack chart))"
    by (rule even_chart_padded_valid) (use assms chart_valid in auto)
  have padding: "length chart mod 2 \<le> 1"
    using mod_less_divisor[of "length chart" 2] by linarith
  show ?thesis
    using assms positive len valid padding even_chart_unpack[of chart]
    unfolding even_bounded_source_contract_def chart_def by blast
qed

lemma even_chart_constructs_source_contract:
  fixes m d seed :: nat and digits :: "nat list"
  defines "chart \<equiv> even_high_trim (rev digits)"
  assumes m_pos: "0 < m" and d_pos: "0 < d" and m_min: "2 \<le> m"
    and radix_min: "4 \<le> m*d" and radix_max: "m*d \<le> 16"
    and radix_even: "2 dvd m*d" and seed_pos: "0 < seed"
    and seed_value: "even_word_value (m*d) digits = seed"
    and canonical: "even_high_trim digits = digits"
    and digits_valid: "list_all (\<lambda>x. x < m*d) digits"
    and digits_width: "length digits \<le> 64"
  shows "even_physical_source_contract m d seed digits (even_chart_pack chart)"
  using even_chart_constructs_bounded_source_contract[where chart=chart and digits=digits
      and m=m and d=d and seed=seed and limit=32]
    assms by (auto simp: even_physical_source_contract_def)

lemma even_chart_cell_value:
  "even_word_value (b*b) (map (\<lambda>(lo,hi). lo + b*hi) cells) =
    even_word_value b (even_pair_digits cells)"
  by (induction cells) (auto simp: algebra_simps split: prod.splits)

lemma even_chart_issued_number:
  assumes canonical: "even_high_trim digits = digits" and multiplier: "0 < m"
  defines "chart \<equiv> even_high_trim (rev digits)"
  shows "even_word_value (b*b)
      (map (\<lambda>(lo,hi). lo + b*hi) (even_chart_pack chart)) =
    even_word_value b (even_word_reflected_step b m digits) div m"
proof -
  have packed: "even_word_value (b*b)
      (map (\<lambda>(lo,hi). lo + b*hi) (even_chart_pack chart)) = even_word_value b chart"
    by (simp add: even_chart_cell_value even_chart_unpack even_word_append_high_zeros)
  have step: "even_word_value b (even_word_reflected_step b m digits) =
      m * even_word_value b chart"
    using even_word_reflected_step_value[of b m digits] canonical
    by (simp add: chart_def even_high_trim_value)
  show ?thesis using packed step multiplier by simp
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
  fixes terminal :: "nat \<times> nat"
  shows "even_h_pair_trace m d previous (cells @ [terminal]) =
    even_chart_body m d previous (cells @ [terminal]) @
      even_h_pair_digits m d terminal (0,0)"
  by (induction cells arbitrary: previous) simp_all

lemma even_chart_terminal_seam:
  fixes terminal :: "nat \<times> nat"
  shows "even_h_pair_trace m d terminal [] = even_h_pair_digits m d terminal (0,0)"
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
   even_chart_pack_nonempty even_chart_padded_valid even_chart_trim_valid
   even_chart_source_nonempty
   even_chart_constructs_bounded_source_contract
   even_chart_constructs_source_contract even_chart_cell_value
   even_chart_issued_number even_chart_near_seam
   even_chart_far_seam even_chart_terminal_seam even_issued_chart_three_physical_steps};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
