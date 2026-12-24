theory Even_Radix_Source_Contract
  imports Even_Radix_Finite_Word.Even_Radix_Finite_Word
begin

text \<open>Logical contract for a bounded physical inlet. This is a predicate,
not an issuer: a caller must still prove that its actual source, source digits,
packing and budget satisfy it. Exterior zeros are part of the finite trace.\<close>

definition even_bounded_source_contract ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow>
      (nat \<times> nat) list \<Rightarrow> bool" where
  "even_bounded_source_contract limit m d seed digits cells \<longleftrightarrow>
    0 < m \<and> 0 < d \<and> 2 \<le> m \<and>
    4 \<le> m*d \<and> m*d \<le> 16 \<and> 2 dvd m*d \<and> 0 < seed \<and>
    even_word_value (m*d) digits = seed \<and>
    even_high_trim digits = digits \<and>
    list_all (\<lambda>digit. digit < m*d) digits \<and>
    list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells) \<and>
    0 < length cells \<and> length cells \<le> limit \<and>
    (\<exists>padding \<le> 1. even_pair_digits cells =
      even_high_trim (rev digits) @ replicate padding 0)"

definition even_physical_source_contract ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow>
      (nat \<times> nat) list \<Rightarrow> bool" where
  "even_physical_source_contract m d seed digits cells \<longleftrightarrow>
    even_bounded_source_contract 32 m d seed digits cells"

lemma even_bounded_source_three_steps:
  assumes source: "even_bounded_source_contract limit m d seed digits cells"
  shows "even_word_value (m*d)
       (even_word_reflected_step (m*d) m
         (even_word_reflected_step (m*d) m
           (even_word_reflected_step (m*d) m digits))) =
    m * even_word_value (m*d)
      (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
proof -
  obtain n where facts:
      "0 < m" "0 < d"
      "list_all (\<lambda>digit. digit < m*d) (even_pair_digits cells)"
      "even_pair_digits cells = even_high_trim (rev digits) @ replicate n 0"
      "even_high_trim digits = digits"
    using source unfolding even_bounded_source_contract_def by blast
  have inlet: "even_pair_digits cells =
      even_high_trim (rev (even_high_trim digits)) @ replicate n 0"
    using facts by simp
  show ?thesis
    by (rule even_h_source_triple_value_padded[OF facts(1-3) inlet])
qed

lemma even_physical_source_owner_step:
  assumes source: "even_physical_source_contract m d seed digits cells"
  shows "even_word_value (m*d) (even_word_reflected_step (m*d) m digits) =
      m * even_owner_reverse_scan (m*d) 0 digits"
proof -
  have canonical: "even_high_trim digits = digits"
    using source by (simp add: even_physical_source_contract_def even_bounded_source_contract_def)
  show ?thesis by (rule even_word_reflected_step_owner_equation[OF canonical])
qed

lemma even_physical_source_three_steps:
  assumes source: "even_physical_source_contract m d seed digits cells"
  shows "even_word_value (m*d)
       (even_word_reflected_step (m*d) m
         (even_word_reflected_step (m*d) m
           (even_word_reflected_step (m*d) m digits))) =
    m * even_word_value (m*d)
      (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
  using source even_bounded_source_three_steps
  by (auto simp: even_physical_source_contract_def)

lemma even_physical_raw_width_accounting:
  "length (even_h_pair_trace m d (0,0) cells) =
    fst (even_low_trim (even_h_pair_trace m d (0,0) cells)) +
    fst (even_low_trim (rev (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))) +
    length (even_high_trim (snd (even_low_trim (even_h_pair_trace m d (0,0) cells))))"
  using even_h_normalized_width_accounting[of m d cells] by simp

text \<open>The scalar owner scans canonical least-significant-first digits.
For b at least one, each partial reversed value is bounded by its completed
value; this is an arithmetic premise for, not a proof of, Python bit checks.\<close>

lemma even_owner_reverse_scan_append:
  "even_owner_reverse_scan b a (left @ right) =
    even_owner_reverse_scan b (even_owner_reverse_scan b a left) right"
  by (induction left arbitrary: a) simp_all

lemma even_owner_reverse_scan_extensive:
  assumes "0 < b"
  shows "a \<le> even_owner_reverse_scan b a digits"
  using assms
proof (induction digits arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons digit digits)
  have "a \<le> a*b+digit" using Cons.prems by (cases b) (simp_all add: algebra_simps)
  moreover have "a*b+digit \<le> even_owner_reverse_scan b (a*b+digit) digits"
    by (rule Cons.IH[OF Cons.prems])
  ultimately show ?case by (simp; linarith)
qed

lemma even_owner_reverse_prefix_bounded:
  assumes "0 < b" and "digits = prefix @ suffix"
  shows "even_owner_reverse_scan b 0 prefix \<le>
    even_owner_reverse_scan b 0 digits"
  using even_owner_reverse_scan_extensive[OF assms(1),
      of "even_owner_reverse_scan b 0 prefix" suffix] assms(2)
  by (simp add: even_owner_reverse_scan_append)

lemma even_positive_scale_preserves_prefix_bound:
  assumes "0 < b" and "0 < m" and "digits = prefix @ suffix"
      and "m * even_owner_reverse_scan b 0 digits \<le> limit"
  shows "even_owner_reverse_scan b 0 prefix \<le> limit"
proof -
  have scale: "x \<le> m*x" for x :: nat
    using assms(2) by (cases m) (simp_all add: algebra_simps)
  show ?thesis by (rule order_trans[OF even_owner_reverse_prefix_bounded[OF assms(1,3)]
    order_trans[OF scale assms(4)]])
qed

ML \<open>
 val checked = @{thms even_bounded_source_three_steps even_physical_source_owner_step
   even_physical_source_three_steps even_physical_raw_width_accounting
   even_owner_reverse_scan_append even_owner_reverse_scan_extensive
   even_owner_reverse_prefix_bounded even_positive_scale_preserves_prefix_bound};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
