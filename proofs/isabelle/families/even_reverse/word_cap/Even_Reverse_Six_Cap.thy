theory Even_Reverse_Six_Cap
  imports Even_Reverse_Six_Physical.Even_Reverse_Six_Physical
begin

lemma six_repeat_word_length:
  "length (repeat_word xs n) = n * length xs"
  by (induction n) simp_all

lemma six_seed_phase_width:
  assumes "p < 12"
  shows "length (six_iter (12 + 12*j + p)) = 12 + 12*j + p"
proof -
  have cases: "p = 0 \<or> p = 1 \<or> p = 2 \<or> p = 3 \<or> p = 4 \<or> p = 5 \<or>
      p = 6 \<or> p = 7 \<or> p = 8 \<or> p = 9 \<or> p = 10 \<or> p = 11"
    using assms by presburger
  show ?thesis using cases
    by (elim disjE; simp only: six_seed_phase_0 six_seed_phase_1 six_seed_phase_2
      six_seed_phase_3 six_seed_phase_4 six_seed_phase_5 six_seed_phase_6
      six_seed_phase_7 six_seed_phase_8 six_seed_phase_9 six_seed_phase_10
      six_seed_phase_11; simp add: six_repeat_word_length algebra_simps)
qed

text \<open>Generic radix bounds for the physical state and each intermediate
prefix during reversal. The hypotheses are intentionally explicit until the
phase words and finite seed entry have been connected below this interface.\<close>

lemma six_lsd_value_below_power:
  assumes "list_all (\<lambda>d. d < 6) xs"
  shows "six_lsd_value xs < 6 ^ length xs"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  have d: "d < 6" and ds: "list_all (\<lambda>d. d < 6) ds"
    using Cons.prems by simp_all
  have tail: "six_lsd_value ds < 6 ^ length ds" by (rule Cons.IH[OF ds])
  show ?case using d tail
    by (simp only: six_lsd_value.simps length_Cons power_Suc; linarith)
qed

lemma six_msd_value_below_power:
  assumes "list_all (\<lambda>d. d < 6) xs"
  shows "six_msd_value xs < 6 ^ length xs"
  unfolding six_msd_value_def
  using six_lsd_value_below_power[of "rev xs"] assms by simp

lemma six_leading_one_lower:
  "6 ^ length ds \<le> six_msd_value (1 # ds)"
  by (simp add: six_msd_value_def six_lsd_value_append)

lemma six_reversed_prefix_below_leading_one:
  assumes digits: "list_all (\<lambda>d. d < 6) xs"
    and width: "length xs < length (1 # ds)"
  shows "six_msd_value (take k (rev xs)) < six_msd_value (1 # ds)"
proof -
  have prefix_digits: "list_all (\<lambda>d. d < 6) (take k (rev xs))"
    using digits set_take_subset[of k "rev xs"] by (auto simp: list_all_iff)
  have prefix_width: "length (take k (rev xs)) \<le> length ds"
    using width by simp
  have power_bound: "(6::nat) ^ length (take k (rev xs)) \<le> 6 ^ length ds"
    by (rule power_increasing) (use prefix_width in auto)
  have "six_msd_value (take k (rev xs)) < 6 ^ length (take k (rev xs))"
    by (rule six_msd_value_below_power[OF prefix_digits])
  also have "... \<le> 6 ^ length ds" by (rule power_bound)
  also have "... \<le> six_msd_value (1 # ds)" by (rule six_leading_one_lower)
  finally show ?thesis .
qed

lemma six_final_reversal_below_output:
  "six_msd_value (rev xs) \<le> six_msd_value (six_physical xs)"
  by (simp add: six_physical_numeric)


lemma six_repeat_word_digits:
  assumes "list_all (\<lambda>d. d < 6) xs"
  shows "list_all (\<lambda>d. d < 6) (repeat_word xs n)"
  using assms by (induction n) simp_all

lemma six_seed_phase_properties:
  assumes "p < 12"
  shows "length (six_iter (12 + 12*j + p)) = 12 + 12*j + p \<and>
    list_all (\<lambda>d. d < 6) (six_iter (12 + 12*j + p)) \<and>
    (\<exists>ds. six_iter (12 + 12*j + p) = 1 # ds)"
proof -
  have cases: "p = 0 \<or> p = 1 \<or> p = 2 \<or> p = 3 \<or> p = 4 \<or> p = 5 \<or>
      p = 6 \<or> p = 7 \<or> p = 8 \<or> p = 9 \<or> p = 10 \<or> p = 11"
    using assms by presburger
  show ?thesis using cases
    by (elim disjE; simp only: six_seed_phase_0 six_seed_phase_1 six_seed_phase_2
      six_seed_phase_3 six_seed_phase_4 six_seed_phase_5 six_seed_phase_6
      six_seed_phase_7 six_seed_phase_8 six_seed_phase_9 six_seed_phase_10
      six_seed_phase_11; simp add: six_repeat_word_length six_repeat_word_digits algebra_simps)
qed

lemma six_seed_early_properties:
  assumes "n < 12"
  shows "length (six_iter n) \<le> max 1 n \<and>
    list_all (\<lambda>d. d < 6) (six_iter n)"
proof -
  have cases: "n = 0 \<or> n = 1 \<or> n = 2 \<or> n = 3 \<or> n = 4 \<or> n = 5 \<or>
      n = 6 \<or> n = 7 \<or> n = 8 \<or> n = 9 \<or> n = 10 \<or> n = 11"
    using assms by presburger
  have first: "six_iter 1 = six_physical (six_iter 0)" by simp
  show ?thesis using cases
    by (elim disjE; simp only: six_iter.simps(1) first six_iter_numeral pred_numeral_simps arith_simps six_seed_step_0 six_seed_step_1
      six_seed_step_2 six_seed_step_3 six_seed_step_4 six_seed_step_5 six_seed_step_6
      six_seed_step_7 six_seed_step_8 six_seed_step_9 six_seed_step_10 six_seed_step_11; simp)
qed

lemma six_seed_late_properties:
  assumes "12 \<le> n"
  shows "length (six_iter n) = n \<and>
    list_all (\<lambda>d. d < 6) (six_iter n) \<and>
    (\<exists>ds. six_iter n = 1 # ds)"
proof -
  let ?j = "(n - 12) div 12"
  let ?p = "(n - 12) mod 12"
  have phase: "?p < 12" by simp
  have index: "n = 12 + 12 * ?j + ?p"
    using assms div_mult_mod_eq[of "n - 12" 12]
    by (simp add: mult.commute)
  show ?thesis using six_seed_phase_properties[OF phase, of ?j]
    by (simp only: index[symmetric])
qed

lemma six_seed_prior_digits_width:
  assumes "12 \<le> n" "i < n"
  shows "length (six_iter i) < n \<and> list_all (\<lambda>d. d < 6) (six_iter i)"
proof (cases "i < 12")
  case True
  then have "length (six_iter i) \<le> max 1 i \<and>
      list_all (\<lambda>d. d < 6) (six_iter i)"
    by (rule six_seed_early_properties)
  then show ?thesis using assms by auto
next
  case False
  then have "12 \<le> i" by simp
  from six_seed_late_properties[OF this] assms show ?thesis by auto
qed

lemma six_seed_all_reversal_prefixes_below_target:
  assumes "12 \<le> n" "i < n"
  shows "six_msd_value (take k (rev (six_iter i))) < six_msd_value (six_iter n)"
proof -
  from six_seed_late_properties[OF assms(1)]
  obtain ds where target: "six_iter n = 1 # ds" and width: "length (six_iter n) = n"
    by blast
  have prior: "length (six_iter i) < n \<and>
      list_all (\<lambda>d. d < 6) (six_iter i)"
    by (rule six_seed_prior_digits_width[OF assms])
  have shorter: "length (six_iter i) < length ((1::nat) # ds)"
    using prior width target by simp
  show ?thesis
    by (subst target, rule six_reversed_prefix_below_leading_one[OF conjunct2[OF prior] shorter])
qed


lemma six_seed_previous_values_below_target:
  assumes "12 \<le> n" "i < n"
  shows "six_msd_value (six_iter i) < six_msd_value (six_iter n)"
proof -
  from six_seed_late_properties[OF assms(1)]
  obtain ds where target: "six_iter n = 1 # ds" and width: "length (six_iter n) = n"
    by blast
  have prior: "length (six_iter i) < n \<and>
      list_all (\<lambda>d. d < 6) (six_iter i)"
    by (rule six_seed_prior_digits_width[OF assms])
  have exponent: "length (six_iter i) \<le> length ds" using prior width target by simp
  have "six_msd_value (six_iter i) < 6 ^ length (six_iter i)"
    using prior by (auto intro: six_msd_value_below_power)
  also have "... \<le> 6 ^ length ds" by (rule power_increasing) (use exponent in auto)
  also have "... \<le> six_msd_value (1 # ds)" by (rule six_leading_one_lower)
  finally show ?thesis using target by simp
qed

lemma six_seed_target_cap_preserves_past:
  assumes "12 \<le> n" "i < n" "six_msd_value (six_iter n) < 2 ^ bits"
  shows "six_msd_value (six_iter i) < 2 ^ bits \<and>
    six_msd_value (take k (rev (six_iter i))) < 2 ^ bits"
  using six_seed_previous_values_below_target[OF assms(1,2)]
    six_seed_all_reversal_prefixes_below_target[OF assms(1,2), of k] assms(3)
  by (blast intro: less_trans)

lemma six_fold_append_value:
  "foldl (\<lambda>v d. 6*v+d) a xs = a * 6 ^ length xs + six_msd_value xs"
  by (induction xs arbitrary: a)
     (simp_all add: six_msd_value_def six_lsd_value_append rev_append algebra_simps)

definition six_affine :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "six_affine factor block value = factor * value + block"

lemma six_affine_square:
  "six_affine factor block \<circ> six_affine factor block =
    six_affine (factor * factor) (block * factor + block)"
  by (rule ext) (simp add: six_affine_def algebra_simps)

lemma six_funpow_double:
  "(f ^^ (n + n)) x = ((f \<circ> f) ^^ n) x"
proof (induction n arbitrary: x)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "(f ^^ (Suc n + Suc n)) x = (f ^^ (n+n)) (f (f x))"
    by (simp only: add_Suc add_Suc_right funpow_Suc_right comp_apply)
  also have "... = ((f \<circ> f) ^^ n) ((f \<circ> f) x)"
    by (simp only: Suc.IH comp_def)
  also have "... = ((f \<circ> f) ^^ Suc n) x"
    by (simp only: funpow_Suc_right comp_apply)
  finally show ?case .
qed

lemma six_affine_binary_even:
  "(six_affine factor block ^^ (n+n)) value =
    (six_affine (factor*factor) (block*factor+block) ^^ n) value"
  using six_funpow_double[where f="six_affine factor block" and n=n and x="value"]
  by (simp only: six_affine_square)

lemma six_affine_binary_odd:
  "(six_affine factor block ^^ Suc (n+n)) value =
    (six_affine (factor*factor) (block*factor+block) ^^ n)
      (six_affine factor block value)"
  by (simp only: funpow_Suc_right comp_apply six_affine_binary_even)

lemma six_repeat_fold_affine:
  "foldl (\<lambda>v d. 6*v+d) value (repeat_word xs n) =
    (six_affine (6 ^ length xs) (six_msd_value xs) ^^ n) value"
proof (induction n arbitrary: "value")
  case 0
  then show ?case by simp
next
  case (Suc n)
  have block: "foldl (\<lambda>v d. 6*v+d) a xs =
    six_affine (6 ^ length xs) (six_msd_value xs) a" for a
    by (subst six_fold_append_value) (simp add: six_affine_def mult.commute)
  have snoc: "repeat_word xs (Suc n) = repeat_word xs n @ xs"
    by (simp add: repeat_word_snoc)
  show ?case
    by (subst snoc, subst foldl_append, subst Suc.IH, subst block) simp
qed

ML \<open>
  val checked = @{thms six_repeat_word_length six_seed_phase_width six_affine_square six_funpow_double six_affine_binary_even
    six_affine_binary_odd six_repeat_fold_affine six_lsd_value_below_power six_msd_value_below_power
    six_leading_one_lower six_reversed_prefix_below_leading_one
    six_final_reversal_below_output six_repeat_word_digits six_seed_phase_properties
    six_seed_early_properties six_seed_late_properties six_seed_prior_digits_width
    six_seed_all_reversal_prefixes_below_target six_seed_previous_values_below_target
    six_seed_target_cap_preserves_past six_fold_append_value};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted six-radix budget bound";
\<close>

end
