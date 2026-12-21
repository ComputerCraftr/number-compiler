theory Double_Reverse_Remainder
  imports Double_Reverse_Fractional_Carry.Double_Reverse_Open_Tail
begin

lemma ratio_fraction:
  fixes a q :: nat
  assumes "0 < q"
  shows "frac (real a / real q) = real (a mod q) / real q"
proof -
  have total: "real (a mod q) + real (a div q) * real q = real a"
    by (simp only: of_nat_mult[symmetric] of_nat_add[symmetric] mod_div_mult_eq)
  show ?thesis using total assms
    by (simp add: frac_def floor_divide_of_nat_eq field_simps; linarith)
qed

lemma rational_source_cycle:
  fixes a q :: nat
  assumes pos: "0 < q"
  shows "\<exists>n p. 0 < p \<and> tail_period p n (source_digit (real a / real q))"
proof -
  let ?x = "real a / real q"
  let ?f = "tail_frac ?x"
  have finite_range: "finite (range ?f)"
  proof (rule finite_subset[of _ "(\<lambda>r. real r / real q) ` {..<q}"])
    show "range ?f \<subseteq> (\<lambda>r. real r / real q) ` {..<q}"
    proof (intro image_subsetI)
      fix i
      have e: "?f i = real ((10^i * a) mod q) / real q"
        using ratio_fraction[OF pos, of "10^i * a"] by (simp add: tail_frac_def)
      show "?f i \<in> (\<lambda>r. real r / real q) ` {..<q}"
        unfolding e by (rule imageI) (simp add: pos)
    qed
  qed simp
  have "\<not> inj ?f" using finite_range by (auto dest: finite_imageD)
  then obtain b c where ne: "b \<noteq> c" and eq: "?f b = ?f c"
    unfolding inj_def by blast
  let ?n = "min b c"
  let ?p = "max b c - ?n"
  have positive: "0 < ?p" using ne by arith
  have start: "?f (?n+?p) = ?f ?n" using eq
    by (cases "b \<le> c") (simp_all add: min_def max_def)
  have same: "?f (i+?p) = ?f i" if "?n \<le> i" for i
    using that by (induction i rule: nat_induct_at_least) (rule start, simp add: tail_shift source_digit_def)
  have "tail_period ?p ?n (source_digit ?x)"
    unfolding tail_period_def source_digit_def by (intro allI impI) (simp only: same)
  then show ?thesis by (intro exI[of _ ?n] exI[of _ ?p] conjI positive)
qed

definition shifted_digits :: "digit_stream \<Rightarrow> nat \<Rightarrow> digit_stream" where
  "shifted_digits x n = (\<lambda>k. x (n+k))"

definition prefix_field :: "digit_stream \<Rightarrow> nat \<Rightarrow> real" where
  "prefix_field x n = (\<Sum>j<n. real (x j) * (1/10)^j)"

lemma shifted_digits_Suc:
  "shifted_digits x (Suc n) = shifted_digits x n \<circ> Suc"
  by (rule ext) (simp add: shifted_digits_def add_Suc_right)

lemma field_prefix_decomposition:
  assumes digits: "\<And>j. x j < 10"
  shows "field_value x = prefix_field x n + (1/10)^n * field_value (shifted_digits x n)"
proof (induction n)
  case 0
  then show ?case by (simp add: prefix_field_def shifted_digits_def)
next
  case (Suc n)
  have bound: "shifted_digits x n j < 10" for j using digits by (simp add: shifted_digits_def)
  note h = field_shift[OF bound]
  have zero: "shifted_digits x n 0 = x n" by (simp add: shifted_digits_def)
  show ?case unfolding shifted_digits_Suc h zero
    using Suc.IH by (simp add: prefix_field_def power_Suc algebra_simps; linarith)
qed

lemma periodic_field_rational:
  assumes digits: "\<And>j. x j < 10" and cycle: "tail_period p n x" and pos: "0 < p"
  shows "field_value x \<in> \<rat>"
proof -
  let ?y = "shifted_digits x n"
  have bound: "?y j < 10" for j using digits by (simp add: shifted_digits_def)
  have equal: "shifted_digits ?y p = ?y"
      proof (rule ext)
    fix k
    have h: "x ((n+k)+p) = x (n+k)" using cycle unfolding tail_period_def by simp
    show "shifted_digits ?y p k = ?y k"
      using h by (simp add: shifted_digits_def add_ac)
  qed
  note decomp = field_prefix_decomposition[where n=p and x="?y", OF bound]
  have factor: "(1/10::real)^p < 1" using pos by (simp add: power_less_one_iff)
  have ratprefix: "prefix_field ?y p \<in> \<rat>" unfolding prefix_field_def by (rule Rats_sum) simp
  have tail: "field_value ?y \<in> \<rat>"
  proof -
    have eq: "field_value ?y = prefix_field ?y p / (1-(1/10)^p)"
      using decomp[unfolded equal] factor by (simp add: field_simps; linarith)
    show ?thesis unfolding eq using ratprefix by simp
  qed
  have pre: "prefix_field x n \<in> \<rat>" unfolding prefix_field_def by (rule Rats_sum) simp
  show ?thesis by (subst field_prefix_decomposition[where n=n and x=x, OF digits]) (simp add: tail pre)
qed

theorem periodic_two_pass_field_rational:
  assumes digits: "\<And>j. x j < 10" and cycle: "tail_period p n x" and pos: "0 < p"
  shows "field_value (tail_pass False (tail_pass True x)) \<in> \<rat>"
  by (rule periodic_field_rational[OF tail_pass_decimal tail_period_forward[OF tail_period_forward[OF cycle]] pos])

theorem rational_two_pass:
  fixes a q :: nat
  assumes "0 < q"
  shows "field_value (tail_pass False (tail_pass True (source_digit (real a / real q)))) \<in> \<rat>"
proof -
  obtain n p where "0 < p" "tail_period p n (source_digit (real a / real q))"
    using rational_source_cycle[OF assms, of a] by auto
  then show ?thesis by (rule periodic_two_pass_field_rational[OF source_digit_bound, rotated])
qed
text \<open>In _repeating_right_carry the whole-part threshold bits form an
integer. The first fractional bit has weight 1/10, whereas field_value
starts with weight one. The second physical step doubles the result.\<close>

definition repeating_pair_value :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "repeating_pair_value whole x =
    2 * (2*x - (99/10) * (real whole +
      field_value (threshold5_digit \<circ> source_digit x) / 10))"

theorem repeating_pair_preserves_rational:
  fixes a q whole :: nat
  assumes "0 < q"
  shows "repeating_pair_value whole (real a / real q) \<in> \<rat>"
proof -
  let ?x = "real a / real q"
  obtain n p where pos: "0 < p" and period: "tail_period p n (source_digit ?x)"
    using rational_source_cycle[OF assms, of a] by auto
  have mask: "tail_period p n (threshold5_digit \<circ> source_digit ?x)"
    using period by (simp add: tail_period_def)
  note field = periodic_field_rational[OF mask_decimal mask pos]
  show ?thesis unfolding repeating_pair_value_def by (simp add: field)
qed

text \<open>One iteration of _cut_prefix appends the next threshold digit.
The same accumulator starts at zero at the returned cycle boundary.\<close>
primrec mask_word :: "digit_stream \<Rightarrow> nat \<Rightarrow> nat" where
  "mask_word x 0 = 0"
| "mask_word x (Suc n) = 10 * mask_word x n + x n"

lemma decimal_word_field:
  "prefix_field x n / 10 = real (mask_word x n) / 10^n"
proof (induction n)
  case 0 show ?case by (simp add: prefix_field_def)
next
  case (Suc n)
  have step: "prefix_field x (Suc n) = prefix_field x n + real (x n) / 10^n"
    by (simp add: prefix_field_def power_divide)
  show ?case unfolding step mask_word.simps power_Suc
    using Suc.IH by (simp add: field_simps; linarith)
qed

lemma decimal_cycle_field:
  assumes digits: "\<And>j. x j < 10" and cycle: "tail_period p n x" and pos: "0 < p"
  shows "field_value x / 10 =
    (real (mask_word x n) * (10^p-1) + real (mask_word (shifted_digits x n) p)) /
       (10^n * (10^p-1))"
proof -
  let ?y = "shifted_digits x n"
  have bound: "?y j < 10" for j using digits by (simp add: shifted_digits_def)
  have equal: "shifted_digits ?y p = ?y"
  proof (rule ext)
    fix k
    have h: "x ((n+k)+p) = x (n+k)" using cycle unfolding tail_period_def by simp
    show "shifted_digits ?y p k = ?y k" using h by (simp add: shifted_digits_def add_ac)
  qed
  have split: "field_value x / 10 =
    real (mask_word x n) / 10^n + (field_value ?y / 10) / 10^n"
    by (subst field_prefix_decomposition[where n=n and x=x, OF digits])
       (simp only: add_divide_distrib decimal_word_field power_divide; simp add: field_simps)
  have self: "field_value ?y / 10 =
    real (mask_word ?y p) / 10^p + (field_value ?y / 10) / 10^p"
    by (subst field_prefix_decomposition[where n=p and x="?y", OF bound])
       (simp only: equal add_divide_distrib decimal_word_field power_divide; simp add: field_simps)
  have gt: "(1::real) < 10^p" using pos by simp
  have ne: "(10::real)^p - 1 \<noteq> 0" using gt by linarith
  have solve: "field_value ?y / 10 = real (mask_word ?y p) / (10^p-1)"
    using self ne by (simp add: field_simps; linarith)
  have combine: "a / s + b / c / s = (a*c+b)/(s*c)" if "s \<noteq> 0" "c \<noteq> 0" for a b s c :: real
    using that by (simp add: field_simps)
  show ?thesis by (subst split, subst solve, rule combine) (simp, rule ne)
qed

theorem admitted_repeating_pair:
  fixes a q whole :: nat
  defines "x \<equiv> real a / real q"
  defines "bits \<equiv> threshold5_digit \<circ> source_digit x"
  assumes pos: "0 < q" and length: "0 < p" and returned: "tail_frac x (n+p) = tail_frac x n"
  shows "2 * (2*x - (99/10) * (real whole +
    (real (mask_word bits n) * (10^p-1) + real (mask_word (shifted_digits bits n) p)) /
      (10^n * (10^p-1)))) = repeating_pair_value whole x"
    and "repeating_pair_value whole x \<in> \<rat>"
proof -
  have same: "tail_frac x (i+p) = tail_frac x i" if "n \<le> i" for i
    using that by (induction i rule: nat_induct_at_least) (rule returned, simp add: tail_shift source_digit_def)
  have period: "tail_period p n bits"
    unfolding bits_def tail_period_def source_digit_def by (intro allI impI) (simp add: same)
  have bound: "bits i < 10" for i unfolding bits_def by (rule mask_decimal)
  show "2 * (2*x - (99/10) * (real whole +
    (real (mask_word bits n) * (10^p-1) + real (mask_word (shifted_digits bits n) p)) /
      (10^n * (10^p-1)))) = repeating_pair_value whole x"
    using decimal_cycle_field[OF bound period length] by (simp only: repeating_pair_value_def bits_def)
  show "repeating_pair_value whole x \<in> \<rat>" unfolding x_def by (rule repeating_pair_preserves_rational[OF pos])
qed


text \<open>The following arithmetic interface matches the checks on each
proposed decimal source step and pair response. Source-language execution
alignment remains a separate obligation.\<close>

lemma checked_source_step:
  fixes r q d r' :: nat
  assumes "0 < q" "r' < q" "d*q+r' = 10*r"
  shows "10*r div q = d" "10*r mod q = r'"
  unfolding assms(3)[symmetric] using assms(1,2)
  by (simp_all add: mult.commute)

lemma checked_pair_response:
  fixes xval whole basefactor cycle mask response :: real
  assumes "0 < cycle" "0 < basefactor"
    "response * (10 * (basefactor*cycle)) =
      40 * (basefactor*cycle) * xval - 198 * (whole*(basefactor*cycle)+mask)"
  shows "response = 2 * (2*xval - (99/10)*(whole + mask/(basefactor*cycle)))"
  using assms by (simp add: field_simps; linarith)

lemma checked_fixed_readout:
  fixes integer scale num den :: nat
  assumes "0 < scale" "0 < den" "num*scale = integer*den"
  shows "real num / real den = real integer / real scale"
  using assms(1,2) arg_cong[OF assms(3), of real] by (simp add: field_simps)

ML \<open>
val checked = @{thms checked_source_step checked_pair_response checked_fixed_readout admitted_repeating_pair repeating_pair_preserves_rational rational_two_pass rational_source_cycle};
val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
  then () else error "Untrusted remainder orbit";
\<close>
end
