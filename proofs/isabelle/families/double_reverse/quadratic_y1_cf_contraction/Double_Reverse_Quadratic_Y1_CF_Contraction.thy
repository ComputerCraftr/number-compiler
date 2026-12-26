theory Double_Reverse_Quadratic_Y1_CF_Contraction
  imports Double_Reverse_Quadratic_Y1_CF.Double_Reverse_Quadratic_Y1_CF
begin

lemma y1_cf_complete_after_first: "1 < y1_cf_complete (Suc n)"
  using one_less_inverse[OF y1_cf_remainder_positive[of n] frac_lt_1[of "y1_cf_complete n"]]
  by simp

lemma y1_cf_positive_coefficient: "1 \<le> y1_cf_coefficient (Suc n)"
  unfolding y1_cf_coefficient_def le_floor_iff
  using y1_cf_complete_after_first[of n] by simp

lemma y1_cf_two_step:
  "y1_cf_complete n = of_int (y1_cf_coefficient n) +
    y1_cf_complete (n+2) /
      (of_int (y1_cf_coefficient (n+1))*y1_cf_complete (n+2)+1)"
proof -
  let ?u = "y1_cf_complete (n+2)"
  let ?b = "of_int (y1_cf_coefficient (n+1)) :: real"
  have u_after: "1 < ?u" using y1_cf_complete_after_first[of "Suc n"] by simp
  have u: "0 < ?u" using u_after by linarith
  have b: "1 \<le> ?b" using y1_cf_positive_coefficient[of n] by simp
  have den: "0 < ?b*?u+1" using u b by (intro add_pos_pos mult_pos_pos) auto
  have u_ne: "?u \<noteq> 0" using u by simp
  have den_ne: "?b*?u+1 \<noteq> 0" using den by simp
  have bpos: "0 < ?b" using b by linarith
  have inner: "0 < ?b+inverse ?u" using bpos u by (intro add_pos_pos) simp_all
  have inner_ne: "?b+inverse ?u \<noteq> 0" using inner by simp
  have identity: "inverse (?b+inverse ?u) = ?u/(?b*?u+1)"
    using u_ne den_ne inner_ne by (simp add: inverse_eq_divide field_simps)
  have successor_eq: "y1_cf_complete (n+1) = ?b+inverse ?u"
    using y1_cf_step[of "Suc n"] by simp
  have current: "y1_cf_complete n = of_int (y1_cf_coefficient n) +
      inverse (y1_cf_complete (n+1))"
    using y1_cf_step[of n] by simp
  show ?thesis using current unfolding successor_eq identity .
qed

lemma cf_pair_difference:
  fixes u v b :: real
  assumes du: "b*u+1 \<noteq> 0" and dv: "b*v+1 \<noteq> 0"
  shows "u/(b*u+1) - v/(b*v+1) = (u-v)/((b*u+1)*(b*v+1))"
proof -
  have cancel: "u*(b*v+1) - v*(b*u+1) = u-v"
    by (simp add: algebra_simps)
  show ?thesis by (simp only: diff_frac_eq[OF du dv] cancel)
qed

lemma y1_cf_pair_contraction:
  assumes first: "y1_cf_coefficient n = y1_cf_coefficient m"
    and second: "y1_cf_coefficient (n+1) = y1_cf_coefficient (m+1)"
  shows "\<bar>y1_cf_complete n-y1_cf_complete m\<bar> \<le>
    (1/4)*\<bar>y1_cf_complete (n+2)-y1_cf_complete (m+2)\<bar>"
proof -
  let ?b = "of_int (y1_cf_coefficient (n+1)) :: real"
  let ?u = "y1_cf_complete (n+2)"
  let ?v = "y1_cf_complete (m+2)"
  let ?du = "?b*?u+1"
  let ?dv = "?b*?v+1"
  have b: "1 \<le> ?b" using y1_cf_positive_coefficient[of n] by simp
  have u_after: "1 < ?u" using y1_cf_complete_after_first[of "Suc n"] by simp
  have v_after: "1 < ?v" using y1_cf_complete_after_first[of "Suc m"] by simp
  have u: "1 \<le> ?u" using u_after by linarith
  have v: "1 \<le> ?v" using v_after by linarith
  have bu: "1 \<le> ?b*?u"
  proof -
    have "(1::real)*1 \<le> ?b*?u" by (rule mult_mono[OF b u]) (use b in auto)
    then show ?thesis by simp
  qed
  have bv: "1 \<le> ?b*?v"
  proof -
    have "(1::real)*1 \<le> ?b*?v" by (rule mult_mono[OF b v]) (use b in auto)
    then show ?thesis by simp
  qed
  have du: "2 \<le> ?du" and dv: "2 \<le> ?dv" using bu bv by auto
  have den: "4 \<le> ?du*?dv"
  proof -
    have "(2::real)*2 \<le> ?du*?dv" by (rule mult_mono[OF du dv]) (use du in auto)
    then show ?thesis by simp
  qed
  have denpos: "0 < ?du*?dv" using den by linarith
  have du_ne: "?du \<noteq> 0" and dv_ne: "?dv \<noteq> 0" using du dv by auto
  have algebra: "?u/?du - ?v/?dv = (?u-?v)/(?du*?dv)"
    by (rule cf_pair_difference[OF du_ne dv_ne])
  have fraction: "\<bar>?u-?v\<bar>/(?du*?dv) \<le> (1/4)*\<bar>?u-?v\<bar>"
  proof -
    have "\<bar>?u-?v\<bar>/(?du*?dv) \<le> \<bar>?u-?v\<bar>/4"
      by (rule frac_le[OF abs_ge_zero order_refl _ den]) simp
    then show ?thesis by (simp only: divide_inverse mult.commute mult_1_left mult_1_right)
  qed
  have relation: "y1_cf_complete n-y1_cf_complete m = ?u/?du - ?v/?dv"
    using y1_cf_two_step[of n] y1_cf_two_step[of m] first second by simp
  show ?thesis unfolding relation algebra abs_divide
    using fraction denpos by simp
qed

lemma y1_cf_common_first_bound:
  assumes "y1_cf_coefficient n = y1_cf_coefficient m"
  shows "\<bar>y1_cf_complete n-y1_cf_complete m\<bar> \<le> 1"
  using y1_cf_coefficient_bounds[of n] y1_cf_coefficient_bounds[of m] assms
  unfolding abs_le_iff by linarith

lemma y1_cf_equal_tail_distance:
  assumes same: "\<And>j. y1_cf_coefficient (n+j) = y1_cf_coefficient (m+j)"
  shows "\<bar>y1_cf_complete n-y1_cf_complete m\<bar> \<le> (1/4::real)^k"
  using same
proof (induction k arbitrary: n m)
  case 0
  have first: "y1_cf_coefficient n = y1_cf_coefficient m"
    using "0.prems"[of 0] by simp
  show ?case using y1_cf_common_first_bound[OF first] by simp
next
  case (Suc k)
  have shifted: "y1_cf_coefficient ((n+2)+j) = y1_cf_coefficient ((m+2)+j)" for j
    using Suc.prems[of "2+j"] by (simp add: add.assoc)
  have tail: "\<bar>y1_cf_complete (n+2)-y1_cf_complete (m+2)\<bar> \<le> (1/4::real)^k"
    by (rule Suc.IH[OF shifted])
  have pair: "\<bar>y1_cf_complete n-y1_cf_complete m\<bar> \<le>
      (1/4)*\<bar>y1_cf_complete (n+2)-y1_cf_complete (m+2)\<bar>"
    by (rule y1_cf_pair_contraction) (use Suc.prems[of 0] Suc.prems[of 1] in simp_all)
  have scaled: "(1/4::real)*\<bar>y1_cf_complete (n+2)-y1_cf_complete (m+2)\<bar> \<le>
      (1/4)*(1/4)^k" by (rule mult_left_mono[OF tail]) simp
  show ?case using order_trans[OF pair scaled] by (simp add: power_Suc mult.commute)
qed

theorem y1_cf_equal_coefficient_tails:
  assumes same: "\<And>j. y1_cf_coefficient (n+j) = y1_cf_coefficient (m+j)"
  shows "y1_cf_complete n = y1_cf_complete m"
proof -
  have limit: "(\<lambda>k. (1/4::real)^k) \<longlonglongrightarrow> 0"
    by (rule LIMSEQ_power_zero) simp
  have distance: "\<bar>y1_cf_complete n-y1_cf_complete m\<bar> \<le> 0"
    by (rule LIMSEQ_le_const[OF limit]) (intro exI[of _ 0] allI impI; rule y1_cf_equal_tail_distance[OF same])
  show ?thesis using distance by simp
qed

corollary y1_cf_periodic_coefficients_repeat_quotient:
  assumes periodic: "\<And>j. n \<le> j \<Longrightarrow> y1_cf_coefficient (j+p) = y1_cf_coefficient j"
  shows "y1_cf_complete (n+p) = y1_cf_complete n"
proof (rule y1_cf_equal_coefficient_tails)
  fix j
  have "y1_cf_coefficient ((n+j)+p) = y1_cf_coefficient (n+j)"
    by (rule periodic) simp
  then show "y1_cf_coefficient ((n+p)+j) = y1_cf_coefficient (n+j)"
    by (simp add: add.assoc add.commute add.left_commute)
qed

ML \<open>
  val checked = @{thms y1_cf_complete_after_first y1_cf_positive_coefficient y1_cf_two_step
    y1_cf_pair_contraction y1_cf_common_first_bound y1_cf_equal_tail_distance y1_cf_equal_coefficient_tails
    y1_cf_periodic_coefficients_repeat_quotient};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 continued-fraction contraction";
\<close>
end
