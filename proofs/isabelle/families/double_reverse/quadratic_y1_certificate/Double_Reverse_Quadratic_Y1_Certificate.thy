theory Double_Reverse_Quadratic_Y1_Certificate
  imports Double_Reverse_Quadratic_Y1_Third_Minor.Double_Reverse_Quadratic_Y1_Third_Minor
    Double_Reverse_Quadratic_General_Sound.Double_Reverse_Quadratic_General_Sound
    Double_Reverse_Height_Assembly.Double_Reverse_Height_Assembly
begin

lemma y1_height_square: "((10::real)^332)^2 = 10^664"
  by (rule trans[OF power_mult[symmetric]], rule arg_cong[where f="power (10::real)"]) simp

lemma y1_real_first:
  "6*((10::real)^332)^2 \<le> of_int y1_g00"
proof -
  have cast: "(of_int (6*10^664) :: real) \<le> of_int y1_g00" by (rule of_int_le_iff[THEN iffD2, OF y1_first_minor])
  show ?thesis using cast by (simp only: y1_height_square of_int_mult of_int_power of_int_numeral)
qed

lemma y1_real_second:
  "6*((10::real)^332)^2*of_int y1_g00 \<le> of_int y1_delta2"
proof -
  have cast: "(of_int (6*10^664*y1_g00) :: real) \<le> of_int y1_delta2" by (rule of_int_le_iff[THEN iffD2, OF y1_second_minor])
  show ?thesis using cast by (simp only: y1_height_square of_int_mult of_int_power of_int_numeral)
qed

lemmas y1_symmetric_third = y1_third_minor[unfolded
  dot_commute[where a=y1_u10 and b=y1_u11 and c=y1_u12 and d=y1_u00 and e=y1_u01 and f=y1_u02]
  dot_commute[where a=y1_u20 and b=y1_u21 and c=y1_u22 and d=y1_u00 and e=y1_u01 and f=y1_u02]
  dot_commute[where a=y1_u20 and b=y1_u21 and c=y1_u22 and d=y1_u10 and e=y1_u11 and f=y1_u12]
  symmetric_gram_det]

text \<open>The checker gives bounded quadratic non-relation. It does not
state transcendence or rule out coefficients beyond the stated height.\<close>
theorem y1_bounded_quadratic_nonrelation:
  fixes A B D :: int
  assumes bounds: "\<bar>of_int A\<bar> \<le> (10::real)^332" "\<bar>of_int B\<bar> \<le> (10::real)^332" "\<bar>of_int D\<bar> \<le> (10::real)^332"
    and relation: "of_int A+of_int B*(quadratic_seed_output 1 0 2)+of_int D*(quadratic_seed_output 1 0 2)^2=0"
  shows "A=0 \<and> B=0 \<and> D=0"
proof -
  let ?H = "(10::real)^332"
  have approximation: "\<bar>of_int y1_S-of_int y1_F*(quadratic_seed_output 1 0 2)\<bar>+
    \<bar>of_int y1_K-of_int y1_F*(quadratic_seed_output 1 0 2)^2\<bar> \<le> (31/20::real)"
    using y1_total_approximation by (simp add: field_simps)
  have hp: "0 < ?H" by (rule zero_less_power) simp
  have ep: "(0::real) \<le> 31/20" by simp
  have err: "\<bar>of_int A*of_int y1_F+of_int B*of_int y1_S+of_int D*of_int y1_K\<bar> \<le> (31/20)*?H"
    by (rule quadratic_relation_error[where Y="quadratic_seed_output 1 0 2" and e="31/20",
      OF hp ep bounds(2,3) approximation relation])
  have threshold_positive: "0 < 6*?H^2" by (intro mult_pos_pos zero_less_power hp; simp)
  have first_positive: "0 < (of_int y1_g00 :: real)"
    by (rule less_le_trans[OF threshold_positive y1_real_first])
  have second_positive: "0 < (of_int y1_delta2 :: real)"
    by (rule less_le_trans[OF mult_pos_pos[OF threshold_positive first_positive] y1_real_second])
  have le: "(of_int m::real) \<le> of_int n" if "m \<le> n" for m n using that by simp
  note casts = y1_g00_def y1_g01_def y1_g11_def y1_delta2_def y1_w0_def y1_w1_def
    height_dot_def of_int_add of_int_diff of_int_mult of_int_power of_int_numeral
  show ?thesis
    apply (rule quadratic_checker_height_general[where F="of_int y1_F" and S="of_int y1_S" and K="of_int y1_K" and H="?H" and c="6" and e="31/20",
      OF y1_det_unit[unfolded y1_det_def det_three_def] hp])
    apply (simp only: power2_eq_square; rule first_positive[unfolded casts])
    apply (simp only: power2_eq_square; rule second_positive[unfolded casts])
    apply simp
    apply (simp add: power2_eq_square field_simps)
    apply (simp only: power2_eq_square; rule y1_real_first[unfolded casts power2_eq_square])
    apply (simp only: power2_eq_square; rule y1_real_second[unfolded casts power2_eq_square])
    apply (simp only: y1_height_square; simp only: power2_eq_square; rule le[OF y1_symmetric_third, unfolded casts])
    apply (rule bounds(1))
    apply (rule bounds(2))
    apply (rule bounds(3))
    apply (rule err)
    done
qed

ML \<open>
  val checked = @{thms y1_third_minor y1_real_first y1_real_second y1_symmetric_third y1_bounded_quadratic_nonrelation};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 quadratic certificate";
\<close>
end
