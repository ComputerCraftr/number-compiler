theory Double_Reverse_Quadratic_Y1_Third_Minor
  imports Double_Reverse_Quadratic_Y1_Approx.Double_Reverse_Quadratic_Y1_Approx
    Double_Reverse_Quadratic_Y1_Det.Double_Reverse_Quadratic_Y1_Det
begin

lemma y1_third_minor:
  "6*10^664*y1_delta2 \<le>
    det_three (height_dot y1_F y1_S y1_K y1_u00 y1_u01 y1_u02 y1_u00 y1_u01 y1_u02)
      (height_dot y1_F y1_S y1_K y1_u00 y1_u01 y1_u02 y1_u10 y1_u11 y1_u12)
      (height_dot y1_F y1_S y1_K y1_u00 y1_u01 y1_u02 y1_u20 y1_u21 y1_u22)
      (height_dot y1_F y1_S y1_K y1_u10 y1_u11 y1_u12 y1_u00 y1_u01 y1_u02)
      (height_dot y1_F y1_S y1_K y1_u10 y1_u11 y1_u12 y1_u10 y1_u11 y1_u12)
      (height_dot y1_F y1_S y1_K y1_u10 y1_u11 y1_u12 y1_u20 y1_u21 y1_u22)
      (height_dot y1_F y1_S y1_K y1_u20 y1_u21 y1_u22 y1_u00 y1_u01 y1_u02)
      (height_dot y1_F y1_S y1_K y1_u20 y1_u21 y1_u22 y1_u10 y1_u11 y1_u12)
      (height_dot y1_F y1_S y1_K y1_u20 y1_u21 y1_u22 y1_u20 y1_u21 y1_u22)"
proof -
  have unit: "det_three y1_u00 y1_u01 y1_u02 y1_u10 y1_u11 y1_u12 y1_u20 y1_u21 y1_u22 = 1 \<or>
    det_three y1_u00 y1_u01 y1_u02 y1_u10 y1_u11 y1_u12 y1_u20 y1_u21 y1_u22 = -1"
    using y1_det_unit by (simp only: y1_det_def)
  have floor: "(1+86^2)*y1_F^2 \<le> det_three
      (height_dot y1_F y1_S y1_K y1_u00 y1_u01 y1_u02 y1_u00 y1_u01 y1_u02)
      (height_dot y1_F y1_S y1_K y1_u00 y1_u01 y1_u02 y1_u10 y1_u11 y1_u12)
      (height_dot y1_F y1_S y1_K y1_u00 y1_u01 y1_u02 y1_u20 y1_u21 y1_u22)
      (height_dot y1_F y1_S y1_K y1_u10 y1_u11 y1_u12 y1_u00 y1_u01 y1_u02)
      (height_dot y1_F y1_S y1_K y1_u10 y1_u11 y1_u12 y1_u10 y1_u11 y1_u12)
      (height_dot y1_F y1_S y1_K y1_u10 y1_u11 y1_u12 y1_u20 y1_u21 y1_u22)
      (height_dot y1_F y1_S y1_K y1_u20 y1_u21 y1_u22 y1_u00 y1_u01 y1_u02)
      (height_dot y1_F y1_S y1_K y1_u20 y1_u21 y1_u22 y1_u10 y1_u11 y1_u12)
      (height_dot y1_F y1_S y1_K y1_u20 y1_u21 y1_u22 y1_u20 y1_u21 y1_u22)"
  proof (rule quadratic_third_minor_floor[OF unit, where B=86])
    show "(0::int) \<le> 86" by simp
    show "86*y1_F \<le> \<bar>y1_K\<bar>" by (rule y1_second_coordinate_floor)
    show "0 \<le> y1_F" unfolding y1_F_def by (rule zero_le_power) simp
  qed
  have fp: "y1_F = (10::int)^997" by (simp only: y1_F_def)
  have pow: "((10::int)^997)^2 = 10^1994"
    by (rule trans[OF power_mult[symmetric]], rule arg_cong[where f="power (10::int)"]) simp
  have factor: "(1+86^2::int) = 7397" by simp
  have nonneg: "(0::int) \<le> 6*10^664" by (intro mult_nonneg_nonneg zero_le_power; simp)
  have budget: "6*10^664*y1_delta2 \<le> (1+86^2)*y1_F^2"
    by (simp only: factor fp pow; rule order_trans[OF mult_left_mono[OF y1_second_minor_limit nonneg] y1_third_budget])
  show ?thesis by (rule order_trans[OF budget floor])
qed

ML \<open>
  val checked = @{thms y1_third_minor y1_det_unit y1_second_minor_limit
    y1_second_coordinate_floor y1_third_budget quadratic_third_minor_floor};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 third minor";
\<close>
end
