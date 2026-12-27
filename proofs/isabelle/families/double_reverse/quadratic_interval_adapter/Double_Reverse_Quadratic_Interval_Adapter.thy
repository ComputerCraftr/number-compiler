theory Double_Reverse_Quadratic_Interval_Adapter
  imports Double_Reverse_Quadratic_Bridge.Double_Reverse_Quadratic_Bridge
begin

text \<open>Transport a certified enclosure through a positive scale without
expanding the scale. The cross inequalities remain explicit witness obligations.\<close>
lemma quadratic_scaled_interval_error:
  fixes q s e x L U :: real
  assumes positive: "0 < q"
    and enclosure: "L \<le> q*x" "q*x \<le> U"
    and cross: "q*(s-e) \<le> L" "U \<le> q*(s+e)"
  shows "\<bar>s-x\<bar> \<le> e"
proof -
  have low: "q*(s-e) \<le> q*x" by (rule order_trans[OF cross(1) enclosure(1)])
  have high: "q*x \<le> q*(s+e)" by (rule order_trans[OF enclosure(2) cross(2)])
  have "s-e \<le> x" "x \<le> s+e"
    by (rule mult_left_le_imp_le[OF low positive], rule mult_left_le_imp_le[OF high positive])
  then show ?thesis unfolding abs_le_iff by linarith
qed

lemma quadratic_scaled_square_interval_error:
  fixes q s e x L U :: real
  assumes positive: "0 < q" and lower: "0 \<le> L"
    and enclosure: "L \<le> q*x" "q*x \<le> U"
    and cross: "q^2*(s-e) \<le> L^2" "U^2 \<le> q^2*(s+e)"
  shows "\<bar>s-x^2\<bar> \<le> e"
proof -
  have nonnegative: "0 \<le> q*x" using lower enclosure(1) by linarith
  have sq: "L^2 \<le> (q*x)^2" "(q*x)^2 \<le> U^2"
    by (rule power_mono[OF enclosure(1) lower],
        rule power_mono[OF enclosure(2) nonnegative])
  have squared: "L^2 \<le> q^2*x^2" "q^2*x^2 \<le> U^2"
    using sq by (simp_all only: power_mult_distrib)
  have scale: "0 < q^2" by (rule zero_less_power[OF positive])
  show ?thesis by (rule quadratic_scaled_interval_error[OF scale squared cross])
qed

ML \<open>
  val checked = @{thms quadratic_scaled_interval_error quadratic_scaled_square_interval_error};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic interval adapter";
\<close>
end
