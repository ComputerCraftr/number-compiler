theory Double_Reverse_Terminating
  imports Double_Reverse_Fractional_Carry.Double_Reverse_Exact_Seeds Complex_Main
begin

text \<open>The public evaluator selects this branch when the reduced denominator
contains only factors two and five. Its integer owner supplies the physical
orbit, and the original scale stays fixed at every admitted even tick. The
statement is conditional on the implementation-to-orbit alignment.\<close>

definition marked_readout :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "marked_readout orbit places tick = real (orbit tick) / 10^places"

lemma marked_readout_rational:
  "marked_readout orbit places tick \<in> \<rat>"
  by (simp add: marked_readout_def)

lemma fixed_scale_admits:
  fixes b c :: nat
  shows "(2::nat)^b * 5^c dvd 10^max b c"
proof -
  have factor: "(10::nat) = 2*5" by simp
  show ?thesis unfolding factor power_mult_distrib
    by (intro mult_dvd_mono le_imp_power_dvd) simp_all
qed

lemma fixed_scale_represents:
  fixes q a places :: nat
  assumes "0 < q" "q dvd 10^places"
  shows "real (a * (10^places div q)) / 10^places = real a / real q"
proof -
  have e: "real (10^places div q) * real q = (10::real)^places"
    by (simp only: of_nat_mult[symmetric] dvd_div_mult_self[OF assms(2)] of_nat_power of_nat_numeral)
  show ?thesis using assms(1) e by (simp add: field_simps mult.assoc)
qed

lemma terminating_even_value:
  assumes owner: "result = marked_readout orbit places (2*k)"
  shows "result \<in> \<rat>"
  using owner marked_readout_rational by simp

lemma terminating_zero_tick:
  assumes "orbit 0 = m"
  shows "marked_readout orbit places 0 = real m / 10^places"
  using assms by (simp add: marked_readout_def)

lemma terminating_fixed_marker_digit:
  fixes orbit :: "nat \<Rightarrow> nat"
  shows "(10^shift * orbit tick div 10^(shift+position)) mod 10 =
    (orbit tick div 10^position) mod 10"
  by (rule decimal_shift_digit)

lemma terminating_zero_owner:
  assumes "orbit tick = 0"
  shows "marked_readout orbit places tick = 0"
  using assms by (simp add: marked_readout_def)

ML \<open>
  val checked = @{thms fixed_scale_admits fixed_scale_represents marked_readout_rational terminating_even_value terminating_zero_tick
    terminating_fixed_marker_digit terminating_zero_owner};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted terminating marker";
\<close>
end
