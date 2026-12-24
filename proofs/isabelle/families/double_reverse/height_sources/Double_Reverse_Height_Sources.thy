theory Double_Reverse_Height_Sources
  imports Double_Reverse_Height_Scale.Double_Reverse_Height_Scale
begin

lemma show_2004: "(1002::nat)*2=2004" by simp
lemma show_1002: "(3::nat)+999=1002" by simp
lemma show_1002': "(2::nat)+1000=1002" by simp
lemma show_thousand: "(10::nat)^3=1000" by simp
lemma show_hundred: "(10::nat)^2=100" by simp

lemma bracket_transfer:
  fixes z d f :: nat
  assumes scale: "d*f = 10^1002" and lo: "d*z \<le> bracket_T" and hi: "bracket_T+1 \<le> d*(z+1)"
  shows "z^2 < 2*f^2 \<and> 2*f^2 < (z+1)^2"
proof -
  have scale2: "2*10^2004 = d^2 * (2*f^2)"
    using arg_cong[OF scale, of "\<lambda>x. x^2"]
    by (simp only: power_mult_distrib power_mult[symmetric] show_2004 mult.left_commute)
  have l: "(d*z)^2 < 2*10^2004" by (rule le_less_trans[OF power_mono[OF lo] common_bracket[THEN conjunct1]]) simp
  have h: "2*10^2004 < (d*(z+1))^2" by (rule less_le_trans[OF common_bracket[THEN conjunct2] power_mono[OF hi]]) simp
  show ?thesis using l h by (simp only: scale2 power_mult_distrib mult_less_cancel1; blast)
qed

lemma scale999: "(1000::nat)*10^999 = 10^1002"
  using power_add[of "10::nat" 3 999] by (simp only: show_1002 show_thousand)

lemma scale1000: "(100::nat)*10^1000 = 10^1002"
  using power_add[of "10::nat" 2 1000] by (simp only: show_1002' show_hundred)

lemma source_root:
  "0 < witness0_S \<and> witness0_S^2 < 2*witness0_F^2 \<and> 2*witness0_F^2 < (witness0_S+1)^2"
proof -
  have bracket: "nat witness0_S ^ 2 < 2 * (10^1000)^2 \<and> 2 * (10^1000)^2 < (nat witness0_S + 1)^2"
    by (rule bracket_transfer[OF scale1000]; simp add: witness0_S_def bracket_T_def)
  have pos: "0 < witness0_S" by (simp add: witness0_S_def)
  have n: "int (nat witness0_S) = witness0_S" using pos by simp
  have cast: "int a < int b" if "a<b" for a b using that by simp
  show ?thesis using cast[OF bracket[THEN conjunct1]] cast[OF bracket[THEN conjunct2]] pos
    by (simp only: witness0_F_def n of_nat_power of_nat_add of_nat_mult of_nat_numeral of_nat_1)
qed

text \<open>Changing the final digit of the common literal from 2 to 3 is
excluded by the already checked strict upper bracket.\<close>
lemma witness0_last_digit_mutation_rejected:
  "\<not> ((witness0_S + 1)^2 < 2*witness0_F^2)"
  using source_root by linarith

lemma witness0_root: "0 < witness0_S \<and> witness0_S^2 < 2*witness0_F^2 \<and> 2*witness0_F^2 < (witness0_S+1)^2"
  using source_root by (simp only: witness0_S_def witness0_F_def witness0_S_def witness0_F_def)

lemma show_factor_0: "(1000::nat)*2^0=1000" by simp
lemma witness0_scaled: "witness0_Z^2 < 2*(2^0*10^999)^2 \<and> 2*(2^0*10^999)^2 < (witness0_Z+1)^2"
proof -
  have scale: "(1000::nat)*(2^0*10^999) = 10^1002"
    using scale999 by (simp only: mult.assoc[symmetric] show_factor_0)
  show ?thesis by (rule bracket_transfer[OF scale]; simp add: witness0_Z_def bracket_T_def)
qed

lemma witness1_root: "0 < witness1_S \<and> witness1_S^2 < 2*witness1_F^2 \<and> 2*witness1_F^2 < (witness1_S+1)^2"
  using source_root by (simp only: witness1_S_def witness1_F_def witness0_S_def witness0_F_def)

lemma show_factor_1: "(500::nat)*2^1=1000" by simp
lemma witness1_scaled: "witness1_Z^2 < 2*(2^1*10^999)^2 \<and> 2*(2^1*10^999)^2 < (witness1_Z+1)^2"
proof -
  have scale: "(500::nat)*(2^1*10^999) = 10^1002"
    using scale999 by (simp only: mult.assoc[symmetric] show_factor_1)
  show ?thesis by (rule bracket_transfer[OF scale]; simp add: witness1_Z_def bracket_T_def)
qed

lemma witness2_root: "0 < witness2_S \<and> witness2_S^2 < 2*witness2_F^2 \<and> 2*witness2_F^2 < (witness2_S+1)^2"
  using source_root by (simp only: witness2_S_def witness2_F_def witness0_S_def witness0_F_def)

lemma show_factor_2: "(250::nat)*2^2=1000" by simp
lemma witness2_scaled: "witness2_Z^2 < 2*(2^2*10^999)^2 \<and> 2*(2^2*10^999)^2 < (witness2_Z+1)^2"
proof -
  have scale: "(250::nat)*(2^2*10^999) = 10^1002"
    using scale999 by (simp only: mult.assoc[symmetric] show_factor_2)
  show ?thesis by (rule bracket_transfer[OF scale]; simp add: witness2_Z_def bracket_T_def)
qed

lemma witness3_root: "0 < witness3_S \<and> witness3_S^2 < 2*witness3_F^2 \<and> 2*witness3_F^2 < (witness3_S+1)^2"
  using source_root by (simp only: witness3_S_def witness3_F_def witness0_S_def witness0_F_def)

lemma show_factor_3: "(125::nat)*2^3=1000" by simp
lemma witness3_scaled: "witness3_Z^2 < 2*(2^3*10^999)^2 \<and> 2*(2^3*10^999)^2 < (witness3_Z+1)^2"
proof -
  have scale: "(125::nat)*(2^3*10^999) = 10^1002"
    using scale999 by (simp only: mult.assoc[symmetric] show_factor_3)
  show ?thesis by (rule bracket_transfer[OF scale]; simp add: witness3_Z_def bracket_T_def)
qed

ML \<open>
  val checked = @{thms witness0_last_digit_mutation_rejected witness0_root witness1_root witness2_root witness3_root
       witness0_scaled witness1_scaled witness2_scaled witness3_scaled};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source brackets";
\<close>
end
