theory Fermat_Annihilator_Composite
  imports "HOL-Number_Theory.Residues" "HOL-Number_Theory.Mod_Exp"
begin

text \<open>A source-bound annihilator need not be a minimal order.  A prime
candidate would force the same base to be annihilated by the gcd of that
exponent and the candidate's Fermat exponent.\<close>

theorem annihilator_contradicts_prime:
  fixes n a e :: nat
  assumes unit: "coprime n a"
    and annihilator: "[a ^ e = 1] (mod n)"
    and distinction: "\<not> [a ^ gcd e (n - 1) = 1] (mod n)"
  shows "\<not> prime n"
proof
  assume prime: "prime n"
  have nonzero: "\<not> n dvd a"
  proof
    assume divides: "n dvd a"
    have "n = 1"
      by (rule coprime_common_divisor_nat[OF unit dvd_refl divides])
    with prime_gt_1_nat[OF prime] show False by simp
  qed
  have terminal: "[a ^ (n - 1) = 1] (mod n)"
    by (rule fermat_theorem[OF prime nonzero])
  have first: "ord n a dvd e" using annihilator ord_divides by blast
  have second: "ord n a dvd n - 1" using terminal ord_divides by blast
  have "ord n a dvd gcd e (n - 1)" by (rule gcd_greatest[OF first second])
  then have "[a ^ gcd e (n - 1) = 1] (mod n)"
    using ord_divides by blast
  with distinction show False by contradiction
qed

text \<open>The executable verifier receives this fixed source exponent.  The
calculation uses the proved binary modular-power equations; it does not
assume that the annihilator is the least order.\<close>

lemma fermat_six_preissued_annihilator:
  "coprime (18446744073709551617::nat) 3 \<and>
   [(3::nat) ^ 10293904460540160 = 1] (mod 18446744073709551617) \<and>
   \<not> [(3::nat) ^ gcd 10293904460540160 (18446744073709551617 - 1) = 1]
       (mod 18446744073709551617)"
proof -
  have unit: "coprime (18446744073709551617::nat) 3"
    by (simp add: coprime_iff_gcd_eq_1 gcd_nat.simps)
  have common: "gcd (10293904460540160::nat) (18446744073709551617 - 1) = 256"
    by (simp add: gcd_nat.simps)
  have annihilator: "mod_exp (3::nat) 10293904460540160 18446744073709551617 = 1"
    by simp
  have distinction: "mod_exp (3::nat) 256 18446744073709551617 = 3670560820241752585"
    by simp
  show ?thesis
    by (simp only: cong_power_nat_code common annihilator distinction unit) simp
qed

theorem fermat_six_preissued_annihilator_composite:
  "\<not> prime ((2::nat) ^ 64 + 1)"
proof -
  have composite: "\<not> prime (18446744073709551617::nat)"
    using fermat_six_preissued_annihilator annihilator_contradicts_prime by blast
  have modulus: "(2::nat) ^ 64 + 1 = 18446744073709551617" by simp
  show ?thesis by (subst modulus, rule composite)
qed

ML \<open>
  val checked = @{thms annihilator_contradicts_prime
    fermat_six_preissued_annihilator fermat_six_preissued_annihilator_composite};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Fermat annihilator proof depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Fermat annihilator proof" else ();
\<close>

end
