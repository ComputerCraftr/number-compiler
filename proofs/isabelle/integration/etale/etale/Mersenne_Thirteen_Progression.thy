theory Mersenne_Thirteen_Progression
  imports Special_Factor_Progressions
begin

text \<open>A prime divisor of 8191 is 1 modulo 26. Up to its square root
there are three possible divisors. Their exact remainders rule out each one.
The computation establishes one fixed candidate and uses no recurrence.\<close>

lemma mersenne_thirteen_progression_slots:
  fixes q :: nat
  assumes "prime q" "q dvd 2^13 - 1" "q^2 \<le> 2^13 - 1"
  shows "q = 27 \<or> q = 53 \<or> q = 79"
proof -
  have small: "\<And>d::nat. d dvd 13 \<Longrightarrow> d^2 \<le> 13 \<Longrightarrow> d = 1"
  proof -
    fix d :: nat
    assume d: "d dvd 13" "d^2 \<le> 13"
    have "d^2 < (4::nat)^2" using d(2) by (simp; arith)
    then have "d < 4" using power_less_imp_less_base by blast
    then have "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3" by arith
    with d(1) show "d = 1" by auto
  qed
  have p: "prime (13::nat)" using small by (simp add: prime_divisor_sqrt)
  have odd: "odd (13::nat)" by simp
  have progression: "26 dvd q - 1"
    using mersenne_prime_factor_progression[OF p odd assms(1,2)] by simp
  have qmin: "2 \<le> q" using assms(1) prime_ge_2_nat by blast
  have squared: "q^2 < (91::nat)^2" using assms(3) by (simp; arith)
  have "q < 91" using power_less_imp_less_base[OF squared] by simp
  then have qmax: "q \<le> 90" by simp
  show ?thesis using progression qmin qmax
    by (auto simp: dvd_def; presburger)
qed

lemma mersenne_thirteen_source_prime: "prime ((2::nat)^13 - 1)"
proof -
  have N: "(2::nat)^13 - 1 = 8191" by simp
  have "\<not> (\<exists>q::nat. prime q \<and> q dvd 2^13 - 1 \<and> q^2 \<le> 2^13 - 1)"
  proof
    assume "\<exists>q::nat. prime q \<and> q dvd 2^13 - 1 \<and> q^2 \<le> 2^13 - 1"
    then obtain q :: nat where q: "prime q" "q dvd 2^13 - 1" "q^2 \<le> 2^13 - 1" by blast
    have slots: "q = 27 \<or> q = 53 \<or> q = 79"
      by (rule mersenne_thirteen_progression_slots[OF q])
    with q(2) show False by (auto simp: N)
  qed
  moreover have "(2::nat)^13 - 1 \<noteq> 0" "(2::nat)^13 - 1 \<noteq> 1" by simp_all
  ultimately show ?thesis
    using prime_prime_factor_sqrt[of "(2::nat)^13 - 1"] by blast
qed

ML \<open>
  val checked = @{thms mersenne_thirteen_progression_slots mersenne_thirteen_source_prime};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "M13 divisor progression has an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
