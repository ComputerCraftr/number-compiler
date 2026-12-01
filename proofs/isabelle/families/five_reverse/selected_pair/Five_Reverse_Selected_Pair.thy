theory Five_Reverse_Selected_Pair
  imports Five_Reverse.Five_Reverse_Point_Receiving Five_Reverse.Five_Reverse_Bounds
begin

text \<open>The physical multiply seam retains both incoming head digits.
The results are exact for each admissible decimal leading pair.\<close>

lemma five_reversed_source_low_pair:
  fixes tail :: "nat list" and d h :: nat
  assumes digits: "list_all (\<lambda>x. x < 10) (tail @ [d,h])"
    and high: "h > 0"
  defines "n \<equiv> decimal_lsd_value (tail @ [d,h])"
  shows "five_reverse_step n mod 100 = 5*h + 50*(d mod 2)"
proof -
  have reverse: "decimal_reverse n = decimal_lsd_value (h # d # rev tail)"
    using decimal_reverse_lsd_value[OF digits] high
    by (simp add: n_def)
  have bounds: "h < 10" "d < 10" using digits by auto
  have folded: "d = 2 * (d div 2) + d mod 2"
    by (simp add: mult.commute)
  have expansion: "5 * (h + 10*d + 100*decimal_lsd_value (rev tail)) =
    100 * (d div 2 + 5 * decimal_lsd_value (rev tail)) + (5*h + 50*(d mod 2))"
    using folded by arith
  have parity: "d mod 2 < 2" by simp
  have small: "5*h + 50*(d mod 2) < 100" using bounds parity by arith
  have prod: "(5 * (h + 10*d + 100*decimal_lsd_value (rev tail))) mod 100 =
      5*h + 50*(d mod 2)"
    unfolding expansion mod_mult_self4 using small by simp
  show ?thesis using prod reverse
    by (simp add: five_reverse_step_def algebra_simps)
qed

lemma five_head_pair_seam:
  fixes h d :: nat
  assumes "1 \<le> h" "h < 10" "d < 10"
  defines "low \<equiv> 5*h + 50*(d mod 2)"
  shows "low < 100"
    "(low mod 10 = 0) = (h mod 2 = 0)"
    "low mod 10 \<noteq> 0 \<Longrightarrow> low mod 10 = 5"
    "low mod 10 = 0 \<Longrightarrow> 1 \<le> low div 10 \<and> low div 10 < 10"
proof -
  have choices: "h = 1 \<or> h = 2 \<or> h = 3 \<or> h = 4 \<or> h = 5 \<or> h = 6 \<or> h = 7 \<or> h = 8 \<or> h = 9"
    using assms by arith
  have parity: "d mod 2 = 0 \<or> d mod 2 = 1"
    using mod_less_divisor[of 2 d] by arith
  show "low < 100" using choices parity by (elim disjE) (simp_all add: low_def)
  show "(low mod 10 = 0) = (h mod 2 = 0)" using choices parity
    by (elim disjE) (simp_all add: low_def)
  show "low mod 10 \<noteq> 0 \<Longrightarrow> low mod 10 = 5" using choices parity
    by (elim disjE) (simp_all add: low_def)
  show "low mod 10 = 0 \<Longrightarrow> 1 \<le> low div 10 \<and> low div 10 < 10" using choices parity
    by (elim disjE) (simp_all add: low_def)
qed

lemma five_head_pair_seam_distinguishes:
  "(5*2 + 50*(0 mod 2)) div 10 = (1::nat)"
  "(5*2 + 50*(1 mod 2)) div 10 = (6::nat)"
  by simp_all

lemma five_pair_width_composition:
  fixes w trim growth odd_trim odd_growth :: int
  defines "w1 \<equiv> w-trim+growth"
    and "w2 \<equiv> w-trim+growth-odd_trim+odd_growth"
  shows "(w1-w)+(w2-w1) = growth-trim+odd_growth-odd_trim"
  by (simp add: w1_def w2_def algebra_simps)

ML \<open>
  val checked = @{thms five_reversed_source_low_pair five_head_pair_seam five_head_pair_seam_distinguishes
    five_pair_width_composition};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked)
    then () else error "five-reversal selected pair used an untrusted proof";
\<close>

end
