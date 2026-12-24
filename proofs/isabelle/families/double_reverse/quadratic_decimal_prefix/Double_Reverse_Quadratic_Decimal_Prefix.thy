theory Double_Reverse_Quadratic_Decimal_Prefix
  imports Double_Reverse_Height_Stream.Double_Reverse_Height_Stream
    Double_Reverse_Height_Sources.Double_Reverse_Height_Sources
begin

text \<open>The source bracket already supplies the scaled integer. Check the
small whole part by subtraction and order, without dividing two thousand-digit
numbers or supplying another decimal string as a premise.\<close>

lemma quadratic_prefix_split:
  fixes z q f k :: nat
  assumes low: "q*f \<le> z" and high: "z < (q+1)*f"
    and rest: "k = z - q*f"
  shows "z = q*f+k" "k = z mod f"
proof -
  have sum: "z = q*f+k" using low rest by simp
  have lt: "k < f" using high sum by (simp only: add_mult_distrib mult_1; arith)
  show "z = q*f+k" by (rule sum)
  show "k = z mod f" using arg_cong[OF sum, of "\<lambda>v. v mod f"] lt by simp
qed

definition y1_prefix_k :: nat where "y1_prefix_k = witness1_Z - 2*10^999"
definition y2_prefix_k :: nat where "y2_prefix_k = witness2_Z - 5*10^999"
definition y3_prefix_k :: nat where "y3_prefix_k = witness3_Z - 11*10^999"

lemmas y1_digits = quadratic_prefix_split[OF _ _ y1_prefix_k_def]
lemmas y2_digits = quadratic_prefix_split[OF _ _ y2_prefix_k_def]
lemmas y3_digits = quadratic_prefix_split[OF _ _ y3_prefix_k_def]

local_setup \<open>fn lthy =>
 let
   val ctxt = Local_Theory.target_of lthy
   fun derive (scaled, prefix, split, literal, digits) thy =
     let
       val simps = [scaled, @{thm height_pow999}]
       val reduce = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps simps)
       val norm = reduce then_conv Simplifier.rewrite ctxt
       val rhs = Conv.arg_conv (Conv.arg_conv norm)
       val value = Conv.fconv_rule rhs prefix
       val _ = HOLogic.dest_number (#2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of value))))
       fun prove th = Goal.prove ctxt [] [] (Thm.concl_of th)
         (fn {context,...} => resolve_tac context [th] 1 THEN
            ALLGOALS (simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps simps)) THEN
            ALLGOALS (simp_tac context))
       val (_, thy') = Local_Theory.note ((literal, []), [value]) thy
     in snd (Local_Theory.note ((digits, []), map prove split) thy') end
 in fold derive
   [(@{thm witness1_Z_def}, @{thm y1_prefix_k_def}, @{thms y1_digits},
      @{binding y1_prefix_literal}, @{binding y1_prefix_split}),
    (@{thm witness2_Z_def}, @{thm y2_prefix_k_def}, @{thms y2_digits},
      @{binding y2_prefix_literal}, @{binding y2_prefix_split}),
    (@{thm witness3_Z_def}, @{thm y3_prefix_k_def}, @{thms y3_digits},
      @{binding y3_prefix_literal}, @{binding y3_prefix_split})] lthy end\<close>

lemma recover_fractional_prefix:
  fixes x f a k :: real
  assumes "of_int (floor (f*x)) = a*f+k" "0 < f"
  shows "x = a + (k + frac (f*x))/f"
  using assms unfolding frac_def by (simp add: field_simps; simp add: algebra_simps)

lemma quadratic_fractional_prefix:
  fixes i z q k :: nat
  assumes bracket: "z^2 < 2*(2^i*10^999)^2 \<and> 2*(2^i*10^999)^2 < (z+1)^2"
    and digits: "z = q*10^999+k"
  shows "2^i*sqrt 2 = real q + (real k + frac (10^999*(2^i*sqrt 2)))/10^999"
proof -
  have src: "floor ((10::real)^999*(2^i*sqrt 2)) = int z"
    by (rule source_bracket_floor[OF bracket[THEN conjunct1] bracket[THEN conjunct2]])
  have cast: "of_int (floor ((10::real)^999*(2^i*sqrt 2))) = real q*10^999+real k"
    by (simp only: src digits of_int_add of_int_mult of_int_power of_int_numeral of_int_of_nat_eq of_nat_add of_nat_mult of_nat_power of_nat_numeral)
  have pos: "(0::real) < 10^999" by (rule zero_less_power) simp
  show ?thesis
    by (rule recover_fractional_prefix[OF cast pos])
qed

lemmas y1_integer_prefix = quadratic_fractional_prefix[OF witness1_scaled y1_prefix_split(1), unfolded of_nat_numeral]
lemmas y2_integer_prefix = quadratic_fractional_prefix[OF witness2_scaled y2_prefix_split(1), unfolded of_nat_numeral]
lemmas y3_integer_prefix = quadratic_fractional_prefix[OF witness3_scaled y3_prefix_split(1), unfolded of_nat_numeral]

ML \<open>
  val checked = @{thms quadratic_prefix_split quadratic_fractional_prefix
    y1_prefix_split y2_prefix_split y3_prefix_split
    y1_prefix_literal y2_prefix_literal y3_prefix_literal
    y1_integer_prefix y2_integer_prefix y3_integer_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted scaled decimal prefixes";
\<close>
end
