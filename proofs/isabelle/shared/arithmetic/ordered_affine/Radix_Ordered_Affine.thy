theory Radix_Ordered_Affine
  imports Main
begin

text \<open>Coefficients act on the left. The first action is applied before
the second, without a commutativity assumption on multiplication.\<close>

lemma radix_affine_then:
  fixes a b c d x :: "'a::semiring_1"
  shows "c * (a * x + b) + d = (c * a) * x + (c * b + d)"
  by (simp only: distrib_left mult.assoc add.assoc)

lemma radix_affine_double:
  fixes a b :: "'a::semiring_1"
  shows "((\<lambda>x. a * x + b) ^^ (n+n)) =
    ((\<lambda>x. (a*a) * x + (a*b + b)) ^^ n)"
proof -
  let ?f = "\<lambda>x. a * x + b"
  have square: "(?f ^^ 2) = (\<lambda>x. (a*a) * x + (a*b + b))"
    by (rule ext) (simp only: numeral_2_eq_2 funpow.simps comp_apply id_apply radix_affine_then)
  have twice: "n+n = 2 * n" by simp
  show ?thesis by (simp only: twice funpow_mult[symmetric] square)
qed

lemma radix_nat_int_column:
  fixes total base :: nat
  assumes "0 < base"
  shows "int (total div base) = int total div int base \<and>
    int (total mod base) = int total mod int base \<and>
    0 \<le> int (total mod base) \<and> int (total mod base) < int base"
  using assms by (simp add: zdiv_int[symmetric] zmod_int[symmetric])

ML \<open>
  val checked = @{thms radix_affine_then radix_affine_double radix_nat_int_column};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered affine contract";
\<close>

end
