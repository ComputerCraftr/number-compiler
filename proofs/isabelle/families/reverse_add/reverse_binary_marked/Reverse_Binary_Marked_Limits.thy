theory Reverse_Binary_Marked_Limits
  imports Complex_Main Shared_Carry_Dynamics.Shared_Carry_Tape
begin

text \<open>These equations describe the marked period numerators and the first
three clock positions. The periodic owner must separately establish its word
reversal and canonical phase. No statement here identifies marked zero with
the scalar integer route or refines the Python implementation.\<close>

lemma binary_repeated_word_reversal:
  "rev (concat (replicate k word)) = concat (replicate k (rev word))"
  by (simp add: rev_concat)

text \<open>The repeated-word identity preserves the supplied cut and width;
it does not establish that a rational issuer selects that cut or period.\<close>

text \<open>The fixed cut is retained even when a supplied period is a
repetition. These identities use the shared least-significant-first value
owner; they do not assume that an arbitrary word is the issuer's canonical
period.\<close>

lemma binary_marked_repeat_cross_product:
  "binary_coefficient_value (concat (replicate n word)) * (2^length word-1) =
    binary_coefficient_value word * ((2^length word)^n-1)"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?q = "(2::int)^length word"
  let ?v = "binary_coefficient_value word"
  let ?tail = "binary_coefficient_value (concat (replicate n word))"
  have "(?v+?q*?tail)*(?q-1) = ?v*(?q-1)+?q*(?tail*(?q-1))"
    by (simp add: algebra_simps)
  also have "... = ?v*(?q-1)+?q*(?v*(?q^n-1))"
    by (simp only: Suc.IH)
  also have "... = ?v*(?q^(Suc n)-1)"
    by (simp add: power_Suc algebra_simps)
  finally show ?case
    by (simp only: replicate.simps concat.simps binary_coefficient_append)
qed

lemma binary_marked_repeat_reflected_cross_product:
  "binary_coefficient_value (rev (concat (replicate n word))) * (2^length word-1) =
    binary_coefficient_value (rev word) * ((2^length word)^n-1)"
  using binary_marked_repeat_cross_product[where word="rev word" and n=n]
  by (simp only: binary_repeated_word_reversal length_rev)

lemma binary_marked_repeat_reflected_ratio:
  assumes base: "(2::real)^length word \<noteq> 1"
    and repeated: "((2::real)^length word)^n \<noteq> 1"
  shows "of_int (binary_coefficient_value (rev (concat (replicate n word)))) /
      (((2::real)^length word)^n-1) =
    of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
proof -
  note cast = arg_cong[OF binary_marked_repeat_reflected_cross_product[where word=word and n=n],
    where f="of_int :: int \<Rightarrow> real"]
  have cross: "of_int (binary_coefficient_value (rev (concat (replicate n word)))) *
      ((2::real)^length word-1) = of_int (binary_coefficient_value (rev word)) *
      (((2::real)^length word)^n-1)"
    using cast by simp
  show ?thesis using cross base repeated by (simp add: field_simps)
qed

corollary binary_marked_nonempty_repeated_period:
  assumes word: "word \<noteq> []" and copies: "0 < n"
  shows "of_int (binary_coefficient_value (rev (concat (replicate n word)))) /
      (((2::real)^length word)^n-1) =
    of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
proof -
  have length: "0 < length word" using word by simp
  have base: "1 < (2::real)^length word" by (rule one_less_power) (use length in auto)
  have repeated: "1 < ((2::real)^length word)^n" by (rule one_less_power[OF base copies])
  show ?thesis by (rule binary_marked_repeat_reflected_ratio) (use base repeated in auto)
qed

lemma binary_marked_half_prefix_phase:
  fixes B P :: nat
  assumes positive: "0 < B" and bound: "P < 2*B"
  shows "(2*P) div (2*B) = (if P < B then 0 else 1)"
proof (cases "P < B")
  case True
  then show ?thesis by simp
next
  case False
  have nonzero: "B \<noteq> 0" using positive by simp
  have difference: "P-B < B" and split: "B+(P-B) = P" using False bound by arith+
  have quotient: "P div B = 1"
    using div_add_self1[OF nonzero, where a="P-B"] difference split by simp
  show ?thesis using False quotient by simp
qed

corollary binary_marked_half_prefix_equal:
  assumes "0 < B"
  shows "(2*B) div (2*B) = (1::nat)"
  using assms by simp

lemma binary_marked_zero_word_value:
  "binary_coefficient_value (replicate n 0) = 0"
  by (induction n) simp_all

lemma binary_marked_wide_second_reverse_value:
  fixes Q R :: "int list" and h :: int
  assumes lengths: "length Q = n" "length R = n"
  shows "binary_coefficient_value (Q @ R @ replicate m 0 @ [h]) =
    binary_coefficient_value Q + 2^n*binary_coefficient_value R + 2^(2*n+m)*h"
proof -
  have exponent: "2*n+m = n+n+m" by arith
  show ?thesis unfolding exponent
    using lengths by (simp add: binary_coefficient_append binary_marked_zero_word_value
        power_add algebra_simps)
qed

lemma binary_marked_original_second_reverse_value:
  fixes Q R :: "int list" and h :: int
  assumes lengths: "length Q+1 = n" "length R = n"
  shows "binary_coefficient_value (Q @ R @ [0,h]) =
    binary_coefficient_value Q + 2^(n-1)*binary_coefficient_value R + 2^(2*n)*h"
proof -
  have q: "length Q = n-1" using lengths by arith
  have exponents: "length Q+length R+1 = 2*n" using lengths by arith
  have valuation: "binary_coefficient_value (Q @ R @ [0,h]) =
      binary_coefficient_value Q + 2^(length Q)*binary_coefficient_value R +
        2^(length Q+length R+1)*h"
    by (simp add: binary_coefficient_append power_add algebra_simps)
  note expanded = valuation[unfolded exponents]
  show ?thesis using expanded by (simp only: q)
qed

lemma binary_marked_second_reflected_words:
  "rev (Q @ R @ replicate m z @ [h]) = h # replicate m z @ rev R @ rev Q"
  "rev (Q @ R @ [z,h]) = h # z # rev R @ rev Q"
  by (simp_all add: rev_append append_assoc)

lemma binary_marked_prefix_cell_error:
  fixes B P f x :: real
  assumes positive: "0 < B"
    and source: "P/B \<le> f" "f \<le> (P+1)/B"
    and candidate: "P/B \<le> x" "x \<le> (P+1)/B"
  shows "\<bar>x-f\<bar> \<le> 1/B"
proof -
  have span: "(P+1)/B = P/B + 1/B"
    by (simp add: add_divide_distrib)
  show ?thesis using source candidate span by (simp only: abs_le_iff; linarith)
qed

lemma binary_marked_prefix_geometric_error:
  fixes f :: real and P x :: "nat \<Rightarrow> real"
  assumes source: "\<And>n. P n / 2^n \<le> f" "\<And>n. f \<le> (P n+1) / 2^n"
    and candidate: "\<And>n. P n / 2^n \<le> x n" "\<And>n. x n \<le> (P n+1) / 2^n"
  shows "\<bar>x n-f\<bar> \<le> (1/2::real)^n"
proof -
  have bound: "\<bar>x n-f\<bar> \<le> 1/(2::real)^n"
    by (rule binary_marked_prefix_cell_error[OF _ source(1) source(2) candidate(1) candidate(2)]) simp
  show ?thesis using bound by (simp add: power_divide)
qed

lemma binary_marked_prefix_residuals:
  fixes B P R :: real
  shows "B*(B*P+B-1-R)-P*(B^2-1) = B*(B-1-R)+P"
    "(P+1)*(B^2-1)-B*(B*P+B-1-R) = B*R+(B-1-P)"
    "B*(2*B*P)-P*(2*B^2-1) = P"
    "(P+1)*(2*B^2-1)-B*(2*B*P) = 2*B^2-(P+1)"
  by (simp_all add: power2_eq_square algebra_simps)

lemma binary_complement_reflected_numerator:
  fixes B P R :: real
  shows "(B-1-P)*B+R = (B^2-1)-(B*P+B-1-R)"
  by (simp add: power2_eq_square algebra_simps)

lemma binary_complement_period_ratios:
  fixes B P R :: real
  assumes denominator: "B^2-1 \<noteq> 0"
  shows "((B-1-P)*B+R)/(B^2-1) = 1-(B*P+B-1-R)/(B^2-1)"
proof -
  have numerator: "(B-1-P)*B+R = (B^2-1)-(B*P+B-1-R)"
    by (rule binary_complement_reflected_numerator)
  show ?thesis unfolding numerator
    by (subst diff_divide_distrib) (use denominator in simp)
qed

lemma binary_zero_padded_period_ratios:
  fixes B P R :: real
  assumes denominator: "2*B^2-1 \<noteq> 0"
  shows "(B*P+R)/(2*B^2-1) = ((2*B*P)/(2*B^2-1))/2 + R/(2*B^2-1)"
proof -
  have half: "(2*x/d)/2 = x/d" for x d :: real
    by (subst divide_divide_eq_left') (rule nonzero_mult_divide_mult_cancel_left, simp)
  show ?thesis by (simp only: add_divide_distrib mult.assoc half)
qed

text \<open>At tick zero both marked sources expose the same scalar. The
zero-padded first and second expressions are marked-source limits even when
f and r are zero; the scalar integer seed one has a different first step.\<close>

definition binary_periodic_marked_step :: "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "binary_periodic_marked_step width value reflected = value + 2^width * reflected"

lemma binary_complement_issued_steps:
  fixes f reflected_first reflected_second :: real
  assumes first: "reflected_first = 1-f" and second: "reflected_second = f"
  shows "binary_periodic_marked_step 1 (1+f) reflected_first = 3-f"
    "binary_periodic_marked_step 2 (3-f) reflected_second = 3*(1+f)"
  using first second by (simp_all add: binary_periodic_marked_step_def algebra_simps)

lemma binary_zero_padded_issued_steps:
  fixes f r reflected_second :: real
  assumes second: "reflected_second = f/2+r"
  shows "binary_periodic_marked_step 1 (1+f) r = 1+f+2*r"
    "binary_periodic_marked_step 1 (1+f+2*r) reflected_second = 1+2*f+4*r"
  using second by (simp_all add: binary_periodic_marked_step_def algebra_simps)

lemma binary_marked_zero_is_not_scalar_step:
  "(1::real)+0+2*0 = 1" "(1::nat)+1 = 2" "(1::real) \<noteq> 2"
  by simp_all

text \<open>The following limit laws do not assume the irrational scalar
operation is defined. Convergence of the authenticated finite source and of
its reflected zero-padded suffix remains an input to this generic theorem.\<close>

theorem binary_marked_limit_laws:
  fixes f :: real and prefix backward :: "nat \<Rightarrow> real"
  assumes prefix: "(prefix \<longlongrightarrow> f) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
proof -
  have first: "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f+2*0) sequentially"
    by (intro tendsto_intros prefix backward)
  have second: "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f+4*0) sequentially"
    by (intro tendsto_intros prefix backward)
  show "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    by (intro tendsto_intros prefix)+
  show "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
    using first second by simp_all
qed

lemma binary_geometric_error_converges:
  fixes X :: "nat \<Rightarrow> real" and L :: real
  assumes bound: "\<And>n. \<bar>X n-L\<bar> \<le> (1/2::real)^n"
  shows "(X \<longlongrightarrow> L) sequentially"
proof -
  have decay: "((\<lambda>n. (1/2::real)^n) \<longlongrightarrow> 0) sequentially"
    by (rule LIMSEQ_power_zero) simp
  show ?thesis
  proof (rule LIMSEQ_I)
    fix r :: real
    assume positive: "0 < r"
    obtain N where small: "\<forall>n\<ge>N. norm ((1/2::real)^n-0) < r"
      using LIMSEQ_D[OF decay positive] by blast
    have "\<forall>n\<ge>N. norm (X n-L) < r"
      using bound small by (auto simp: real_norm_def intro: le_less_trans)
    then show "\<exists>N. \<forall>n\<ge>N. norm (X n-L) < r" by blast
  qed
qed

theorem binary_marked_limits_from_errors:
  fixes f :: real and prefix backward :: "nat \<Rightarrow> real"
  assumes prefix_error: "\<And>n. \<bar>prefix n-f\<bar> \<le> (1/2::real)^n"
    and backward_error: "\<And>n. \<bar>backward n\<bar> \<le> (1/2::real)^n"
  shows "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
proof -
  have prefix: "(prefix \<longlongrightarrow> f) sequentially"
    by (rule binary_geometric_error_converges[OF prefix_error])
  have backward: "(backward \<longlongrightarrow> 0) sequentially"
    by (rule binary_geometric_error_converges[where L=0]) (use backward_error in simp)
  show "((\<lambda>n. 1+prefix n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 3-f) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*(1+f)) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 1+2*f) sequentially"
    using binary_marked_limit_laws[OF prefix backward] by blast+
qed

lemma binary_affine_endpoint_limits:
  fixes x :: real and prefix backward :: "nat \<Rightarrow> real"
  assumes prefix: "(prefix \<longlongrightarrow> x-1) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-x) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*x) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> x) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 2*x-1) sequentially"
  using binary_marked_limit_laws[OF prefix backward] by (simp_all add: algebra_simps)

corollary binary_sqrt2_marked_limits:
  fixes prefix backward :: "nat \<Rightarrow> real"
  assumes prefix: "(prefix \<longlongrightarrow> sqrt 2-1) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-sqrt 2) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*sqrt 2) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> sqrt 2) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> 2*sqrt 2-1) sequentially"
  by (rule binary_affine_endpoint_limits[OF prefix backward])+

corollary binary_golden_marked_limits:
  fixes prefix backward :: "nat \<Rightarrow> real" and phi :: real
  defines "phi \<equiv> (1+sqrt 5)/2"
  assumes prefix: "(prefix \<longlongrightarrow> phi-1) sequentially"
    and backward: "(backward \<longlongrightarrow> 0) sequentially"
  shows "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-phi) sequentially"
    "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*phi) sequentially"
    "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> phi) sequentially"
    "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> sqrt 5) sequentially"
proof -
  have twice: "2*(x/2) = x" for x :: real
  proof -
    have unit: "x/1 = x" by simp
    have "(2*x)/(2*1) = x/1" by (rule nonzero_mult_divide_mult_cancel_left) simp
    then show ?thesis by (simp only: times_divide_eq_right mult_1_right unit)
  qed
  have endpoint: "2*phi-1 = sqrt 5" unfolding phi_def by (subst twice) simp
  note limits = binary_affine_endpoint_limits[OF prefix backward]
  show "((\<lambda>n. 3-prefix n) \<longlongrightarrow> 4-phi) sequentially" by (rule limits(1))
  show "((\<lambda>n. 3*(1+prefix n)) \<longlongrightarrow> 3*phi) sequentially" by (rule limits(2))
  show "((\<lambda>n. 1+prefix n+2*backward n) \<longlongrightarrow> phi) sequentially" by (rule limits(3))
  show "((\<lambda>n. 1+2*prefix n+4*backward n) \<longlongrightarrow> sqrt 5) sequentially"
    using limits(4) unfolding endpoint .
qed

ML \<open>
  val checked = @{thms binary_repeated_word_reversal binary_marked_repeat_cross_product
    binary_marked_repeat_reflected_cross_product binary_marked_repeat_reflected_ratio
    binary_marked_nonempty_repeated_period
    binary_marked_half_prefix_phase binary_marked_half_prefix_equal binary_marked_zero_word_value
    binary_marked_wide_second_reverse_value binary_marked_original_second_reverse_value
    binary_marked_second_reflected_words binary_marked_prefix_cell_error
    binary_marked_prefix_geometric_error binary_marked_prefix_residuals
    binary_complement_reflected_numerator binary_complement_period_ratios
    binary_zero_padded_period_ratios binary_periodic_marked_step_def
    binary_complement_issued_steps binary_zero_padded_issued_steps
    binary_marked_zero_is_not_scalar_step binary_marked_limit_laws
    binary_geometric_error_converges binary_marked_limits_from_errors
    binary_sqrt2_marked_limits binary_golden_marked_limits};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted binary marked period limits";
\<close>
end
