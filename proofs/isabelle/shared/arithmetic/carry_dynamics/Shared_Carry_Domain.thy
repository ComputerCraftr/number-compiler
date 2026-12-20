theory Shared_Carry_Domain
  imports Main
begin

text \<open>A family-independent three-element carry domain, its scalar decimal
threshold classifier, and ordered identity/reset/set actions.\<close>

datatype carry_domain = Below | Equal | Above

definition domain :: "nat \<Rightarrow> carry_domain" where
  "domain s = (if s < 9 then Below else if s = 9 then Equal else Above)"

fun carry_apply :: "carry_domain \<Rightarrow> bool \<Rightarrow> bool" where
  "carry_apply Below c = False"
| "carry_apply Equal c = c"
| "carry_apply Above c = True"

definition carry_then ::
    "carry_domain \<Rightarrow> carry_domain \<Rightarrow> carry_domain" where
  "carry_then after before = (if after = Equal then before else after)"

lemma carry_then_apply:
  "carry_apply (carry_then after before) c =
    carry_apply after (carry_apply before c)"
  by (cases after; cases before; cases c; simp_all add: carry_then_def)

lemma carry_domain_idempotent:
  "carry_apply d (carry_apply d c) = carry_apply d c"
  by (cases d) simp_all

lemma carry_apply_decimal_threshold:
  "carry_apply (domain s) c = (10 \<le> s + (if c then 1 else 0))"
  by (cases c; auto simp: domain_def split: if_splits; arith)

definition pointed_pair_image :: "'a \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'b \<times> 'b" where
  "pointed_pair_image zero one project =
    (let low = project zero in (low, if zero = one then low else project one))"

lemma pointed_pair_image_exact:
  "case_prod (\<lambda>low high. if selector then high else low)
      (pointed_pair_image zero one project) =
    project (if selector then one else zero)"
  by (cases selector; simp add: pointed_pair_image_def Let_def)

lemma decimal_double_digit_carry:
  fixes a carry :: nat
  assumes digit: "a < 10" and carry: "carry \<le> 1"
  shows "2*a + carry = (2*a + carry) mod 10 +
    10*(if 5 \<le> a then 1 else 0)"
proof (cases "5 \<le> a")
  case True
  have small: "2*(a-5) + carry < 10" using digit carry True by arith
  have expanded: "2*a + carry = 10 + (2*(a-5) + carry)"
    using True by arith
  show ?thesis using True small by (simp add: expanded)
next
  case False
  have small: "2*a + carry < 10" using digit carry False by arith
  show ?thesis using False small by simp
qed

text \<open>Doubling a decimal digit resets the outgoing carry. Only the
arithmetic boundary converts a Boolean port to a natural number.\<close>

definition decimal_double_bit :: "nat \<Rightarrow> bool" where
  "decimal_double_bit d = (5 \<le> d)"

lemma decimal_double_digit_quotient:
  fixes d c :: nat
  assumes digit: "d < 10" and inlet: "c < 2"
  shows "(2*d + c) div 10 = (if decimal_double_bit d then 1 else 0)"
proof -
  have small: "c \<le> 1" using inlet by arith
  have balance: "2*d + c = (2*d + c) mod 10 + 10 * (if decimal_double_bit d then 1 else 0)"
    unfolding decimal_double_bit_def by (rule decimal_double_digit_carry[OF digit small])
  have split: "2*d + c = (2*d + c) mod 10 + 10 * ((2*d + c) div 10)" by simp
  show ?thesis using balance split by arith
qed

lemma decimal_double_digit_floor_carry:
  assumes digit: "d < 10"
  shows "carry_apply (domain (d + d)) c =
      ((d + d + (if c then 1 else 0)) div 10 = 1)"
proof -
  have q: "(d + d + (if c then 1 else 0)) div 10 =
      (if decimal_double_bit d then 1 else 0)"
    using decimal_double_digit_quotient[OF digit, of "if c then 1 else 0"]
    by (simp add: mult_2)
  show ?thesis unfolding q carry_apply_decimal_threshold decimal_double_bit_def
    by (cases c; auto split: if_splits; arith)
qed

ML \<open>
  val checked = @{thms carry_then_apply carry_apply_decimal_threshold pointed_pair_image_exact
      carry_domain_idempotent decimal_double_digit_carry decimal_double_digit_quotient
      decimal_double_digit_floor_carry};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Shared carry-domain proof depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped shared carry-domain proof" else ();
\<close>

end
