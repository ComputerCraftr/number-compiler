theory Even_Radix_Chart_Extraction
  imports Even_Radix_Chart_Issuer.Even_Radix_Chart_Issuer
begin

text \<open>Finite divmod extraction in the same least-significant-cell order as
an input chart. The bounded fuel is a proof device, not a claim about Python or
native implementation refinement.\<close>

fun even_chart_extract :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "even_chart_extract base 0 value = []"
| "even_chart_extract base (Suc fuel) value =
    (if value = 0 then [] else
      value mod base # even_chart_extract base fuel (value div base))"

lemma even_chart_extract_length:
  "length (even_chart_extract base fuel value) \<le> fuel"
  by (induction fuel arbitrary: "value") (auto split: if_splits)

lemma even_chart_extract_digits:
  assumes "0 < base"
  shows "list_all (\<lambda>digit. digit < base) (even_chart_extract base fuel value)"
  using assms by (induction fuel arbitrary: "value") auto

lemma even_chart_extract_value:
  assumes base: "1 < base" and bound: "value < base ^ fuel"
  shows "even_word_value base (even_chart_extract base fuel value) = value"
  using bound
proof (induction fuel arbitrary: "value")
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "value = 0")
    case True
    then show ?thesis by simp
  next
    case False
    have div_bound: "value div base < base ^ fuel"
      using Suc.prems base
      by (simp add: power_Suc div_less_iff_less_mult mult.commute)
    have sub: "even_word_value base (even_chart_extract base fuel (value div base)) =
      value div base"
      by (rule Suc.IH[OF div_bound])
    have split: "value mod base + base * (value div base) = value"
      using div_mult_mod_eq[of "value" base] by (simp add: mult.commute add.commute)
    show ?thesis using False sub split by simp
  qed
qed

lemma even_chart_extracted_physical_value:
  assumes canonical: "even_high_trim digits = digits" and m: "0 < m"
      and radix: "1 < b*b"
      and bound: "even_word_value b (even_word_reflected_step b m digits) div m < (b*b)^fuel"
  shows "even_word_value (b*b) (even_chart_extract (b*b) fuel
      (even_word_value b (even_word_reflected_step b m digits) div m)) =
    even_word_value (b*b)
      (map (\<lambda>(lo,hi). lo + b*hi)
        (even_chart_pack (even_high_trim (rev digits))))"
proof -
  have extracted:
    "even_word_value (b*b) (even_chart_extract (b*b) fuel
      (even_word_value b (even_word_reflected_step b m digits) div m)) =
      even_word_value b (even_word_reflected_step b m digits) div m"
    by (rule even_chart_extract_value[OF radix bound])
  have issued:
    "even_word_value (b*b)
      (map (\<lambda>(lo,hi). lo + b*hi)
        (even_chart_pack (even_high_trim (rev digits)))) =
      even_word_value b (even_word_reflected_step b m digits) div m"
    by (rule even_chart_issued_number[OF canonical m, simplified])
  show ?thesis using extracted issued by simp
qed

ML \<open>
 val checked = @{thms even_chart_extract_length even_chart_extract_digits
   even_chart_extract_value even_chart_extracted_physical_value};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
