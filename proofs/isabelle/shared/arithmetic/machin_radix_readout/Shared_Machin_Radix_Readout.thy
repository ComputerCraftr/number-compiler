theory Shared_Machin_Radix_Readout
  imports Shared_Real_Source.Shared_Machin_Floor
begin

text \<open>A finite most-significant-first digit word is accepted only after
its length, every digit and the quotient-plus-Horner decomposition have been
checked against the certified Machin floor. This is an arithmetic source
contract, not a claim about an executable issuer or its resource bounds.\<close>

lemma radix_horner_digits_bound:
  fixes radix :: nat
  assumes valid: "\<forall>d\<in>set word. d < radix"
  shows "horner_sum id radix word < radix ^ length word"
  using valid
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons d word)
  have digit: "d < radix" and tail: "\<forall>x\<in>set word. x < radix"
    using Cons.prems by auto
  have tail_bound: "horner_sum id radix word < radix ^ length word"
    by (rule Cons.IH[OF tail])
  have upper: "radix * Suc (horner_sum id radix word) \<le> radix * radix ^ length word"
    by (rule mult_le_mono2) (use tail_bound in simp)
  have lower: "d + radix * horner_sum id radix word < radix * Suc (horner_sum id radix word)"
    using digit by (simp only: mult_Suc_right; arith)
  have "d + radix * horner_sum id radix word < radix * radix ^ length word"
    by (rule less_le_trans[OF lower upper])
  then show ?case by (simp add: id_def power_Suc)
qed

theorem machin_radix_checked_horner_readout:
  fixes radix digits extra offset n5 n239 scale divisor width :: nat
    and lower upper quotient :: int and word :: "nat list"
  assumes scale_eq: "scale = radix^(digits+extra)"
    and divisor_eq: "divisor = radix^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and radix: "1 < radix"
    and stop5: "scale < atan_divisor 5 n5"
    and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and width: "length word = width"
    and valid: "\<forall>d\<in>set word. d < radix"
    and checked: "lower div int divisor = quotient * int (radix^width) +
      int (horner_sum id radix (rev word))"
  shows "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
    and "floor ((real radix)^digits * (real offset + pi)) div int (radix^width) =
      quotient"
    and "floor ((real radix)^digits * (real offset + pi)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    and "int (horner_sum id radix (rev word)) < int (radix^width)"
    and "length word = width \<and> (\<forall>d\<in>set word. d < radix)"
proof -
  have exact: "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
    by (rule machin_radix_equal_quotient_floor[OF scale_eq divisor_eq lower_eq upper_eq
      radix stop5 stop239 equal])
  have valid_rev: "\<forall>d\<in>set (rev word). d < radix" using valid by simp
  have bound_nat: "horner_sum id radix (rev word) < radix^width"
    using radix_horner_digits_bound[OF valid_rev] width by simp
  have bound: "int (horner_sum id radix (rev word)) < int (radix^width)"
    using bound_nat by simp
  have nonnegative: "0 \<le> int (horner_sum id radix (rev word))" by simp
  have nonzero: "int (radix^width) \<noteq> 0" using radix by simp
  have part_div: "int (horner_sum id radix (rev word)) div int (radix^width) = 0"
    by (rule div_pos_pos_trivial[OF nonnegative bound])
  have part_mod: "int (horner_sum id radix (rev word)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    by (rule mod_pos_pos_trivial[OF nonnegative bound])
  show "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor" by (rule exact)
  show "floor ((real radix)^digits * (real offset + pi)) div int (radix^width) = quotient"
    using exact checked nonzero part_div by simp
  show "floor ((real radix)^digits * (real offset + pi)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    using exact checked part_mod by simp
  show "int (horner_sum id radix (rev word)) < int (radix^width)" by (rule bound)
  show "length word = width \<and> (\<forall>d\<in>set word. d < radix)" using width valid by blast
qed

ML \<open>
  val checked = @{thms radix_horner_digits_bound machin_radix_checked_horner_readout};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Machin radix readout";
\<close>
end
