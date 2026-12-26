theory XOR_Reverse_Octal_Pi_Loop_Step
  imports XOR_Reverse_Octal_Pi_Scaled.XOR_Reverse_Octal_Pi_Scaled
begin

text \<open>The integer state of a single arctangent loop step, before the
final alternating-remainder adjustment. The power premise is essential:
an arbitrary caller-supplied power does not authenticate the source. This
is an arithmetic transition theorem, not Python execution or budget refinement.\<close>

lemma atan_loop_step:
  fixes q scale i power :: nat and lower upper :: int
  assumes power: "power = q^(2*i+1)"
    and lower: "lower = atan_signed_lower q scale i"
    and upper: "upper = atan_signed_upper q scale i"
  shows "atan_signed_lower q scale (Suc i) =
      (if even i then lower + int (scale div (power * (2*i+1)))
       else lower - int (atan_ceiling scale (power * (2*i+1))))"
    "atan_signed_upper q scale (Suc i) =
      (if even i then upper + int (atan_ceiling scale (power * (2*i+1)))
       else upper - int (scale div (power * (2*i+1))))"
    "q^(2*Suc i+1) = power * (q*q)"
proof -
  have divisor: "atan_divisor q i = power * (2*i+1)"
    using power by (simp add: atan_divisor_def mult.commute)
  show "atan_signed_lower q scale (Suc i) =
      (if even i then lower + int (scale div (power * (2*i+1)))
       else lower - int (atan_ceiling scale (power * (2*i+1))))"
    using lower by (simp add: atan_signed_lower_def sum.lessThan_Suc divisor)
  show "atan_signed_upper q scale (Suc i) =
      (if even i then upper + int (atan_ceiling scale (power * (2*i+1)))
       else upper - int (scale div (power * (2*i+1))))"
    using upper by (simp add: atan_signed_upper_def sum.lessThan_Suc divisor)
  have exponent: "2*Suc i+1 = (2*i+1)+2" by arith
  show "q^(2*Suc i+1) = power * (q*q)"
    using power by (simp add: exponent power_add power2_eq_square)
qed

lemma atan_loop_current_exit:
  fixes q scale i power :: nat and lower upper :: int
  assumes q: "1 < q" and power: "power = q^(2*i+1)"
    and lower: "lower = atan_signed_lower q scale i"
    and upper: "upper = atan_signed_upper q scale i"
    and exit: "scale div (2*i+1) < power"
  shows "of_int lower - (if odd i then 1 else 0) \<le> real scale * arctan (1 / real q)"
    "real scale * arctan (1 / real q) \<le> of_int upper + (if even i then 1 else 0)"
proof -
  have stop: "scale < atan_divisor q i"
    by (rule atan_current_guard_exit) (use power exit in simp)
  show "of_int lower - (if odd i then 1 else 0) \<le> real scale * arctan (1 / real q)"
    using atan_scaled_enclosure(1)[OF q stop] lower by simp
  show "real scale * arctan (1 / real q) \<le> of_int upper + (if even i then 1 else 0)"
    using atan_scaled_enclosure(2)[OF q stop] upper by simp
qed

lemma atan_loop_positive_control:
  "(19::real) \<le> 100 * arctan (1 / 5)"
  "100 * arctan (1 / 5) \<le> (20::real)"
proof -
  have power: "(125::nat) = 5^(2*1+1)" by simp
  have lower: "(20::int) = atan_signed_lower 5 100 1"
    by (simp add: atan_signed_lower_def atan_divisor_def)
  have upper: "(20::int) = atan_signed_upper 5 100 1"
    by (simp add: atan_signed_upper_def atan_divisor_def atan_ceiling_def)
  have exit: "(100::nat) div (2*1+1) < 125" by simp
  have q: "1 < (5::nat)" by simp
  note bounds = atan_loop_current_exit[OF q power lower upper exit]
  show "(19::real) \<le> 100 * arctan (1 / 5)" using bounds(1) by simp
  show "100 * arctan (1 / 5) \<le> (20::real)" using bounds(2) by simp
qed

lemma atan_loop_wrong_power_control:
  "(100::nat) div 5 \<noteq> 100 div 6"
  by simp

ML \<open>
  val checked = @{thms atan_loop_step atan_loop_current_exit atan_loop_positive_control
    atan_loop_wrong_power_control};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted arctangent loop step";
\<close>

end
