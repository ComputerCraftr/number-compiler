theory Comma_Mixed_Rational_Band
  imports Comma_Packed_Entry_Band.Comma_Packed_Entry_Band
begin

text \<open>
The authenticated Entry provides a literal index and a factored origin.
Normalize their difference at the demanded cut before testing repetition.
The multiplier carry and the unit subtraction borrow have separate roles.
\<close>

lemma rational_normalized_operand:
  fixes index_lo origin_lo index_hi origin_hi R M beta :: int
  assumes radix: "0 < R"
    and index: "0 \<le> index_lo" "index_lo < R"
    and origin: "0 \<le> origin_lo" "origin_lo < R"
  defines "d \<equiv> index_lo-origin_lo"
    and "borrow \<equiv> (index_lo-origin_lo) div R"
    and "seam \<equiv> (M*(index_lo-origin_lo)+beta) div R"
  shows "borrow = -1 \<or> borrow = 0"
    and "(d+(index_hi-origin_hi)*R) div R = index_hi-origin_hi+borrow"
    and "(M*(d mod R)+beta) div R = seam-M*borrow"
proof -
  have bdef: "borrow = d div R" unfolding borrow_def d_def by simp
  have domain: "-R < d" "d < R" using index origin unfolding d_def by linarith+
  have upper: "borrow \<le> 0"
  proof (cases "d < 0")
    case True
    have "d div R \<le> 0 div R"
      by (rule zdiv_mono1[OF order.strict_implies_order[OF True] radix])
    then show ?thesis by (simp add: bdef)
  next
    case False
    then have "d div R = 0" using domain radix by (simp add: zdiv_eq_0_iff)
    then show ?thesis by (simp add: bdef)
  qed
  have negative: "(-R) div R = -1"
  proof -
    have "(-R+R) div R = (-R) div R + 1"
      by (rule div_add_self2) (use radix in simp)
    then have "0 = (-R) div R + 1" by simp
    then show ?thesis by arith
  qed
  have lower: "-1 \<le> borrow"
    using zdiv_mono1[OF order.strict_implies_order[OF domain(1)] radix]
    by (simp only: bdef negative)
  show "borrow = -1 \<or> borrow = 0" using lower upper by linarith
  show "(d+(index_hi-origin_hi)*R) div R = index_hi-origin_hi+borrow"
    using radix bdef by (simp add: add.commute mult.commute)
  have decomposition: "d div R * R + d mod R = d" by simp
  have "M*(d mod R)+beta + (M*borrow)*R = M*(d div R * R + d mod R)+beta"
    by (simp only: bdef algebra_simps)
  also have "... = M*d+beta" by (simp only: decomposition)
  finally have pullback: "M*d+beta = (M*(d mod R)+beta) + (M*borrow)*R" by (rule sym)
  have "seam = (M*(d mod R)+beta) div R + M*borrow"
    unfolding seam_def d_def[symmetric] pullback
    using radix by (simp add: mult.commute)
  then show "(M*(d mod R)+beta) div R = seam-M*borrow" by simp
qed

lemma repeated_four_word_action:
  fixes T R inlet :: int
  defines "a \<equiv> (T+inlet) div R"
    and "b \<equiv> (T+(T+inlet) div R) div R"
  assumes radix: "1 < R" and closed: "(T+b) div R = b"
  shows "T*(1+R+R^2+R^3)+inlet =
    b*R^4 + (T+inlet) mod R + R*((T+a) mod R) +
      (R^2+R^3)*((T+b) mod R)"
proof -
  have first: "T+inlet = a*R+(T+inlet) mod R"
    unfolding a_def using div_mult_mod_eq[of "T+inlet" R] by simp
  have second: "T+a = b*R+(T+a) mod R"
    unfolding a_def b_def using div_mult_mod_eq[of "T+(T+inlet) div R" R] by simp
  have steady: "T+b = b*R+(T+b) mod R"
    using div_mult_mod_eq[of "T+b" R] closed by simp
  let ?w0 = "(T+inlet) mod R"
  let ?w1 = "(T+a) mod R"
  let ?w2 = "(T+b) mod R"
  have four: "R^4 = R*R*R*R"
    using power_Suc[of R 3] by (simp add: power3_eq_cube mult.assoc)
  have "T*(1+R+R^2+R^3)+inlet = (T+inlet)+R*(T+R*(T+R*T))"
    by (simp add: algebra_simps power2_eq_square power3_eq_cube)
  also have "... = (a*R+?w0)+R*(T+R*(T+R*T))"
    by (rule arg_cong[OF first, of "\<lambda>x. x+R*(T+R*(T+R*T))"])
  also have "... = ?w0+R*((T+a)+R*(T+R*T))" by (simp add: algebra_simps)
  also have "... = ?w0+R*((b*R+?w1)+R*(T+R*T))"
    by (rule arg_cong[OF second, of "\<lambda>x. ?w0+R*(x+R*(T+R*T))"])
  also have "... = ?w0+R*(?w1+R*((T+b)+R*T))" by (simp add: algebra_simps)
  also have "... = ?w0+R*(?w1+R*((b*R+?w2)+R*T))"
    by (rule arg_cong[OF steady, of "\<lambda>x. ?w0+R*(?w1+R*(x+R*T))"])
  also have "... = ?w0+R*(?w1+R*(?w2+R*(T+b)))" by (simp add: algebra_simps)
  also have "... = ?w0+R*(?w1+R*(?w2+R*(b*R+?w2)))"
    by (rule arg_cong[OF steady, of "\<lambda>x. ?w0+R*(?w1+R*(?w2+R*x))"])
  also have "... = b*R^4 + ?w0 + R*?w1 + (R^2+R^3)*?w2"
    by (simp add: algebra_simps power2_eq_square power3_eq_cube four)
  finally show ?thesis .
qed

ML \<open>
  val checked = @{thms rational_normalized_operand repeated_four_word_action packed_motif_second_pass};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Comma mixed rational band used an untrusted proof";
\<close>

end
