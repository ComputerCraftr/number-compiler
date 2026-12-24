theory Double_Reverse_Height_Assembly
  imports Double_Reverse_Height_Split_Check.Double_Reverse_Height_Determinant
begin

lemma int_root_floor:
  fixes z :: int and n :: nat
  assumes root: "0 < z \<and> z^2 < 2*(10^n)^2 \<and> 2*(10^n)^2 < (z+1)^2"
  shows "floor (10^n * sqrt 2) = z"
proof -
  let ?x = "(10::real)^n * sqrt 2"
  have sq: "?x^2 = 2*(10^n)^2"
    by (simp only: power_mult_distrib real_sqrt_pow2[of 2, OF zero_le_numeral] mult_ac)
  have cast: "(of_int a::real) < of_int b" if "a<b" for a b using that by simp
  have l: "(of_int z)^2 < ?x^2" using cast[OF root[THEN conjunct2, THEN conjunct1]]
    by (simp only: sq of_int_power of_int_mult of_int_numeral)
  have h: "?x^2 < (of_int z + 1)^2" using cast[OF root[THEN conjunct2, THEN conjunct2]]
    by (simp only: sq of_int_power of_int_mult of_int_numeral of_int_add of_int_1)
  have pos: "0 \<le> ?x" by (intro mult_nonneg_nonneg zero_le_power; simp)
  have lower: "of_int z < ?x"
  proof (rule ccontr)
    assume "\<not> of_int z < ?x"
    then have le: "?x \<le> of_int z" by (simp only: not_less)
    show False by (rule notE[OF not_le[THEN iffD2, OF l]], rule power_mono[OF le pos])
  qed
  have upper: "?x < of_int z + 1"
  proof (rule ccontr)
    assume "\<not> ?x < of_int z + 1"
    then have le: "of_int z + 1 \<le> ?x" by (simp only: not_less)
    have nn: "0 \<le> (of_int z::real) + 1" using root by linarith
    show False by (rule notE[OF not_le[THEN iffD2, OF h]], rule power_mono[OF le nn])
  qed
  show ?thesis using less_imp_le[OF lower] upper by (simp only: floor_eq_iff; blast)
qed

lemma symmetric_gram_det:
  fixes a b c d e f :: int
  shows "det_three a c d c b e d e f =
    a*b*f + 2*c*d*e - a*e*e - b*d*d - f*c*c"
  unfolding det_three_def by (simp add: algebra_simps)

lemma dot_commute:
  "height_dot F S K a b c d e f = height_dot F S K d e f a b c"
  unfolding height_dot_def by (simp only: mult.commute)

lemma assembled_linear_checker:
  fixes a b c d e f g h i F S K H A B D :: int
  defines "u \<equiv> height_dot F S K a b c a b c"
    and "v \<equiv> height_dot F S K d e f d e f"
    and "w \<equiv> height_dot F S K a b c d e f"
    and "r \<equiv> height_dot F S K a b c g h i"
    and "s \<equiv> height_dot F S K d e f g h i"
    and "t \<equiv> height_dot F S K g h i g h i"
  assumes unit: "det_three a b c d e f g h i = 1 \<or> det_three a b c d e f g h i = -1"
    and pos: "0 < H"
    and first: "7*H^2 \<le> u"
    and second: "7*H^2*u \<le> u*v-w^2"
    and last: "7*H^2*(u*v-w^2) \<le> F^2"
    and bounded: "\<bar>of_int A::real\<bar> \<le> of_int H" "\<bar>of_int B::real\<bar> \<le> of_int H"
      "\<bar>of_int D::real\<bar> \<le> of_int H"
    and err: "\<bar>(of_int A::real)*of_int F+of_int B*of_int S+of_int D*of_int K\<bar> \<le> 10*of_int H/9"
  shows "A = 0 \<and> B = 0 \<and> D = 0"
proof -
  have positive: "0 < 7*H^2" using pos by simp
  have up: "0 < u" by (rule less_le_trans[OF positive first])
  have dp: "0 < u*v-w^2" by (rule less_le_trans[OF mult_pos_pos[OF positive up] second])
  have det: "F^2 \<le> det_three u w r w v s r s t"
    unfolding u_def v_def w_def r_def s_def t_def
    using determinant_unit_floor[where F=F and S=S and K=K, OF unit]
    by (simp only: dot_commute[where a=d and b=e and c=f and d=a and e=b and f=c]
       dot_commute[where a=g and b=h and c=i and d=a and e=b and f=c]
       dot_commute[where a=g and b=h and c=i and d=d and e=e and f=f])
  have third: "7*H^2*(u*v-w^2) \<le> u*v*t+2*w*r*s-u*s*s-v*r*r-t*w*w"
    using order_trans[OF last det] by (simp only: symmetric_gram_det)
  have lt: "(of_int m::real) < of_int n" if "m < n" for m n using that by simp
  have le: "(of_int m::real) \<le> of_int n" if "m \<le> n" for m n using that by simp
  note casts = u_def v_def w_def r_def s_def t_def height_dot_def of_int_add of_int_diff
    of_int_mult of_int_power of_int_numeral of_int_0 power2_eq_square
  show ?thesis
    apply (rule finite_checker_height_sound[where F="of_int F" and S="of_int S" and K="of_int K" and H="of_int H",
      OF unit[unfolded det_three_def]])
    apply (rule lt[OF pos, unfolded of_int_0])
    apply (simp only: power2_eq_square; rule lt[OF up, unfolded casts])
    apply (simp only: power2_eq_square; rule lt[OF dp, unfolded casts])
    apply (simp only: power2_eq_square; rule le[OF first, unfolded casts])
    apply (simp only: power2_eq_square; rule le[OF second, unfolded casts])
    apply (simp only: power2_eq_square; rule le[OF third, unfolded casts])
    apply (rule bounded(1))
    apply (rule bounded(2))
    apply (rule bounded(3))
    apply (rule err)
    done
qed

lemma checked_source_exclusion:
  fixes a b c d e f g h i F S K A B D :: int and j :: nat
  defines "u \<equiv> height_dot F S K a b c a b c"
    and "v \<equiv> height_dot F S K d e f d e f"
    and "w \<equiv> height_dot F S K a b c d e f"
  assumes unit: "det_three a b c d e f g h i = 1 \<or> det_three a b c d e f g h i = -1"
    and scale: "F = 10^1000"
    and root: "0 < S \<and> S^2 < 2*F^2 \<and> 2*F^2 < (S+1)^2"
    and prefix: "int (height_prefix j 999) = K"
    and minor: "7*10^664 \<le> u \<and> 7*10^664*u \<le> u*v-w^2 \<and> u*v-w^2 \<le> 10^1335"
    and bounded: "\<bar>of_int A::real\<bar> \<le> 10^332" "\<bar>of_int B::real\<bar> \<le> 10^332"
      "\<bar>of_int D::real\<bar> \<le> 10^332"
    and relation: "of_int A + of_int B * sqrt 2 + of_int D * height_mask j = 0"
  shows "A = 0 \<and> B = 0 \<and> D = 0"
proof -
  have p: "0 < (10::real)^332" by (rule zero_less_power) simp
  have pi: "0 < (10::int)^332" by (rule zero_less_power) simp
  have exp: "((10::int)^332)^2 = 10^664"
    by (rule trans[OF power_mult[symmetric]], rule arg_cong[where f="power (10::int)"]) simp
  have sf: "floor (10^1000 * sqrt 2) = S" by (rule int_root_floor[OF root[unfolded scale]])
  have er: "\<bar>(of_int A::real)*of_int F+of_int B*of_int S+of_int D*of_int K\<bar> \<le>
      10*of_int ((10::int)^332)/9"
    using height_relation_error[OF p bounded(2,3) relation]
    by (simp only: sf scale prefix[symmetric] of_int_power of_int_numeral of_int_of_nat_eq)
  have last: "7*10^664*(u*v-w^2) \<le> F^2"
    by (rule determinant_height_threshold[OF order_refl minor[THEN conjunct2, THEN conjunct2] eq_refl[OF scale[symmetric]]])
  show ?thesis
    apply (rule assembled_linear_checker[where F=F and S=S and K=K, OF unit pi])
    apply (simp only: exp u_def[symmetric], rule minor[THEN conjunct1])
    apply (simp only: exp u_def[symmetric] v_def[symmetric] w_def[symmetric], rule minor[THEN conjunct2, THEN conjunct1])
    apply (simp only: exp u_def[symmetric] v_def[symmetric] w_def[symmetric], rule last)
    apply (simp only: of_int_power of_int_numeral, rule bounded(1))
    apply (simp only: of_int_power of_int_numeral, rule bounded(2))
    apply (simp only: of_int_power of_int_numeral, rule bounded(3))
    apply (rule er)
    done
qed
ML \<open>
val checked = @{thms checked_source_exclusion assembled_linear_checker int_root_floor};
val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
  then () else error "Untrusted linear height assembly";
\<close>
end
