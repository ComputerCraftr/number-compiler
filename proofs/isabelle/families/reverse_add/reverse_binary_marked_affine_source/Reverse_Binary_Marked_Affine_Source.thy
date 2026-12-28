theory Reverse_Binary_Marked_Affine_Source
  imports Reverse_Binary_Marked_Limits.Reverse_Binary_Marked_Issuer
    "HOL-Library.Discrete_Functions"
begin

text \<open>The source constructor rejects a square radicand by testing the
integer square root. The two square-root bounds and this rejection imply
irrationality, and hence no positive integer scaling of the issued affine
root can be integral. This is arithmetic source authority, not a refinement
of the executable integer-root implementation.\<close>

lemma binary_marked_isqrt_rejects_squares:
  fixes r c :: nat
  assumes lower: "r^2 \<le> c" and upper: "c < (Suc r)^2"
    and reject: "r^2 \<noteq> c"
  shows "\<not> (\<exists>k. k^2 = c)"
proof
  assume "\<exists>k. k^2 = c"
  then obtain k where square: "k^2 = c" by blast
  have strict: "r^2 < c" using lower reject by arith
  show False
  proof (cases "k \<le> r")
    case True
    have "k^2 \<le> r^2" by (rule power_mono[OF True]) simp
    then show False using strict square by arith
  next
    case False
    have successor: "Suc r \<le> k" using False by simp
    have "(Suc r)^2 \<le> k^2" by (rule power_mono[OF successor]) simp
    then show False using upper square by arith
  qed
qed

lemma binary_marked_nonsquare_sqrt_irrational:
  fixes c :: nat
  assumes nonsquare: "\<not> (\<exists>k. k^2 = c)"
  shows "sqrt (real c) \<notin> \<rat>"
proof
  assume "sqrt (real c) \<in> \<rat>"
  then obtain a b :: nat where nz: "b \<noteq> 0"
    and eq: "abs (sqrt (real c)) = real a / real b" and cop: "coprime a b"
    by (rule Rats_abs_nat_div_natE)
  have e: "real a = sqrt (real c) * real b"
    using eq nz by (simp add: nonzero_eq_divide_eq)
  have "real a ^ 2 = real c * real b ^ 2"
    by (simp add: e power_mult_distrib)
  then have square: "a^2 = c*b^2"
    by (subst of_nat_eq_iff[where 'a=real, symmetric]) simp
  have cop2: "coprime (a^2) (b^2)" using cop by simp
  have dvd: "b^2 dvd a^2" by (simp only: square; simp)
  have "b^2 = 1" by (rule coprime_common_divisor_nat[OF cop2 dvd dvd_refl])
  then have b_square: "b^2 = 1" .
  have "b dvd b^2" by simp
  then have "b dvd 1" using b_square by simp
  then have "b = 1" by simp
  then have "a^2 = c" using square by simp
  then show False using nonsquare by blast
qed

lemma binary_marked_signed_floor:
  fixes x :: real
  shows "\<lfloor>-x\<rfloor> = -\<lfloor>x\<rfloor> - (if x = of_int \<lfloor>x\<rfloor> then 0 else 1)"
proof (cases "x = of_int \<lfloor>x\<rfloor>")
  case True
  have exact: "\<lfloor>-x\<rfloor> = -\<lfloor>x\<rfloor>"
    using True by (metis floor_uminus_of_int)
  show ?thesis using True exact by simp
next
  case False
  have lower: "of_int \<lfloor>x\<rfloor> < x" using of_int_floor_le[of x] False by linarith
  have upper: "x < of_int \<lfloor>x\<rfloor> + 1" using floor_correct[of x] by simp
  have "\<lfloor>-x\<rfloor> = -\<lfloor>x\<rfloor>-1"
  proof (rule floor_unique)
    show "of_int (-\<lfloor>x\<rfloor>-1) \<le> -x" using upper by (simp; linarith)
    show "-x < of_int (-\<lfloor>x\<rfloor>-1) + 1" using lower by (simp; linarith)
  qed
  then show ?thesis using False by simp
qed

theorem binary_marked_scaled_affine_nonintegral:
  fixes a b d :: int and c r scale :: nat
  assumes root_lower: "r^2 \<le> c" and root_upper: "c < (Suc r)^2"
    and reject: "r^2 \<noteq> c" and b: "0 < b" and d: "0 < d" and scale: "0 < scale"
  defines "u \<equiv> real scale * ((of_int a + of_int b * sqrt (real c)) / of_int d)"
  shows "u \<notin> \<int>" "\<lfloor>-u\<rfloor> = -\<lfloor>u\<rfloor>-1"
proof -
  have irrational: "sqrt (real c) \<notin> \<rat>"
    by (rule binary_marked_nonsquare_sqrt_irrational)
      (rule binary_marked_isqrt_rejects_squares[OF root_lower root_upper reject])
  have dne: "(of_int d :: real) \<noteq> 0" using d by simp
  have product_ne: "real scale * (of_int b :: real) \<noteq> 0" using scale b by simp
  have recover:
    "(of_int d * u - real scale * of_int a) / (real scale * of_int b) = sqrt (real c)"
    unfolding u_def using dne product_ne by (simp add: field_simps algebra_simps)
  have not_rat: "u \<notin> \<rat>"
  proof
    assume rational: "u \<in> \<rat>"
    have numerator: "of_int d * u - real scale * of_int a \<in> \<rat>"
      using rational by simp
    have denominator: "real scale * (of_int b :: real) \<in> \<rat>" by simp
    have "(of_int d * u - real scale * of_int a) / (real scale * of_int b) \<in> \<rat>"
      by (rule Rats_divide[OF numerator denominator])
    then show False using recover irrational by simp
  qed
  show "u \<notin> \<int>" using not_rat Ints_subset_Rats by blast
  have integral_rat: "(of_int \<lfloor>u\<rfloor> :: real) \<in> \<rat>" by (rule Rats_of_int)
  have "u \<noteq> of_int \<lfloor>u\<rfloor>" using not_rat integral_rat by metis
  then show "\<lfloor>-u\<rfloor> = -\<lfloor>u\<rfloor>-1"
    using binary_marked_signed_floor[of u] by simp
qed

text \<open>The rational source computes a quotient and remainder. The
quadratic-radicand source instead computes the integer square root of the
quotient after scaling the numerator by the square of the magnitude. The
exactness tests below are arithmetic facts about those values; they do not
claim a refinement of the executable implementation.\<close>

theorem binary_marked_rational_signed_readout:
  fixes numerator denominator :: nat and offset :: int
  assumes denominator: "0 < denominator"
  shows "\<lfloor>real numerator / real denominator\<rfloor> = int (numerator div denominator)"
    "(real numerator / real denominator = real (numerator div denominator)) \<longleftrightarrow>
      numerator mod denominator = 0"
    "\<lfloor>real numerator / real denominator + of_int offset\<rfloor> =
      int (numerator div denominator) + offset"
    "\<lfloor>-(real numerator / real denominator) + of_int offset\<rfloor> =
      -int (numerator div denominator) - (if numerator mod denominator = 0 then 0 else 1) + offset"
proof -
  let ?x = "real numerator / real denominator"
  let ?q = "numerator div denominator"
  have floor: "\<lfloor>?x\<rfloor> = int ?q" by (rule floor_divide_of_nat_eq)
  have decomposition: "?q * denominator + numerator mod denominator = numerator"
    by (rule div_mult_mod_eq)
  have ratio: "?x = real ?q \<longleftrightarrow> numerator = ?q * denominator"
    using denominator by (simp add: nonzero_divide_eq_eq; simp only: of_nat_mult[symmetric] of_nat_eq_iff)
  have exact: "?x = real ?q \<longleftrightarrow> numerator mod denominator = 0"
    using ratio decomposition by arith
  show "\<lfloor>?x\<rfloor> = int ?q" by (rule floor)
  show "?x = real ?q \<longleftrightarrow> numerator mod denominator = 0" by (rule exact)
  show "\<lfloor>?x + of_int offset\<rfloor> = int ?q + offset"
    by (simp only: floor_add_int[symmetric] floor)
  show "\<lfloor>-?x + of_int offset\<rfloor> =
      -int ?q - (if numerator mod denominator = 0 then 0 else 1) + offset"
    using binary_marked_signed_floor[of ?x] exact floor
    by (simp only: floor_add_int[symmetric] of_int_of_nat_eq)
qed

theorem binary_marked_isqrt_quotient_readout:
  fixes numerator denominator q :: nat and offset :: int
  assumes denominator: "0 < denominator"
    and quotient: "q = floor_sqrt (numerator div denominator)"
  shows "q^2 * denominator \<le> numerator"
    "numerator < (Suc q)^2 * denominator"
    "\<lfloor>sqrt (real numerator / real denominator)\<rfloor> = int q"
    "(sqrt (real numerator / real denominator) = real q) \<longleftrightarrow> q^2 * denominator = numerator"
    "\<lfloor>sqrt (real numerator / real denominator) + of_int offset\<rfloor> = int q + offset"
    "\<lfloor>-sqrt (real numerator / real denominator) + of_int offset\<rfloor> =
      -int q - (if q^2 * denominator = numerator then 0 else 1) + offset"
proof -
  let ?x = "real numerator / real denominator"
  have quotient_lower: "q^2 \<le> numerator div denominator"
    unfolding quotient by (rule floor_sqrt_power2_le)
  have quotient_upper: "numerator div denominator < (Suc q)^2"
    unfolding quotient by (rule Suc_floor_sqrt_power2_gt)
  have lower: "q^2 * denominator \<le> numerator"
    using quotient_lower denominator by (simp add: less_eq_div_iff_mult_less_eq)
  have upper: "numerator < (Suc q)^2 * denominator"
    using quotient_upper denominator by (simp add: div_less_iff_less_mult)
  have cast_lower: "real (q^2 * denominator) \<le> real numerator" using lower by (simp only: of_nat_le_iff)
  have cast_upper: "real numerator < real ((Suc q)^2 * denominator)" using upper by (simp only: of_nat_less_iff)
  have real_lower: "(real q)^2 \<le> ?x"
    using cast_lower denominator by (simp add: pos_le_divide_eq of_nat_mult of_nat_power)
  have real_upper: "?x < (real (Suc q))^2"
    using cast_upper denominator by (simp add: pos_divide_less_eq of_nat_mult of_nat_power)
  have sqrt_lower: "real q \<le> sqrt ?x" by (rule real_le_rsqrt[OF real_lower])
  have sqrt_upper: "sqrt ?x < real (Suc q)"
    by (rule real_less_lsqrt[OF _ real_upper]) simp
  have floor: "\<lfloor>sqrt ?x\<rfloor> = int q"
  proof (rule floor_unique)
    show "of_int (int q) \<le> sqrt ?x" using sqrt_lower by simp
    show "sqrt ?x < of_int (int q) + 1" using sqrt_upper by simp
  qed
  have exact: "sqrt ?x = real q \<longleftrightarrow> q^2 * denominator = numerator"
  proof
    assume equal: "sqrt ?x = real q"
    have squared: "(sqrt ?x)^2 = (real q)^2"
      by (rule arg_cong[OF equal])
    have square: "?x = (real q)^2" using squared denominator by simp
    have "real (q^2 * denominator) = real numerator"
      using square denominator by (simp add: nonzero_divide_eq_eq of_nat_mult of_nat_power)
    then show "q^2 * denominator = numerator" by (simp only: of_nat_eq_iff)
  next
    assume "q^2 * denominator = numerator"
    then have cast_eq: "real numerator = real (q^2 * denominator)"
      by (metis of_nat_eq_iff)
    have "?x = (real q)^2"
      using cast_eq denominator by (simp add: nonzero_divide_eq_eq of_nat_mult of_nat_power)
    then show "sqrt ?x = real q" by simp
  qed
  show "q^2 * denominator \<le> numerator" by (rule lower)
  show "numerator < (Suc q)^2 * denominator" by (rule upper)
  show "\<lfloor>sqrt ?x\<rfloor> = int q" by (rule floor)
  show "sqrt ?x = real q \<longleftrightarrow> q^2 * denominator = numerator" by (rule exact)
  show "\<lfloor>sqrt ?x + of_int offset\<rfloor> = int q + offset"
    by (simp only: floor_add_int[symmetric] floor)
  show "\<lfloor>-sqrt ?x + of_int offset\<rfloor> =
      -int q - (if q^2 * denominator = numerator then 0 else 1) + offset"
    using binary_marked_signed_floor[of "sqrt ?x"] exact floor
    by (simp only: floor_add_int[symmetric] of_int_of_nat_eq)
qed

theorem binary_marked_scaled_radicand_readout:
  fixes numerator denominator magnitude scale q :: nat and offset :: int
  assumes denominator: "0 < denominator"
    and quotient: "q = floor_sqrt ((numerator * magnitude^2) div denominator)"
  shows "\<lfloor>real magnitude * sqrt (real numerator / real denominator) +
        of_int offset * real scale\<rfloor> = int q + offset * int scale"
    "\<lfloor>-(real magnitude * sqrt (real numerator / real denominator)) +
        of_int offset * real scale\<rfloor> =
      -int q - (if q^2 * denominator = numerator * magnitude^2 then 0 else 1) + offset * int scale"
proof -
  have ratio:
    "real (numerator * magnitude^2) / real denominator =
      (real numerator / real denominator) * (real magnitude)^2"
    using denominator by (simp add: of_nat_mult of_nat_power divide_simps algebra_simps)
  have factor:
    "sqrt (real (numerator * magnitude^2) / real denominator) =
      real magnitude * sqrt (real numerator / real denominator)"
    unfolding ratio by (subst real_sqrt_mult) (simp add: mult.commute)
  note source = binary_marked_isqrt_quotient_readout(5,6)[where offset="offset * int scale",
    OF denominator quotient]
  show "\<lfloor>real magnitude * sqrt (real numerator / real denominator) +
        of_int offset * real scale\<rfloor> = int q + offset * int scale"
    using source(1) by (simp only: factor of_int_mult of_int_of_nat_eq)
  show "\<lfloor>-(real magnitude * sqrt (real numerator / real denominator)) +
        of_int offset * real scale\<rfloor> =
      -int q - (if q^2 * denominator = numerator * magnitude^2 then 0 else 1) + offset * int scale"
    using source(2) by (simp only: factor of_int_mult of_int_of_nat_eq)
qed

ML \<open>
  val checked = @{thms binary_marked_isqrt_rejects_squares
    binary_marked_nonsquare_sqrt_irrational binary_marked_signed_floor
    binary_marked_scaled_affine_nonintegral binary_marked_rational_signed_readout
    binary_marked_isqrt_quotient_readout binary_marked_scaled_radicand_readout};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted marked affine source";
\<close>

end
