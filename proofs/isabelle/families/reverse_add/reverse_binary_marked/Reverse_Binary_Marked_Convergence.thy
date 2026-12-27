theory Reverse_Binary_Marked_Convergence
  imports Reverse_Binary_Marked_Issuer
begin

text \<open>The period denominators dominate the square of the source scale.
Consequently any bounded source or reflected suffix numerator, and one,
produce vanishing normalized quantities. No issuer implementation is assumed.\<close>

lemma binary_marked_denominator_square_bounds:
  fixes A :: real
  assumes scale: "1 \<le> A"
  shows "A*A \<le> 2*A*A-1" "A*A \<le> 4*A*A-1"
proof -
  have a: "0 \<le> A" using scale by linarith
  have "A*1 \<le> A*A" by (rule mult_left_mono[OF scale a])
  then have square: "1 \<le> A*A" using scale by linarith
  show "A*A \<le> 2*A*A-1" "A*A \<le> 4*A*A-1"
    using square by (simp only: mult.assoc; linarith)+
qed

lemma binary_marked_bounded_ratio:
  fixes A D v :: real
  assumes scale: "1 \<le> A" and numerator: "0 \<le> v" "v \<le> A"
    and denominator: "A*A \<le> D"
  shows "\<bar>v/D\<bar> \<le> 1/A"
proof -
  have apos: "0 < A" using scale by linarith
  have sqpos: "0 < A*A" by (rule mult_pos_pos[OF apos apos])
  have dpos: "0 < D" using sqpos denominator by linarith
  have nonzero: "A \<noteq> 0" using apos by simp
  have bound: "v/D \<le> A/(A*A)"
    by (rule frac_le[OF _ numerator(2) sqpos denominator]) (use scale in linarith)
  have cancel: "A/(A*A) = 1/A"
    using nonzero_mult_divide_mult_cancel_left[OF nonzero, where a=1 and b=A] by simp
  have nonnegative: "0 \<le> v/D"
    by (rule divide_nonneg_nonneg) (use numerator dpos in auto)
  show ?thesis using bound cancel nonnegative by simp
qed

lemma binary_marked_shifted_binary_decay:
  fixes v D :: "nat \<Rightarrow> real" and offset :: nat
  assumes numerator: "\<And>n. 0 \<le> v n" "\<And>n. v n \<le> (2::real)^(Suc (n+offset))"
    and denominator: "\<And>n. (2::real)^(Suc (n+offset)) * 2^(Suc (n+offset)) \<le> D n"
  shows "((\<lambda>n. v n/D n) \<longlongrightarrow> 0) sequentially"
proof -
  have bound: "\<bar>v n/D n\<bar> \<le> (1/2::real)^n" for n
  proof -
    have scale: "1 \<le> (2::real)^(Suc (n+offset))" by (rule one_le_power) simp
    have first: "\<bar>v n/D n\<bar> \<le> 1/(2::real)^(Suc (n+offset))"
      by (rule binary_marked_bounded_ratio[OF scale numerator(1,2) denominator])
    have nonnegative: "0 \<le> (1/2::real)^n" by simp
    have suffix: "(1/2::real)^(Suc offset) \<le> 1" by (rule power_le_one) simp_all
    have shrink: "(1/2::real)^n*(1/2)^(Suc offset) \<le> (1/2)^n*1"
      by (rule mult_left_mono[OF suffix nonnegative])
    have exponent: "Suc (n+offset) = n+Suc offset" by simp
    have second: "(1/2::real)^(Suc (n+offset)) \<le> (1/2)^n"
      using shrink by (simp only: exponent power_add mult_1_right)
    show ?thesis using first second by (simp add: power_divide)
  qed
  show ?thesis by (rule binary_geometric_error_converges[where L=0]) (use bound in simp)
qed

lemma binary_marked_wide_prefix_residuals:
  fixes A P :: real
  shows "A*(4*A*P)-P*(4*A*A-1) = P"
    "(P+1)*(4*A*A-1)-A*(4*A*P) = 4*A*A-(P+1)"
  by (simp_all add: algebra_simps)

lemma binary_marked_prefix_from_residuals:
  fixes A D N P :: real
  assumes apos: "0 < A" and dpos: "0 < D"
    and low: "0 \<le> A*N-P*D" and high: "0 \<le> (P+1)*D-A*N"
  shows "P/A \<le> N/D" "N/D \<le> (P+1)/A"
  using apos dpos low high by (simp_all add: field_simps algebra_simps; linarith)+

lemma binary_marked_source_fraction_cells:
  fixes A P :: real
  assumes scale: "1 \<le> A" and lower: "0 \<le> P" and upper: "P+1 \<le> A"
  shows "P/A \<le> (2*A*P)/(2*A*A-1)" "(2*A*P)/(2*A*A-1) \<le> (P+1)/A"
    "P/A \<le> (4*A*P)/(4*A*A-1)" "(4*A*P)/(4*A*A-1) \<le> (P+1)/A"
proof -
  have apos: "0 < A" using scale by linarith
  have square: "A*A \<le> 2*A*A-1" "A*A \<le> 4*A*A-1"
    by (rule binary_marked_denominator_square_bounds[OF scale])+
  have sqpos: "0 < A*A" by (rule mult_pos_pos[OF apos apos])
  have oldpos: "0 < 2*A*A-1" and widepos: "0 < 4*A*A-1"
    using square sqpos by linarith+
  have growth: "A \<le> A*A"
  proof -
    have "A*1 \<le> A*A" by (rule mult_left_mono[OF scale]) (use apos in linarith)
    then show ?thesis by simp
  qed
  have oldhigh: "0 \<le> (P+1)*(2*A*A-1)-A*(2*A*P)"
    using binary_marked_prefix_residuals(4)[where B=A and P=P] growth upper scale sqpos
    by (simp only: power2_eq_square mult.assoc; linarith)
  have widehigh: "0 \<le> (P+1)*(4*A*A-1)-A*(4*A*P)"
    using binary_marked_wide_prefix_residuals(2)[where A=A and P=P] growth upper scale sqpos
    by (simp only: mult.assoc; linarith)
  have oldlow: "0 \<le> A*(2*A*P)-P*(2*A*A-1)"
    using binary_marked_prefix_residuals(3)[where B=A and P=P] lower
    by (simp only: power2_eq_square mult.assoc)
  have widelow: "0 \<le> A*(4*A*P)-P*(4*A*A-1)"
    using binary_marked_wide_prefix_residuals(1)[where A=A and P=P] lower by simp
  note old = binary_marked_prefix_from_residuals[OF apos oldpos oldlow oldhigh]
  note wide = binary_marked_prefix_from_residuals[OF apos widepos widelow widehigh]
  show "P/A \<le> (2*A*P)/(2*A*A-1)" by (rule old(1))
  show "(2*A*P)/(2*A*A-1) \<le> (P+1)/A" by (rule old(2))
  show "P/A \<le> (4*A*P)/(4*A*A-1)" by (rule wide(1))
  show "(4*A*P)/(4*A*A-1) \<le> (P+1)/A" by (rule wide(2))
qed

lemma binary_marked_scaled_fraction_limit:
  fixes P :: "nat \<Rightarrow> real" and f :: real and wide :: bool and offset :: nat
  assumes lower: "\<And>n. 0 \<le> P n"
    and upper: "\<And>n. P n+1 \<le> (2::real)^(Suc (n+offset))"
    and source_low: "\<And>n. P n / (2::real)^(Suc (n+offset)) \<le> f"
    and source_high: "\<And>n. f < (P n+1) / (2::real)^(Suc (n+offset))"
  shows "((\<lambda>n. if wide then (4*2^(Suc (n+offset))*P n)/(4*2^(Suc (n+offset))*2^(Suc (n+offset))-1)
      else (2*2^(Suc (n+offset))*P n)/(2*2^(Suc (n+offset))*2^(Suc (n+offset))-1)) \<longlongrightarrow> f) sequentially"
proof -
  let ?F = "\<lambda>n. if wide then (4*2^(Suc (n+offset))*P n)/(4*2^(Suc (n+offset))*2^(Suc (n+offset))-1)
      else (2*2^(Suc (n+offset))*P n)/(2*2^(Suc (n+offset))*2^(Suc (n+offset))-1)"
  have bound: "\<bar>?F n-f\<bar> \<le> (1/2::real)^n" for n
  proof -
    have scale: "1 \<le> (2::real)^(Suc (n+offset))" by (rule one_le_power) simp
    note cells = binary_marked_source_fraction_cells[OF scale lower[of n] upper[of n]]
    have candidatelow: "P n/(2::real)^(Suc (n+offset)) \<le> ?F n"
      using cells by (cases wide) simp_all
    have candidatehigh: "?F n \<le> (P n+1)/(2::real)^(Suc (n+offset))"
      using cells by (cases wide) simp_all
    have apos: "0 < (2::real)^(Suc (n+offset))" by simp
    have first: "\<bar>?F n-f\<bar> \<le> 1/(2::real)^(Suc (n+offset))"
      by (rule binary_marked_prefix_cell_error[OF apos source_low[of n] _ candidatelow candidatehigh])
         (use source_high[of n] in linarith)
    have nonnegative: "0 \<le> (1/2::real)^n" by simp
    have suffix: "(1/2::real)^(Suc offset) \<le> 1" by (rule power_le_one) simp_all
    have shrink: "(1/2::real)^n*(1/2)^(Suc offset) \<le> (1/2)^n*1"
      by (rule mult_left_mono[OF suffix nonnegative])
    have exponent: "Suc (n+offset) = n+Suc offset" by simp
    have second: "(1/2::real)^(Suc (n+offset)) \<le> (1/2)^n"
      using shrink by (simp only: exponent power_add mult_1_right)
    show ?thesis using first second by (simp add: power_divide)
  qed
  show ?thesis by (rule binary_geometric_error_converges[where L=f, OF bound])
qed

text \<open>A source sequence supplies exact fixed-width binary prefix bits
and a half-open prefix cell for the same real f. Both second-word constructions
then have the derived third-step limit; at f=1/2 the high branch applies.
This theorem concerns the proved marked word semantics, not a Python issuer.\<close>

theorem binary_marked_source_third_limit:
  fixes f :: real and wide :: bool and digit :: "nat \<Rightarrow> int"
    and tail :: "nat \<Rightarrow> int list" and P R T D N W :: "nat \<Rightarrow> real"
    and offset :: nat
  assumes digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n) = n+offset"
    and proper: "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    and P_def: "P = (\<lambda>n. of_int (binary_coefficient_value (rev (digit n#tail n))))"
    and R_def: "R = (\<lambda>n. of_int (binary_coefficient_value (digit n#tail n)))"
    and T_def: "T = (\<lambda>n. of_int (binary_coefficient_value (tail n)))"
    and D_def: "D = (\<lambda>n. if wide then 4*(2::real)^(Suc (n+offset))*2^(Suc (n+offset))-1
      else 2*(2::real)^(Suc (n+offset))*2^(Suc (n+offset))-1)"
    and N_def: "N = (\<lambda>n. if wide then 4*(2::real)^(Suc (n+offset))*
        of_int (binary_coefficient_value (rev (digit n#tail n)))
      else 2*(2::real)^(Suc (n+offset))*of_int (binary_coefficient_value (rev (digit n#tail n))))"
    and W_def: "W = (\<lambda>n. of_int (binary_coefficient_value
      (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
       else tail n @ rev (digit n#tail n) @ [0,digit n])))"
  assumes source_low: "\<And>n. P n / (2::real)^(Suc (n+offset)) \<le> f"
    and source_high: "\<And>n. f < (P n+1) / (2::real)^(Suc (n+offset))"
  shows "((\<lambda>n. binary_periodic_marked_step (if digit n=0 then 1 else 2)
      (1+2*(N n/D n)+4*(R n/D n)) (W n/D n)) \<longlongrightarrow>
    (if f<1/2 then (5*(1+f)-3)/2 else 3*(1+f))) sequentially"
proof -
  have scale: "1 \<le> (2::real)^(Suc (n+offset))" for n by (rule one_le_power) simp
  have denominator: "(2::real)^(Suc (n+offset))*2^(Suc (n+offset)) \<le> D n" for n
    using binary_marked_denominator_square_bounds[OF scale[of n]]
    unfolding D_def by (cases wide) simp_all
  have dpos: "0 < D n" for n
  proof -
    have positive: "0 < (2::real)^(Suc (n+offset))" by simp
    have square: "0 < (2::real)^(Suc (n+offset))*2^(Suc (n+offset))" by (rule mult_pos_pos[OF positive positive])
    show ?thesis using denominator[of n] square by linarith
  qed
  have nonzero: "D n \<noteq> 0" for n using dpos[of n] by simp
  have p_nonnegative: "0 \<le> P n" and p_upper: "P n+1 \<le> (2::real)^(Suc (n+offset))" for n
  proof -
    have bits: "set (rev (digit n#tail n)) \<subseteq> {0,1}" using digit[of n] digits[of n] by auto
    note b = binary_marked_digit_word_bound[OF bits]
    have lo: "0 \<le> binary_coefficient_value (rev (digit n#tail n))" using b by blast
    have hi: "binary_coefficient_value (rev (digit n#tail n)) < (2::int)^(Suc (n+offset))"
      using b width[of n] by simp
    show "0 \<le> P n" using lo by (simp add: P_def)
    have integer_upper: "binary_coefficient_value (rev (digit n#tail n))+1 \<le> (2::int)^(Suc (n+offset))"
      using hi by arith
    have cast_upper: "(of_int (binary_coefficient_value (rev (digit n#tail n))+1)::real) \<le>
        of_int ((2::int)^(Suc (n+offset)))" using integer_upper by (simp only: of_int_le_iff)
    show "P n+1 \<le> (2::real)^(Suc (n+offset))" using cast_upper by (simp add: P_def)
  qed
  have phase: "digit n = (if f<1/2 then 0 else 1)" for n
  proof -
    have ascale: "(2::int)^(Suc (n+offset)) = 2^(Suc (length (tail n)))" using width[of n] by simp
    have bscale: "(2::int)^(n+offset) = 2^(length (tail n))" using width[of n] by simp
    have source: "binary_coefficient_value (rev (digit n#tail n)) =
        binary_coefficient_value (rev (digit n#tail n))" by simp
    have low: "of_int (binary_coefficient_value (rev (digit n#tail n))) /
        of_int ((2::int)^(Suc (n+offset))) \<le> f" using source_low[of n] by (simp add: P_def)
    have high: "f < of_int (binary_coefficient_value (rev (digit n#tail n))+1) /
        of_int ((2::int)^(Suc (n+offset)))" using source_high[of n] by (simp add: P_def)
    show ?thesis by (rule binary_marked_source_half_branch
      [OF digit[of n] digits[of n] ascale bscale source low high])
  qed
  have rlo: "0 \<le> R n" and rhi: "R n \<le> (2::real)^(Suc (n+offset))"
    and tlo: "0 \<le> T n" and thi: "T n \<le> (2::real)^(Suc (n+offset))" for n
  proof -
    have intscale: "(2::int)^(Suc (n+offset)) = 2^(Suc (length (tail n)))" using width[of n] by simp
    note b = binary_marked_source_reverse_bounds[OF digit[of n] digits[of n] intscale]
    have rcast: "(of_int (binary_coefficient_value (digit n#tail n))::real) <
        of_int ((2::int)^(Suc (n+offset)))" using b(2) by (simp only: of_int_less_iff)
    have tcast: "(of_int (binary_coefficient_value (tail n))::real) <
        of_int ((2::int)^(Suc (n+offset)))" using b(4) by (simp only: of_int_less_iff)
    show "0 \<le> R n" using b(1) by (simp add: R_def)
    show "R n \<le> (2::real)^(Suc (n+offset))" using rcast by (simp add: R_def; linarith)
    show "0 \<le> T n" using b(3) by (simp add: T_def)
    show "T n \<le> (2::real)^(Suc (n+offset))" using tcast by (simp add: T_def; linarith)
  qed
  have fraction: "((\<lambda>n. N n/D n) \<longlongrightarrow> f) sequentially"
    using binary_marked_scaled_fraction_limit[OF p_nonnegative p_upper source_low source_high, where wide=wide]
    by (cases wide) (simp_all add: N_def D_def P_def)
  have backward: "((\<lambda>n. R n/D n) \<longlongrightarrow> 0) sequentially"
    by (rule binary_marked_shifted_binary_decay[OF rlo rhi denominator])
  have suffix: "((\<lambda>n. T n/D n) \<longlongrightarrow> 0) sequentially"
    by (rule binary_marked_shifted_binary_decay[OF tlo thi denominator])
  have inverse: "((\<lambda>n. 1/D n) \<longlongrightarrow> 0) sequentially"
  proof -
    have one: "(1::real) \<le> 2^(Suc (n+offset))" for n by (rule scale)
    have zero: "(0::real) \<le> 1" by simp
    show ?thesis by (rule binary_marked_shifted_binary_decay[where v="\<lambda>_. 1" and offset=offset, OF _ one denominator]) (simp add: zero)
  qed
  have issued: "4*W n = 4*T n+N n+2*(D n+1)*of_int (digit n)" for n
  proof -
    have aeq: "((2::int)^(Suc (n+offset))) = 2^(Suc (length (tail n)))"
      by (simp only: width)
    note raw = binary_marked_source_third_numerators
      [where d="digit n" and tail="tail n" and A="(2::int)^(Suc (n+offset))"
        and P="binary_coefficient_value (rev (digit n#tail n))", OF aeq refl]
    note wc = arg_cong[OF raw(1), where f="of_int :: int \<Rightarrow> real"]
    note oc = arg_cong[OF raw(2), where f="of_int :: int \<Rightarrow> real"]
    show ?thesis using wc oc width[of n]
      unfolding W_def T_def N_def D_def P_def by (cases wide) simp_all
  qed
  show ?thesis by (rule binary_marked_third_issued_limit
    [OF phase nonzero issued fraction backward suffix inverse])
qed

text \<open>Every bounded natural has an exact fixed-width binary word,
including leading zeroes. This is an existence proof using the shared value
owner, not an executable word or occurrence generator.\<close>

lemma binary_marked_fixed_width_exists:
  fixes p n :: nat
  assumes "p < 2^n"
  shows "\<exists>word::int list. length word=n \<and> set word \<subseteq> {0,1} \<and>
    binary_coefficient_value word = int p"
  using assms
proof (induction n arbitrary: p)
  case 0
  then have "p=0" by simp
  then show ?case by (intro exI[where x="[]"]) simp
next
  case (Suc n)
  have quotient: "p div 2 < 2^n"
    using Suc.prems by (simp add: div_less_iff_less_mult power_Suc mult.commute)
  obtain word :: "int list" where word:
    "length word=n" "set word \<subseteq> {0,1}"
    "binary_coefficient_value word = int (p div 2)"
    using Suc.IH[OF quotient] by blast
  have digit_bound: "p mod 2 < 2" by simp
  have digit: "p mod 2=0 \<or> p mod 2=1" using digit_bound by arith
  have column: "int (p mod 2) + 2*int (p div 2) = int p"
    proof -
    have eq: "p mod 2 + 2*(p div 2) = p" by presburger
    show ?thesis using arg_cong[OF eq, where f=int]
      by (simp only: of_nat_add of_nat_mult of_nat_numeral)
  qed
  show ?case
    by (intro exI[where x="int (p mod 2)#word"]) (use word digit column in auto)
qed

lemma binary_marked_fixed_width_unique:
  fixes left right :: "int list"
  assumes lengths: "length left = length right"
    and ldigits: "set left \<subseteq> {0,1}" and rdigits: "set right \<subseteq> {0,1}"
    and equal: "binary_coefficient_value left = binary_coefficient_value right"
  shows "left=right"
  using lengths ldigits rdigits equal
proof (induction left arbitrary: right)
  case Nil
  then show ?case by simp
next
  case (Cons a left)
  obtain b right_tail where right: "right=b#right_tail"
    using Cons.prems(1) by (cases right) auto
  have al: "a=0 \<or> a=1" and bl: "b=0 \<or> b=1"
    using Cons.prems(2,3) right by auto
  have amod: "binary_coefficient_value (a#left) mod 2 = a"
    using al by (auto simp: binary_coefficient_value.simps mod_add_eq)
  have bmod: "binary_coefficient_value (b#right_tail) mod 2 = b"
    using bl by (auto simp: binary_coefficient_value.simps mod_add_eq)
  have mod_equal: "binary_coefficient_value (a#left) mod 2 =
      binary_coefficient_value (b#right_tail) mod 2"
    using Cons.prems(4) right by simp
  have same: "a=b" using mod_equal amod bmod by simp
  have lengths: "length left=length right_tail" using Cons.prems(1) right by simp
  have ldigits: "set left \<subseteq> {0,1}" and rdigits: "set right_tail \<subseteq> {0,1}"
    using Cons.prems(2,3) right by auto
  have equal: "binary_coefficient_value left = binary_coefficient_value right_tail"
    using Cons.prems(4) right same by (simp only: binary_coefficient_value.simps; linarith)
  have "left=right_tail" by (rule Cons.IH[OF lengths ldigits rdigits equal])
  then show ?case using right same by simp
qed

lemma binary_marked_msd_prefix_exists:
  fixes p n :: nat
  assumes bound: "p < 2^(Suc n)"
  shows "\<exists>d tail. length tail=n \<and> (d=0 \<or> d=1) \<and>
    set tail \<subseteq> {0,1} \<and> binary_coefficient_value (rev (d#tail)) = int p"
proof -
  obtain word :: "int list" where word:
    "length word=Suc n" "set word \<subseteq> {0,1}" "binary_coefficient_value word=int p"
    using binary_marked_fixed_width_exists[OF bound] by blast
  have nonempty: "rev word \<noteq> []" using word(1) by auto
  obtain d tail where split: "rev word = d#tail" using nonempty by (cases "rev word") auto
  have len: "length tail=n" using arg_cong[OF split, where f=length] word(1) by simp
  have digits: "d=0 \<or> d=1" "set tail \<subseteq> {0,1}"
    using arg_cong[OF split, where f=set] word(2) by auto
  have valuation: "binary_coefficient_value (rev (d#tail)) = int p"
    using arg_cong[OF split, where f=rev] word(3) by simp
  show ?thesis using len digits valuation by blast
qed

lemma binary_marked_floor_prefix_cell:
  fixes f :: real and n :: nat
  assumes lower: "0 \<le> f" and upper: "f<1"
  shows "0 \<le> \<lfloor>(2::real)^n*f\<rfloor>"
    "\<lfloor>(2::real)^n*f\<rfloor> < (2::int)^n"
    "of_int \<lfloor>(2::real)^n*f\<rfloor>/(2::real)^n \<le> f"
    "f < of_int (\<lfloor>(2::real)^n*f\<rfloor>+1)/(2::real)^n"
proof -
  have apos: "0 < (2::real)^n" by simp
  have nonnegative: "0 \<le> (2::real)^n*f" by (rule mult_nonneg_nonneg) (use apos lower in auto)
  have strict: "(2::real)^n*f < 2^n"
    using mult_strict_left_mono[OF upper apos] by simp
  have low: "of_int \<lfloor>(2::real)^n*f\<rfloor> \<le> (2::real)^n*f" by (rule of_int_floor_le)
  have high: "(2::real)^n*f < of_int (\<lfloor>(2::real)^n*f\<rfloor>+1)"
    using floor_correct[of "(2::real)^n*f"] by blast
  show "0 \<le> \<lfloor>(2::real)^n*f\<rfloor>" using nonnegative by (simp add: le_floor_iff)
  show "\<lfloor>(2::real)^n*f\<rfloor> < (2::int)^n" using strict by (simp add: floor_less_iff)
  show "of_int \<lfloor>(2::real)^n*f\<rfloor>/(2::real)^n \<le> f"
    using low apos by (simp add: divide_le_eq mult.commute)
  show "f < of_int (\<lfloor>(2::real)^n*f\<rfloor>+1)/(2::real)^n"
    using high apos by (simp add: less_divide_eq mult.commute)
qed

lemma binary_marked_floor_eventually_positive:
  fixes f :: real
  assumes positive: "0 < f"
  shows "\<exists>offset. \<forall>n. 0 < \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
proof -
  have decay: "((\<lambda>n. (1/2::real)^n) \<longlongrightarrow> 0) sequentially"
    by (rule LIMSEQ_power_zero) simp
  obtain offset where small: "\<forall>j\<ge>offset. norm ((1/2::real)^j-0) < f"
    using LIMSEQ_D[OF decay positive] by blast
  have positive_floor: "0 < \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>" for n
  proof -
    have index: "offset \<le> Suc (n+offset)" by simp
    have power: "(1/2::real)^(Suc (n+offset)) < f"
      using small[rule_format, OF index] by (simp add: real_norm_def)
    have reciprocal: "1/(2::real)^(Suc (n+offset)) < f"
      using power by (simp add: power_divide)
    have apos: "0 < (2::real)^(Suc (n+offset))" by simp
    have greater: "1 < (2::real)^(Suc (n+offset))*f"
      using pos_divide_less_eq[OF apos, THEN iffD1, OF reciprocal] by (simp only: mult.commute)
    have "(1::int) \<le> \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
      using greater by (simp add: le_floor_iff)
    then show ?thesis by linarith
  qed
  show ?thesis using positive_floor by blast
qed

text \<open>For every 0<f<1, an initial finite offset makes all later
canonical floor prefixes positive. The exact-width words include any leading
zeroes; the existential sequence carries no executable issuer claim.\<close>

theorem binary_marked_floor_source_exists:
  fixes f :: real
  assumes positive: "0 < f" and below: "f < 1"
  obtains offset digit tail where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n) = n+offset"
    "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    "\<And>n. of_int (binary_coefficient_value (rev (digit n#tail n))) /
      (2::real)^(Suc (n+offset)) \<le> f"
    "\<And>n. f < (of_int (binary_coefficient_value (rev (digit n#tail n)))+1) /
      (2::real)^(Suc (n+offset))"
proof -
  obtain offset where strictly_positive:
      "\<forall>n. 0 < \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    using binary_marked_floor_eventually_positive[OF positive] by blast
  let ?ok = "\<lambda>n (pair::int \<times> int list).
    (let d=fst pair; tail=snd pair;
         z=\<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor> in
      (d=0 \<or> d=1) \<and> set tail \<subseteq> {0,1} \<and> length tail=n+offset \<and>
      0 < binary_coefficient_value (rev (d#tail)) \<and>
      binary_coefficient_value (rev (d#tail))=z \<and>
      of_int (binary_coefficient_value (rev (d#tail)))/(2::real)^(Suc (n+offset)) \<le> f \<and>
      f < (of_int (binary_coefficient_value (rev (d#tail)))+1)/(2::real)^(Suc (n+offset)))"
  have witnesses: "\<forall>n. \<exists>pair. ?ok n pair"
  proof
    fix n
    let ?m = "Suc (n+offset)"
    let ?z = "\<lfloor>(2::real)^?m*f\<rfloor>"
    have f_nonnegative: "0 \<le> f" using positive by linarith
    note cell = binary_marked_floor_prefix_cell[OF f_nonnegative below, where n="?m"]
    have z0: "0 \<le> ?z" by (rule cell(1))
    have zb: "?z < (2::int)^?m" by (rule cell(2))
    have natbound: "nat ?z < (2::nat)^?m" using zb z0 by (simp add: nat_less_iff)
    obtain d tail where fields:
      "length tail=n+offset" "d=0 \<or> d=1" "set tail \<subseteq> {0,1}"
      "binary_coefficient_value (rev (d#tail))=int (nat ?z)"
      using binary_marked_msd_prefix_exists[where n="n+offset", OF natbound] by blast
    have exact: "binary_coefficient_value (rev (d#tail))=?z" using fields(4) z0 by simp
    have proper: "0 < binary_coefficient_value (rev (d#tail))" using strictly_positive[rule_format, of n] exact by simp
    have lo: "of_int ?z/(2::real)^?m \<le> f" by (rule cell(3))
    have hi: "f < of_int (?z+1)/(2::real)^?m" by (rule cell(4))
    show "\<exists>pair. ?ok n pair"
      by (intro exI[where x="(d,tail)"]) (use fields proper exact lo hi in auto)
  qed
  obtain pairs :: "nat \<Rightarrow> int \<times> int list" where pairs: "\<forall>n. ?ok n (pairs n)"
    using choice[OF witnesses] by blast
  show thesis
  proof (rule that[where offset=offset and digit="\<lambda>n. fst (pairs n)" and tail="\<lambda>n. snd (pairs n)"])
    fix n
    show "fst (pairs n)=0 \<or> fst (pairs n)=1" using pairs[rule_format, of n] by (auto simp only: Let_def)
    show "set (snd (pairs n)) \<subseteq> {0,1}" using pairs[rule_format, of n] by (auto simp only: Let_def)
    show "length (snd (pairs n))=n+offset" using pairs[rule_format, of n] by (auto simp only: Let_def)
    show "0 < binary_coefficient_value (rev (fst (pairs n)#snd (pairs n)))" using pairs[rule_format, of n] by (auto simp only: Let_def)
    show "binary_coefficient_value (rev (fst (pairs n)#snd (pairs n))) =
        \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>" using pairs[rule_format, of n] by (auto simp only: Let_def)
    show "of_int (binary_coefficient_value (rev (fst (pairs n)#snd (pairs n)))) /
        (2::real)^(Suc (n+offset)) \<le> f" using pairs[rule_format, of n] by (auto simp only: Let_def)
    show "f < (of_int (binary_coefficient_value (rev (fst (pairs n)#snd (pairs n))))+1) /
        (2::real)^(Suc (n+offset))" using pairs[rule_format, of n] by (auto simp only: Let_def)
  qed
qed

text \<open>The floor prefix is the source of both marked constructions.
The limit is for those issued finite words and does not define an irrational
scalar reverse-add operation or assert implementation refinement.\<close>

theorem binary_marked_floor_source_third_limit:
  fixes f :: real and wide :: bool
  assumes positive: "0 < f" and below: "f < 1"
  obtains offset digit tail where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n)=n+offset"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    "((\<lambda>n.
      let scale=(2::real)^(Suc (n+offset));
          prefix=of_int (binary_coefficient_value (rev (digit n#tail n)));
          backward=of_int (binary_coefficient_value (digit n#tail n));
          denominator=(if wide then 4*scale*scale-1 else 2*scale*scale-1);
          numerator=(if wide then 4*scale*prefix else 2*scale*prefix);
          reflected=of_int (binary_coefficient_value
            (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
             else tail n @ rev (digit n#tail n) @ [0,digit n]))
      in binary_periodic_marked_step (if digit n=0 then 1 else 2)
          (1+2*(numerator/denominator)+4*(backward/denominator))
          (reflected/denominator)) \<longlongrightarrow>
      (if f<1/2 then (5*(1+f)-3)/2 else 3*(1+f))) sequentially"
proof -
  obtain offset digit tail where digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n)=n+offset"
    and proper: "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    and exact: "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    and source_low: "\<And>n. of_int (binary_coefficient_value (rev (digit n#tail n))) /
      (2::real)^(Suc (n+offset)) \<le> f"
    and source_high: "\<And>n. f < (of_int (binary_coefficient_value (rev (digit n#tail n)))+1) /
      (2::real)^(Suc (n+offset))"
    by (rule binary_marked_floor_source_exists[OF positive below]) blast
  let ?P = "\<lambda>n. of_int (binary_coefficient_value (rev (digit n#tail n))) :: real"
  let ?R = "\<lambda>n. of_int (binary_coefficient_value (digit n#tail n)) :: real"
  let ?T = "\<lambda>n. of_int (binary_coefficient_value (tail n)) :: real"
  let ?D = "\<lambda>n. if wide then 4*(2::real)^(Suc (n+offset))*2^(Suc (n+offset))-1
      else 2*(2::real)^(Suc (n+offset))*2^(Suc (n+offset))-1"
  let ?N = "\<lambda>n. if wide then 4*(2::real)^(Suc (n+offset))*?P n
      else 2*(2::real)^(Suc (n+offset))*?P n"
  let ?W = "\<lambda>n. of_int (binary_coefficient_value
      (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
       else tail n @ rev (digit n#tail n) @ [0,digit n])) :: real"
  have low: "\<And>n. ?P n/(2::real)^(Suc (n+offset)) \<le> f" using source_low by simp
  have high: "\<And>n. f < (?P n+1)/(2::real)^(Suc (n+offset))" using source_high by simp
  note limit = binary_marked_source_third_limit
    [where f=f and wide=wide and digit=digit and tail=tail and offset=offset
      and P="?P" and R="?R" and T="?T" and D="?D" and N="?N" and W="?W",
      OF digit digits width proper refl refl refl refl refl refl low high]
  show thesis
  proof (rule that[where offset=offset and digit=digit and tail=tail])
    show "\<And>n. digit n=0 \<or> digit n=1" by (rule digit)
    show "\<And>n. set (tail n) \<subseteq> {0,1}" by (rule digits)
    show "\<And>n. length (tail n)=n+offset" by (rule width)
    show "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>" by (rule exact)
    show "((\<lambda>n.
      let scale=(2::real)^(Suc (n+offset));
          prefix=of_int (binary_coefficient_value (rev (digit n#tail n)));
          backward=of_int (binary_coefficient_value (digit n#tail n));
          denominator=(if wide then 4*scale*scale-1 else 2*scale*scale-1);
          numerator=(if wide then 4*scale*prefix else 2*scale*prefix);
          reflected=of_int (binary_coefficient_value
            (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
             else tail n @ rev (digit n#tail n) @ [0,digit n]))
      in binary_periodic_marked_step (if digit n=0 then 1 else 2)
          (1+2*(numerator/denominator)+4*(backward/denominator))
          (reflected/denominator)) \<longlongrightarrow>
      (if f<1/2 then (5*(1+f)-3)/2 else 3*(1+f))) sequentially"
      using limit by (simp only: Let_def)
  qed
qed

lemma binary_marked_sqrt2_third_branch:
  shows "0 < sqrt 2-1" "sqrt 2-1 < 1" "sqrt 2-1 < (1/2::real)"
    "(if sqrt 2-1 < (1/2::real) then (5*(1+(sqrt 2-1))-3)/2
      else 3*(1+(sqrt 2-1))) = (5*sqrt 2-3)/2"
proof -
  have lower: "1 < sqrt (2::real)" by (rule real_less_rsqrt) simp
  have upper: "sqrt (2::real) < 3/2" by (rule real_less_lsqrt) (simp_all add: power_divide field_simps)
  show "0 < sqrt 2-1" "sqrt 2-1 < 1" "sqrt 2-1 < (1/2::real)"
    using lower upper by (simp add: field_simps; linarith)+
  have branch: "sqrt 2-1 < (1/2::real)" using upper by (simp add: field_simps; linarith)
  show "(if sqrt 2-1 < (1/2::real) then (5*(1+(sqrt 2-1))-3)/2
      else 3*(1+(sqrt 2-1))) = (5*sqrt 2-3)/2"
    by (simp only: if_P[OF branch]; simp add: algebra_simps)
qed

lemma binary_marked_phi_third_branch:
  shows "0 < (sqrt 5-1)/2" "(sqrt 5-1)/2 < (1::real)"
    "\<not> ((sqrt 5-1)/2 < (1/2::real))"
    "(if (sqrt 5-1)/2 < (1/2::real) then (5*(1+(sqrt 5-1)/2)-3)/2
      else 3*(1+(sqrt 5-1)/2)) = 3*(1+sqrt 5)/2"
proof -
  have lower: "2 < sqrt (5::real)" by (rule real_less_rsqrt) simp
  have upper: "sqrt (5::real) < 3" by (rule real_less_lsqrt) (simp_all add: power_divide field_simps)
  show "0 < (sqrt 5-1)/2" "(sqrt 5-1)/2 < (1::real)"
    "\<not> ((sqrt 5-1)/2 < (1/2::real))" using lower upper by (simp add: field_simps; linarith)+
  have branch: "\<not> ((sqrt 5-1)/2 < (1/2::real))" using lower by (simp add: field_simps; linarith)
  show "(if (sqrt 5-1)/2 < (1/2::real) then (5*(1+(sqrt 5-1)/2)-3)/2
      else 3*(1+(sqrt 5-1)/2)) = 3*(1+sqrt 5)/2"
    by (simp only: if_not_P[OF branch]; simp add: field_simps algebra_simps)
qed

corollary binary_marked_sqrt2_floor_third_limit:
  fixes wide :: bool
  obtains offset digit tail where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n)=n+offset"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*(sqrt 2-1)\<rfloor>"
    "((\<lambda>n.
      let scale=(2::real)^(Suc (n+offset));
          prefix=of_int (binary_coefficient_value (rev (digit n#tail n)));
          backward=of_int (binary_coefficient_value (digit n#tail n));
          denominator=(if wide then 4*scale*scale-1 else 2*scale*scale-1);
          numerator=(if wide then 4*scale*prefix else 2*scale*prefix);
          reflected=of_int (binary_coefficient_value
            (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
             else tail n @ rev (digit n#tail n) @ [0,digit n]))
      in binary_periodic_marked_step (if digit n=0 then 1 else 2)
          (1+2*(numerator/denominator)+4*(backward/denominator))
          (reflected/denominator)) \<longlongrightarrow>
      (5*sqrt 2-3)/2) sequentially"
  apply (rule binary_marked_floor_source_third_limit
    [OF binary_marked_sqrt2_third_branch(1,2), where wide=wide])
  apply (rule that)
      apply assumption
     apply assumption
    apply assumption
   apply assumption
  by (simp only: binary_marked_sqrt2_third_branch(4))

corollary binary_marked_phi_floor_third_limit:
  fixes wide :: bool
  obtains offset digit tail where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n)=n+offset"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*((sqrt 5-1)/2)\<rfloor>"
    "((\<lambda>n.
      let scale=(2::real)^(Suc (n+offset));
          prefix=of_int (binary_coefficient_value (rev (digit n#tail n)));
          backward=of_int (binary_coefficient_value (digit n#tail n));
          denominator=(if wide then 4*scale*scale-1 else 2*scale*scale-1);
          numerator=(if wide then 4*scale*prefix else 2*scale*prefix);
          reflected=of_int (binary_coefficient_value
            (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
             else tail n @ rev (digit n#tail n) @ [0,digit n]))
      in binary_periodic_marked_step (if digit n=0 then 1 else 2)
          (1+2*(numerator/denominator)+4*(backward/denominator))
          (reflected/denominator)) \<longlongrightarrow>
      3*(1+sqrt 5)/2) sequentially"
  apply (rule binary_marked_floor_source_third_limit
    [OF binary_marked_phi_third_branch(1,2), where wide=wide])
  apply (rule that)
      apply assumption
     apply assumption
    apply assumption
   apply assumption
  by (simp only: binary_marked_phi_third_branch(4))

text \<open>The fixed-width zero padding is part of the source word, not
an integer normalization. These identities cover both the original and the
widened construction with the same source prefix.\<close>

lemma binary_marked_zero_padded_geometry:
  fixes source :: "int list" and wide :: bool
  defines "padded \<equiv> source @ replicate (if wide then length source+2 else length source+1) 0"
  shows "binary_coefficient_value padded = binary_coefficient_value source"
    "binary_coefficient_value (rev padded) =
      (if wide then 4*2^length source else 2*2^length source) * binary_coefficient_value (rev source)"
    "(2::real)^length padded-1 =
      (if wide then 4*2^length source*2^length source-1 else 2*2^length source*2^length source-1)"
  unfolding padded_def
  by (cases wide; simp_all add: binary_coefficient_append binary_marked_zero_word_value
      rev_append power_add power_Suc algebra_simps)+

lemma binary_marked_no_one_is_zero:
  fixes source :: "int list"
  assumes "set source \<subseteq> {0,1}" "1 \<notin> set source"
  shows "binary_coefficient_value source = 0"
  using assms by (induction source) auto

lemma binary_marked_zero_padded_properties:
  fixes digit :: int and tail word :: "int list" and wide :: bool
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
    and positive: "0 < binary_coefficient_value (rev (digit#tail))"
    and shape: "word = (digit#tail) @
      replicate (if wide then length (digit#tail)+2 else length (digit#tail)+1) 0"
  shows "set word \<subseteq> {0,1}" "0 \<in> set word" "1 \<in> set word"
proof -
  have prefix_digits: "set (digit#tail) \<subseteq> {0,1}" using digit digits by auto
  have prefix_one: "1 \<in> set (digit#tail)"
  proof (rule ccontr)
    assume absent: "1 \<notin> set (digit#tail)"
    have none: "1 \<notin> set (rev (digit#tail))" using absent by simp
    have valid: "set (rev (digit#tail)) \<subseteq> {0,1}" using prefix_digits by simp
    have "binary_coefficient_value (rev (digit#tail)) = 0"
      by (rule binary_marked_no_one_is_zero[OF valid none])
    with positive show False by simp
  qed
  show "set word \<subseteq> {0,1}" using prefix_digits shape by auto
  show "0 \<in> set word" using shape by simp
  show "1 \<in> set word" using prefix_one shape by auto
qed

theorem binary_marked_floor_reduced_zero_padded_limit:
  fixes f :: real and wide :: bool and offset :: nat
    and digit :: "nat \<Rightarrow> int" and tail :: "nat \<Rightarrow> int list"
    and word :: "nat \<Rightarrow> int list" and p q g :: "nat \<Rightarrow> nat"
  assumes digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n)=n+offset"
    and positive: "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    and source_low: "\<And>n. of_int (binary_coefficient_value (rev (digit n#tail n))) /
      (2::real)^(Suc (n+offset)) \<le> f"
    and source_high: "\<And>n. f < (of_int (binary_coefficient_value (rev (digit n#tail n)))+1) /
      (2::real)^(Suc (n+offset))"
    and shape: "\<And>n. word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0"
    and proper: "\<And>n. 0 < p n" "\<And>n. p n < q n"
    and factor: "\<And>n. 0 < g n"
    and denominator: "\<And>n. (2::nat)^length (word n)-1 = g n*q n"
    and numerator: "\<And>n. binary_coefficient_value (rev (word n)) = int (g n*p n)"
  shows "word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
proof -
  let ?A = "\<lambda>n. (2::real)^(Suc (n+offset))"
  let ?P = "\<lambda>n. of_int (binary_coefficient_value (rev (digit n#tail n))) :: real"
  let ?R = "\<lambda>n. of_int (binary_coefficient_value (digit n#tail n)) :: real"
  let ?D = "\<lambda>n. if wide then 4*?A n*?A n-1 else 2*?A n*?A n-1"
  let ?N = "\<lambda>n. if wide then 4*?A n*?P n else 2*?A n*?P n"
  have prefix_digits: "set (digit n#tail n) \<subseteq> {0,1}" for n using digit digits by auto
  have word_digits: "set (word n) \<subseteq> {0,1}"
    and word_zero: "0 \<in> set (word n)" and word_one: "1 \<in> set (word n)" for n
  proof -
    have issued: "word n = (digit n#tail n) @
      replicate (if wide then length (digit n#tail n)+2 else length (digit n#tail n)+1) 0"
      using shape[of n] width[of n] by simp
    note props = binary_marked_zero_padded_properties[OF digit[of n] digits[of n] positive[of n] issued]
    show "set (word n) \<subseteq> {0,1}" by (rule props(1))
    show "0 \<in> set (word n)" by (rule props(2))
    show "1 \<in> set (word n)" by (rule props(3))
  qed
  show "word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    by (rule binary_marked_reduced_source_issuer(2)
      [where word="word n" and p="p n" and q="q n" and g="g n",
        OF word_digits[of n] word_zero[of n] word_one[of n] proper(1)[of n]
          proper(2)[of n] factor[of n] denominator[of n] numerator[of n]])
  have geometry:
    "of_int (binary_coefficient_value (word n)) = ?R n"
    "of_int (binary_coefficient_value (rev (word n))) = ?N n"
    "(2::real)^length (word n)-1 = ?D n" for n
  proof -
    have padded: "word n = (digit n#tail n) @
      replicate (if wide then length (digit n#tail n)+2 else length (digit n#tail n)+1) 0"
      using shape[of n] width[of n] by simp
    note fields = binary_marked_zero_padded_geometry
      [where source="digit n#tail n" and wide=wide]
    show "of_int (binary_coefficient_value (word n)) = ?R n"
      using fields(1) padded by simp
    show "of_int (binary_coefficient_value (rev (word n))) = ?N n"
      using fields(2) padded width[of n] by (cases wide; simp add: algebra_simps)
    show "(2::real)^length (word n)-1 = ?D n"
      using fields(3) padded width[of n] by simp
  qed
  have low: "0 \<le> ?P n" and high: "?P n+1 \<le> ?A n" for n
  proof -
    have valid: "set (rev (digit n#tail n)) \<subseteq> {0,1}" using prefix_digits by simp
    note bound = binary_marked_digit_word_bound[OF valid]
    have int_low: "0 \<le> binary_coefficient_value (rev (digit n#tail n))" using bound by blast
    have int_high: "binary_coefficient_value (rev (digit n#tail n))+1 \<le> (2::int)^(Suc (n+offset))"
      using bound width[of n] by simp
    show "0 \<le> ?P n" using int_low by simp
    have cast_upper: "(of_int (binary_coefficient_value (rev (digit n#tail n))+1)::real)
        \<le> of_int ((2::int)^(Suc (n+offset)))"
      using int_high by (simp only: of_int_le_iff)
    show "?P n+1 \<le> ?A n" using cast_upper by simp
  qed
  have source_limit: "((\<lambda>n. ?N n / ?D n) \<longlongrightarrow> f) sequentially"
  proof -
    note limit = binary_marked_scaled_fraction_limit
      [where P="?P" and f=f and wide=wide and offset=offset, OF low high source_low source_high]
    show ?thesis using limit by (cases wide; simp_all)
  qed
  have rlow: "0 \<le> ?R n" and rhigh: "?R n \<le> ?A n" for n
  proof -
    note bound = binary_marked_digit_word_bound[OF prefix_digits[of n]]
    have int_low: "0 \<le> binary_coefficient_value (digit n#tail n)" using bound by blast
    have int_high: "binary_coefficient_value (digit n#tail n) \<le> (2::int)^(Suc (n+offset))"
      using bound width[of n] by simp
    show "0 \<le> ?R n" using int_low by simp
    have cast_upper: "(of_int (binary_coefficient_value (digit n#tail n))::real)
        \<le> of_int ((2::int)^(Suc (n+offset)))"
      using int_high by (simp only: of_int_le_iff)
    show "?R n \<le> ?A n" using cast_upper by simp
  qed
  have den_bound: "?A n * ?A n \<le> ?D n" for n
  proof -
    have scale: "1 \<le> ?A n" by (rule one_le_power) simp
    note bounds = binary_marked_denominator_square_bounds[OF scale]
    show ?thesis using bounds by (cases wide) simp_all
  qed
  have reflected_limit: "((\<lambda>n. ?R n / ?D n) \<longlongrightarrow> 0) sequentially"
    by (rule binary_marked_shifted_binary_decay
      [where v="?R" and D="?D" and offset=offset, OF rlow rhigh den_bound])
  have ratio: "real (p n)/real (q n) = ?N n/?D n" for n
    using binary_marked_reduced_source_ratio
      [where word="word n" and p="p n" and q="q n" and g="g n",
        OF factor[of n] proper(1)[of n] proper(2)[of n] denominator[of n] numerator[of n]]
      geometry(2,3)[of n] by simp
  have reduced_limit: "((\<lambda>n. real (p n)/real (q n)) \<longlongrightarrow> f) sequentially"
    using source_limit by (simp only: ratio)
  note result = binary_marked_limit_laws(4)[OF reduced_limit reflected_limit]
  show "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
    using result by (simp only: binary_periodic_marked_step_def geometry(1,3) power_one_right)
qed

text \<open>The following instantiation takes the prefix from the exact
floor cell and derives the normalized quotient factors from the source word's
greatest common divisor. The equalities define the mathematical quotient;
they do not assert an executable implementation refinement.\<close>

theorem binary_marked_floor_gcd_zero_padded_limit:
  fixes f :: real and wide :: bool and offset :: nat
    and digit :: "nat \<Rightarrow> int" and tail :: "nat \<Rightarrow> int list"
    and word :: "nat \<Rightarrow> int list" and p q g :: "nat \<Rightarrow> nat"
  assumes f: "0 < f" "f < 1"
    and digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n)=n+offset"
    and positive: "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    and floor: "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    and shape: "\<And>n. word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0"
    and g_def: "\<And>n. g n = gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)"
    and p_def: "\<And>n. p n = nat (binary_coefficient_value (rev (word n))) div
      gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)"
    and q_def: "\<And>n. q n = ((2::nat)^length (word n)-1) div
      gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)"
  shows "word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
proof -
  have word_digits: "set (word n) \<subseteq> {0,1}"
    and word_zero: "0 \<in> set (word n)" and word_one: "1 \<in> set (word n)" for n
  proof -
    have issued: "word n = (digit n#tail n) @
      replicate (if wide then length (digit n#tail n)+2 else length (digit n#tail n)+1) 0"
      using shape[of n] width[of n] by simp
    note props = binary_marked_zero_padded_properties[OF digit[of n] digits[of n] positive[of n] issued]
    show "set (word n) \<subseteq> {0,1}" by (rule props(1))
    show "0 \<in> set (word n)" by (rule props(2))
    show "1 \<in> set (word n)" by (rule props(3))
  qed
  have factor: "0 < g n" and proper1: "0 < p n" and proper2: "p n < q n"
    and denominator: "(2::nat)^length (word n)-1 = g n*q n"
    and numerator: "binary_coefficient_value (rev (word n)) = int (g n*p n)" for n
  proof -
    note reduced = binary_marked_word_gcd_source[OF word_digits[of n] word_zero[of n] word_one[of n]]
    show "0 < g n" using reduced(1) by (simp only: g_def)
    show "0 < p n" using reduced(2) by (simp only: p_def)
    show "p n < q n" using reduced(3) by (simp only: p_def q_def)
    show "(2::nat)^length (word n)-1 = g n*q n" using reduced(5) by (simp only: g_def q_def)
    show "binary_coefficient_value (rev (word n)) = int (g n*p n)"
      using reduced(6) by (simp only: g_def p_def)
  qed
  have nonnegative: "0 \<le> f" using f by simp
  have source_low: "of_int (binary_coefficient_value (rev (digit n#tail n))) /
      (2::real)^(Suc (n+offset)) \<le> f" for n
    using binary_marked_floor_prefix_cell(3)[OF nonnegative f(2), of "Suc (n+offset)"] floor[of n] by simp
  have source_high: "f < (of_int (binary_coefficient_value (rev (digit n#tail n)))+1) /
      (2::real)^(Suc (n+offset))" for n
    using binary_marked_floor_prefix_cell(4)[OF nonnegative f(2), of "Suc (n+offset)"] floor[of n] by simp
  note result = binary_marked_floor_reduced_zero_padded_limit
    [where f=f and wide=wide and offset=offset and digit=digit and tail=tail and word=word and p=p and q=q and g=g,
      OF digit digits width positive source_low source_high shape proper1 proper2 factor denominator numerator]
  show "word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)" by (rule result(1))
  show "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially" by (rule result(2))
qed

theorem binary_marked_floor_gcd_source_exists:
  fixes f :: real and wide :: bool
  assumes f: "0 < f" "f < 1"
  obtains offset digit tail word p q g where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n)=n+offset"
    "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    "\<And>n. word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0"
    "\<And>n. g n = gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)"
    "\<And>n. p n = nat (binary_coefficient_value (rev (word n))) div g n"
    "\<And>n. q n = ((2::nat)^length (word n)-1) div g n"
    "\<And>n j. word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
proof -
  obtain offset digit tail where digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n)=n+offset"
    and positive: "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    and floor: "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    and lower: "\<And>n. of_int (binary_coefficient_value (rev (digit n#tail n))) /
      (2::real)^(Suc (n+offset)) \<le> f"
    and upper: "\<And>n. f < (of_int (binary_coefficient_value (rev (digit n#tail n)))+1) /
      (2::real)^(Suc (n+offset))"
    by (rule binary_marked_floor_source_exists[OF f]) blast
  let ?word = "\<lambda>n. (digit n#tail n) @
    replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0"
  let ?v = "\<lambda>n. nat (binary_coefficient_value (rev (?word n)))"
  let ?d = "\<lambda>n. (2::nat)^length (?word n)-1"
  let ?g = "\<lambda>n. gcd (?v n) (?d n)"
  let ?p = "\<lambda>n. ?v n div ?g n"
  let ?q = "\<lambda>n. ?d n div ?g n"
  have shape: "\<And>n. ?word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0" by simp
  have gd: "\<And>n. ?g n = gcd (nat (binary_coefficient_value (rev (?word n)))) ((2::nat)^length (?word n)-1)" by simp
  have pd: "\<And>n. ?p n = nat (binary_coefficient_value (rev (?word n))) div
      gcd (nat (binary_coefficient_value (rev (?word n)))) ((2::nat)^length (?word n)-1)" by simp
  have qd: "\<And>n. ?q n = ((2::nat)^length (?word n)-1) div
      gcd (nat (binary_coefficient_value (rev (?word n)))) ((2::nat)^length (?word n)-1)" by simp
  note issued = binary_marked_floor_gcd_zero_padded_limit
    [where f=f and wide=wide and offset=offset and digit=digit and tail=tail and word="?word" and p="?p" and q="?q" and g="?g",
      OF f digit digits width positive floor shape gd pd qd]
  show thesis
  proof (rule that[where offset=offset and digit=digit and tail=tail and word="?word" and p="?p" and q="?q" and g="?g"])
    show "\<And>n. digit n=0 \<or> digit n=1" by (rule digit)
    show "\<And>n. set (tail n) \<subseteq> {0,1}" by (rule digits)
    show "\<And>n. length (tail n)=n+offset" by (rule width)
    show "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))" by (rule positive)
    show "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>" by (rule floor)
    show "\<And>n. ?word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0" by (rule shape)
    show "\<And>n. ?g n = gcd (nat (binary_coefficient_value (rev (?word n)))) ((2::nat)^length (?word n)-1)" by (rule gd)
    show "\<And>n. ?p n = nat (binary_coefficient_value (rev (?word n))) div ?g n" by simp
    show "\<And>n. ?q n = ((2::nat)^length (?word n)-1) div ?g n" by simp
    show "\<And>n j. ?word n ! (j mod length (?word n)) = int ((2*((2^j*?p n) mod ?q n)) div ?q n)"
      by (rule issued(1))
    show "((\<lambda>n. binary_periodic_marked_step 1 (1+real (?p n)/real (?q n))
      (of_int (binary_coefficient_value (?word n)) / ((2::real)^length (?word n)-1)))
      \<longlongrightarrow> 1+f) sequentially" by (rule issued(2))
  qed
qed

ML \<open>
  val checked = @{thms binary_marked_denominator_square_bounds binary_marked_bounded_ratio
    binary_marked_shifted_binary_decay binary_marked_wide_prefix_residuals
    binary_marked_prefix_from_residuals binary_marked_source_fraction_cells
    binary_marked_scaled_fraction_limit binary_marked_source_third_limit
    binary_marked_fixed_width_exists binary_marked_fixed_width_unique
    binary_marked_msd_prefix_exists
    binary_marked_floor_prefix_cell binary_marked_floor_eventually_positive
    binary_marked_floor_source_exists binary_marked_floor_source_third_limit
    binary_marked_sqrt2_third_branch binary_marked_phi_third_branch
    binary_marked_sqrt2_floor_third_limit binary_marked_phi_floor_third_limit
    binary_marked_zero_padded_geometry binary_marked_no_one_is_zero
    binary_marked_zero_padded_properties binary_marked_floor_reduced_zero_padded_limit
    binary_marked_floor_gcd_zero_padded_limit binary_marked_floor_gcd_source_exists};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted marked binary convergence";
\<close>
end
