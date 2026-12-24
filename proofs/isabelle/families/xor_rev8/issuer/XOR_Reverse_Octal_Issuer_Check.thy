theory XOR_Reverse_Octal_Issuer_Check
  imports XOR_Reverse_Octal_Sheet_Binding.XOR_Reverse_Octal_Sheet_Binding
begin

unbundle bit_operations_syntax

text \<open>Executable finite witness contract for the checked fixed-marker band.
The matching production owners are fixed_marker_band.fixed_marker_band and
fixed_marker_check.check_fixed_marker_witness.  Exact arithmetic and list
semantics are modeled here; Python execution, integer resource caps and the
source-issuer correspondence are separate refinement obligations.\<close>

datatype octal_exact_source =
    Octal_Rational nat nat
  | Octal_Root nat nat nat

record octal_issuer_witness =
  whole_lsd :: "nat list"
  fraction_msd :: "nat list"
  first_product_lsd :: "nat list"
  lower_prefix_msd :: "nat list"
  band_pairs :: "(nat \<times> nat) list"
  returned_digits :: "nat list"
  incoming_carry :: nat

definition octal_encode :: "nat list \<Rightarrow> nat" where
  "octal_encode digits = foldl (\<lambda>v d. 8*v+d) 0 digits"

definition octal_issuer_encoded :: "octal_issuer_witness \<Rightarrow> nat" where
  "octal_issuer_encoded w = octal_encode (rev (whole_lsd w) @ fraction_msd w)"

fun octal_issuer_decode_check :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "octal_issuer_decode_check n [] = (n = 0)"
| "octal_issuer_decode_check n (d#ds) =
    (n mod 8 = d \<and> octal_issuer_decode_check (n div 8) ds)"

definition octal_issuer_source_bracket :: "octal_exact_source \<Rightarrow> octal_issuer_witness \<Rightarrow> bool" where
  "octal_issuer_source_bracket source w \<longleftrightarrow>
    (let r = octal_issuer_encoded w; k = length (fraction_msd w)
     in case source of
       Octal_Rational p q \<Rightarrow> 0 < q \<and> r*q \<le> p*8^k \<and> p*8^k < (Suc r)*q
     | Octal_Root p q degree \<Rightarrow> 0 < q \<and> 0 < degree \<and> degree \<le> 64 \<and>
         r^degree*q \<le> p*8^(k*degree) \<and> p*8^(k*degree) < (Suc r)^degree*q)"

fun octal_issuer_product_check :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "octal_issuer_product_check m c input [] = True"
| "octal_issuer_product_check m c [] (z#zs) = False"
| "octal_issuer_product_check m c (d#ds) (z#zs) =
    (z = octal_product_digit m d c \<and>
      octal_issuer_product_check m (octal_carry_step m d c) ds zs)"

definition octal_issuer_first :: "octal_issuer_witness \<Rightarrow> int \<Rightarrow> nat option" where
  "octal_issuer_first w j =
    (if j < 0 then
       (let i = nat (-j-1) in if i < length (fraction_msd w) then Some (fraction_msd w ! i) else None)
     else let i = nat j in
       if i < length (first_product_lsd w) then
         Some ((if i < length (whole_lsd w) then whole_lsd w ! i else 0) XOR first_product_lsd w ! i)
       else None)"

definition octal_issuer_reflected :: "octal_issuer_witness \<Rightarrow> int \<Rightarrow> nat option" where
  "octal_issuer_reflected w j = octal_issuer_first w (int (length (whole_lsd w)) - 1 - j)"

definition octal_issuer_core :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> octal_issuer_witness \<Rightarrow> bool" where
  "octal_issuer_core m start count w \<longleftrightarrow>
    (let lower = lower_prefix_msd w; pairs = band_pairs w; k = length lower;
         p = octal_encode lower; q = 8^k;
         lo = (m*p) div q; hi = (m*(p+1)) div q;
         input = rev (whole_lsd w) @ fraction_msd w
     in (m = 2 \<or> m = 3) \<and> 0 < count \<and> count \<le> 128 \<and>
       0 < k \<and> k \<le> 512 \<and> length (whole_lsd w) \<le> 4096 \<and>
       length (fraction_msd w) \<le> 4096 \<and> length (first_product_lsd w) \<le> 8192 \<and>
       length pairs = count \<and> length (returned_digits w) = count \<and>
       (whole_lsd w = [] \<or> last (whole_lsd w) \<noteq> 0) \<and>
       list_all (\<lambda>d. d < 8) (whole_lsd w @ fraction_msd w @ first_product_lsd w @ lower @ returned_digits w) \<and>
       list_all (\<lambda>(a,b). a < 8 \<and> b < 8) pairs \<and>
       octal_issuer_decode_check (octal_issuer_encoded w) (rev (fraction_msd w) @ whole_lsd w) \<and>
       octal_issuer_product_check m 0 input (first_product_lsd w) \<and>
       list_all (\<lambda>i. octal_issuer_reflected w (start - 1 - int i) = Some (lower ! i)) [0..<k] \<and>
       list_all (\<lambda>i. octal_issuer_first w (start + int i) = Some (fst (pairs ! i)) \<and>
          octal_issuer_reflected w (start + int i) = Some (snd (pairs ! i))) [0..<count] \<and>
       lo = hi \<and> incoming_carry w = lo \<and>
       returned_digits w = octal_emit_pairs m lo pairs)"

definition octal_issuer_check :: "octal_exact_source \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> octal_issuer_witness \<Rightarrow> bool" where
  "octal_issuer_check source m start count w \<longleftrightarrow>
    octal_issuer_core m start count w \<and> octal_issuer_source_bracket source w"

lemma octal_issuer_check_core:
  "octal_issuer_check source m start count w \<Longrightarrow> octal_issuer_core m start count w"
  by (simp add: octal_issuer_check_def)

lemma octal_issuer_core_components:
  assumes "octal_issuer_core m start count w"
  shows "octal_issuer_product_check m 0 (rev (whole_lsd w) @ fraction_msd w) (first_product_lsd w)"
    "length (band_pairs w) = count"
    "length (returned_digits w) = count"
    "(m*octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w)) =
      (m*(octal_encode (lower_prefix_msd w)+1)) div (8^length (lower_prefix_msd w))"
    "returned_digits w = octal_emit_pairs m (incoming_carry w) (band_pairs w)"
  using assms unfolding octal_issuer_core_def Let_def by auto

lemma octal_issuer_check_components:
  assumes "octal_issuer_check source m start count w"
  shows "octal_issuer_source_bracket source w"
    "octal_issuer_product_check m 0 (rev (whole_lsd w) @ fraction_msd w) (first_product_lsd w)"
    "length (band_pairs w) = count"
    "length (returned_digits w) = count"
    "(m*octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w)) =
      (m*(octal_encode (lower_prefix_msd w)+1)) div (8^length (lower_prefix_msd w))"
    "returned_digits w = octal_emit_pairs m (incoming_carry w) (band_pairs w)"
  using assms unfolding octal_issuer_check_def octal_issuer_core_def Let_def by auto

lemma octal_issuer_rational_bracket:
  assumes "octal_issuer_source_bracket (Octal_Rational p q) w"
  shows "0 < q" "octal_issuer_encoded w * q \<le> p * 8^(length (fraction_msd w))"
    "p * 8^(length (fraction_msd w)) < Suc (octal_issuer_encoded w) * q"
  using assms by (simp_all add: octal_issuer_source_bracket_def Let_def)

lemma octal_issuer_root_bracket:
  assumes "octal_issuer_source_bracket (Octal_Root p q degree) w"
  shows "0 < q" "0 < degree" "degree \<le> 64"
    "(octal_issuer_encoded w)^degree*q \<le> p*8^(length (fraction_msd w)*degree)"
    "p*8^(length (fraction_msd w)*degree) < Suc (octal_issuer_encoded w)^degree*q"
  using assms by (simp_all add: octal_issuer_source_bracket_def Let_def)

lemma octal_source_digit_position:
  "int (octal_source_digit x n) = floor (8^(Suc n) * x) mod 8"
proof -
  have e: "floor (8 * octal_tail_frac x n) = int (octal_source_digit x n)"
    using octal_source_floor[of x n] by (intro floor_unique) simp_all
  have eq: "8^(Suc n)*x = 8*octal_tail_frac x n + of_int (8*floor (8^n*x))"
    unfolding octal_tail_frac_def frac_def by (simp add: algebra_simps)
  have small: "int (octal_source_digit x n) < 8" using octal_source_digit_bound[of x n] by simp
  have reduce: "int (octal_source_digit x n) mod 8 = int (octal_source_digit x n)"
    by (rule mod_pos_pos_trivial[OF _ small]) simp
  show ?thesis by (simp only: eq floor_add_int[symmetric] e; simp add: reduce)
qed

lemma octal_issuer_decode_nth:
  assumes check: "octal_issuer_decode_check value digits" and within: "i < length digits"
  shows "digits ! i = (value div 8^i) mod 8"
  using check within
proof (induction digits arbitrary: "value" i)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  show ?case
  proof (cases i)
    case 0 then show ?thesis using Cons.prems by simp
  next
    case (Suc j)
    have ok: "octal_issuer_decode_check (value div 8) ds" using Cons.prems by simp
    have bound: "j < length ds" using Cons.prems Suc by simp
    show ?thesis using Cons.IH[OF ok bound] Suc
      by (simp add: power_Suc div_mult2_eq mult.commute)
  qed
qed

lemma octal_issuer_decode_drop:
  assumes "octal_issuer_decode_check value (a @ b)"
  shows "octal_issuer_decode_check (value div 8^(length a)) b"
  using assms by (induction a arbitrary: "value") (simp_all add: power_Suc div_mult2_eq mult.commute)

lemma octal_issuer_decode_bound:
  assumes "octal_issuer_decode_check value digits"
  shows "value < 8^(length digits)"
  using assms
proof (induction digits arbitrary: "value")
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have smaller: "value div 8 < 8^(length ds)" using Cons.IH Cons.prems by simp
  have remainder: "value mod 8 < 8" by simp
  have division: "value = (value div 8)*8 + value mod 8" by simp
  show ?case using smaller remainder division by (simp add: power_Suc; linarith)
qed

lemma octal_floor_divide_nat:
  fixes y :: real and q :: nat
  assumes nonneg: "0 \<le> y" and positive: "0 < q"
  shows "floor (y / real q) = floor y div int q"
proof -
  let ?a = "floor y"
  let ?b = "?a div int q"
  let ?r = "?a mod int q"
  have rem: "0 \<le> ?r" "?r < int q" using positive by simp_all
  have decomposition: "?a = ?b * int q + ?r" by simp
  have floor: "real_of_int ?a \<le> y" "y < real_of_int (?a+1)" using floor_correct[of y] by simp_all
  have decomposition_cast: "real_of_int ?a = real_of_int (?b * int q + ?r)"
    by (rule arg_cong[OF decomposition])
  have decomposition_real: "real_of_int ?a = real_of_int ?b * real q + real_of_int ?r"
    using decomposition_cast by (simp only: of_int_add of_int_mult of_int_of_nat_eq)
  have rem_real: "0 \<le> real_of_int ?r" "real_of_int ?r < real q"
    using rem by simp_all
  have low: "real_of_int ?b * real q \<le> y"
    using floor rem_real decomposition_real by linarith
  have rem_succ: "?r + 1 \<le> int q" using rem by linarith
  have rem_succ_real: "real_of_int ?r + 1 \<le> real q"
    using rem_succ by simp
  have upper_floor: "y < real_of_int ?a + 1" using floor(2) by simp
  have high: "y < (real_of_int ?b + 1) * real q"
    using upper_floor rem_succ_real decomposition_real by (simp only: distrib_right mult_1_left; linarith)
  have q: "0 < (real q)" using positive by simp
  show ?thesis by (rule floor_unique) (use low high q in \<open>simp_all add: le_divide_eq divide_less_eq\<close>)
qed

lemma octal_floor_scaled_prefix:
  fixes x :: real
  assumes "0 \<le> x" "i \<le> k"
  shows "floor ((8::real)^i * x) = floor ((8::real)^k * x) div int (8^(k-i))"
proof -
  have split: "k = i + (k-i)" using assms by simp
  have eq: "((8::real)^k * x) / real (8^(k-i)) = (8::real)^i*x"
    by (subst split) (simp add: power_add)
  show ?thesis using octal_floor_divide_nat[of "(8::real)^k*x" "8^(k-i)"] assms eq by simp
qed

lemma octal_issuer_rational_floor:
  fixes x :: real
  assumes bracket: "octal_issuer_source_bracket (Octal_Rational p q) w"
    and source_value: "x * real q = real p"
  shows "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
proof -
  let ?k = "length (fraction_msd w)"
  let ?r = "octal_issuer_encoded w"
  have q: "0 < (real q)" using octal_issuer_rational_bracket(1)[OF bracket] by simp
  have identity: "real (p * 8^?k) = ((8::real)^?k * x) * real q"
    using source_value by (simp add: algebra_simps)
  have lo: "real (?r*q) \<le> real (p*8^?k)"
    using octal_issuer_rational_bracket(2)[OF bracket] by (metis of_nat_le_iff)
  have hi: "real (p*8^?k) < real (Suc ?r*q)"
    using octal_issuer_rational_bracket(3)[OF bracket] by (metis of_nat_less_iff)
  have lo_product: "real ?r * real q \<le> ((8::real)^?k*x) * real q"
    using lo[unfolded identity] by (simp only: of_nat_mult)
  have hi_product: "((8::real)^?k*x) * real q < real (Suc ?r) * real q"
    using hi[unfolded identity] by (simp only: of_nat_mult)
  have "real ?r \<le> (8::real)^?k*x" "(8::real)^?k*x < real (Suc ?r)"
    using lo_product hi_product q by (simp_all add: mult_less_cancel_right mult_le_cancel_right)
  then show ?thesis by (intro floor_unique) simp_all
qed

lemma octal_issuer_root_floor:
  fixes x :: real
  assumes bracket: "octal_issuer_source_bracket (Octal_Root p q degree) w"
    and nonneg: "0 \<le> x" and source_value: "x^degree * real q = real p"
  shows "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
proof -
  let ?k = "length (fraction_msd w)"
  let ?r = "octal_issuer_encoded w"
  let ?z = "(8::real)^?k * x"
  have q: "0 < (real q)" using octal_issuer_root_bracket(1)[OF bracket] by simp
  have degree: "0 < degree" by (rule octal_issuer_root_bracket(2)[OF bracket])
  have power_swap: "((8::real)^?k)^degree = ((8::real)^degree)^?k"
    by (simp only: power_mult[symmetric] mult.commute)
  have identity: "real (p * 8^(?k*degree)) = ?z^degree * real q"
    apply (simp only: of_nat_mult of_nat_power of_nat_numeral power_mult power_mult_distrib power_swap)
    using source_value by (simp add: algebra_simps)
  have lo: "real ((?r^degree)*q) \<le> real (p*8^(?k*degree))"
    using octal_issuer_root_bracket(4)[OF bracket] by (metis of_nat_le_iff)
  have hi: "real (p*8^(?k*degree)) < real ((Suc ?r)^degree*q)"
    using octal_issuer_root_bracket(5)[OF bracket] by (metis of_nat_less_iff)
  have lower: "(real ?r)^degree \<le> ?z^degree"
    using lo q identity by (simp add: mult_le_cancel_right)
  have upper: "?z^degree < (real (Suc ?r))^degree"
    using hi q identity by (simp add: mult_less_cancel_right)
  show ?thesis by (rule octal_root_bracket_floor[OF _ degree lower upper]) (use nonneg in simp)
qed

lemma octal_issuer_product_length:
  assumes "octal_issuer_product_check m c input output"
  shows "length output \<le> length input"
  using assms
  by (induction "output" arbitrary: input c) (case_tac input; auto)+

lemma octal_issuer_product_nth:
  assumes valid: "octal_issuer_product_check m c input output" and index: "i < length output"
  shows "output ! i = octal_product_digit m (input ! i)
    (octal_carry_run m (\<lambda>j. input ! j) c i)"
  using valid index
proof (induction "output" arbitrary: input c i)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  obtain d ds where input: "input = d#ds" using Cons.prems by (cases input) auto
  show ?case
  proof (cases i)
    case 0 then show ?thesis using Cons.prems input by simp
  next
    case (Suc k)
    have next_check: "octal_issuer_product_check m (octal_carry_step m d c) ds zs"
      using Cons.prems input by simp
    have within: "k < length zs" using Cons.prems Suc by simp
    have shift: "octal_carry_run m (\<lambda>j. (d#ds)!j) c (Suc k) =
      octal_carry_run m (\<lambda>j. ds!j) (octal_carry_step m d c) k"
      using octal_carry_run_shift[of m "\<lambda>j. (d#ds)!j" c 1 k] by simp
    show ?thesis using Cons.IH[OF next_check within] input Suc shift by simp
  qed
qed

definition octal_issuer_source_digits :: "octal_issuer_witness \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "octal_issuer_source_digits w x integer \<longleftrightarrow>
    (\<forall>i<length (whole_lsd w). whole_lsd w ! i = integer i) \<and>
    (\<forall>i<length (fraction_msd w). fraction_msd w ! i = octal_source_digit x i)"

definition octal_integer_digit :: "real \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_integer_digit x i = nat ((floor x div int (8^i)) mod 8)"

lemma octal_integer_digit_bound: "octal_integer_digit x i < 8"
  unfolding octal_integer_digit_def by (simp add: nat_less_iff)

lemma octal_issuer_fraction_digit_from_floor:
  fixes x :: real
  assumes accepted: "octal_issuer_core m start count w"
    and nonneg: "0 \<le> x"
    and floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    and index: "i < length (fraction_msd w)"
  shows "fraction_msd w ! i = octal_source_digit x i"
proof -
  let ?k = "length (fraction_msd w)"
  let ?j = "?k - Suc i"
  let ?decoded = "rev (fraction_msd w) @ whole_lsd w"
  have check: "octal_issuer_decode_check (octal_issuer_encoded w) ?decoded"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  have j: "?j < length ?decoded" using index by simp
  have j_small: "?j < ?k" using index by simp
  have j_inverse: "?k - Suc ?j = i" using index by simp
  have decoded_digit: "?decoded ! ?j = fraction_msd w ! i"
    using j_small j_inverse by (simp add: nth_append rev_nth)
  have list_digit: "fraction_msd w ! i = (octal_issuer_encoded w div 8^?j) mod 8"
    using octal_issuer_decode_nth[OF check j] decoded_digit by simp
  have cast_div: "int (octal_issuer_encoded w) div (8::int)^?j = int (octal_issuer_encoded w div 8^?j)"
    by (simp only: zdiv_int of_nat_power of_nat_numeral)
  have scaled: "floor ((8::real)^(Suc i) * x) = int (octal_issuer_encoded w div 8^?j)"
    using octal_floor_scaled_prefix[OF nonneg, of "Suc i" ?k] floor index cast_div by simp
  have cast_mod: "int ((octal_issuer_encoded w div 8^?j) mod 8) =
      int (octal_issuer_encoded w div 8^?j) mod 8"
    by (simp only: zmod_int of_nat_numeral)
  have "int (fraction_msd w ! i) = int (octal_source_digit x i)"
    using list_digit octal_source_digit_position[of x i] scaled cast_mod by simp
  then show ?thesis by simp
qed

lemma octal_issuer_integer_digit_from_floor:
  fixes x :: real
  assumes accepted: "octal_issuer_core m start count w"
    and nonneg: "0 \<le> x"
    and floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    and index: "i < length (whole_lsd w)"
  shows "whole_lsd w ! i = octal_integer_digit x i"
proof -
  let ?k = "length (fraction_msd w)"
  let ?decoded = "rev (fraction_msd w) @ whole_lsd w"
  have check: "octal_issuer_decode_check (octal_issuer_encoded w) ?decoded"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  have bound: "?k+i < length ?decoded" using index by simp
  have list_digit: "whole_lsd w ! i = (octal_issuer_encoded w div 8^(?k+i)) mod 8"
    using octal_issuer_decode_nth[OF check bound] by (simp add: nth_append)
  have cast_div: "int (octal_issuer_encoded w) div (8::int)^?k = int (octal_issuer_encoded w div 8^?k)"
    by (simp only: zdiv_int of_nat_power of_nat_numeral)
  have integer_floor: "floor x = int (octal_issuer_encoded w div 8^?k)"
    using octal_floor_scaled_prefix[OF nonneg, of 0 ?k] floor cast_div by simp
  have cast_digit: "(int (octal_issuer_encoded w div 8^?k) div (8::int)^i) mod 8 =
      int ((octal_issuer_encoded w div 8^?k div 8^i) mod 8)"
    by (simp only: zdiv_int zmod_int of_nat_power of_nat_numeral)
  show ?thesis using list_digit integer_floor cast_digit
    unfolding octal_integer_digit_def by (simp only: power_add div_mult2_eq of_nat_power of_nat_numeral cast_digit nat_int)
qed

lemma octal_issuer_source_digits_from_floor:
  assumes accepted: "octal_issuer_core m start count w" and nonneg: "0 \<le> x"
    and floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
  shows "octal_issuer_source_digits w x (octal_integer_digit x)"
  unfolding octal_issuer_source_digits_def
  using octal_issuer_fraction_digit_from_floor[OF accepted nonneg floor]
    octal_issuer_integer_digit_from_floor[OF accepted nonneg floor] by blast

definition octal_canonical_width :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "octal_canonical_width value width \<longleftrightarrow>
    (if width = 0 then value = 0 else 8^(width-1) \<le> value \<and> value < 8^width)"

lemma octal_issuer_integer_width_from_floor:
  fixes x :: real
  assumes accepted: "octal_issuer_core m start count w"
    and nonneg: "0 \<le> x"
    and floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
proof -
  let ?k = "length (fraction_msd w)"
  let ?q = "octal_issuer_encoded w div 8^?k"
  let ?whole = "whole_lsd w"
  have decoded: "octal_issuer_decode_check (octal_issuer_encoded w) (rev (fraction_msd w) @ ?whole)"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  have whole: "octal_issuer_decode_check ?q ?whole"
    using octal_issuer_decode_drop[OF decoded] by simp
  have cast_div: "int (octal_issuer_encoded w) div (8::int)^?k = int ?q"
    by (simp only: zdiv_int of_nat_power of_nat_numeral)
  have floor0: "nat (floor x) = ?q"
    using octal_floor_scaled_prefix[OF nonneg, of 0 ?k] floor cast_div by simp
  have canonical: "?whole = [] \<or> last ?whole \<noteq> 0"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  show ?thesis
  proof (cases "?whole = []")
    case True then show ?thesis using whole floor0 by (simp add: octal_canonical_width_def)
  next
    case False
    have positive_length: "0 < length ?whole" using False by simp
    have last_nonzero: "last ?whole \<noteq> 0" using canonical False by simp
    have last_digit: "last ?whole = (?q div 8^(length ?whole-1)) mod 8"
      using octal_issuer_decode_nth[OF whole, of "length ?whole-1"] False by (simp add: last_conv_nth)
    have lower: "8^(length ?whole-1) \<le> ?q"
    proof (rule ccontr)
      assume "\<not> 8^(length ?whole-1) \<le> ?q"
      then have "?q div 8^(length ?whole-1) = 0" by (simp add: div_less)
      with last_digit last_nonzero show False by simp
    qed
    have upper: "?q < 8^(length ?whole)" by (rule octal_issuer_decode_bound[OF whole])
    show ?thesis using floor0 lower upper positive_length by (simp add: octal_canonical_width_def)
  qed
qed

lemma octal_canonical_width_zero:
  assumes "octal_canonical_width 0 width"
  shows "width = 0"
  using assms by (cases "width = 0") (auto simp: octal_canonical_width_def)

lemma octal_canonical_width_power:
  assumes "octal_canonical_width (8^t) width"
  shows "width = Suc t"
proof -
  have positive: "0 < width" using assms by (cases width) (simp_all add: octal_canonical_width_def)
  have upper: "8^t < (8::nat)^width" and lower: "(8::nat)^(width-1) \<le> 8^t"
    using assms positive by (simp_all add: octal_canonical_width_def)
  have "t < width" using upper by simp
  moreover have "width-1 \<le> t" using lower by simp
  ultimately show ?thesis using positive by linarith
qed

lemma octal_issuer_input_source:
  assumes digits: "octal_issuer_source_digits w x integer"
    and index: "i < length (rev (whole_lsd w) @ fraction_msd w)"
  shows "(rev (whole_lsd w) @ fraction_msd w) ! i =
    octal_fixed_reflect (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer) (int i)"
proof -
  have index_cast: "i < length (whole_lsd w) \<Longrightarrow>
      nat (int (length (whole_lsd w)) - 1 - int i) = length (whole_lsd w) - Suc i"
    by (simp add: nat_diff_distrib')
  show ?thesis using digits index index_cast
    unfolding octal_issuer_source_digits_def octal_fixed_reflect_def octal_source_sheet_def
    by (cases "i < length (whole_lsd w)") (auto simp: nth_append rev_nth nat_diff_distrib')
qed

lemma octal_issuer_first_source:
  assumes digits: "octal_issuer_source_digits w x integer"
    and product: "octal_issuer_product_check m 0 (rev (whole_lsd w) @ fraction_msd w) (first_product_lsd w)"
    and issued: "octal_issuer_first w j = Some d"
  shows "d = octal_first_xor_sheet m (length (whole_lsd w))
    (octal_source_sheet x (length (whole_lsd w)) integer) j"
proof (cases "j < 0")
  case True
  then show ?thesis using issued digits
    unfolding octal_issuer_first_def octal_issuer_source_digits_def
      octal_first_xor_sheet_def octal_first_product_sheet_def octal_source_sheet_def Let_def by (auto split: if_splits)
next
  case False
  let ?input = "rev (whole_lsd w) @ fraction_msd w"
  let ?source = "octal_source_sheet x (length (whole_lsd w)) integer"
  let ?reflected = "\<lambda>i. octal_fixed_reflect (length (whole_lsd w)) ?source (int i)"
  let ?i = "nat j"
  have within: "?i < length (first_product_lsd w)"
    using issued False unfolding octal_issuer_first_def Let_def by (auto split: if_splits)
  have source_index: "?i < length ?input"
    using octal_issuer_product_length[OF product] within by linarith
  have carry: "octal_carry_run m (\<lambda>i. ?input ! i) 0 ?i = octal_carry_run m ?reflected 0 ?i"
  proof (rule octal_carry_run_prefix_cong)
    fix i assume "i < ?i"
    then have "i < length ?input" using source_index by linarith
    then show "?input ! i = ?reflected i" by (rule octal_issuer_input_source[OF digits])
  qed
  have product_digit: "first_product_lsd w ! ?i =
      octal_product_digit m (?reflected ?i) (octal_carry_run m ?reflected 0 ?i)"
    using octal_issuer_product_nth[OF product within] octal_issuer_input_source[OF digits source_index] carry by simp
  show ?thesis using issued digits False within product_digit
    unfolding octal_issuer_first_def octal_issuer_source_digits_def octal_first_xor_sheet_def
      octal_first_product_sheet_def octal_source_sheet_def Let_def by auto
qed

lemma octal_issuer_reflected_source:
  assumes digits: "octal_issuer_source_digits w x integer"
    and product: "octal_issuer_product_check m 0 (rev (whole_lsd w) @ fraction_msd w) (first_product_lsd w)"
    and issued: "octal_issuer_reflected w j = Some d"
  shows "d = octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer)) j"
  using octal_issuer_first_source[OF digits product] issued
    unfolding octal_issuer_reflected_def octal_fixed_reflect_def by blast

text \<open>This predicate names the remaining source bridge: every finite cell
used by the checked witness must equal the mathematical fixed-marker sheet.
It is not implied here merely by acceptance of the arithmetic bracket.\<close>

definition octal_issuer_source_binding ::
  "octal_issuer_witness \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> bool" where
  "octal_issuer_source_binding w first reflected start \<longleftrightarrow>
    (\<forall>i<length (lower_prefix_msd w). octal_issuer_reflected w (start-1-int i) = Some (reflected (start-1-int i))) \<and>
    (\<forall>i<length (band_pairs w). octal_issuer_first w (start+int i) = Some (first (start+int i)) \<and>
      octal_issuer_reflected w (start+int i) = Some (reflected (start+int i)))"

lemma octal_issuer_checked_source_binding:
  assumes accepted: "octal_issuer_core m start count w"
    and digits: "octal_issuer_source_digits w x integer"
  shows "octal_issuer_source_binding w
    (octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer))
    (octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer))) start"
  using accepted digits octal_issuer_core_components(1)[OF accepted]
    octal_issuer_first_source octal_issuer_reflected_source
  unfolding octal_issuer_core_def octal_issuer_source_binding_def Let_def
  by (auto simp: list_all_iff)

theorem octal_issuer_rational_source_binding:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Rational p q) m start count w"
    and nonneg: "0 \<le> x" and source_value: "x * real q = real p"
  shows "octal_issuer_source_binding w
    (octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))
    (octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))) start"
proof -
  have bracket: "octal_issuer_source_bracket (Octal_Rational p q) w"
    by (rule octal_issuer_check_components(1)[OF accepted])
  have floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    by (rule octal_issuer_rational_floor[OF bracket source_value])
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF octal_issuer_check_core[OF accepted] nonneg floor])
  show ?thesis by (rule octal_issuer_checked_source_binding[OF octal_issuer_check_core[OF accepted] digits])
qed

theorem octal_issuer_root_source_binding:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Root p q degree) m start count w"
    and nonneg: "0 \<le> x" and source_value: "x^degree * real q = real p"
  shows "octal_issuer_source_binding w
    (octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))
    (octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))) start"
proof -
  have bracket: "octal_issuer_source_bracket (Octal_Root p q degree) w"
    by (rule octal_issuer_check_components(1)[OF accepted])
  have floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    by (rule octal_issuer_root_floor[OF bracket nonneg source_value])
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF octal_issuer_check_core[OF accepted] nonneg floor])
  show ?thesis by (rule octal_issuer_checked_source_binding[OF octal_issuer_check_core[OF accepted] digits])
qed

corollary octal_issuer_rational_width:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Rational p q) m start count w"
    and nonneg: "0 \<le> x" and source_value: "x * real q = real p"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
  by (rule octal_issuer_integer_width_from_floor[OF octal_issuer_check_core[OF accepted] nonneg
      octal_issuer_rational_floor[OF octal_issuer_check_components(1)[OF accepted] source_value]])

corollary octal_issuer_root_width:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Root p q degree) m start count w"
    and nonneg: "0 \<le> x" and source_value: "x^degree * real q = real p"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
  by (rule octal_issuer_integer_width_from_floor[OF octal_issuer_check_core[OF accepted] nonneg
      octal_issuer_root_floor[OF octal_issuer_check_components(1)[OF accepted] nonneg source_value]])

lemma octal_issuer_checked_band_transfer:
  assumes accepted: "octal_issuer_core m start count w"
    and binding: "octal_issuer_source_binding w first reflected start"
  shows "octal_checked_issued_band m first reflected start count
    (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
proof -
  have fields: "length (band_pairs w) = count"
    "(m*octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w)) =
      (m*(octal_encode (lower_prefix_msd w)+1)) div (8^length (lower_prefix_msd w))"
    "returned_digits w = octal_emit_pairs m (incoming_carry w) (band_pairs w)"
    using octal_issuer_core_components[OF accepted] by auto
  have prefix: "lower_prefix_msd w = map (octal_lower_at start reflected) [0..<length (lower_prefix_msd w)]"
    using accepted binding unfolding octal_issuer_core_def octal_issuer_source_binding_def
      octal_lower_at_def Let_def
    by (intro nth_equalityI) (auto simp: list_all_iff nth_equalityI)
  have pairs: "band_pairs w = octal_source_pairs first reflected start count"
    using accepted binding fields unfolding octal_issuer_core_def octal_issuer_source_binding_def
      octal_source_pairs_def Let_def
    by (intro nth_equalityI) (auto simp: list_all_iff nth_equalityI prod_eq_iff)
  have incoming: "incoming_carry w = (m * octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w))"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  show ?thesis using fields prefix pairs incoming
    unfolding octal_checked_issued_band_def octal_encode_def Let_def by simp
qed

theorem octal_issuer_rational_checked_band:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Rational p q) m start count w"
    and nonneg: "0 \<le> x" and source_value: "x * real q = real p"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x))"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))"
  shows "octal_checked_issued_band m first reflected start count
    (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
  by (rule octal_issuer_checked_band_transfer[OF octal_issuer_check_core[OF accepted]])
    (use octal_issuer_rational_source_binding[OF accepted nonneg source_value] in \<open>simp add: first_def reflected_def\<close>)

theorem octal_issuer_root_checked_band:
  fixes x :: real
  assumes accepted: "octal_issuer_check (Octal_Root p q degree) m start count w"
    and nonneg: "0 \<le> x" and source_value: "x^degree * real q = real p"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x))"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))"
  shows "octal_checked_issued_band m first reflected start count
    (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
  by (rule octal_issuer_checked_band_transfer[OF octal_issuer_check_core[OF accepted]])
    (use octal_issuer_root_source_binding[OF accepted nonneg source_value] in \<open>simp add: first_def reflected_def\<close>)

corollary octal_issuer_source_sound:
  assumes accepted: "octal_issuer_core m start count w"
    and binding: "octal_issuer_source_binding w first reflected start"
    and digits: "\<And>j. reflected j < 8" and positive: "0 < m"
  shows "length (returned_digits w) = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    and "\<And>n. n < count \<Longrightarrow> returned_digits w ! n =
      octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
  using octal_checked_source_band[OF octal_issuer_checked_band_transfer[OF accepted binding] digits positive] by auto

corollary octal_issuer_exact_source_sound:
  assumes accepted: "octal_issuer_core m start count w"
    and digit_binding: "octal_issuer_source_digits w x integer"
    and integer_bound: "\<And>n. integer n < 8"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer)"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer))"
  shows "length (returned_digits w) = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    and "\<And>n. n < count \<Longrightarrow> returned_digits w ! n =
      octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
proof -
  have bound: "\<And>j. reflected j < 8"
    unfolding reflected_def first_def octal_fixed_reflect_def
    by (rule octal_first_xor_source_bound[OF integer_bound])
  have positive: "0 < m" using accepted unfolding octal_issuer_core_def Let_def by auto
  have binding: "octal_issuer_source_binding w first reflected start"
    using octal_issuer_checked_source_binding[OF accepted digit_binding]
    unfolding first_def reflected_def by simp
  show "length (returned_digits w) = count"
    by (rule octal_issuer_source_sound(1)[OF accepted binding bound positive])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    by (rule octal_issuer_source_sound(2)[OF accepted binding bound positive])
  fix n assume n: "n < count"
  show "returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
    by (rule octal_issuer_source_sound(3)[OF accepted binding bound positive n])
qed

text \<open>The result projection carries precisely the fixed-marker width,
first exponent, returned digits and number of checked lower-prefix digits.
This is a logical projection, not a claim about Python or JSON execution.\<close>

definition octal_checked_result ::
  "octal_exact_source \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> octal_issuer_witness \<Rightarrow>
    (nat \<times> int \<times> nat list \<times> nat) option" where
  "octal_checked_result source m start count w =
    (if octal_issuer_check source m start count w then
      Some (length (whole_lsd w), start, returned_digits w, length (lower_prefix_msd w))
     else None)"

lemma octal_checked_result_projection:
  assumes "octal_checked_result source m start count w = Some (width, exponent, result, refinement)"
  shows "octal_issuer_check source m start count w" "width = length (whole_lsd w)"
    "exponent = start" "result = returned_digits w" "refinement = length (lower_prefix_msd w)"
    "length result = count"
  using assms octal_issuer_check_components(4)
  by (auto simp: octal_checked_result_def split: if_splits)

lemma octal_checked_result_refuses:
  assumes "\<not> octal_issuer_check source m start count w"
  shows "octal_checked_result source m start count w = None"
  using assms by (simp add: octal_checked_result_def)

text \<open>A small witness recorded from the fixed-marker 8/7 request, represented
in the same whole-LSD, fractional-MSD, product, prefix and ordered-pair fields.
The equality below is a finite arithmetic check, not an installed-code receipt.\<close>

definition octal_issuer_example_witness :: octal_issuer_witness where
  "octal_issuer_example_witness =
    \<lparr>whole_lsd = [1], fraction_msd = [1,1,1], first_product_lsd = [2,2,2,2],
      lower_prefix_msd = [2], band_pairs = [(1,2),(1,2),(3,3)],
      returned_digits = [5,5,5], incoming_carry = 0\<rparr>"

lemma octal_issuer_upt_one: "[0..<1::nat] = [0]"
  by (simp only: upt_rec[of 0 1] upt_rec[of 1 1]) simp

lemma octal_issuer_upt_three: "[0..<3::nat] = [0,1,2]"
proof (rule nth_equalityI)
  show "length [0..<3::nat] = length [0,1,2]" by simp
  fix i assume "i < length [0..<3::nat]"
  then have bound: "i < 3" by simp
  consider "i = 0" | "i = 1" | "i = 2" using bound by linarith
  then show "[0..<3::nat] ! i = [0,1,2] ! i" by cases simp_all
qed

lemma octal_issuer_example_checked:
  "octal_checked_result (Octal_Rational 8 7) 2 (-2) 3 octal_issuer_example_witness =
    Some (1, -2, [5,5,5], 1)"
  by (simp add: octal_checked_result_def octal_issuer_check_def octal_issuer_core_def octal_issuer_example_witness_def
      octal_issuer_source_bracket_def octal_issuer_encoded_def octal_encode_def
      octal_issuer_reflected_def octal_issuer_first_def octal_product_digit_def octal_carry_step_def
      list_all_iff octal_issuer_upt_one octal_issuer_upt_three Let_def)

lemma octal_issuer_example_tampered_result:
  "octal_checked_result (Octal_Rational 8 7) 2 (-2) 3
    (octal_issuer_example_witness\<lparr>returned_digits := [4,5,5]\<rparr>) = None"
  by (simp add: octal_checked_result_def octal_issuer_check_def octal_issuer_core_def octal_issuer_example_witness_def
      octal_issuer_source_bracket_def octal_issuer_encoded_def octal_encode_def
      octal_issuer_reflected_def octal_issuer_first_def octal_product_digit_def octal_carry_step_def
      list_all_iff octal_issuer_upt_one octal_issuer_upt_three Let_def)

lemma octal_issuer_example_tampered_source:
  "octal_checked_result (Octal_Rational 8 7) 2 (-2) 3
    (octal_issuer_example_witness\<lparr>fraction_msd := [1,1,2]\<rparr>) = None"
  by (simp add: octal_checked_result_def octal_issuer_check_def octal_issuer_core_def octal_issuer_example_witness_def
      octal_issuer_source_bracket_def octal_issuer_encoded_def octal_encode_def
      octal_issuer_reflected_def octal_issuer_first_def octal_product_digit_def octal_carry_step_def
      list_all_iff octal_issuer_upt_one octal_issuer_upt_three Let_def)

ML \<open>
  val checked = @{thms octal_checked_result_projection octal_checked_result_refuses
    octal_issuer_example_checked octal_issuer_example_tampered_result octal_issuer_example_tampered_source
    octal_issuer_rational_checked_band octal_issuer_root_checked_band
    octal_issuer_rational_source_binding octal_issuer_root_source_binding
    octal_issuer_rational_width octal_issuer_root_width octal_canonical_width_zero octal_canonical_width_power
    octal_issuer_integer_width_from_floor octal_integer_digit_bound octal_issuer_fraction_digit_from_floor
    octal_issuer_integer_digit_from_floor octal_issuer_source_digits_from_floor octal_issuer_decode_nth octal_issuer_decode_drop
    octal_issuer_decode_bound octal_floor_divide_nat octal_floor_scaled_prefix octal_issuer_exact_source_sound octal_source_digit_position octal_issuer_input_source octal_issuer_first_source
    octal_issuer_reflected_source octal_issuer_checked_source_binding octal_issuer_rational_floor octal_issuer_root_floor
    octal_issuer_product_length octal_issuer_product_nth octal_issuer_check_components octal_issuer_check_core octal_issuer_core_components octal_issuer_rational_bracket
    octal_issuer_root_bracket octal_issuer_checked_band_transfer octal_issuer_source_sound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted octal issuer checker";
\<close>

end
