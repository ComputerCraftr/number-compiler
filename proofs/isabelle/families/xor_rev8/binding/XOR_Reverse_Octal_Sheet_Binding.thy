theory XOR_Reverse_Octal_Sheet_Binding
  imports
    XOR_Reverse_Octal_Carry_Sync.XOR_Reverse_Octal_Source_Irrational
    XOR_Reverse_Octal_Fixed_Marker.XOR_Reverse_Octal_Fixed_Marker
begin

unbundle bit_operations_syntax

text \<open>An explicit two-sided source sheet and fixed-marker reflection. The
lower-tail representation and exact second carry are still supplied as
premises. This is a mathematical sheet model, not a theorem about the Python
issuer or its work accounting.\<close>

definition octal_source_sheet :: "real \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "octal_source_sheet x w integer j =
    (if j < 0 then octal_source_digit x (nat (-j-1))
     else if j < int w then integer (nat j) else 0)"

definition octal_fixed_reflect :: "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "octal_fixed_reflect w digits k = digits (int w - 1 - k)"

lemma octal_fixed_reflect_below_zero:
  assumes "j < 0"
  shows "octal_fixed_reflect w (octal_source_sheet x w integer) j = 0"
  using assms unfolding octal_fixed_reflect_def octal_source_sheet_def by simp

lemma octal_fixed_reflect_source_high:
  "octal_fixed_reflect w (octal_source_sheet x w integer) (int w + int n) = octal_source_digit x n"
  unfolding octal_fixed_reflect_def octal_source_sheet_def by simp

lemma octal_source_sheet_bound:
  assumes "\<And>n. integer n < 8"
  shows "octal_source_sheet x w integer j < 8"
  using assms octal_source_digit_bound unfolding octal_source_sheet_def by auto

lemma octal_carry_run_shift:
  "octal_carry_run m ds c (w+n) =
    octal_carry_run m (\<lambda>j. ds (w+j)) (octal_carry_run m ds c w) n"
  by (induction n) (simp_all add: add_Suc_right)

definition octal_first_product_sheet ::
  "nat \<Rightarrow> nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "octal_first_product_sheet m w source j =
    (if j < 0 then 0 else
      octal_product_digit m (octal_fixed_reflect w source j)
        (octal_carry_run m (\<lambda>n. octal_fixed_reflect w source (int n)) 0 (nat j)))"

definition octal_first_xor_sheet ::
  "nat \<Rightarrow> nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "octal_first_xor_sheet m w source j = source j XOR octal_first_product_sheet m w source j"

lemma octal_sheet_xor_bound:
  fixes a b :: nat
  assumes "a < 8" "b < 8"
  shows "a XOR b < 8"
proof -
  have a_cases: "a = 0 \<or> a = 1 \<or> a = 2 \<or> a = 3 \<or> a = 4 \<or> a = 5 \<or> a = 6 \<or> a = 7" using assms(1) by presburger
  have b_cases: "b = 0 \<or> b = 1 \<or> b = 2 \<or> b = 3 \<or> b = 4 \<or> b = 5 \<or> b = 6 \<or> b = 7" using assms(2) by presburger
  show ?thesis using a_cases b_cases by auto
qed

lemma octal_first_xor_source_bound:
  assumes integer: "\<And>n. integer n < 8"
  shows "octal_first_xor_sheet m w (octal_source_sheet x w integer) j < 8"
proof -
  have source: "octal_source_sheet x w integer j < 8"
    by (rule octal_source_sheet_bound[OF integer])
  have product: "octal_first_product_sheet m w (octal_source_sheet x w integer) j < 8"
    unfolding octal_first_product_sheet_def octal_product_digit_def by simp
  show ?thesis unfolding octal_first_xor_sheet_def by (rule octal_sheet_xor_bound[OF source product])
qed

lemma octal_first_xor_below_zero:
  assumes "j < 0"
  shows "octal_first_xor_sheet m w source j = source j"
  using assms unfolding octal_first_xor_sheet_def octal_first_product_sheet_def by simp

lemma octal_second_input_common_high:
  "octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))
      (int w + int n) = octal_source_digit x n"
  unfolding octal_fixed_reflect_def octal_first_xor_sheet_def octal_first_product_sheet_def
    octal_source_sheet_def by simp

definition octal_reflected_lower_tail :: "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> real" where
  "octal_reflected_lower_tail w second_input =
    suminf (\<lambda>n. real (second_input (int w - 1 - int n)) / 8 ^ (Suc n))"

text \<open>The reflected lower interface is represented by a finite prefix and a
closed remainder.  The closed endpoint is intentional: it preserves the
all-seven side until the carry interval has actually resolved.\<close>

definition octal_lower_digit :: "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_lower_digit w input n = input (int w - 1 - int n)"

fun octal_lower_prefix :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_lower_prefix d 0 = 0"
| "octal_lower_prefix d (Suc k) = 8 * octal_lower_prefix d k + d k"

definition octal_tail_value :: "(nat \<Rightarrow> nat) \<Rightarrow> real" where
  "octal_tail_value d = (\<Sum>n. real (d n) * (1/8::real) ^ Suc n)"

lemma octal_tail_summable:
  assumes digit: "\<And>n. d n < 8"
  shows "summable (\<lambda>n. real (d n) * (1/8::real) ^ Suc n)"
proof (rule summable_comparison_test'[where g="\<lambda>n. 8 * (1/8::real) ^ Suc n" and N=0])
  show "summable (\<lambda>n. 8 * (1/8::real) ^ Suc n)"
    by (simp add: power_Suc summable_mult)
  fix n :: nat assume "0 \<le> n"
  have "real (d n) \<le> 8" using digit[of n] by simp
  then show "norm (real (d n) * (1/8::real) ^ Suc n) \<le> 8 * (1/8::real) ^ Suc n"
    by (simp add: mult_right_mono)
qed

lemma octal_tail_value_bounds:
  assumes digit: "\<And>n. d n < 8"
  shows "0 \<le> octal_tail_value d" "octal_tail_value d \<le> 1"
proof -
  have summable: "summable (\<lambda>n. real (d n) * (1/8::real)^Suc n)"
    by (rule octal_tail_summable[OF digit])
  show "0 \<le> octal_tail_value d" unfolding octal_tail_value_def
    by (rule suminf_nonneg[OF summable]) simp
  have bound: "real (d n) * (1/8::real)^Suc n \<le> 7 * (1/8::real)^Suc n" for n
    by (rule mult_right_mono) (use digit[of n] in linarith, simp)
  have upper: "octal_tail_value d \<le> (\<Sum>n. 7 * (1/8::real)^Suc n)"
    unfolding octal_tail_value_def
    by (rule suminf_le[OF bound summable]) (simp add: power_Suc summable_mult)
  have summable_geom: "summable (\<lambda>n. (1/8::real)^n)" by simp
  have geom: "(\<Sum>n. (1/8::real)^n) = 8/7"
    using suminf_geometric[of "(1/8::real)"] by simp
  have factors: "(\<Sum>n. 7 * (1/8::real)^Suc n) =
      (7/8)*(\<Sum>n. (1/8::real)^n)"
    using suminf_mult[where f="\<lambda>n. (1/8::real)^n" and c="7/8", OF summable_geom]
    by (simp add: power_Suc algebra_simps)
  show "octal_tail_value d \<le> 1" using upper factors geom by simp
qed

lemma octal_lower_tail_shift:
  assumes digit: "\<And>n. d n < 8"
  shows "octal_tail_value d = (real (d 0) + octal_tail_value (d \<circ> Suc)) / 8"
proof -
  have split: "octal_tail_value d = real (d 0) / 8 +
      (\<Sum>n. real (d (Suc n)) * (1/8::real) ^ Suc (Suc n))"
    using suminf_split_head[where f="\<lambda>n. real (d n) * (1/8::real)^Suc n",
        OF octal_tail_summable[OF digit]]
    unfolding octal_tail_value_def by simp
  have shifted: "(\<Sum>n. real (d (Suc n)) * (1/8::real) ^ Suc (Suc n)) =
      octal_tail_value (d \<circ> Suc) / 8"
  proof -
    have shifted_digits: "\<And>n. (d \<circ> Suc) n < 8" using digit by simp
    have summable: "summable (\<lambda>n. real (d (Suc n)) * (1/8::real)^Suc n)"
      using octal_tail_summable[OF shifted_digits] by simp
    have divide: "(\<Sum>n. (real (d (Suc n)) * (1/8::real)^Suc n) / 8) =
        (\<Sum>n. real (d (Suc n)) * (1/8::real)^Suc n) / 8"
      by (rule suminf_divide[OF summable])
    have terms: "(\<Sum>n. real (d (Suc n)) * (1/8::real)^Suc (Suc n)) =
        (\<Sum>n. (real (d (Suc n)) * (1/8::real)^Suc n) / 8)"
      by (rule suminf_cong) (simp add: power_Suc algebra_simps)
    show ?thesis using terms divide unfolding octal_tail_value_def by simp
  qed
  show ?thesis using split shifted by simp
qed

lemma octal_tail_prefix_decomposition:
  assumes digit: "\<And>n. d n < 8"
  shows "octal_tail_value d =
    (real (octal_lower_prefix d k) + octal_tail_value (\<lambda>n. d (k+n))) / real (8^k)"
  using digit
proof (induction k arbitrary: d)
  case 0 then show ?case by simp
next
  case (Suc k)
  have tail_digit: "\<And>n. d (k+n) < 8" using Suc.prems by simp
  have shift: "octal_tail_value (\<lambda>n. d (k+n)) =
      (real (d k) + octal_tail_value (\<lambda>n. d (Suc k+n))) / 8"
    using octal_lower_tail_shift[OF tail_digit] by (simp add: comp_def add_Suc)
  show ?case using Suc.IH[where d=d, OF Suc.prems] shift
    by (simp add: power_Suc field_simps algebra_simps; linarith)
qed

lemma octal_lower_prefix_bound:
  assumes digit: "\<And>n. d n < 8"
  shows "octal_lower_prefix d k + 1 \<le> 8^k"
  using digit
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have bound: "octal_lower_prefix d k + 1 \<le> 8^k" by (rule Suc.IH[OF Suc.prems])
  have dk: "d k \<le> 7" using Suc.prems[of k] by simp
  show ?case using bound dk
    by (simp only: octal_lower_prefix.simps power_Suc; linarith)
qed

lemma octal_tail_less_one_if_nonseven:
  assumes digits: "\<And>n. d n < 8" and witness: "d k < 7"
  shows "octal_tail_value d < 1"
proof -
  have p: "octal_lower_prefix d (Suc k) + 2 \<le> 8^(Suc k)"
    using octal_lower_prefix_bound[where d=d and k=k, OF digits] witness
    by (simp add: power_Suc; linarith)
  have rest: "\<And>n. d (Suc k+n) < 8" using digits by simp
  have upper: "octal_tail_value (\<lambda>n. d (Suc k+n)) \<le> 1"
    by (rule octal_tail_value_bounds(2)[OF rest])
  have exp: "(0::real) < real (8^(Suc k) :: nat)" by simp
  have cast: "real (octal_lower_prefix d (Suc k) + 2) \<le> real (8^(Suc k) :: nat)"
    by (rule of_nat_mono[OF p])
  have numerator: "real (octal_lower_prefix d (Suc k)) + octal_tail_value (\<lambda>n. d (Suc k+n)) <
      real (8^(Suc k) :: nat)" using cast upper by simp
  have fraction: "(real (octal_lower_prefix d (Suc k)) + octal_tail_value (\<lambda>n. d (Suc k+n))) /
      real (8^(Suc k) :: nat) < 1" using numerator exp by (simp add: divide_less_eq)
  show ?thesis using octal_tail_prefix_decomposition[where d=d and k="Suc k", OF digits] fraction by simp
qed

lemma octal_reflected_tail_as_prefix:
  assumes digit: "\<And>j. input j < 8"
  shows "octal_reflected_lower_tail w input =
    (real (octal_lower_prefix (octal_lower_digit w input) k) +
      octal_tail_value (\<lambda>n. octal_lower_digit w input (k+n))) / real (8^k)"
proof -
  have bounds: "\<And>n. octal_lower_digit w input n < 8"
    using digit unfolding octal_lower_digit_def by simp
  have eq: "octal_reflected_lower_tail w input = octal_tail_value (octal_lower_digit w input)"
    unfolding octal_reflected_lower_tail_def octal_tail_value_def octal_lower_digit_def
    by (rule suminf_cong) (simp only: divide_inverse power_inverse mult_1_left)
  show ?thesis using octal_tail_prefix_decomposition[where d="octal_lower_digit w input" and k=k, OF bounds] eq by simp
qed

definition octal_lower_at :: "int \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_lower_at start input n = input (start - 1 - int n)"

lemma octal_lower_at_prefix:
  assumes digit: "\<And>j. input j < 8"
  shows "octal_tail_value (octal_lower_at start input) =
    (real (octal_lower_prefix (octal_lower_at start input) k) +
      octal_tail_value (\<lambda>n. octal_lower_at start input (k+n))) / real (8^k)"
  by (rule octal_tail_prefix_decomposition) (use digit in \<open>simp add: octal_lower_at_def\<close>)

definition octal_exact_lower_carry :: "nat \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
  "octal_exact_lower_carry m tail carry \<longleftrightarrow>
    0 \<le> tail \<and> tail < 1 \<and> int carry = floor (real m * tail)"

lemma octal_exact_lower_carry_bound3:
  assumes "octal_exact_lower_carry 3 tail carry"
  shows "carry < 3"
  using assms unfolding octal_exact_lower_carry_def
    using floor_correct[of "3 * tail"] by linarith

lemma octal_exact_lower_carry_bound2:
  assumes "octal_exact_lower_carry 2 tail carry"
  shows "carry < 2"
  using assms unfolding octal_exact_lower_carry_def
    using floor_correct[of "2 * tail"] by linarith

lemma octal_closed_prefix_carry_matches_code:
  fixes m p n :: nat and t :: real
  assumes "0 < n" "0 \<le> t" "t \<le> 1"
    and same: "(m*p) div n = (m*(p+1)) div n"
  shows "floor (real m * (real p+t) / real n) = int ((m*p) div n)"
proof -
  have lo: "floor (real m * real p / real n) = int ((m*p) div n)"
    using floor_divide_of_nat_eq[of "m*p" n] by simp
  have hi: "floor (real m * (real p+1) / real n) = int ((m*(p+1)) div n)"
    using floor_divide_of_nat_eq[of "m*(p+1)" n] by (simp add: algebra_simps)
  have eq: "floor (real m * real p / real n) = floor (real m * (real p+1) / real n)"
    using lo hi same by simp
  have "floor (real m * (real p+t) / real n) = floor (real m * real p / real n)"
    by (rule fixed_marker_closed_carry_interval[OF _ _ assms(2,3) eq]) (use assms in auto)
  then show ?thesis using lo by simp
qed


lemma octal_resolved_prefix_issues_exact_carry:
  fixes m p k :: nat and t tail :: real
  assumes tail: "0 \<le> tail" "tail < 1"
    and remainder: "0 \<le> t" "t \<le> 1"
    and representation: "tail = (real p + t) / real (8^k)"
    and resolved: "(m*p) div (8^k) = (m*(p+1)) div (8^k)"
  shows "octal_exact_lower_carry m tail ((m*p) div (8^k))"
proof -
  have eq: "floor (real m * (real p+t) / real (8^k)) = int ((m*p) div (8^k))"
    by (rule octal_closed_prefix_carry_matches_code[OF _ remainder resolved]) simp
  show ?thesis unfolding octal_exact_lower_carry_def
    using tail representation eq by (simp add: algebra_simps)
qed

lemma octal_resolved_lower_at_strict:
  fixes m k :: nat and start :: int and input :: "int \<Rightarrow> nat"
  assumes digit: "\<And>j. input j < 8" and positive: "0 < m"
    and resolved: "(m * octal_lower_prefix (octal_lower_at start input) k) div (8^k) =
      (m * (octal_lower_prefix (octal_lower_at start input) k + 1)) div (8^k)"
  shows "octal_tail_value (octal_lower_at start input) < 1"
proof -
  let ?d = "octal_lower_at start input"
  let ?p = "octal_lower_prefix ?d k"
  let ?q = "8^k :: nat"
  have digits: "\<And>n. ?d n < 8" using digit by (simp add: octal_lower_at_def)
  have rem_digits: "\<And>n. ?d (k+n) < 8" using digits by simp
  have rem: "octal_tail_value (\<lambda>n. ?d (k+n)) \<le> 1"
    by (rule octal_tail_value_bounds(2)[OF rem_digits])
  have bounded: "octal_tail_value ?d \<le> 1" by (rule octal_tail_value_bounds(2)[OF digits])
  have prefix: "?p + 1 \<le> ?q" by (rule octal_lower_prefix_bound[OF digits])
  have qpos: "0 < ?q" by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not> octal_tail_value ?d < 1"
    then have one: "octal_tail_value ?d = 1" using bounded by linarith
    have eq: "real ?q = real ?p + octal_tail_value (\<lambda>n. ?d (k+n))"
      using octal_lower_at_prefix[where input=input and start=start and k=k, OF digit] one
      by (simp add: field_simps)
    have last: "?p + 1 = ?q" using eq rem prefix by linarith
    have plt: "?p < ?q" using last by simp
    have lo: "(m*?p) div ?q < m"
      using positive plt qpos by (simp add: div_less_iff_less_mult mult.commute)
    have hi: "(m*(?p+1)) div ?q = m" using last qpos by simp
    from resolved lo hi show False by simp
  qed
qed

lemma octal_checked_lower_at_carry:
  fixes m k :: nat and start :: int and input :: "int \<Rightarrow> nat"
  assumes digit: "\<And>j. input j < 8"
    and strict: "octal_tail_value (octal_lower_at start input) < 1"
    and resolved: "(m * octal_lower_prefix (octal_lower_at start input) k) div (8^k) =
      (m * (octal_lower_prefix (octal_lower_at start input) k + 1)) div (8^k)"
  shows "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start input))
    ((m * octal_lower_prefix (octal_lower_at start input) k) div (8^k))"
proof -
  have bounds: "\<And>n. octal_lower_at start input n < 8"
    using digit by (simp add: octal_lower_at_def)
  have rest: "\<And>n. octal_lower_at start input (k+n) < 8" using bounds by simp
  show ?thesis
    by (rule octal_resolved_prefix_issues_exact_carry[OF octal_tail_value_bounds(1)[OF bounds]
      strict octal_tail_value_bounds(1)[OF rest] octal_tail_value_bounds(2)[OF rest]
      octal_lower_at_prefix[OF digit] resolved])
qed

lemma octal_rational_remainder_step:
  fixes r q :: nat
  assumes q: "0 < q" and r: "r < q"
  shows "(8*r) div q < 8" "(8*r) mod q < q"
    "8*r = q * ((8*r) div q) + (8*r) mod q"
  using q r by (simp_all add: div_less_iff_less_mult mult.commute)

text \<open>The root-digit issuer checks the analogous scaled integer bracket;
its general integer-division equivalence is the existing
Double_Reverse_Exact_Seeds.root_prefix_bounds.  The bridge from those
checked witnesses to this sheet model is not asserted here.\<close>

lemma octal_root_bracket_floor:
  fixes z :: real and r degree :: nat
  assumes nonneg: "0 \<le> z" and degree: "0 < degree"
    and lower: "(real r)^degree \<le> z^degree"
    and upper: "z^degree < (real (Suc r))^degree"
  shows "floor z = int r"
proof -
  obtain n where degree_eq: "degree = Suc n" using degree by (cases degree) auto
  have lo: "real r \<le> z"
    using lower nonneg unfolding degree_eq by (rule power_le_imp_le_base)
  have hi: "z < real (Suc r)"
    by (rule power_less_imp_less_base[OF upper]) simp
  show ?thesis by (rule floor_unique) (use lo hi in simp_all)
qed

text \<open>For a scaled rational radicand, the integer comparison checked by
an issuer implies the two power bounds after casting and dividing by the
positive denominator.  This theorem authenticates the mathematical bracket,
not the implementation that produced the witness.\<close>

definition octal_band_digit ::
  "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow>
    int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_band_digit m first_xor reflected start incoming n =
    first_xor (start + int n) XOR
      octal_product_digit m (reflected (start + int n))
        (octal_carry_run m (\<lambda>i. reflected (start + int i)) incoming n)"

lemma octal_band_first_step:
  "octal_band_digit m first_xor reflected start incoming 0 =
    first_xor start XOR ((m * reflected start + incoming) mod 8)"
  by (simp add: octal_band_digit_def octal_product_digit_def)

lemma octal_band_successor_step:
  "octal_band_digit m first_xor reflected start incoming (Suc n) =
    first_xor (start + int (Suc n)) XOR
      ((m * reflected (start + int (Suc n)) +
        octal_carry_step m (reflected (start + int n))
          (octal_carry_run m (\<lambda>i. reflected (start + int i)) incoming n)) mod 8)"
  by (simp add: octal_band_digit_def octal_product_digit_def)

text \<open>These are source-level recurrences.  They do not establish that a
particular executable produced the prefix, carry, or returned list.\<close>

text \<open>The following checker treats both issued lists and the proposed output
as untrusted.  It authenticates the lower prefix and every ordered pair
against the same source functions before checking the carry and output.  The
finite checker is a mathematical contract; it is not yet a refinement theorem
for Python's list construction or its allocation budget.\<close>

fun octal_emit_pairs :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list" where
  "octal_emit_pairs m carry [] = []"
| "octal_emit_pairs m carry ((a,b)#xs) =
    (a XOR octal_product_digit m b carry) #
      octal_emit_pairs m (octal_carry_step m b carry) xs"

lemma octal_emit_pairs_length:
  "length (octal_emit_pairs m carry xs) = length xs"
  by (induction xs arbitrary: carry) (auto split: prod.splits)

lemma octal_carry_run_prefix_cong:
  assumes equal: "\<And>i. i < n \<Longrightarrow> a i = b i"
  shows "octal_carry_run m a carry n = octal_carry_run m b carry n"
  using equal by (induction n) auto

lemma octal_carry_run_cons:
  "octal_carry_run m (\<lambda>j. snd ((p#xs)!j)) carry (Suc n) =
    octal_carry_run m (\<lambda>j. snd (xs!j)) (octal_carry_step m (snd p) carry) n"
proof -
  have shift: "(\<lambda>j. snd ((p#xs)!(1+j))) = (\<lambda>j. snd (xs!j))"
    by (rule ext) simp
  show ?thesis
    using octal_carry_run_shift[of m "\<lambda>j. snd ((p#xs)!j)" carry 1 n] shift by simp
qed

lemma octal_emit_pairs_nth:
  assumes "n < length xs"
  shows "octal_emit_pairs m carry xs ! n = fst (xs!n) XOR
    octal_product_digit m (snd (xs!n)) (octal_carry_run m (\<lambda>j. snd (xs!j)) carry n)"
  using assms
proof (induction xs arbitrary: n carry)
  case Nil then show ?case by simp
next
  case (Cons p xs)
  obtain a b where p: "p = (a,b)" by (cases p) simp
  show ?case
  proof (cases n)
    case 0 then show ?thesis by (simp add: p)
  next
    case (Suc k)
    have within: "k < length xs" using Cons.prems Suc by simp
    have run: "octal_carry_run m (\<lambda>j. snd (((a,b)#xs)!j)) carry (Suc k) =
        octal_carry_run m (\<lambda>j. snd (xs!j)) (octal_carry_step m b carry) k"
      using octal_carry_run_cons[where m=m and p="(a,b)" and xs=xs and carry=carry and n=k]
      by simp
    show ?thesis using Cons.IH[where n=k and carry="octal_carry_step m b carry", OF within]
      by (simp only: p Suc octal_emit_pairs.simps nth_Cons_Suc fst_conv snd_conv run)
  qed
qed

lemma octal_fold_lower_prefix:
  "foldl (\<lambda>p d. 8*p+d) 0 (map d [0..<k]) = octal_lower_prefix d k"
  by (induction k) (simp_all add: upt_Suc)

definition octal_source_pairs ::
  "(int \<Rightarrow> nat) \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "octal_source_pairs first_xor reflected start count =
    map (\<lambda>n. (first_xor (start + int n), reflected (start + int n))) [0..<count]"

definition octal_checked_issued_band ::
  "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow>
    nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list option" where
  "octal_checked_issued_band m first_xor reflected start count prefix pairs output =
    (let k = length prefix;
         p = foldl (\<lambda>v d. 8*v+d) 0 prefix;
         lo = (m*p) div (8^k);
         hi = (m*(p+1)) div (8^k)
     in if length pairs = count \<and> prefix = map (octal_lower_at start reflected) [0..<k] \<and>
           pairs = octal_source_pairs first_xor reflected start (length pairs) \<and>
           lo = hi \<and> output = octal_emit_pairs m lo pairs
        then Some output else None)"

lemma octal_checked_issued_band_sound:
  assumes accepted: "octal_checked_issued_band m first_xor reflected start count prefix pairs output = Some output"
  shows "prefix = map (octal_lower_at start reflected) [0..<length prefix]"
    "pairs = octal_source_pairs first_xor reflected start (length pairs)"
    "output = octal_emit_pairs m
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) pairs"
    "(m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix)) =
      (m * (octal_lower_prefix (octal_lower_at start reflected) (length prefix) + 1)) div (8^(length prefix))"
    "length output = length pairs"
    "length output = count"
proof -
  let ?d = "octal_lower_at start reflected"
  let ?p = "foldl (\<lambda>v d. 8*v+d) 0 prefix"
  have fields: "length pairs = count \<and> prefix = map ?d [0..<length prefix] \<and>
      pairs = octal_source_pairs first_xor reflected start (length pairs) \<and>
      (m*?p) div (8^(length prefix)) = (m*(?p+1)) div (8^(length prefix)) \<and>
      output = octal_emit_pairs m ((m*?p) div (8^(length prefix))) pairs"
    using accepted unfolding octal_checked_issued_band_def Let_def by (auto split: if_splits)
  have prefix: "prefix = map ?d [0..<length prefix]" using fields by blast
  have fold: "?p = octal_lower_prefix ?d (length prefix)"
  proof -
    have "?p = foldl (\<lambda>v d. 8*v+d) 0 (map ?d [0..<length prefix])"
      by (rule arg_cong[where f="foldl (\<lambda>v d. 8*v+d) 0", OF prefix])
    also have "... = octal_lower_prefix ?d (length prefix)" by (rule octal_fold_lower_prefix)
    finally show ?thesis .
  qed
  have raw_output: "output = octal_emit_pairs m ((m*?p) div (8^(length prefix))) pairs"
    using fields by blast
  have raw_resolved: "(m*?p) div (8^(length prefix)) = (m*(?p+1)) div (8^(length prefix))"
    using fields by blast
  have count: "length pairs = count" using fields by blast
  show "prefix = map ?d [0..<length prefix]" by (rule prefix)
  show "pairs = octal_source_pairs first_xor reflected start (length pairs)" using fields by blast
  show "output = octal_emit_pairs m
      ((m * octal_lower_prefix ?d (length prefix)) div (8^(length prefix))) pairs"
    using raw_output fold by simp
  show "(m * octal_lower_prefix ?d (length prefix)) div (8^(length prefix)) =
      (m * (octal_lower_prefix ?d (length prefix) + 1)) div (8^(length prefix))"
    using raw_resolved fold by simp
  show "length output = length pairs" using raw_output by (simp add: octal_emit_pairs_length)
  show "length output = count" using raw_output count by (simp add: octal_emit_pairs_length)
qed

lemma octal_checked_issued_band_order:
  assumes accepted: "octal_checked_issued_band m first_xor reflected start count prefix pairs output = Some output"
    and within: "n < length pairs"
  shows "output ! n = octal_band_digit m first_xor reflected start
    ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) n"
proof -
  have matches: "pairs = octal_source_pairs first_xor reflected start (length pairs)"
    by (rule octal_checked_issued_band_sound(2)[OF accepted])
  have emit: "output = octal_emit_pairs m
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) pairs"
    by (rule octal_checked_issued_band_sound(3)[OF accepted])
  have run_eq: "octal_carry_run m (\<lambda>j. snd (pairs!j))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) n =
    octal_carry_run m (\<lambda>j. reflected (start + int j))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) n"
  proof (rule octal_carry_run_prefix_cong)
    fix j assume smaller: "j < n"
    have jwithin: "j < length pairs" using smaller within by linarith
    have pair: "pairs!j = (first_xor (start + int j), reflected (start + int j))"
      by (subst matches) (simp add: octal_source_pairs_def jwithin)
    show "snd (pairs!j) = reflected (start + int j)" using pair by simp
  qed
  have pair: "pairs!n = (first_xor (start + int n), reflected (start + int n))"
    by (subst matches) (simp add: octal_source_pairs_def within)
  have emitted: "octal_emit_pairs m
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) pairs ! n =
      fst (pairs!n) XOR octal_product_digit m (snd (pairs!n))
        (octal_carry_run m (\<lambda>j. snd (pairs!j))
          ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) n)"
    by (rule octal_emit_pairs_nth[OF within])
  show ?thesis using emitted emit pair run_eq unfolding octal_band_digit_def by simp
qed

theorem octal_checked_source_band:
  assumes accepted: "octal_checked_issued_band m first_xor reflected start count prefix pairs output = Some output"
    and digit: "\<And>j. reflected j < 8" and positive: "0 < m"
  shows "length output = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix)))"
    and "\<And>n. n < count \<Longrightarrow> output ! n =
      octal_band_digit m first_xor reflected start
        ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) n"
proof -
  have resolved: "(m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix)) =
    (m * (octal_lower_prefix (octal_lower_at start reflected) (length prefix) + 1)) div (8^(length prefix))"
    by (rule octal_checked_issued_band_sound(4)[OF accepted])
  have strict: "octal_tail_value (octal_lower_at start reflected) < 1"
    by (rule octal_resolved_lower_at_strict[OF digit positive resolved])
  show "length output = count" by (rule octal_checked_issued_band_sound(6)[OF accepted])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix)))"
    by (rule octal_checked_lower_at_carry[OF digit strict resolved])
  fix n assume n: "n < count"
  have length_pairs: "length output = length pairs" by (rule octal_checked_issued_band_sound(5)[OF accepted])
  have count: "length pairs = count"
    using length_pairs octal_checked_issued_band_sound(6)[OF accepted] by simp
  show "output ! n = octal_band_digit m first_xor reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length prefix)) div (8^(length prefix))) n"
    by (rule octal_checked_issued_band_order[OF accepted]) (use n count in simp)
qed

lemma octal_checked_issued_band_wrong_count:
  assumes "length pairs \<noteq> count"
  shows "octal_checked_issued_band m first_xor reflected start count prefix pairs output = None"
  using assms by (simp add: octal_checked_issued_band_def Let_def)

lemma octal_checked_issued_band_tamper_prefix:
  assumes "prefix \<noteq> map (octal_lower_at start reflected) [0..<length prefix]"
  shows "octal_checked_issued_band m first_xor reflected start count prefix pairs output = None"
  using assms by (simp add: octal_checked_issued_band_def Let_def)

lemma octal_checked_issued_band_tamper_pair:
  assumes "pairs \<noteq> octal_source_pairs first_xor reflected start (length pairs)"
  shows "octal_checked_issued_band m first_xor reflected start count prefix pairs output = None"
  using assms by (simp add: octal_checked_issued_band_def Let_def)

lemma octal_checked_issued_band_tamper_output:
  assumes "output \<noteq> octal_emit_pairs m
    ((m * foldl (\<lambda>v d. 8*v+d) 0 prefix) div (8^(length prefix))) pairs"
  shows "octal_checked_issued_band m first_xor reflected start count prefix pairs output = None"
  using assms by (simp add: octal_checked_issued_band_def Let_def)

lemma octal_checked_issued_band_unresolved:
  assumes "(m * foldl (\<lambda>v d. 8*v+d) 0 prefix) div (8^(length prefix)) \<noteq>
    (m * (foldl (\<lambda>v d. 8*v+d) 0 prefix + 1)) div (8^(length prefix))"
  shows "octal_checked_issued_band m first_xor reflected start count prefix pairs output = None"
  using assms by (simp add: octal_checked_issued_band_def Let_def)

definition octal_fixed_high_output ::
  "nat \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_fixed_high_output m x w integer second_carry n =
    (let source = octal_source_sheet x w integer;
         input = (\<lambda>j. octal_fixed_reflect w source (int j));
         first_carry = octal_carry_run m input 0 w;
         d = octal_source_digit x n
     in octal_product_digit m d (octal_carry_run m (octal_source_digit x) first_carry n)
       XOR octal_product_digit m d (octal_carry_run m (octal_source_digit x) second_carry n))"

lemma octal_first_carry3_bound:
  assumes integer: "\<And>n. integer n < 8"
  shows "octal_carry_run 3 (\<lambda>n. octal_fixed_reflect w (octal_source_sheet x w integer) (int n)) 0 k < 3"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have digit: "octal_fixed_reflect w (octal_source_sheet x w integer) (int k) < 8"
    unfolding octal_fixed_reflect_def by (rule octal_source_sheet_bound[OF integer])
  show ?case using octal_carry3_range[OF digit Suc.IH] by simp
qed

lemma octal_first_carry2_bound:
  assumes integer: "\<And>n. integer n < 8"
  shows "octal_carry_run 2 (\<lambda>n. octal_fixed_reflect w (octal_source_sheet x w integer) (int n)) 0 k < 2"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have digit: "octal_fixed_reflect w (octal_source_sheet x w integer) (int k) < 8"
    unfolding octal_fixed_reflect_def by (rule octal_source_sheet_bound[OF integer])
  show ?case using octal_carry2_range[OF digit Suc.IH] by simp
qed


definition octal_second_product_high ::
  "nat \<Rightarrow> nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_second_product_high m w source carry n =
    (let second = octal_fixed_reflect w (octal_first_xor_sheet m w source);
         digits = (\<lambda>j. second (int w + int j))
     in octal_product_digit m (digits n) (octal_carry_run m digits carry n))"

definition octal_actual_two_sheet_high ::
  "nat \<Rightarrow> nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_actual_two_sheet_high m w source carry n =
    octal_first_xor_sheet m w source (int w + int n) XOR
      octal_second_product_high m w source carry n"

lemma octal_first_product_source_high:
  "octal_first_product_sheet m w (octal_source_sheet x w integer) (int w + int n) =
    octal_product_digit m (octal_source_digit x n)
      (octal_carry_run m (octal_source_digit x)
        (octal_carry_run m (\<lambda>j. octal_fixed_reflect w (octal_source_sheet x w integer) (int j)) 0 w) n)"
proof -
  have digits: "(\<lambda>j. octal_fixed_reflect w (octal_source_sheet x w integer) (int (w+j))) = octal_source_digit x"
    by (rule ext) (simp add: octal_fixed_reflect_source_high)
  show ?thesis
    unfolding octal_first_product_sheet_def
    using octal_fixed_reflect_source_high[of w x integer n]
      octal_carry_run_shift[of m "\<lambda>j. octal_fixed_reflect w (octal_source_sheet x w integer) (int j)" 0 w n] digits
    by (simp add: nat_add_distrib)
qed

lemma octal_lower_high_product:
  "octal_lower_digit w (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer))) (w+n) =
    octal_product_digit m (octal_source_digit x n)
      (octal_carry_run m (octal_source_digit x)
        (octal_carry_run m (\<lambda>j. octal_fixed_reflect w
          (octal_source_sheet x w integer) (int j)) 0 w) n)"
  unfolding octal_lower_digit_def octal_fixed_reflect_def octal_first_xor_sheet_def
  by (simp add: octal_source_sheet_def octal_first_product_source_high octal_fixed_reflect_def)

lemma octal_irrational_reflected_tail_strict:
  assumes irrational: "x \<notin> \<rat>" and mul: "m = 2 \<or> m = 3"
    and integer: "\<And>n. integer n < 8"
  shows "octal_tail_value (octal_lower_digit w (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer)))) < 1"
proof -
  let ?d = "octal_lower_digit w (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer)))"
  let ?carry = "octal_carry_run m (\<lambda>j. octal_fixed_reflect w
      (octal_source_sheet x w integer) (int j)) 0 w"
  have bounded: "\<And>n. ?d n < 8"
    unfolding octal_lower_digit_def octal_fixed_reflect_def
    by (rule octal_first_xor_source_bound[OF integer])
  have witness: "\<exists>n. ?d (w+n) < 7"
  proof (rule ccontr)
    assume no: "\<not> (\<exists>n. ?d (w+n) < 7)"
    have seven: "octal_product_digit m (octal_source_digit x n)
      (octal_carry_run m (octal_source_digit x) ?carry n) = 7" for n
    proof -
      have not_less: "\<not> ?d (w+n) < 7" using no by blast
      have exact: "?d (w+n) = 7" using bounded[of "w+n"] not_less by linarith
      show ?thesis using exact
        octal_lower_high_product[where w=w and m=m and x=x and integer=integer and n=n] by simp
    qed
    have period: "octal_source_digit x (n+2) = octal_source_digit x n" for n
    proof (cases "m = 2")
      case True
      have bound: "?carry < 2" using octal_first_carry2_bound[OF integer] True by simp
      show ?thesis using octal_product2_seven_tail_period_two[
          where ds="octal_source_digit x" and c="?carry" and N=0 and n=n, OF octal_source_digit_bound bound]
        seven True by simp
    next
      case False
      then have m3: "m = 3" using mul by simp
      have bound: "?carry < 3" using octal_first_carry3_bound[OF integer] m3 by simp
      show ?thesis using octal_product3_seven_tail_period_two[
          where ds="octal_source_digit x" and c="?carry" and N=0 and n=n, OF octal_source_digit_bound bound]
        seven m3 by simp
    qed
    have "x \<in> \<rat>" by (rule octal_two_periodic_source_rational[where x=x and n=0]) (use period in simp)
    with irrational show False by contradiction
  qed
  then obtain n where "?d (w+n) < 7" by blast
  from octal_tail_less_one_if_nonseven[where d="?d" and k="w+n", OF bounded this]
  show ?thesis .
qed

lemma octal_lower_at_high_product:
  fixes start :: int and w m n :: nat and x :: real and integer :: "nat \<Rightarrow> nat"
  shows "octal_lower_at start (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer))) (nat (max 0 start)+n) =
    octal_product_digit m (octal_source_digit x (nat (max 0 (-start))+n))
      (octal_carry_run m (octal_source_digit x)
        (octal_carry_run m (\<lambda>j. octal_fixed_reflect w
          (octal_source_sheet x w integer) (int j)) 0 w) (nat (max 0 (-start))+n))"
proof -
  have index: "int (nat (max 0 start)) - start = int (nat (max 0 (-start)))"
    by (cases "0 \<le> start") auto
  have position: "int w - 1 - (start - 1 - int (nat (max 0 start)+n)) =
      int w + int (nat (max 0 (-start))+n)"
    using index by (simp add: algebra_simps; linarith)
  have lower: "octal_lower_at start (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer))) (nat (max 0 start)+n) =
      octal_first_xor_sheet m w (octal_source_sheet x w integer)
        (int w + int (nat (max 0 (-start))+n))"
    unfolding octal_lower_at_def octal_fixed_reflect_def by (rule arg_cong[OF position])
  have source_zero: "octal_source_sheet x w integer (int w + int (nat (max 0 (-start))+n)) = 0"
  proof -
    have nonnegative: "0 \<le> int w + int (nat (max 0 (-start))+n)" by simp
    have above: "int w \<le> int w + int (nat (max 0 (-start))+n)" by simp
    show ?thesis unfolding octal_source_sheet_def using nonnegative above by auto
  qed
  have first: "octal_first_xor_sheet m w (octal_source_sheet x w integer)
      (int w + int (nat (max 0 (-start))+n)) =
    octal_product_digit m (octal_source_digit x (nat (max 0 (-start))+n))
      (octal_carry_run m (octal_source_digit x)
        (octal_carry_run m (\<lambda>j. octal_fixed_reflect w
          (octal_source_sheet x w integer) (int j)) 0 w) (nat (max 0 (-start))+n))"
    unfolding octal_first_xor_sheet_def
    using source_zero octal_first_product_source_high[
      where m=m and w=w and x=x and integer=integer and n="nat (max 0 (-start))+n"] by simp
  show ?thesis using lower first by simp
qed

lemma octal_irrational_lower_at_strict:
  assumes irrational: "x \<notin> \<rat>" and mul: "m = 2 \<or> m = 3"
    and integer: "\<And>n. integer n < 8"
  shows "octal_tail_value (octal_lower_at start (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer)))) < 1"
proof -
  let ?d = "octal_lower_at start (octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer)))"
  let ?k = "nat (max 0 start)"
  let ?offset = "nat (max 0 (-start))"
  let ?carry = "octal_carry_run m (\<lambda>j. octal_fixed_reflect w
      (octal_source_sheet x w integer) (int j)) 0 w"
  have bounded: "\<And>n. ?d n < 8"
    unfolding octal_lower_at_def octal_fixed_reflect_def
    by (rule octal_first_xor_source_bound[OF integer])
  have witness: "\<exists>n. ?d (?k+n) < 7"
  proof (rule ccontr)
    assume no: "\<not> (\<exists>n. ?d (?k+n) < 7)"
    have seven: "octal_product_digit m (octal_source_digit x n)
      (octal_carry_run m (octal_source_digit x) ?carry n) = 7" if beyond: "?offset \<le> n" for n
    proof -
      obtain t :: nat where index_eq: "n = ?offset + t" using beyond by (auto simp: le_iff_add)
      have not_less: "\<not> ?d (?k+t) < 7" using no by blast
      have exact: "?d (?k+t) = 7" using bounded[of "?k+t"] not_less by linarith
      show ?thesis using exact
        octal_lower_at_high_product[where start=start and w=w and m=m and x=x and integer=integer and n=t]
        unfolding index_eq by simp
    qed
    have period: "octal_source_digit x (n+2) = octal_source_digit x n"
      if "?offset \<le> n" for n
    proof (cases "m = 2")
      case True
      have bound: "?carry < 2" using octal_first_carry2_bound[OF integer] True by simp
      show ?thesis using octal_product2_seven_tail_period_two[
          where ds="octal_source_digit x" and c="?carry" and N="?offset" and n=n, OF octal_source_digit_bound bound]
        seven that True by simp
    next
      case False
      then have m3: "m = 3" using mul by simp
      have bound: "?carry < 3" using octal_first_carry3_bound[OF integer] m3 by simp
      show ?thesis using octal_product3_seven_tail_period_two[
          where ds="octal_source_digit x" and c="?carry" and N="?offset" and n=n, OF octal_source_digit_bound bound]
        seven that m3 by simp
    qed
    have "x \<in> \<rat>" by (rule octal_two_periodic_source_rational[where x=x and n="?offset"]) (use period in simp)
    with irrational show False by contradiction
  qed
  then obtain n where "?d (?k+n) < 7" by blast
  from octal_tail_less_one_if_nonseven[where d="?d" and k="?k+n", OF bounded this]
  show ?thesis .
qed

theorem octal_irrational_resolved_band_carry:
  assumes irrational: "x \<notin> \<rat>" and mul: "m = 2 \<or> m = 3"
    and integer: "\<And>n. integer n < 8"
    and resolved: "(m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))) k)
      div (8^k) =
      (m * (octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))) k + 1))
      div (8^k)"
  shows "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))))
    ((m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))) k)
      div (8^k))"
proof -
  have digits: "\<And>j. octal_fixed_reflect w
      (octal_first_xor_sheet m w (octal_source_sheet x w integer)) j < 8"
    unfolding octal_fixed_reflect_def by (rule octal_first_xor_source_bound[OF integer])
  show ?thesis by (rule octal_checked_lower_at_carry[OF digits
      octal_irrational_lower_at_strict[OF irrational mul integer] resolved])
qed

theorem octal_irrational_checked_issued_band:
  assumes irrational: "x \<notin> \<rat>" and multiplier: "m = 2 \<or> m = 3"
    and integer: "\<And>n. integer n < 8"
    and accepted: "octal_checked_issued_band m
      (octal_first_xor_sheet m w (octal_source_sheet x w integer))
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))
      start count prefix pairs output = Some output"
  shows "length output = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))))
      ((m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))))
      (length prefix)) div (8^(length prefix)))"
    and "\<And>n. n < length pairs \<Longrightarrow> output ! n =
      octal_band_digit m (octal_first_xor_sheet m w (octal_source_sheet x w integer))
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))) start
      ((m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))))
      (length prefix)) div (8^(length prefix))) n"
proof -
  show "length output = count"
    by (rule octal_checked_issued_band_sound(6)[OF accepted])
  have resolved: "(m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))))
      (length prefix)) div (8^(length prefix)) =
      (m * (octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))))
      (length prefix) + 1)) div (8^(length prefix))"
    by (rule octal_checked_issued_band_sound(4)[OF accepted])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)))))
      ((m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))))
      (length prefix)) div (8^(length prefix)))"
    by (rule octal_irrational_resolved_band_carry[OF irrational multiplier integer resolved])
  fix n assume n: "n < length pairs"
  show "output ! n = octal_band_digit m
      (octal_first_xor_sheet m w (octal_source_sheet x w integer))
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))) start
      ((m * octal_lower_prefix (octal_lower_at start
      (octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))))
      (length prefix)) div (8^(length prefix))) n"
    by (rule octal_checked_issued_band_order[OF accepted n])
qed

lemma octal_second_product_source_high:
  "octal_second_product_high m w (octal_source_sheet x w integer) carry n =
    octal_product_digit m (octal_source_digit x n)
      (octal_carry_run m (octal_source_digit x) carry n)"
proof -
  have digits: "(\<lambda>j. octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer)) (int w + int j)) = octal_source_digit x"
    by (rule ext) (rule octal_second_input_common_high)
  have digit: "octal_fixed_reflect w (octal_first_xor_sheet m w (octal_source_sheet x w integer))
      (int w + int n) = octal_source_digit x n"
    by (rule fun_cong[OF digits])
  show ?thesis unfolding octal_second_product_high_def Let_def using digits digit by simp
qed

lemma octal_actual_high_reduces:
  "octal_actual_two_sheet_high m w (octal_source_sheet x w integer) carry n =
    octal_fixed_high_output m x w integer carry n"
  unfolding octal_actual_two_sheet_high_def octal_first_xor_sheet_def octal_fixed_high_output_def Let_def
  by (simp add: octal_source_sheet_def octal_first_product_source_high octal_second_product_source_high)

theorem octal_actual_two_sheet_xor3_irrational_high_zero:
  fixes x :: real
  assumes irrational: "x \<notin> \<rat>" and integer: "\<And>n. integer n < 8"
    and boundary: "octal_exact_lower_carry 3
      (octal_reflected_lower_tail w (octal_fixed_reflect w
        (octal_first_xor_sheet 3 w (octal_source_sheet x w integer)))) carry"
  shows "\<exists>N. \<forall>n\<ge>N. octal_actual_two_sheet_high 3 w (octal_source_sheet x w integer) carry n = 0"
proof -
  let ?a = "octal_carry_run 3 (\<lambda>j. octal_fixed_reflect w (octal_source_sheet x w integer) (int j)) 0 w"
  have ab: "?a < 3" by (rule octal_first_carry3_bound[OF integer])
  have cb: "carry < 3" by (rule octal_exact_lower_carry_bound3[OF boundary])
  have nonperiodic: "\<not> (\<exists>N. \<forall>n\<ge>N. octal_source_digit x (n+2) = octal_source_digit x n)"
    using irrational octal_two_periodic_source_rational by blast
  show ?thesis
  proof (cases "?a \<le> carry")
    case True
    have sync: "\<exists>N. \<forall>n\<ge>N. octal_carry_run 3 (octal_source_digit x) ?a n = octal_carry_run 3 (octal_source_digit x) carry n"
      by (rule octal_carry3_nonperiodic_eventual_sync[OF octal_source_digit_bound True cb nonperiodic])
    from octal_sync_yields_zero_high_tail[OF sync]
    show ?thesis by (simp add: octal_actual_high_reduces octal_fixed_high_output_def Let_def)
  next
    case False
    have order: "carry \<le> ?a" using False by simp
    have sync: "\<exists>N. \<forall>n\<ge>N. octal_carry_run 3 (octal_source_digit x) carry n = octal_carry_run 3 (octal_source_digit x) ?a n"
      by (rule octal_carry3_nonperiodic_eventual_sync[OF octal_source_digit_bound order ab nonperiodic])
    from octal_sync_yields_zero_high_tail[OF sync]
    show ?thesis by (simp add: octal_actual_high_reduces octal_fixed_high_output_def Let_def xor.commute)
  qed
qed

theorem octal_actual_two_sheet_xor2_high_zero:
  assumes integer: "\<And>n. integer n < 8"
    and boundary: "octal_exact_lower_carry 2
      (octal_reflected_lower_tail w (octal_fixed_reflect w
        (octal_first_xor_sheet 2 w (octal_source_sheet x w integer)))) carry"
  shows "\<forall>n\<ge>1. octal_actual_two_sheet_high 2 w (octal_source_sheet x w integer) carry n = 0"
proof -
  let ?a = "octal_carry_run 2 (\<lambda>j. octal_fixed_reflect w (octal_source_sheet x w integer) (int j)) 0 w"
  have ab: "?a < 2" by (rule octal_first_carry2_bound[OF integer])
  have cb: "carry < 2" by (rule octal_exact_lower_carry_bound2[OF boundary])
  from octal_xor2_bounded_high_zero[OF octal_source_digit_bound ab cb]
  show ?thesis by (simp add: octal_actual_high_reduces octal_fixed_high_output_def Let_def)
qed

ML \<open>
  val checked = @{thms octal_checked_source_band octal_resolved_lower_at_strict octal_irrational_checked_issued_band octal_carry_run_prefix_cong octal_emit_pairs_length octal_carry_run_cons octal_emit_pairs_nth
    octal_fold_lower_prefix octal_checked_issued_band_sound octal_checked_issued_band_order
    octal_checked_issued_band_wrong_count octal_checked_issued_band_tamper_prefix octal_checked_issued_band_tamper_pair
    octal_checked_issued_band_tamper_output octal_checked_issued_band_unresolved octal_root_bracket_floor octal_irrational_resolved_band_carry octal_lower_at_high_product octal_irrational_lower_at_strict octal_rational_remainder_step octal_sheet_xor_bound octal_first_xor_source_bound octal_lower_high_product octal_irrational_reflected_tail_strict octal_lower_prefix_bound octal_tail_less_one_if_nonseven octal_band_first_step octal_band_successor_step octal_tail_value_bounds octal_lower_at_prefix octal_checked_lower_at_carry octal_tail_summable octal_lower_tail_shift octal_tail_prefix_decomposition
    octal_reflected_tail_as_prefix octal_fixed_reflect_below_zero octal_fixed_reflect_source_high
    octal_source_sheet_bound octal_carry_run_shift octal_first_xor_below_zero
    octal_second_input_common_high octal_exact_lower_carry_bound3 octal_exact_lower_carry_bound2
    octal_closed_prefix_carry_matches_code octal_resolved_prefix_issues_exact_carry octal_first_carry3_bound octal_first_carry2_bound
    octal_first_product_source_high octal_second_product_source_high octal_actual_high_reduces
    octal_actual_two_sheet_xor3_irrational_high_zero octal_actual_two_sheet_xor2_high_zero};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted octal sheet binding";
\<close>

end
