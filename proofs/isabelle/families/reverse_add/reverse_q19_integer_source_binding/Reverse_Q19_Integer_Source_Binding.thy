theory Reverse_Q19_Integer_Source_Binding
  imports "Reverse_Q19_Complementary_No_Hit_Physical.Reverse_Q19_Complementary_No_Hit_Physical"
    "Shared_Carry_Dynamics.Decimal_Word_Reversal"
begin

definition q19_complementary_word :: "nat \<Rightarrow> nat list" where
  "q19_complementary_word n = replicate n 7 @ replicate (2*n) 1 @ replicate n 9"

definition q19_source_pairs :: "nat list \<Rightarrow> nat list" where
  "q19_source_pairs ds = map (\<lambda>(a,b). a+b) (zip ds (rev ds))"

definition q19_repunit :: "nat \<Rightarrow> nat" where
  "q19_repunit n = decimal_lsd_value (replicate n 1)"

lemma q19_decimal_value_equal_length_unique:
  assumes left: "list_all (\<lambda>d. d < 10) xs"
      and right: "list_all (\<lambda>d. d < 10) ys"
      and width: "length xs = length ys"
      and same_value: "decimal_lsd_value xs = decimal_lsd_value ys"
  shows "xs = ys"
  using left right width same_value
proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then obtain b bs where ys: "ys = b # bs" by (cases ys) auto
  have bounds: "a < 10" "b < 10" using Cons.prems ys by simp_all
  have low_left: "decimal_lsd_value (a#xs) mod 10 = a"
    using decimal_word_split(2)[where q="decimal_lsd_value xs" and r=a, OF bounds(1)]
    by (simp add: add.commute)
  have low_right: "decimal_lsd_value (b#bs) mod 10 = b"
    using decimal_word_split(2)[where q="decimal_lsd_value bs" and r=b, OF bounds(2)]
    by (simp add: add.commute)
  have head: "a = b" using Cons.prems(4) ys low_left low_right by simp
  have div_left: "decimal_lsd_value (a#xs) div 10 = decimal_lsd_value xs"
    using decimal_word_split(1)[where q="decimal_lsd_value xs" and r=a, OF bounds(1)]
    by (simp add: add.commute)
  have div_right: "decimal_lsd_value (b#bs) div 10 = decimal_lsd_value bs"
    using decimal_word_split(1)[where q="decimal_lsd_value bs" and r=b, OF bounds(2)]
    by (simp add: add.commute)
  have tail_value: "decimal_lsd_value xs = decimal_lsd_value bs"
    using Cons.prems(4) ys div_left div_right by simp
  have tail: "xs = bs"
    by (rule Cons.IH) (use Cons.prems ys tail_value in simp_all)
  show ?case using ys head tail by simp
qed

lemma q19_canonical_decimal_value_unique:
  assumes left: "list_all (\<lambda>d. d < 10) xs" "xs \<noteq> []" "last xs > 0"
      and right: "list_all (\<lambda>d. d < 10) ys" "ys \<noteq> []" "last ys > 0"
      and same_value: "decimal_lsd_value xs = decimal_lsd_value ys"
  shows "xs = ys"
proof -
  have widths: "length xs = length ys"
    using decimal_word_digits_lsd_value[OF left]
      decimal_word_digits_lsd_value[OF right] same_value by simp
  show ?thesis by (rule q19_decimal_value_equal_length_unique[OF left(1) right(1) widths same_value])
qed

lemma q19_complementary_word_properties:
  assumes "0 < n"
  shows "length (q19_complementary_word n) = 4*n"
    "list_all (\<lambda>d. d < 10) (q19_complementary_word n)"
    "q19_complementary_word n \<noteq> []"
    "last (q19_complementary_word n) = 9"
  using assms by (auto simp: q19_complementary_word_def list_all_iff)

lemma q19_complementary_source_pairs:
  "q19_source_pairs (q19_complementary_word n) =
    replicate n 16 @ replicate (2*n) 2 @ replicate n 16"
  by (simp add: q19_source_pairs_def q19_complementary_word_def zip_append)

lemma q19_repunit_times_nine:
  "9 * q19_repunit n + 1 = 10^n"
  by (induction n) (simp_all add: q19_repunit_def algebra_simps power_Suc)

lemma q19_repunit_quotient:
  "(10^n - 1) div 9 = q19_repunit n"
  using q19_repunit_times_nine[of n] by simp

lemma q19_replicate_digit_value:
  "decimal_lsd_value (replicate n d) = d * q19_repunit n"
  by (induction n) (simp_all add: q19_repunit_def algebra_simps)

lemma q19_complementary_word_value:
  "decimal_lsd_value (q19_complementary_word n) =
    (10^n - 1) * (10^n)^3 +
      ((10^(2*n)-1) div 9) * 10^n + 7*((10^n-1) div 9)"
proof -
  have nines: "9 * q19_repunit n = 10^n - 1"
    using q19_repunit_times_nine[of n] by arith
  have cube: "((10::nat)^n)^3 = 10^n * (10^n)^2"
    by (simp only: power3_eq_cube power2_eq_square mult.assoc)
  show ?thesis
    using nines cube q19_repunit_quotient[of n] q19_repunit_quotient[of "2*n"]
    by (simp add: q19_complementary_word_def decimal_lsd_value_append
        q19_replicate_digit_value power_add power_mult power3_eq_cube
        power2_eq_square algebra_simps)
qed

theorem q19_integer_source_binds_word_and_pairs:
  assumes positive: "0 < n"
      and canonical: "list_all (\<lambda>d. d < 10) ds" "ds \<noteq> []" "last ds > 0"
      and source: "decimal_lsd_value ds =
        (10^n - 1) * (10^n)^3 +
          ((10^(2*n)-1) div 9) * 10^n + 7*((10^n-1) div 9)"
  shows "ds = q19_complementary_word n \<and>
    length ds = 4*n \<and>
    q19_source_pairs ds = replicate n 16 @ replicate (2*n) 2 @ replicate n 16"
proof -
  have word_props: "list_all (\<lambda>d. d < 10) (q19_complementary_word n)"
      "q19_complementary_word n \<noteq> []" "last (q19_complementary_word n) > 0"
    using q19_complementary_word_properties[OF positive] by simp_all
  have same_value: "decimal_lsd_value ds = decimal_lsd_value (q19_complementary_word n)"
    using source q19_complementary_word_value[of n] by simp
  have equal: "ds = q19_complementary_word n"
    by (rule q19_canonical_decimal_value_unique[OF canonical word_props same_value])
  show ?thesis using equal q19_complementary_word_properties[OF positive]
    q19_complementary_source_pairs[of n] by simp
qed

theorem q19_integer_source_inclusive_nonpalindrome:
  assumes positive: "0 < n"
      and canonical: "list_all (\<lambda>d. d < 10) ds" "ds \<noteq> []" "last ds > 0"
      and source: "decimal_lsd_value ds =
        (10^n - 1) * (10^n)^3 +
          ((10^(2*n)-1) div 9) * 10^n + 7*((10^n-1) div 9)"
      and tick: "0 < t" "t \<le> n div 2"
  shows "rev (digits (run step (t-1) (q19_source_pairs ds))) \<noteq>
    digits (run step (t-1) (q19_source_pairs ds))"
proof -
  let ?field = "q19_source_pairs ds"
  let ?j = "t-1"
  have field: "?field = replicate n 16 @ replicate (2*n) 2 @ replicate n 16"
    using q19_integer_source_binds_word_and_pairs[OF positive canonical source]
    by (elim conjE) assumption
  have valid: "valid_pair ?field"
    using positive by (simp add: field valid_pair_def)
  have half: "2 * (n div 2) \<le> n" by simp
  have bound: "2*?j < n" using tick half by arith
  have upper: "n \<le> length ?field" "3*n \<le> length ?field"
    by (simp_all add: field)
  have width: "0 + 2*?j < n" "n + 2*?j < 3*n"
    using bound by arith+
  have first: "?field ! i = 16" if "0 \<le> i" "i < n" for i
    using that by (simp add: field nth_append)
  have second: "?field ! i = 18-16" if "n \<le> i" "i < 3*n" for i
    using that by (simp add: field nth_append)
  show ?thesis
    by (rule q19_complementary_runs_next_nonpalindrome
      [where s=16 and lo=0 and hi=n and lo'=n and hi'="3*n", OF valid _ upper width first second]) simp
qed

text \<open>On an interior birth the two opposing additions use adjacent
coefficients. On a quiet row they use the same coefficient. A non-nine
neighbour resets its incoming carry, independently on each side.\<close>

definition q19_cross :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat" where
  "q19_cross l a b r x y = emit x [l,a] ! 1 + emit y [r,b] ! 1"

lemma q19_cross_reset:
  assumes "l \<noteq> 9" "r \<noteq> 9"
  shows "q19_cross l a b r x y =
    (a + (if l > 9 then 1 else 0)) mod 10 +
    (b + (if r > 9 then 1 else 0)) mod 10"
  using assms by (auto simp: q19_cross_def domain_def split: if_splits)

definition q19_birth_link where
  "q19_birth_link l r = q19_cross l r l r False False"

definition q19_quiet_link where
  "q19_quiet_link l a r = q19_cross l a a r False False"

theorem q19_source_diagonal_reset:
  assumes source: "q19_source_pairs ds = pre @ [a,b,c,d,e] @ post"
    and entry: "9 \<notin> set (take 5 (drop (length pre) (q19_source_pairs ds)))"
    and birth: "u = q19_birth_link a b" "v = q19_birth_link b c"
      "w = q19_birth_link c d" "z = q19_birth_link d e"
      "9 \<notin> set [u,v,w,z]"
    and quiet: "s = q19_quiet_link u v w" "t = q19_quiet_link v w z"
      "s \<noteq> 9" "t \<noteq> 9"
  shows "q19_cross a b a b x y = u" "q19_cross b c b c x y = v"
    "q19_cross c d c d x y = w" "q19_cross d e d e x y = z"
    "q19_cross u v v w x y = s" "q19_cross v w w z x y = t"
    "q19_cross s t s t x y = q19_birth_link s t"
proof -
  have init: "a \<noteq> 9" "b \<noteq> 9" "c \<noteq> 9" "d \<noteq> 9" "e \<noteq> 9"
    using entry by (simp_all add: source)
  have middle: "u \<noteq> 9" "v \<noteq> 9" "w \<noteq> 9" "z \<noteq> 9"
    using birth(5) by simp_all
  show "q19_cross a b a b x y = u" "q19_cross b c b c x y = v"
    "q19_cross c d c d x y = w" "q19_cross d e d e x y = z"
    by (simp_all add: birth(1-4) q19_birth_link_def q19_cross_reset init)
  show "q19_cross u v v w x y = s" "q19_cross v w w z x y = t"
    by (simp_all add: quiet(1,2) q19_quiet_link_def q19_cross_reset middle)
  show "q19_cross s t s t x y = q19_birth_link s t"
    by (simp add: q19_birth_link_def q19_cross_reset quiet(3,4))
qed

ML \<open>
  val checked = @{thms q19_source_diagonal_reset q19_decimal_value_equal_length_unique
    q19_canonical_decimal_value_unique q19_complementary_word_properties
    q19_complementary_source_pairs q19_repunit_times_nine
    q19_repunit_quotient q19_replicate_digit_value q19_complementary_word_value
    q19_integer_source_binds_word_and_pairs q19_integer_source_inclusive_nonpalindrome};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 integer source binding depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Q19 integer source binding" else ();
\<close>

end
