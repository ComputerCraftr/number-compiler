theory Reverse_Binary_Marked_Second
  imports Reverse_Binary_Marked_Convergence
begin

text \<open>The first finite output preserves the period width. The zero gap
is present only for the wider source. All claims here concern the marked
mathematical source, not executable issuer refinement.\<close>

definition binary_marked_zero_source :: "bool \<Rightarrow> int list \<Rightarrow> int list" where
  "binary_marked_zero_source wide prefix = prefix @
    replicate (if wide then length prefix+2 else length prefix+1) 0"

definition binary_marked_zero_first_word :: "bool \<Rightarrow> int list \<Rightarrow> int list" where
  "binary_marked_zero_first_word wide prefix = prefix @
    replicate (if wide then 1 else 0) 0 @ rev prefix @ [0]"

lemma binary_marked_zero_first_word_checked:
  fixes digit :: int and tail :: "int list"
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
    and positive: "0 < binary_coefficient_value (rev (digit#tail))"
  shows "length (binary_marked_zero_first_word wide (digit#tail)) =
      length (binary_marked_zero_source wide (digit#tail))"
    "set (binary_marked_zero_first_word wide (digit#tail)) \<subseteq> {0,1}"
    "0 < binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit#tail)))"
    "binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit#tail))) <
      2^length (binary_marked_zero_source wide (digit#tail))-1"
    "binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit#tail))) =
      binary_coefficient_value (rev (binary_marked_zero_source wide (digit#tail))) +
        2*binary_coefficient_value (binary_marked_zero_source wide (digit#tail))"
    "2*binary_coefficient_value (binary_marked_zero_first_word wide (digit#tail)) =
      binary_coefficient_value (rev (binary_marked_zero_source wide (digit#tail))) +
        2*binary_coefficient_value (binary_marked_zero_source wide (digit#tail))"
proof -
  let ?prefix = "digit#tail"
  let ?A = "(2::int)^(Suc (length tail))"
  let ?B = "(2::int)^length tail"
  let ?P = "binary_coefficient_value (rev ?prefix)"
  let ?R = "binary_coefficient_value ?prefix"
  let ?initial = "binary_marked_zero_source wide ?prefix"
  let ?first_word = "binary_marked_zero_first_word wide ?prefix"
  note fields = binary_marked_source_prefix_fields
    [where d=digit and tail=tail and A="?A" and B="?B" and P="?P", OF digit digits refl refl refl]
  have prefix_digits: "set ?prefix \<subseteq> {0,1}" using digit digits by auto
  note reverse_bound = binary_marked_digit_word_bound[OF prefix_digits]
  have rlo: "0 \<le> ?R" and rhi: "?R < ?A" using reverse_bound by auto
  note normal = binary_marked_two_cut_normalization
    [where A="?A" and B="?B" and P="?P" and R="?R" and h=digit and Q="2*?P-digit*?A",
      OF fields(2) fields(1) positive fields(4) rlo rhi fields(5) refl]
  have identities:
    "binary_coefficient_value (rev ?initial) = (if wide then 4*?A*?P else 2*?A*?P)"
    "binary_coefficient_value ?initial = ?R"
    "binary_coefficient_value (rev ?first_word) = (if wide then 4*?A*?P+2*?R else 2*?A*?P+2*?R)"
    "2*binary_coefficient_value ?first_word = (if wide then 4*?A*?P+2*?R else 2*?A*?P+2*?R)"
    "(2::int)^length ?initial-1 = (if wide then 4*?A*?A-1 else 2*?A*?A-1)"
    by (cases wide; simp_all add: binary_marked_zero_source_def binary_marked_zero_first_word_def
      binary_coefficient_append binary_marked_zero_word_value rev_append power_add power_Suc algebra_simps)+
  show "length ?first_word = length ?initial"
    by (cases wide; simp add: binary_marked_zero_source_def binary_marked_zero_first_word_def)
  show "set ?first_word \<subseteq> {0,1}"
    using prefix_digits by (cases wide; auto simp: binary_marked_zero_first_word_def)
  show "0 < binary_coefficient_value (rev ?first_word)"
    using normal(4,6) identities(3) by (cases wide; simp_all)
  show "binary_coefficient_value (rev ?first_word) < 2^length ?initial-1"
    using normal(5,7) identities(3,5) by (cases wide; simp_all)
  show "binary_coefficient_value (rev ?first_word) =
      binary_coefficient_value (rev ?initial) + 2*binary_coefficient_value ?initial"
    using identities(1,2,3) by (cases wide; simp_all)
  show "2*binary_coefficient_value ?first_word =
      binary_coefficient_value (rev ?initial) + 2*binary_coefficient_value ?initial"
    using identities(1,2,4) by (cases wide; simp_all)
qed

corollary binary_marked_zero_first_reissue:
  fixes digit :: int and tail :: "int list"
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
    and positive: "0 < binary_coefficient_value (rev (digit#tail))"
  obtains period copies where
    "period \<noteq> []" "0 < copies"
    "binary_marked_zero_first_word wide (digit#tail) = concat (replicate copies period)"
    "of_int (binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit#tail)))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit#tail))-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    "of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit#tail))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit#tail))-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
proof -
  have nonempty: "binary_marked_zero_first_word wide (digit#tail) \<noteq> []"
    by (simp add: binary_marked_zero_first_word_def)
  obtain period copies where cut:
    "period = take (binary_marked_least_tiling (binary_marked_zero_first_word wide (digit#tail)))
      (binary_marked_zero_first_word wide (digit#tail))"
    and selected:
    "period \<noteq> []" "0 < copies"
    "binary_marked_zero_first_word wide (digit#tail) = concat (replicate copies period)"
    and least: "\<And>i. binary_marked_tiling (binary_marked_zero_first_word wide (digit#tail)) i
      \<Longrightarrow> binary_marked_least_tiling (binary_marked_zero_first_word wide (digit#tail)) \<le> i"
    and period_ratio: "of_int (binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit#tail)))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit#tail))-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    by (rule binary_marked_least_tiling_reflection[OF nonempty]) blast
  have reversed_cut: "rev (binary_marked_zero_first_word wide (digit#tail)) =
      concat (replicate copies (rev period))"
    using selected(3) by (simp only: binary_repeated_word_reversal)
  have reversed_nonempty: "rev period \<noteq> []" using selected(1) by simp
  have reflected: "of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit#tail))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit#tail))-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
    using binary_marked_checked_period_reduction[OF reversed_cut reversed_nonempty selected(2)]
    by simp
  show thesis by (rule that[OF selected period_ratio reflected])
qed

lemma binary_marked_second_real_algebra:
  fixes A B C D :: real
  assumes numerator: "2*C = A+2*B"
  shows "1+A/D+2*(B/D)+2*(C/D) = 2*(1+A/D+2*(B/D))-1"
proof -
  have divided: "(2*C)/D = (A+2*B)/D"
    by (rule arg_cong[OF numerator, where f="\<lambda>v. v/D"])
  have parts: "2*(C/D) = A/D+2*(B/D)"
    using divided by (simp only: times_divide_eq_right add_divide_distrib)
  show ?thesis by (subst parts) (simp add: algebra_simps)
qed

lemma binary_marked_zero_second_step:
  fixes digit :: int and tail :: "int list" and x :: real
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
    and positive: "0 < binary_coefficient_value (rev (digit#tail))"
    and source: "x = of_int (binary_coefficient_value (rev (binary_marked_zero_source wide (digit#tail)))) /
      ((2::real)^length (binary_marked_zero_source wide (digit#tail))-1)"
  shows "binary_periodic_marked_step 1
      (binary_periodic_marked_step 1 (1+x)
        (of_int (binary_coefficient_value (binary_marked_zero_source wide (digit#tail))) /
          ((2::real)^length (binary_marked_zero_source wide (digit#tail))-1)))
      (of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit#tail))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit#tail))-1)) =
    2*binary_periodic_marked_step 1 (1+x)
      (of_int (binary_coefficient_value (binary_marked_zero_source wide (digit#tail))) /
        ((2::real)^length (binary_marked_zero_source wide (digit#tail))-1))-1"
proof -
  note checked = binary_marked_zero_first_word_checked[where wide=wide, OF digit digits positive]
  let ?den = "(2::real)^length (binary_marked_zero_source wide (digit#tail))-1"
  note cast = arg_cong[OF checked(6), where f="of_int :: int \<Rightarrow> real"]
  have numerator: "(2::real)*of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit#tail))) =
      of_int (binary_coefficient_value (rev (binary_marked_zero_source wide (digit#tail)))) +
        2*of_int (binary_coefficient_value (binary_marked_zero_source wide (digit#tail)))"
    using cast by (simp only: of_int_add of_int_mult of_int_numeral)
  show ?thesis
    unfolding checked(1) binary_periodic_marked_step_def power_one_right source
    by (rule binary_marked_second_real_algebra[OF numerator])
qed

text \<open>The source exists for every 0<f<1 by the floor-prefix owner.
Its first word has a checked same-cut period and no integer carry; the second
marked output is therefore the exact affine image of the first.\<close>

theorem binary_marked_floor_gcd_second_exists:
  fixes f :: real and wide :: bool
  assumes f: "0 < f" "f < 1"
  obtains offset digit tail word p q where
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    "\<And>n. word n = binary_marked_zero_source wide (digit n#tail n)"
    "\<And>n. binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit n#tail n))) <
      (2::int)^length (word n)-1"
    "\<And>n. \<exists>period copies. period \<noteq> [] \<and> 0 < copies \<and>
      binary_marked_zero_first_word wide (digit n#tail n) = concat (replicate copies period) \<and>
      of_int (binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit n#tail n)))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit n#tail n))-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1) \<and>
      of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit n#tail n))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit n#tail n))-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
    "\<And>n j. word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
    "((\<lambda>n. binary_periodic_marked_step 1
      (binary_periodic_marked_step 1 (1+real (p n)/real (q n))
        (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      (of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit n#tail n))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit n#tail n))-1)))
      \<longlongrightarrow> 1+2*f) sequentially"
proof -
  obtain offset digit tail word p q g where digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n)=n+offset"
    and positive: "\<And>n. 0 < binary_coefficient_value (rev (digit n#tail n))"
    and floor: "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    and shape: "\<And>n. word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0"
    and gd: "\<And>n. g n = gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)"
    and pd: "\<And>n. p n = nat (binary_coefficient_value (rev (word n))) div g n"
    and qd: "\<And>n. q n = ((2::nat)^length (word n)-1) div g n"
    and issuer: "\<And>n j. word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)"
    and first_limit: "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
    by (rule binary_marked_floor_gcd_source_exists[where wide=wide, OF f]) blast
  have word_eq: "word n = binary_marked_zero_source wide (digit n#tail n)" for n
    using shape[of n] width[of n] by (simp add: binary_marked_zero_source_def)
  have source_ratio: "real (p n)/real (q n) =
      of_int (binary_coefficient_value (rev (binary_marked_zero_source wide (digit n#tail n)))) /
        ((2::real)^length (binary_marked_zero_source wide (digit n#tail n))-1)" for n
  proof -
    have issued_shape: "word n = (digit n#tail n) @
      replicate (if wide then length (digit n#tail n)+2 else length (digit n#tail n)+1) 0"
      using shape[of n] width[of n] by simp
    note props = binary_marked_zero_padded_properties[OF digit[of n] digits[of n] positive[of n] issued_shape]
    note reduced = binary_marked_word_gcd_source[OF props]
    have factor: "0 < g n" using reduced(1) by (simp only: gd)
    have ppos: "0 < p n" using reduced(2) by (simp only: gd pd)
    have proper: "p n < q n" using reduced(3) by (simp only: gd pd qd)
    have den: "(2::nat)^length (word n)-1 = g n*q n"
      using reduced(5) by (simp only: gd qd)
    have num: "binary_coefficient_value (rev (word n)) = int (g n*p n)"
      using reduced(6) by (simp only: gd pd)
    show ?thesis using binary_marked_reduced_source_ratio[OF factor ppos proper den num]
      by (simp only: word_eq)
  qed
  let ?first = "\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1))"
  let ?second = "\<lambda>n. binary_periodic_marked_step 1 (?first n)
      (of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit n#tail n))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit n#tail n))-1))"
  have second_eq: "?second n = 2*?first n-1" for n
    using binary_marked_zero_second_step[OF digit[of n] digits[of n] positive[of n] source_ratio[of n]]
    by (simp only: word_eq)
  have scaled: "((\<lambda>n. 2*?first n-1) \<longlongrightarrow> 2*(1+f)-1) sequentially"
    by (intro tendsto_intros first_limit)
  have second_limit: "(?second \<longlongrightarrow> 1+2*f) sequentially"
  proof -
    have endpoint: "2*(1+f)-1 = 1+2*f" by (simp add: algebra_simps)
    show ?thesis using scaled by (simp only: second_eq endpoint)
  qed
  show thesis
  proof (rule that[where offset=offset and digit=digit and tail=tail and word=word and p=p and q=q])
    show "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>" by (rule floor)
    show "\<And>n. word n = binary_marked_zero_source wide (digit n#tail n)" by (rule word_eq)
    show "\<And>n. binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit n#tail n))) <
      (2::int)^length (word n)-1"
      using binary_marked_zero_first_word_checked(4)[OF digit digits positive] by (simp only: word_eq)
    show "\<And>n. \<exists>period copies. period \<noteq> [] \<and> 0 < copies \<and>
      binary_marked_zero_first_word wide (digit n#tail n) = concat (replicate copies period) \<and>
      of_int (binary_coefficient_value (rev (binary_marked_zero_first_word wide (digit n#tail n)))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit n#tail n))-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1) \<and>
      of_int (binary_coefficient_value (binary_marked_zero_first_word wide (digit n#tail n))) /
        ((2::real)^length (binary_marked_zero_first_word wide (digit n#tail n))-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
      by (rule binary_marked_zero_first_reissue[where wide=wide, OF digit digits positive])
         (intro exI conjI; assumption)
    show "\<And>n j. word n ! (j mod length (word n)) = int ((2*((2^j*p n) mod q n)) div q n)" by (rule issuer)
    show "(?first \<longlongrightarrow> 1+f) sequentially" by (rule first_limit)
    show "(?second \<longlongrightarrow> 1+2*f) sequentially" by (rule second_limit)
  qed
qed

text \<open>This bounded loop follows the production period scan's order:
consume one unit of fuel, advance the remainder, reject zero, and return at
the first boundary. It models the checked mathematics, not Python execution
or the outer preperiod and resource ledger.\<close>

fun binary_marked_period_scan :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "binary_marked_period_scan 0 q boundary remainder = None"
| "binary_marked_period_scan (Suc fuel) q boundary remainder =
    (let following = (2*remainder) mod q in
      if following=0 then None
      else if following=boundary then Some 1
      else map_option Suc (binary_marked_period_scan fuel q boundary following))"

lemma binary_marked_period_scan_refusals:
  "binary_marked_period_scan 0 q boundary remainder = None"
  "(2*remainder) mod q = 0 \<Longrightarrow> binary_marked_period_scan (Suc fuel) q boundary remainder = None"
  by (simp_all add: Let_def)

lemma binary_marked_period_scan_path:
  fixes q boundary fuel n :: nat and remainder :: "nat \<Rightarrow> nat"
  assumes positive: "0 < n" and budget: "n \<le> fuel"
    and nonzero: "\<And>i. i \<le> n \<Longrightarrow> 0 < remainder i"
    and advance: "\<And>i. i < n \<Longrightarrow> remainder (Suc i) = (2*remainder i) mod q"
    and earlier: "\<And>i. Suc i < n \<Longrightarrow> remainder (Suc i) \<noteq> boundary"
    and returned: "remainder n = boundary"
  shows "binary_marked_period_scan fuel q boundary (remainder 0) = Some n"
  using positive budget nonzero advance earlier returned
proof (induction n arbitrary: fuel remainder)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain remaining where fuel: "fuel = Suc remaining" using Suc.prems(2) by (cases fuel) auto
  have step: "remainder 1 = (2*remainder 0) mod q" using Suc.prems(4)[of 0] by simp
  have nz: "remainder 1 \<noteq> 0" using Suc.prems(3)[of 1] by simp
  show ?case
  proof (cases "n=0")
    case True
    then show ?thesis using Suc.prems(6) nz step
      by (simp add: fuel Let_def)
  next
    case False
    have npos: "0 < n" using False by simp
    have nbudget: "n \<le> remaining" using Suc.prems(2) fuel by simp
    have not_returned: "remainder 1 \<noteq> boundary" using Suc.prems(5)[of 0] npos by simp
    have shifted_nonzero: "0 < remainder (Suc i)" if "i \<le> n" for i
      by (rule Suc.prems(3)) (use that in simp)
    have shifted_advance: "remainder (Suc (Suc i)) = (2*remainder (Suc i)) mod q" if "i < n" for i
      by (rule Suc.prems(4)) (use that in simp)
    have shifted_earlier: "remainder (Suc (Suc i)) \<noteq> boundary" if "Suc i < n" for i
      by (rule Suc.prems(5)) (use that in simp)
    have shifted_return: "remainder (Suc n) = boundary" by (rule Suc.prems(6))
    have rest: "binary_marked_period_scan remaining q boundary (remainder (Suc 0)) = Some n"
      by (rule Suc.IH[where remainder="\<lambda>i. remainder (Suc i)" and fuel=remaining,
        OF npos nbudget shifted_nonzero shifted_advance shifted_earlier shifted_return])
    show ?thesis using nz step not_returned rest by (simp add: fuel Let_def)
  qed
qed

text \<open>The reduced, fixed-width source supplies the quotient digits and
all remainders; no proposed digit list or stopping time is trusted. The fuel
premise represents the available period budget after any preperiod.\<close>

theorem binary_marked_period_scan_source:
  fixes word :: "int list" and p q g fuel j :: nat
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  defines "first \<equiv> (LEAST n. 0 < n \<and> q dvd (2^n-1))"
  assumes budget: "first \<le> fuel"
  shows "binary_marked_period_scan fuel q p p = Some first"
    "word ! (j mod length word) = int ((2*((2^j*p) mod q)) div q)"
    "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first] = take first word"
proof -
  have q: "1 < q" using proper by linarith
  have width: "0 < length word" using one by auto
  have divides: "q dvd (2^length word-1)" using denominator by simp
  note first_result = binary_marked_first_reduced_return[OF q proper coprime width divides, folded first_def]
  let ?r = "\<lambda>i. ((2::nat)^i*p) mod q"
  let ?den = "(2::int)^length word-1"
  let ?word_value = "\<lambda>i. binary_coefficient_value (rev (rotate i word))"
  note rotation = binary_marked_rotating_period_issuer[OF digits zero one]
  have positive_r: "0 < ?r i" for i
  proof -
    have equal: "?word_value i = int (g * ?r i)"
      by (rule binary_marked_reduced_source_issuer(1)
        [where word=word and p=p and q=q and g=g and j=i,
          OF digits zero one proper factor denominator numerator])
    have "0 < ?word_value i" by (rule rotation(1))
    then show ?thesis using equal by (cases "?r i = 0") auto
  qed
  have start: "?r 0 = p" using proper by simp
  have advance: "?r (Suc i) = (2*?r i) mod q" for i
    by (simp add: power_Suc mod_mult_right_eq mult.assoc)
  have earlier: "?r (Suc i) \<noteq> p" if "Suc i < first" for i
    using first_result(4) that by auto
  have returned: "?r first = p" by (rule first_result(3))
  have result: "binary_marked_period_scan fuel q p (?r 0) = Some first"
    by (rule binary_marked_period_scan_path[where remainder="?r" and q=q and boundary=p,
        OF first_result(1) budget _ _ _ returned])
       (use positive_r advance earlier in auto)
  show "binary_marked_period_scan fuel q p p = Some first" using result start by simp
  show "word ! (j mod length word) = int ((2*((2^j*p) mod q)) div q)"
    by (rule binary_marked_reduced_source_issuer(2)[OF digits zero one proper factor denominator numerator])
  show "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first] = take first word"
  proof (rule nth_equalityI)
    show "length (map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first]) = length (take first word)"
      using first_result(2) by simp
  next
    fix i
    assume index: "i < length (map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first])"
    have below: "i < first" using index by simp
    have in_word: "i < length word" using below first_result(2) by linarith
    have issued: "word ! (i mod length word) = int ((2*((2^i*p) mod q)) div q)"
      by (rule binary_marked_reduced_source_issuer(2)
        [where j=i, OF digits zero one proper factor denominator numerator])
    show "(map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first]) ! i = (take first word) ! i"
      using issued below in_word by simp
  qed
qed

text \<open>The checked first return restores the actual whole-word phase.
Fixed-width uniqueness retains leading zeroes; this does not identify Python
execution or assert that a shorter repeated word has been issued.\<close>

lemma binary_marked_repeat_length:
  "length (concat (replicate n xs)) = n * length xs"
  by (induction n) simp_all

lemma binary_marked_repeat_commute:
  "concat (replicate n xs) @ xs = xs @ concat (replicate n xs)"
  by (induction n) (auto simp: append_assoc)

lemma binary_marked_repeat_multiply:
  "concat (replicate n (concat (replicate m xs))) = concat (replicate (n*m) xs)"
  by (induction n) (simp_all add: replicate_add append_assoc)

lemma binary_marked_rotation_tiling:
  fixes word :: "int list"
  assumes positive: "0 < k" and bound: "k \<le> length word"
    and rotation: "rotate k word = word" and divides: "k dvd length word"
  shows "binary_marked_tiling word k"
proof -
  let ?a = "take k word"
  let ?b = "drop k word"
  have alen: "length ?a = k" using bound by simp
  have whole: "word = ?a @ ?b" by simp
  have commute: "?a @ ?b = ?b @ ?a"
    using rotation whole alen rotate_append[of ?a ?b] by metis
  obtain m n base where a: "concat (replicate m base) = ?a"
    and b: "concat (replicate n base) = ?b"
    using comm_append_are_replicate[OF commute] by blast
  have base_pos: "0 < length base" using a alen positive by (cases base) auto
  have klength: "k = m * length base" using arg_cong[OF a, where f=length] alen by (simp add: binary_marked_repeat_length)
  have a_length: "length ?a = m * length base"
    using arg_cong[OF a, where f=length] by (simp only: binary_marked_repeat_length; blast)
  have b_length: "length ?b = n * length base"
    using arg_cong[OF b, where f=length] by (simp only: binary_marked_repeat_length; blast)
  have wlength: "length word = (m+n) * length base"
  proof -
    have "length word = length ?a + length ?b"
      using arg_cong[OF whole, where f=length] by (simp only: length_append)
    also have "... = (m+n) * length base"
      by (simp only: a_length b_length distrib_right)
    finally show ?thesis .
  qed
  have multiples: "m dvd m+n"
    by (rule dvd_mult_cancel[of "length base" m "m+n"]) (use divides klength wlength base_pos in \<open>simp_all add: mult.commute\<close>)
  obtain c where c: "m+n = m*c" using multiples unfolding dvd_def by blast
  have word_rep: "word = concat (replicate (m+n) base)"
    using whole a b by (simp add: replicate_add)
  have cut: "word = concat (replicate c ?a)"
    using word_rep c a binary_marked_repeat_multiply[of c m base]
    by (simp add: mult.commute)
  have cpos: "0 < c" using cut positive bound by (cases c) auto
  show ?thesis unfolding binary_marked_tiling_def using positive bound cpos cut by blast
qed

lemma binary_marked_tiling_rotation:
  assumes tiling: "binary_marked_tiling word k"
  shows "rotate k word = word"
proof -
  obtain copies where pos: "0 < k" and bound: "k \<le> length word" and copies: "0 < copies"
    and cut: "word = concat (replicate copies (take k word))"
    using tiling unfolding binary_marked_tiling_def by blast
  obtain n where copies_eq: "copies = Suc n" using copies by (cases copies) auto
  let ?a = "take k word"
  have len: "length ?a = k" using bound by simp
  have form: "word = ?a @ concat (replicate n ?a)" using cut copies_eq by simp
  show ?thesis using form len rotate_append[of ?a "concat (replicate n ?a)"]
      binary_marked_repeat_commute[of n ?a] by metis
qed

theorem binary_marked_period_scan_source_rotation:
  fixes word :: "int list" and p q g fuel :: nat
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  defines "first \<equiv> (LEAST n. 0 < n \<and> q dvd (2^n-1))"
  assumes budget: "first \<le> fuel"
  shows "binary_marked_period_scan fuel q p p = Some first"
    "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first] = take first word"
    "rotate first word = word"
    "first dvd length word"
    "binary_marked_least_tiling word = first"
proof -
  have actual_budget: "(LEAST n. 0 < n \<and> q dvd (2^n-1)) \<le> fuel"
    using budget by (simp only: first_def)
  note scan = binary_marked_period_scan_source
    [where word=word and p=p and q=q and g=g and fuel=fuel,
      OF digits zero one proper factor coprime denominator numerator actual_budget, folded first_def]
  show "binary_marked_period_scan fuel q p p = Some first" by (rule scan(1))
  show "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q)) [0..<first] = take first word"
    by (rule scan(3))
  have q: "1 < q" using proper by linarith
  have width: "0 < length word" using one by auto
  have divides: "q dvd (2^length word-1)" using denominator by simp
  note result = binary_marked_first_reduced_return
    [OF q proper coprime width divides, folded first_def]
  have rotated_value: "binary_coefficient_value (rev (rotate first word)) = int (g*p)"
    using binary_marked_reduced_source_issuer(1)
      [where j=first, OF digits zero one proper factor denominator numerator] result(3) by simp
  have same_value: "binary_coefficient_value (rev (rotate first word)) =
      binary_coefficient_value (rev word)" using rotated_value numerator by simp
  have same_length: "length (rev (rotate first word)) = length (rev word)" by simp
  have rotated_digits: "set (rev (rotate first word)) \<subseteq> {0,1}" using digits by simp
  have source_digits: "set (rev word) \<subseteq> {0,1}" using digits by simp
  have same_reverse: "rev (rotate first word) = rev word"
    by (rule binary_marked_fixed_width_unique[OF same_length rotated_digits source_digits same_value])
  have rotation: "rotate first word = word"
    using arg_cong[OF same_reverse, where f=rev] by simp
  show "rotate first word = word" by (rule rotation)
  have repeated: "rotate (first*n) word = word" for n
  proof (induction n)
    case 0 then show ?case by simp
  next
    case (Suc n)
    have "rotate (first * Suc n) word = rotate first (rotate (first*n) word)"
      by (simp only: mult_Suc_right rotate_rotate)
    then show ?case using Suc.IH rotation by simp
  qed
  let ?rest = "length word mod first"
  have split: "length word = first*(length word div first) + ?rest"
    using div_mult_mod_eq[of "length word" first] by (simp add: mult.commute)
  have rotated_split: "rotate (length word) word =
      rotate (first*(length word div first) + ?rest) word"
    by (rule arg_cong[OF split, where f="\<lambda>n. rotate n word"])
  have rest_rotation: "rotate ?rest word = word"
  proof -
    have "word = rotate (length word) word" by simp
    also have "... = rotate (first*(length word div first) + ?rest) word"
      by (rule rotated_split)
    also have "... = rotate ?rest (rotate (first*(length word div first)) word)"
      by (simp only: rotate_rotate add.commute)
    also have "... = rotate ?rest word" by (simp only: repeated)
    finally show ?thesis by simp
  qed
  have rest_value: "binary_coefficient_value (rev (rotate ?rest word)) =
      int (g*((2^?rest*p) mod q))"
    by (rule binary_marked_reduced_source_issuer(1)
      [where j="?rest", OF digits zero one proper factor denominator numerator])
  have source_value: "binary_coefficient_value (rev word) = int (g*((2^?rest*p) mod q))"
    using rest_value by (simp only: rest_rotation)
  have cast_eq: "int (g*((2^?rest*p) mod q)) = int (g*p)"
    by (rule trans[OF sym[OF source_value] numerator])
  have product: "g*((2^?rest*p) mod q) = g*p"
    using cast_eq by (simp only: int_int_eq)
  have rest_return: "(2^?rest*p) mod q = p" using product factor by simp
  have rest_less: "?rest < first" using result(1) by simp
  have rest_zero: "?rest = 0"
  proof (rule ccontr)
    assume "?rest \<noteq> 0"
    then have "0 < ?rest" by simp
    with result(4) rest_less rest_return show False by blast
  qed
  have divisor: "first dvd length word" using rest_zero by (simp only: mod_eq_0_iff_dvd)
  show "first dvd length word" by (rule divisor)
  have tiled: "binary_marked_tiling word first"
    by (rule binary_marked_rotation_tiling[OF result(1,2) rotation divisor])
  have least_le: "binary_marked_least_tiling word \<le> first"
    unfolding binary_marked_least_tiling_def by (rule Least_le[where P="binary_marked_tiling word", OF tiled])
  have selected: "binary_marked_tiling word (binary_marked_least_tiling word)"
    unfolding binary_marked_least_tiling_def by (rule LeastI[where P="binary_marked_tiling word", OF tiled])
  let ?k = "binary_marked_least_tiling word"
  have kpos: "0 < ?k" using selected unfolding binary_marked_tiling_def by blast
  have krot: "rotate ?k word = word" by (rule binary_marked_tiling_rotation[OF selected])
  have kval: "binary_coefficient_value (rev (rotate ?k word)) = int (g*((2^?k*p) mod q))"
    by (rule binary_marked_reduced_source_issuer(1)
      [where j="?k", OF digits zero one proper factor denominator numerator])
  have ksource: "binary_coefficient_value (rev word) = int (g*((2^?k*p) mod q))"
    using kval by (simp only: krot)
  have kcast: "int (g*((2^?k*p) mod q)) = int (g*p)"
    by (rule trans[OF sym[OF ksource] numerator])
  have kproduct: "g*((2^?k*p) mod q) = g*p" using kcast by (simp only: int_int_eq)
  have kreturn: "(2^?k*p) mod q = p" using kproduct factor by simp
  have "first \<le> ?k"
  proof (rule ccontr)
    assume "\<not> first \<le> ?k"
    then have "?k < first" by simp
    with result(4) kpos kreturn show False by blast
  qed
  then show "binary_marked_least_tiling word = first" using least_le by simp
qed

theorem binary_marked_source_least_tiling:
  fixes word :: "int list" and p q g :: nat
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  shows "binary_marked_least_tiling word = (LEAST n. 0 < n \<and> q dvd (2^n-1))"
proof -
  have q: "1 < q" using proper by linarith
  have width: "0 < length word" using one by auto
  have divides: "q dvd (2^length word-1)" using denominator by simp
  have bound: "(LEAST n. 0 < n \<and> q dvd (2^n-1)) \<le> length word"
    by (rule binary_marked_first_reduced_return(2)[OF q proper coprime width divides])
  show ?thesis
    by (rule binary_marked_period_scan_source_rotation(5)
      [where fuel="length word", OF digits zero one proper factor coprime denominator numerator bound])
qed

text \<open>The production binary preperiod strips a power of two from the
reduced denominator before testing the first return. Its full-denominator
boundary is the scaled normalized remainder. The fixed-length prefix list
retains leading zeroes even when its numeric value is zero.\<close>

lemma binary_marked_prefix_remainders:
  fixes p m a j :: nat
  assumes positive: "0 < m"
  shows "((2^a*p) mod (2^a*m)) = 2^a*(p mod m)"
    "((2^(a+j)*p) mod (2^a*m)) = 2^a*((2^j*(p mod m)) mod m)"
    "(2*((2^(a+j)*p) mod (2^a*m))) div (2^a*m) =
      (2*((2^j*(p mod m)) mod m)) div m"
    "length (map (\<lambda>i. (2*((2^i*p) mod (2^a*m))) div (2^a*m)) [0..<a]) = a"
    "\<forall>i<a. (2*((2^i*p) mod (2^a*m))) div (2^a*m) < 2"
proof -
  have power_nonzero: "(2::nat)^a \<noteq> 0" by simp
  show "((2^a*p) mod (2^a*m)) = 2^a*(p mod m)"
    by (rule mod_mult_mult1)
  have product: "(2::nat)^(a+j)*p = 2^a*(2^j*p)"
    by (simp add: power_add mult.assoc)
  have remainder: "((2^(a+j)*p) mod (2^a*m)) = 2^a*((2^j*(p mod m)) mod m)"
    by (simp only: product mod_mult_mult1 mod_mult_right_eq)
  show "((2^(a+j)*p) mod (2^a*m)) = 2^a*((2^j*(p mod m)) mod m)" by (rule remainder)
  have twice: "2*(2^a*((2^j*(p mod m)) mod m)) = 2^a*(2*((2^j*(p mod m)) mod m))"
    by (simp only: mult.assoc mult.left_commute)
  show "(2*((2^(a+j)*p) mod (2^a*m))) div (2^a*m) =
      (2*((2^j*(p mod m)) mod m)) div m"
    by (simp only: remainder twice div_mult_mult1[OF power_nonzero])
  show "length (map (\<lambda>i. (2*((2^i*p) mod (2^a*m))) div (2^a*m)) [0..<a]) = a"
    by simp
  have qpos: "0 < 2^a*m" using positive by simp
  show "\<forall>i<a. (2*((2^i*p) mod (2^a*m))) div (2^a*m) < 2"
  proof (intro allI impI)
    fix i
    assume "i<a"
    have bound: "(2^i*p) mod (2^a*m) < 2^a*m" by (rule mod_less_divisor[OF qpos])
    have double: "2*((2^i*p) mod (2^a*m)) < 2*(2^a*m)" using bound by simp
    show "(2*((2^i*p) mod (2^a*m))) div (2^a*m) < 2"
      using double qpos by (simp add: div_less_iff_less_mult mult.commute)
  qed
qed

lemma binary_marked_period_scan_scale:
  fixes scale q boundary remainder fuel :: nat
  assumes scale: "0 < scale"
  shows "binary_marked_period_scan fuel (scale*q) (scale*boundary) (scale*remainder) =
    binary_marked_period_scan fuel q boundary remainder"
  using scale
proof (induction fuel arbitrary: remainder)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  have next_step: "(2*(scale*remainder)) mod (scale*q) = scale*((2*remainder) mod q)"
    by (subst mult.left_commute, rule mod_mult_mult1)
  show ?case using Suc.prems Suc.IH[of "(2*remainder) mod q"]
    by (simp add: Let_def next_step)
qed

text \<open>This is the source-bound prefix/period join for a supplied odd
residual denominator and its checked fixed-width period word. The factoring
loop's own proof of the minimal exponent and Python execution remain separate.\<close>

theorem binary_marked_prefixed_period_scan_source:
  fixes word :: "int list" and p m a g cap j :: nat
  assumes residual: "1 < m" and odd: "coprime 2 m"
    and source: "0 < p" "p < 2^a*m"
    and boundary: "0 < p mod m" and relatively_prime: "coprime m (p mod m)"
    and digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and factor: "0 < g"
    and denominator: "(2::nat)^length word-1 = g*m"
    and numerator: "binary_coefficient_value (rev word) = int (g*(p mod m))"
  defines "first \<equiv> (LEAST n. 0 < n \<and> m dvd (2^n-1))"
  assumes cap: "a+first \<le> cap"
  shows "0 < first" "a < cap"
    "((2^a*p) mod (2^a*m)) = 2^a*(p mod m)"
    "binary_marked_period_scan (cap-a) (2^a*m) (2^a*(p mod m)) (2^a*(p mod m)) = Some first"
    "(2*((2^(a+j)*p) mod (2^a*m))) div (2^a*m) = nat (word ! (j mod length word))"
    "length (map (\<lambda>i. (2*((2^i*p) mod (2^a*m))) div (2^a*m)) [0..<a]) = a"
    "\<forall>i<a. (2*((2^i*p) mod (2^a*m))) div (2^a*m) < 2"
proof -
  have proper: "0 < p mod m" "p mod m < m" using boundary residual by simp_all
  have fuel: "first \<le> cap-a" using cap by arith
  have width: "0 < length word" using one by auto
  have divides: "m dvd (2^length word-1)" using denominator by simp
  note first_result = binary_marked_first_reduced_return
    [OF residual proper relatively_prime width divides, folded first_def]
  have mpos: "0 < m" using residual by simp
  show "0 < first" by (rule first_result(1))
  show "a < cap" using cap first_result(1) by arith
  show "((2^a*p) mod (2^a*m)) = 2^a*(p mod m)"
    by (rule binary_marked_prefix_remainders(1)[OF mpos])
  have least_budget: "(LEAST n. 0 < n \<and> m dvd (2^n-1)) \<le> cap-a"
    using fuel by (simp only: first_def)
  note period = binary_marked_period_scan_source
    [where word=word and p="p mod m" and q=m and g=g and fuel="cap-a",
      OF digits zero one proper factor relatively_prime denominator numerator least_budget,
      folded first_def]
  have scale: "0 < (2::nat)^a" by simp
  show "binary_marked_period_scan (cap-a) (2^a*m) (2^a*(p mod m)) (2^a*(p mod m)) = Some first"
    using binary_marked_period_scan_scale[OF scale, where q=m and boundary="p mod m" and remainder="p mod m" and fuel="cap-a"]
      period(1) by simp
  have digit: "int ((2*((2^j*(p mod m)) mod m)) div m) = word ! (j mod length word)"
    using period(2)[where j=j] by simp
  show "(2*((2^(a+j)*p) mod (2^a*m))) div (2^a*m) = nat (word ! (j mod length word))"
    using binary_marked_prefix_remainders(3)[OF mpos, where p=p and a=a and j=j] digit
    by simp
  show "length (map (\<lambda>i. (2*((2^i*p) mod (2^a*m))) div (2^a*m)) [0..<a]) = a"
    by simp
  show "\<forall>i<a. (2*((2^i*p) mod (2^a*m))) div (2^a*m) < 2"
    by (rule binary_marked_prefix_remainders(5)[OF mpos])
qed

ML \<open>
  val checked = @{thms binary_marked_zero_source_def binary_marked_zero_first_word_def
    binary_marked_zero_first_word_checked binary_marked_zero_first_reissue binary_marked_second_real_algebra
    binary_marked_zero_second_step
    binary_marked_floor_gcd_second_exists binary_marked_period_scan.simps
    binary_marked_period_scan_refusals binary_marked_period_scan_path binary_marked_period_scan_source
    binary_marked_repeat_length binary_marked_repeat_commute binary_marked_repeat_multiply binary_marked_rotation_tiling
    binary_marked_tiling_rotation binary_marked_period_scan_source_rotation
    binary_marked_source_least_tiling
    binary_marked_prefix_remainders binary_marked_period_scan_scale binary_marked_prefixed_period_scan_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted marked binary second output";
\<close>
end
