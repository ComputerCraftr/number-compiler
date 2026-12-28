theory Reverse_Binary_Marked_Floor_Scan
  imports Reverse_Binary_Marked_Second
begin

text \<open>A period scan starts from the word and gcd factors supplied by
the floor source. Its fuel is still a caller-provided bound. The theorem
identifies the mathematical loop and source digits, not Python execution.\<close>

lemma binary_marked_floor_word_period_scan:
  fixes digit :: int and tail word :: "int list" and wide :: bool
    and p q g fuel :: nat
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
    and positive: "0 < binary_coefficient_value (rev (digit#tail))"
    and shape: "word = (digit#tail) @
      replicate (if wide then length (digit#tail)+2 else length (digit#tail)+1) 0"
    and gd: "g = gcd (nat (binary_coefficient_value (rev word))) ((2::nat)^length word-1)"
    and pd: "p = nat (binary_coefficient_value (rev word)) div g"
    and qd: "q = ((2::nat)^length word-1) div g"
    and budget: "(LEAST k. 0 < k \<and> q dvd (2^k-1)) \<le> fuel"
  shows "binary_marked_period_scan fuel q p p = Some (LEAST k. 0 < k \<and> q dvd (2^k-1))"
    "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q))
       [0..<(LEAST k. 0 < k \<and> q dvd (2^k-1))] =
     take (LEAST k. 0 < k \<and> q dvd (2^k-1)) word"
    "rotate (LEAST k. 0 < k \<and> q dvd (2^k-1)) word = word"
    "(LEAST k. 0 < k \<and> q dvd (2^k-1)) dvd length word"
    "binary_marked_least_tiling word = (LEAST k. 0 < k \<and> q dvd (2^k-1))"
proof -
  note props = binary_marked_zero_padded_properties[OF digit digits positive shape]
  note reduced = binary_marked_word_gcd_source[OF props]
  have factor: "0 < g" using reduced(1) by (simp only: gd)
  have ppos: "0 < p" using reduced(2) by (simp only: gd pd)
  have proper: "p < q" using reduced(3) by (simp only: gd pd qd)
  have coprime: "coprime q p" using reduced(4) by (simp only: gd pd qd)
  have denominator: "(2::nat)^length word-1 = g*q" using reduced(5) by (simp only: gd qd)
  have numerator: "binary_coefficient_value (rev word) = int (g*p)"
    using reduced(6) by (simp only: gd pd)
  note scan = binary_marked_period_scan_source_rotation
    [where word=word and p=p and q=q and g=g and fuel=fuel,
      OF props ppos proper factor coprime denominator numerator budget]
  show "binary_marked_period_scan fuel q p p = Some (LEAST k. 0 < k \<and> q dvd (2^k-1))"
    by (rule scan(1))
  show "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q))
       [0..<(LEAST k. 0 < k \<and> q dvd (2^k-1))] =
     take (LEAST k. 0 < k \<and> q dvd (2^k-1)) word"
    by (rule scan(2))
  show "rotate (LEAST k. 0 < k \<and> q dvd (2^k-1)) word = word"
    by (rule scan(3))
  show "(LEAST k. 0 < k \<and> q dvd (2^k-1)) dvd length word"
    by (rule scan(4))
  show "binary_marked_least_tiling word = (LEAST k. 0 < k \<and> q dvd (2^k-1))"
    by (rule scan(5))
qed

theorem binary_marked_floor_period_scan_exists:
  fixes f :: real and wide :: bool and fuel :: "nat \<Rightarrow> nat"
  assumes f: "0 < f" "f < 1"
  obtains offset digit tail word p q g where
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    "\<And>n. word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0"
    "\<And>n. g n = gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)"
    "\<And>n. p n = nat (binary_coefficient_value (rev (word n))) div g n"
    "\<And>n. q n = ((2::nat)^length (word n)-1) div g n"
    "\<And>n. (LEAST k. 0 < k \<and> q n dvd (2^k-1)) \<le> fuel n \<Longrightarrow>
      binary_marked_period_scan (fuel n) (q n) (p n) (p n) = Some (LEAST k. 0 < k \<and> q n dvd (2^k-1))"
    "\<And>n. (LEAST k. 0 < k \<and> q n dvd (2^k-1)) \<le> fuel n \<Longrightarrow>
      map (\<lambda>i. int ((2*((2^i*p n) mod q n)) div q n))
        [0..<(LEAST k. 0 < k \<and> q n dvd (2^k-1))] =
      take (LEAST k. 0 < k \<and> q n dvd (2^k-1)) (word n)"
    "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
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
    and first_limit: "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially"
    by (rule binary_marked_floor_gcd_source_exists[where wide=wide, OF f]) blast
  have exact: "word n = (digit n#tail n) @
      replicate (if wide then length (digit n#tail n)+2 else length (digit n#tail n)+1) 0" for n
    using shape[of n] width[of n] by simp
  have scan: "binary_marked_period_scan (fuel n) (q n) (p n) (p n) =
      Some (LEAST k. 0 < k \<and> q n dvd (2^k-1))" if budget:
      "(LEAST k. 0 < k \<and> q n dvd (2^k-1)) \<le> fuel n" for n
    by (rule binary_marked_floor_word_period_scan(1)
      [OF digit[of n] digits[of n] positive[of n] exact[of n] gd[of n] pd[of n] qd[of n] budget])
  have emitted: "map (\<lambda>i. int ((2*((2^i*p n) mod q n)) div q n))
        [0..<(LEAST k. 0 < k \<and> q n dvd (2^k-1))] =
      take (LEAST k. 0 < k \<and> q n dvd (2^k-1)) (word n)" if budget:
      "(LEAST k. 0 < k \<and> q n dvd (2^k-1)) \<le> fuel n" for n
    by (rule binary_marked_floor_word_period_scan(2)
      [OF digit[of n] digits[of n] positive[of n] exact[of n] gd[of n] pd[of n] qd[of n] budget])
  show thesis
  proof (rule that[where offset=offset and digit=digit and tail=tail and word=word and p=p and q=q and g=g])
    show "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>" by (rule floor)
    show "\<And>n. word n = (digit n#tail n) @
      replicate (if wide then Suc (n+offset)+2 else Suc (n+offset)+1) 0" by (rule shape)
    show "\<And>n. g n = gcd (nat (binary_coefficient_value (rev (word n)))) ((2::nat)^length (word n)-1)" by (rule gd)
    show "\<And>n. p n = nat (binary_coefficient_value (rev (word n))) div g n" by (rule pd)
    show "\<And>n. q n = ((2::nat)^length (word n)-1) div g n" by (rule qd)
    show "\<And>n. (LEAST k. 0 < k \<and> q n dvd (2^k-1)) \<le> fuel n \<Longrightarrow>
      binary_marked_period_scan (fuel n) (q n) (p n) (p n) = Some (LEAST k. 0 < k \<and> q n dvd (2^k-1))"
      by (rule scan)
    show "\<And>n. (LEAST k. 0 < k \<and> q n dvd (2^k-1)) \<le> fuel n \<Longrightarrow>
      map (\<lambda>i. int ((2*((2^i*p n) mod q n)) div q n))
        [0..<(LEAST k. 0 < k \<and> q n dvd (2^k-1))] =
      take (LEAST k. 0 < k \<and> q n dvd (2^k-1)) (word n)"
      by (rule emitted)
    show "((\<lambda>n. binary_periodic_marked_step 1 (1+real (p n)/real (q n))
      (of_int (binary_coefficient_value (word n)) / ((2::real)^length (word n)-1)))
      \<longlongrightarrow> 1+f) sequentially" by (rule first_limit)
  qed
qed

text \<open>The bounded scan mirrors the gcd and division operations in the
binary special case of the rational source's denominator factoring loop.
Fuel accounts for the final test as well as each division. This is a
mathematical refinement, not a claim about Python execution.\<close>

fun binary_marked_factor_scan :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option" where
  "binary_marked_factor_scan 0 q = None"
| "binary_marked_factor_scan (Suc fuel) q =
    (if gcd q 2 = 1 then Some (0,q)
     else map_option (\<lambda>(a,m). (Suc a,m))
       (binary_marked_factor_scan fuel (q div gcd q 2)))"

lemma binary_marked_factor_scan_exact:
  fixes a m fuel :: nat
  assumes odd: "coprime 2 m" and budget: "Suc a \<le> fuel"
  shows "binary_marked_factor_scan fuel (2^a*m) = Some (a,m)"
  using budget
proof (induction a arbitrary: fuel)
  case 0
  then obtain f where fuel: "fuel = Suc f" by (cases fuel) auto
  have gcd_one: "gcd m 2 = 1" using odd by (simp add: coprime_iff_gcd_eq_1 gcd.commute)
  show ?case by (simp only: fuel power_0 mult_1 binary_marked_factor_scan.simps gcd_one if_True; simp)
next
  case (Suc a)
  then obtain f where fuel: "fuel = Suc f" by (cases fuel) auto
  have bound: "Suc a \<le> f" using Suc.prems fuel by arith
  have gcd_two: "gcd (2^(Suc a)*m) 2 = 2"
    by (rule gcd_proj2_if_dvd_nat) (simp add: power_Suc)
  have quotient: "(2^(Suc a)*m) div 2 = 2^a*m"
    by (simp add: power_Suc mult.assoc)
  show ?case
    by (simp only: fuel binary_marked_factor_scan.simps gcd_two if_False
      quotient Suc.IH[OF bound] option.map case_prod_beta; simp)
qed

lemma binary_marked_reduced_boundary:
  fixes p m a :: nat
  assumes residual: "1 < m" and reduced: "coprime p (2^a*m)"
  shows "coprime m (p mod m)" "0 < p mod m"
proof -
  have pm: "coprime p m" using reduced by simp
  have mp: "coprime m p" using pm by (simp only: coprime_commute)
  have boundary_coprime: "coprime m (p mod m)" using mp residual by simp
  show "coprime m (p mod m)" by (rule boundary_coprime)
  show "0 < p mod m"
  proof (rule ccontr)
    assume "\<not> 0 < p mod m"
    then have "p mod m = 0" by simp
    with boundary_coprime have "m = 1" by simp
    with residual show False by simp
  qed
qed

corollary binary_marked_factored_prefix_period_scan:
  fixes word :: "int list" and p m a g cap fuel :: nat
  assumes residual: "1 < m" and odd: "coprime 2 m"
    and source: "0 < p" "p < 2^a*m"
    and reduced: "coprime p (2^a*m)"
    and digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and factor: "0 < g"
    and denominator: "(2::nat)^length word-1 = g*m"
    and numerator: "binary_coefficient_value (rev word) = int (g*(p mod m))"
    and factor_budget: "Suc a \<le> fuel"
    and period_budget: "a+(LEAST n. 0 < n \<and> m dvd (2^n-1)) \<le> cap"
  shows "binary_marked_factor_scan fuel (2^a*m) = Some (a,m)"
    "binary_marked_period_scan (cap-a) (2^a*m) (2^a*(p mod m)) (2^a*(p mod m)) =
      Some (LEAST n. 0 < n \<and> m dvd (2^n-1))"
proof -
  note boundary = binary_marked_reduced_boundary[OF residual reduced]
  show "binary_marked_factor_scan fuel (2^a*m) = Some (a,m)"
    by (rule binary_marked_factor_scan_exact[OF odd factor_budget])
  show "binary_marked_period_scan (cap-a) (2^a*m) (2^a*(p mod m)) (2^a*(p mod m)) =
      Some (LEAST n. 0 < n \<and> m dvd (2^n-1))"
    by (rule binary_marked_prefixed_period_scan_source(4)
      [OF residual odd source boundary(2) boundary(1) digits zero one factor denominator numerator period_budget])
qed

text \<open>For a positive denominator, the usual bit-length contract
q < 2^bits bounds the number of divisions. The production factor loop has
no fuel parameter; this gives a mathematical bound on its iterations.\<close>

lemma binary_marked_odd_factor_below_bits:
  fixes q bits :: nat
  assumes positive: "0 < q" and bound: "q < 2^bits"
  shows "\<exists>a m. q = 2^a*m \<and> 0 < m \<and> coprime 2 m \<and> a < bits"
  using positive bound
proof (induction bits arbitrary: q)
  case 0
  then show ?case by simp
next
  case (Suc bits)
  show ?case
  proof (cases "odd q")
    case True
    have "coprime 2 q" using True by simp
    then show ?thesis using Suc.prems by (intro exI[of _ 0] exI[of _ q]) simp
  next
    case False
    then have "even q" by simp
    then obtain r where qr: "q = 2*r" by (elim evenE)
    have rpos: "0 < r" using Suc.prems(1) qr by simp
    have rbound: "r < 2^bits" using Suc.prems(2) qr
      by (simp only: power_Suc; simp)
    obtain a m where factor: "r = 2^a*m" and mpos: "0 < m"
      and odd: "coprime 2 m" and count: "a < bits"
      using Suc.IH[OF rpos rbound] by blast
    have "q = 2^(Suc a)*m" using qr factor by (simp only: power_Suc mult.assoc)
    then show ?thesis using mpos odd count
      by (intro exI[of _ "Suc a"] exI[of _ m]) simp
  qed
qed

corollary binary_marked_factor_scan_bit_bound:
  fixes q bits :: nat
  assumes "0 < q" "q < 2^bits"
  obtains a m where "q = 2^a*m" "0 < m" "coprime 2 m" "a < bits"
    "binary_marked_factor_scan bits q = Some (a,m)"
proof -
  obtain a m where factor: "q = 2^a*m" and positive: "0 < m"
    and odd: "coprime 2 m" and count: "a < bits"
    using binary_marked_odd_factor_below_bits[OF assms] by blast
  have budget: "Suc a \<le> bits" using count by simp
  have scan: "binary_marked_factor_scan bits q = Some (a,m)"
    using binary_marked_factor_scan_exact[OF odd budget] factor by simp
  show thesis by (rule that[OF factor positive odd count scan])
qed

text \<open>When the residual denominator is one, the reduced proper source
uses a fixed binary marker instead of a repeating-period scan. The marked
integer is the reduced numerator; execution of the integer owner remains a
separate refinement. Zero and integer sources are outside this proper case.\<close>

lemma binary_marked_reduced_finite_source:
  fixes p a i j fuel :: nat
  assumes proper: "0 < p" "p < 2^a"
    and reduced: "coprime p (2^a)" and budget: "Suc a \<le> fuel"
  shows "binary_marked_factor_scan fuel (2^a) = Some (a,1)"
    "length (map (\<lambda>i. (2*((2^i*p) mod 2^a)) div 2^a) [0..<a]) = a"
    "\<forall>i<a. (2*((2^i*p) mod 2^a)) div 2^a < 2"
    "(2^(a+j)*p) mod 2^a = 0"
    "i < a \<Longrightarrow> 0 < (2^i*p) mod 2^a"
    "p * (2^a div 2^a) = p"
    "(p * (2^a div 2^a)) * 2^a = p * 2^a"
proof -
  have odd_one: "coprime (2::nat) 1" by simp
  show "binary_marked_factor_scan fuel (2^a) = Some (a,1)"
    using binary_marked_factor_scan_exact[OF odd_one budget] by simp
  show "length (map (\<lambda>i. (2*((2^i*p) mod 2^a)) div 2^a) [0..<a]) = a"
    by simp
  show "\<forall>i<a. (2*((2^i*p) mod 2^a)) div 2^a < 2"
    using binary_marked_prefix_remainders(5)[where m=1 and p=p and a=a] by simp
  show "(2^(a+j)*p) mod 2^a = 0"
    by (simp add: power_add mult.assoc)
  show "0 < (2^i*p) mod 2^a" if before: "i < a"
  proof (rule ccontr)
    assume "\<not> 0 < (2^i*p) mod 2^a"
    then have divides: "2^a dvd 2^i*p" by (simp add: dvd_eq_mod_eq_0)
    have coprime: "coprime (2^a) p" using reduced by (simp only: coprime_commute)
    have power_divides: "2^a dvd (2::nat)^i"
      using divides coprime by (simp only: coprime_dvd_mult_left_iff)
    have le: "(2::nat)^a \<le> 2^i" by (rule dvd_imp_le[OF power_divides]) simp
    have lt: "(2::nat)^i < 2^a" by (rule power_strict_increasing[OF before]) simp
    from le lt show False by simp
  qed
  show "p * (2^a div 2^a) = p" by simp
  show "(p * (2^a div 2^a)) * 2^a = p * 2^a" by simp
qed

text \<open>Reducing a finite source to its least anchored tile preserves
both its forward and reflected rational values. The tile is selected from
the actual fixed-width word, so leading zeroes and the original cut remain
part of the source. No executable period finder is identified here.\<close>

lemma binary_marked_least_bidirectional_cut:
  fixes word :: "int list"
  assumes nonempty: "word \<noteq> []"
  obtains period copies where
    "period = take (binary_marked_least_tiling word) word"
    "period \<noteq> []" "0 < copies"
    "word = concat (replicate copies period)"
    "length word = copies * length period"
    "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    "of_int (binary_coefficient_value word) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
proof -
  obtain period copies where cut: "period = take (binary_marked_least_tiling word) word"
    and period: "period \<noteq> []" and copies: "0 < copies"
    and whole: "word = concat (replicate copies period)"
    and forward: "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    by (rule binary_marked_least_tiling_reflection[OF nonempty]) blast
  have length: "length word = copies * length period"
    using whole by (simp only: binary_carry_word_repeat_length)
  have reverse_word: "rev word = concat (replicate copies (rev period))"
    using whole by (simp only: binary_repeated_word_reversal)
  have reverse_nonempty: "rev period \<noteq> []" using period by simp
  have reflected: "of_int (binary_coefficient_value word) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
    using binary_marked_checked_period_reduction[OF reverse_word reverse_nonempty copies] by simp
  show thesis by (rule that[OF cut period copies whole length forward reflected])
qed

text \<open>The second marked word is built from the same authenticated
prefix for either padding width. Its least anchored period preserves both
forward and reflected values, including leading zeroes and the original cut.\<close>

theorem binary_marked_second_source_period:
  fixes digit :: int and tail :: "int list" and wide :: bool
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
    and positive: "0 < binary_coefficient_value (rev (digit#tail))"
  obtains period copies where
    "set (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit]) \<subseteq> {0,1}"
    "0 < binary_coefficient_value (rev (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit]))"
    "binary_coefficient_value (rev (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit])) <
       (2::int)^length (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit])-1"
    "period = take (binary_marked_least_tiling
       (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
        else tail @ rev (digit#tail) @ [0,digit]))
       (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
        else tail @ rev (digit#tail) @ [0,digit])"
    "period \<noteq> []" "0 < copies"
    "(if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit]) = concat (replicate copies period)"
    "of_int (binary_coefficient_value (rev (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit]))) /
       ((2::real)^length (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit])-1) =
       of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    "of_int (binary_coefficient_value (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit])) /
       ((2::real)^length (if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
       else tail @ rev (digit#tail) @ [0,digit])-1) =
       of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
proof -
  let ?second = "if wide then (tail@[0]) @ rev (digit#tail) @ [0,digit]
      else tail @ rev (digit#tail) @ [0,digit]"
  have padded_one: "1 \<in> set ((digit#tail) @ replicate (length (digit#tail)+1) 0)"
    using binary_marked_zero_padded_properties(3)
      [where wide=False and word="(digit#tail) @ replicate (length (digit#tail)+1) 0",
        OF digit digits positive] by simp
  have prefix_one: "1 \<in> set (digit#tail)" using padded_one by simp
  have valid: "set ?second \<subseteq> {0,1}" using digit digits by (cases wide; auto)
  have zero: "0 \<in> set ?second" by (cases wide; simp_all)
  have one: "1 \<in> set ?second" using prefix_one by (cases wide; auto)
  have nonempty: "?second \<noteq> []" using zero by auto
  have rev_valid: "set (rev ?second) \<subseteq> {0,1}" using valid by simp
  have rev_one: "1 \<in> set (rev ?second)" using one by simp
  have rev_zero: "0 \<in> set (rev ?second)" using zero by simp
  have lower: "0 < binary_coefficient_value (rev ?second)"
    by (rule binary_marked_value_positive[OF rev_valid rev_one])
  have upper: "binary_coefficient_value (rev ?second) < (2::int)^length ?second-1"
    using binary_marked_value_below_ones[OF rev_valid rev_zero] by simp
  obtain period copies where selected:
    "period = take (binary_marked_least_tiling ?second) ?second"
    "period \<noteq> []" "0 < copies" "?second = concat (replicate copies period)"
    "of_int (binary_coefficient_value (rev ?second)) / ((2::real)^length ?second-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    "of_int (binary_coefficient_value ?second) / ((2::real)^length ?second-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
    using binary_marked_least_bidirectional_cut[OF nonempty] by blast
  show thesis by (rule that[OF valid lower upper selected])
qed

text \<open>The third-output convergence can use the reflected value of the
least anchored period of the actual second word. This is a mathematical
source/period connection, not an executable issuer or budget claim.\<close>

theorem binary_marked_floor_period_third_limit:
  fixes f :: real and wide :: bool
  assumes positive: "0 < f" and below: "f < 1"
  obtains offset digit tail period where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n)=n+offset"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    "\<And>n. period n = take (binary_marked_least_tiling
      (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
       else tail n @ rev (digit n#tail n) @ [0,digit n]))
      (if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
       else tail n @ rev (digit n#tail n) @ [0,digit n])"
    "\<And>n. period n \<noteq> []"
    "((\<lambda>n.
      let scale=(2::real)^(Suc (n+offset));
          prefix=of_int (binary_coefficient_value (rev (digit n#tail n)));
          backward=of_int (binary_coefficient_value (digit n#tail n));
          denominator=(if wide then 4*scale*scale-1 else 2*scale*scale-1);
          numerator=(if wide then 4*scale*prefix else 2*scale*prefix)
      in binary_periodic_marked_step (if digit n=0 then 1 else 2)
          (1+2*(numerator/denominator)+4*(backward/denominator))
          (of_int (binary_coefficient_value (period n)) / ((2::real)^length (period n)-1)))
      \<longlongrightarrow> (if f<1/2 then (5*(1+f)-3)/2 else 3*(1+f))) sequentially"
proof -
  obtain offset digit tail where digit: "\<And>n. digit n=0 \<or> digit n=1"
    and digits: "\<And>n. set (tail n) \<subseteq> {0,1}"
    and width: "\<And>n. length (tail n)=n+offset"
    and floor: "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*f\<rfloor>"
    and limit: "((\<lambda>n.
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
    by (rule binary_marked_floor_source_third_limit[OF positive below, where wide=wide]) blast
  let ?word = "\<lambda>n. if wide then (tail n@[0]) @ rev (digit n#tail n) @ [0,digit n]
      else tail n @ rev (digit n#tail n) @ [0,digit n]"
  let ?period = "\<lambda>n. take (binary_marked_least_tiling (?word n)) (?word n)"
  have period: "?period n \<noteq> []" and reflected:
    "of_int (binary_coefficient_value (?word n)) / ((2::real)^length (?word n)-1) =
      of_int (binary_coefficient_value (?period n)) / ((2::real)^length (?period n)-1)" for n
  proof -
    have nonempty: "?word n \<noteq> []" by (cases wide; simp_all)
    obtain chosen copies where selected:
      "chosen = ?period n" "chosen \<noteq> []"
      "of_int (binary_coefficient_value (?word n)) / ((2::real)^length (?word n)-1) =
        of_int (binary_coefficient_value chosen) / ((2::real)^length chosen-1)"
      using binary_marked_least_bidirectional_cut[OF nonempty] by blast
    show "?period n \<noteq> []" using selected by simp
    show "of_int (binary_coefficient_value (?word n)) / ((2::real)^length (?word n)-1) =
      of_int (binary_coefficient_value (?period n)) / ((2::real)^length (?period n)-1)"
      using selected by simp
  qed
  have denominator: "(2::real)^length (?word n)-1 =
      (if wide then 4*2^(Suc (n+offset))*2^(Suc (n+offset))-1
       else 2*2^(Suc (n+offset))*2^(Suc (n+offset))-1)" for n
    by (cases wide; simp add: width power_add power_Suc algebra_simps)
  have ratio: "of_int (binary_coefficient_value (?word n)) /
      (if wide then 4*(2::real)^(Suc (n+offset))*2^(Suc (n+offset))-1
       else 2*(2::real)^(Suc (n+offset))*2^(Suc (n+offset))-1) =
      of_int (binary_coefficient_value (?period n)) / ((2::real)^length (?period n)-1)" for n
    using reflected[of n] by (simp only: denominator)
  show thesis
    apply (rule that[where offset=offset and digit=digit and tail=tail and period="?period"])
          apply (rule digit)
         apply (rule digits)
        apply (rule width)
       apply (rule floor)
      apply simp
     apply (rule period)
    using limit by (simp only: Let_def ratio)
qed

lemma binary_marked_floor_issued_word_cut:
  fixes digit :: int and tail word :: "int list" and f :: real
    and complement wide :: bool
  assumes floor: "binary_coefficient_value (rev (digit#tail)) = \<lfloor>(2::real)^length (digit#tail)*f\<rfloor>"
  defines "word \<equiv> if complement then (digit#tail) @ map (\<lambda>d. 1-d) (rev (digit#tail))
    else binary_marked_zero_source wide (digit#tail)"
  obtains period copies where
    "period = take (binary_marked_least_tiling word) word"
    "period \<noteq> []" "0 < copies" "word = concat (replicate copies period)"
    "length word = (if complement then 2*length (digit#tail)
      else length (digit#tail) + (if wide then length (digit#tail)+2 else length (digit#tail)+1))"
    "length word = copies * length period"
    "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    "of_int (binary_coefficient_value word) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
proof -
  have nonempty: "word \<noteq> []"
    unfolding word_def binary_marked_zero_source_def by (cases complement) simp_all
  obtain period copies where cut: "period = take (binary_marked_least_tiling word) word"
    and period: "period \<noteq> []" and copies: "0 < copies"
    and whole: "word = concat (replicate copies period)"
    and tile_width: "length word = copies * length period"
    and forward: "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    and reflected: "of_int (binary_coefficient_value word) / ((2::real)^length word-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
    by (rule binary_marked_least_bidirectional_cut[OF nonempty]) blast
  have width: "length word = (if complement then 2*length (digit#tail)
      else length (digit#tail) + (if wide then length (digit#tail)+2 else length (digit#tail)+1))"
    unfolding word_def binary_marked_zero_source_def by (cases complement) simp_all
  show thesis by (rule that[OF cut period copies whole width tile_width forward reflected])
qed

text \<open>The complement-mirror source has an exact two-bit whole part
after its first marked step. The returned fractional word keeps the source
cut; a least-tile reduction may then use the bidirectional cut theorem above.\<close>

lemma binary_marked_complement_word_sum:
  fixes word :: "int list"
  shows "binary_coefficient_value (map (\<lambda>d. 1-d) word) +
    binary_coefficient_value word = 2^length word-1"
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons digit tail)
  show ?case using Cons.IH
    by (simp only: list.map binary_coefficient_value.simps length_Cons power_Suc; linarith)
qed

lemma binary_marked_complement_mirror_successor:
  fixes digit :: int and tail word :: "int list"
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
  defines "word \<equiv> (digit#tail) @ map (\<lambda>d. 1-d) (rev (digit#tail))"
  shows "rev word = map (\<lambda>d. 1-d) word"
    "0 < of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
    "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) < 1"
    "of_int (binary_coefficient_value word) / ((2::real)^length word-1) =
      1 - of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
    "\<lfloor>binary_periodic_marked_step 1
      (1 + of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1))
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1))\<rfloor> = (2::int)"
    "binary_periodic_marked_step 1
      (1 + of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1))
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1)) =
      2 + of_int (binary_coefficient_value word) / ((2::real)^length word-1)"
    "of_int (binary_coefficient_value (rev (rev word))) / ((2::real)^length (rev word)-1) =
      of_int (binary_coefficient_value word) / ((2::real)^length word-1)"
    "of_int (binary_coefficient_value (rev word)) / ((2::real)^length (rev word)-1) =
      of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
    "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1) = 1/2 \<Longrightarrow>
      binary_periodic_marked_step 1 (1+1/2) (1/2) = 5/2"
proof -
  let ?F = "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
  let ?R = "of_int (binary_coefficient_value word) / ((2::real)^length word-1)"
  have reverse: "rev word = map (\<lambda>d. 1-d) word"
    unfolding word_def by (simp add: rev_append rev_map map_append map_map o_def)
  have valid: "set word \<subseteq> {0,1}"
    unfolding word_def using digit digits by auto
  have zero: "0 \<in> set word" and one: "1 \<in> set word"
    unfolding word_def using digit by auto
  have rev_valid: "set (rev word) \<subseteq> {0,1}" using valid by simp
  have rev_zero: "0 \<in> set (rev word)" using zero by simp
  have rev_one: "1 \<in> set (rev word)" using one by simp
  have positive: "0 < binary_coefficient_value (rev word)"
    by (rule binary_marked_value_positive[OF rev_valid rev_one])
  have below: "binary_coefficient_value (rev word) < (2::int)^length word-1"
    using binary_marked_value_below_ones[OF rev_valid rev_zero] by simp
  have size: "0 < length word" using one by auto
  have denominator: "0 < (2::real)^length word-1"
    using one_less_power[of "2::real" "length word"] size by simp
  have sum_int: "binary_coefficient_value (rev word) + binary_coefficient_value word =
      (2::int)^length word-1"
    using binary_marked_complement_word_sum[of word] reverse by simp
  have sum_real: "of_int (binary_coefficient_value (rev word)) +
      of_int (binary_coefficient_value word) = (2::real)^length word-1"
    using arg_cong[OF sum_int, where f="of_int :: int \<Rightarrow> real"] by simp
  have fpos: "0 < ?F" using positive denominator by simp
  have cast_below: "(of_int (binary_coefficient_value (rev word))::real) <
      of_int ((2::int)^length word-1)"
    by (rule of_int_less_iff[THEN iffD2, OF below])
  have real_below: "(of_int (binary_coefficient_value (rev word))::real) <
      (2::real)^length word-1"
    using cast_below by (simp only: of_int_diff of_int_power of_int_numeral of_int_1)
  have flt: "?F < 1" using real_below denominator by (simp add: divide_less_eq)
  have reflection: "?R = 1-?F"
  proof -
    have "?F + ?R = 1" using sum_real denominator
      by (simp only: add_divide_distrib[symmetric]; simp)
    then show ?thesis by linarith
  qed
  have result: "binary_periodic_marked_step 1 (1+?F) ?R = 2+?R"
    using reflection by (simp add: binary_periodic_marked_step_def; linarith)
  have whole: "\<lfloor>binary_periodic_marked_step 1 (1+?F) ?R\<rfloor> = (2::int)"
  proof (rule floor_unique)
    show "of_int (2::int) \<le> binary_periodic_marked_step 1 (1+?F) ?R"
      using fpos flt reflection result by (simp only: of_int_numeral; linarith)
    show "binary_periodic_marked_step 1 (1+?F) ?R < of_int (2::int)+1"
      using fpos flt reflection result by (simp only: of_int_numeral; linarith)
  qed
  show "rev word = map (\<lambda>d. 1-d) word" by (rule reverse)
  show "0 < ?F" by (rule fpos)
  show "?F < 1" by (rule flt)
  show "?R = 1-?F" by (rule reflection)
  show "\<lfloor>binary_periodic_marked_step 1 (1+?F) ?R\<rfloor> = (2::int)" by (rule whole)
  show "binary_periodic_marked_step 1 (1+?F) ?R = 2+?R" by (rule result)
  show "of_int (binary_coefficient_value (rev (rev word))) / ((2::real)^length (rev word)-1) = ?R" by simp
  show "of_int (binary_coefficient_value (rev word)) / ((2::real)^length (rev word)-1) = ?F" by simp
  show "?F = 1/2 \<Longrightarrow> binary_periodic_marked_step 1 (1+1/2) (1/2) = 5/2"
    by (simp add: binary_periodic_marked_step_def)
qed

text \<open>The second marked step consumes the same returned cut, now at
whole width two. The least-tile equations bind its forward and reflected
values; they do not identify an executable period issuer.\<close>

corollary binary_marked_complement_reduced_second:
  fixes digit :: int and tail word :: "int list"
  assumes digit: "digit=0 \<or> digit=1" and digits: "set tail \<subseteq> {0,1}"
  defines "word \<equiv> (digit#tail) @ map (\<lambda>d. 1-d) (rev (digit#tail))"
  obtains period copies where
    "period = take (binary_marked_least_tiling (rev word)) (rev word)"
    "period \<noteq> []" "0 < copies" "rev word = concat (replicate copies period)"
    "\<lfloor>binary_periodic_marked_step 1
      (1 + of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1))
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1))\<rfloor> = (2::int)"
    "binary_periodic_marked_step 1
      (1 + of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1))
      (of_int (binary_coefficient_value word) / ((2::real)^length word-1)) =
      2 + of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    "binary_periodic_marked_step 2
      (2 + of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1))
      (of_int (binary_coefficient_value period) / ((2::real)^length period-1)) =
      3 * (1 + of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1))"
proof -
  let ?F = "of_int (binary_coefficient_value (rev word)) / ((2::real)^length word-1)"
  let ?R = "of_int (binary_coefficient_value word) / ((2::real)^length word-1)"
  note successor = binary_marked_complement_mirror_successor[OF digit digits, folded word_def]
  have nonempty: "rev word \<noteq> []" unfolding word_def by simp
  obtain period copies where cut:
      "period = take (binary_marked_least_tiling (rev word)) (rev word)"
    and period: "period \<noteq> []" and copies: "0 < copies"
    and whole: "rev word = concat (replicate copies period)"
    and width: "length (rev word) = copies * length period"
    and forward: "of_int (binary_coefficient_value (rev (rev word))) /
        ((2::real)^length (rev word)-1) =
      of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    and reflected: "of_int (binary_coefficient_value (rev word)) /
        ((2::real)^length (rev word)-1) =
      of_int (binary_coefficient_value period) / ((2::real)^length period-1)"
    by (rule binary_marked_least_bidirectional_cut[OF nonempty]) blast
  have forward_cut: "?R = of_int (binary_coefficient_value (rev period)) /
      ((2::real)^length period-1)" using forward by simp
  have reflected_cut: "?F = of_int (binary_coefficient_value period) /
      ((2::real)^length period-1)" using reflected by simp
  have first: "binary_periodic_marked_step 1 (1+?F) ?R =
      2 + of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1)"
    using successor(6) forward_cut by simp
  have reduced_forward: "of_int (binary_coefficient_value (rev period)) /
      ((2::real)^length period-1) = 1-?F"
    by (rule trans[OF forward_cut[symmetric] successor(4)])
  have reduced_reflected: "of_int (binary_coefficient_value period) /
      ((2::real)^length period-1) = ?F"
    by (rule reflected_cut[symmetric])
  have second_numeric: "binary_periodic_marked_step 2 (2+(1-?F)) ?F = 3*(1+?F)"
    by (simp add: binary_periodic_marked_step_def algebra_simps)
  have second: "binary_periodic_marked_step 2
      (2 + of_int (binary_coefficient_value (rev period)) / ((2::real)^length period-1))
      (of_int (binary_coefficient_value period) / ((2::real)^length period-1)) = 3*(1+?F)"
    by (simp only: reduced_forward reduced_reflected second_numeric)
  show thesis by (rule that[OF cut period copies whole successor(5) first second])
qed

text \<open>A successful scan records a positive number of consumed steps,
within its fuel, and really returns to the supplied boundary. This is the
mathematical control flow of the checked loop, not a Python refinement.\<close>

lemma binary_marked_period_scan_sound:
  fixes fuel q boundary remainder n :: nat
  assumes accepted: "binary_marked_period_scan fuel q boundary remainder = Some n"
  shows "0 < n \<and> n \<le> fuel \<and> ((\<lambda>r. (2*r) mod q) ^^ n) remainder = boundary"
  using accepted
proof (induction fuel arbitrary: remainder n)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  let ?next = "(2*remainder) mod q"
  show ?case
  proof (cases "?next=0")
    case True
    with Suc.prems show ?thesis by (simp add: Let_def)
  next
    case nonzero: False
    show ?thesis
    proof (cases "?next=boundary")
      case True
      with Suc.prems nonzero have "n = 1" by (simp add: Let_def)
      then show ?thesis using True by simp
    next
      case not_boundary: False
      obtain k where result: "binary_marked_period_scan fuel q boundary ?next = Some k"
        and n: "n = Suc k"
        using Suc.prems nonzero not_boundary
        by (cases "binary_marked_period_scan fuel q boundary ?next") (auto simp: Let_def)
      have rest: "0 < k \<and> k \<le> fuel \<and>
          ((\<lambda>r. (2*r) mod q) ^^ k) ?next = boundary"
        by (rule Suc.IH[OF result])
      show ?thesis unfolding n funpow_Suc_right comp_apply using rest by auto
    qed
  qed
qed

lemma binary_marked_period_remainder_iter:
  fixes q p n :: nat
  assumes "p < q"
  shows "((\<lambda>r. (2*r) mod q) ^^ n) p = (2^n*p) mod q"
  using assms
  by (induction n) (simp_all add: power_Suc mod_mult_right_eq mult.assoc)

theorem binary_marked_period_scan_exact_budget:
  fixes word :: "int list" and p q g fuel :: nat
  assumes digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and proper: "0 < p" "p < q" and factor: "0 < g" and coprime: "coprime q p"
    and denominator: "(2::nat)^length word-1 = g*q"
    and numerator: "binary_coefficient_value (rev word) = int (g*p)"
  shows "binary_marked_period_scan fuel q p p =
    (if (LEAST n. 0 < n \<and> q dvd (2^n-1)) \<le> fuel
     then Some (LEAST n. 0 < n \<and> q dvd (2^n-1)) else None)"
proof -
  let ?first = "(LEAST n. 0 < n \<and> q dvd (2^n-1))"
  have q: "1 < q" using proper by arith
  have width: "0 < length word" using one by auto
  have divides: "q dvd (2^length word-1)" using denominator by simp
  note first = binary_marked_first_reduced_return[OF q proper coprime width divides]
  show ?thesis
  proof (cases "?first \<le> fuel")
    case True
    have result: "binary_marked_period_scan fuel q p p = Some ?first"
      by (rule binary_marked_period_scan_source(1)
        [OF digits zero one proper factor coprime denominator numerator True])
    show ?thesis using result True by simp
  next
    case False
    have refusal: "binary_marked_period_scan fuel q p p = None"
    proof (cases "binary_marked_period_scan fuel q p p")
      case None
      then show ?thesis .
    next
      case (Some k)
      have sound: "0 < k \<and> k \<le> fuel \<and>
          ((\<lambda>r. (2*r) mod q) ^^ k) p = p"
        by (rule binary_marked_period_scan_sound[OF Some])
      have returned: "(2^k*p) mod q = p"
        using sound binary_marked_period_remainder_iter[OF proper(2), where n=k] by simp
      have earlier: "k < ?first" using sound False by arith
      have "(2^k*p) mod q \<noteq> p" using first(4) sound earlier by blast
      with returned show ?thesis by contradiction
    qed
    show ?thesis using False refusal by simp
  qed
qed

corollary binary_marked_source_bit_budget:
  fixes word :: "int list" and p q g max_bits :: nat
  assumes "set word \<subseteq> {0,1}" "0 \<in> set word" "1 \<in> set word"
    "0 < p" "p < q" "0 < g" "coprime q p"
    "(2::nat)^length word-1 = g*q" "binary_coefficient_value (rev word) = int (g*p)"
  shows "binary_marked_period_scan (max_bits div 2) q p p =
    (if binary_marked_least_tiling word \<le> max_bits div 2
     then Some (binary_marked_least_tiling word) else None)"
  using binary_marked_period_scan_exact_budget[OF assms, where fuel="max_bits div 2"]
    binary_marked_source_least_tiling[OF assms] by simp

corollary binary_marked_prefixed_scan_exact_budget:
  fixes word :: "int list" and p m a g cap :: nat
  assumes residual: "1 < m" and reduced: "coprime p (2^a*m)"
    and digits: "set word \<subseteq> {0,1}" and zero: "0 \<in> set word" and one: "1 \<in> set word"
    and factor: "0 < g" and denominator: "(2::nat)^length word-1 = g*m"
    and numerator: "binary_coefficient_value (rev word) = int (g*(p mod m))"
    and prefix_cap: "a < cap"
  shows "binary_marked_period_scan (cap-a) (2^a*m) (2^a*(p mod m)) (2^a*(p mod m)) =
    (if a+(LEAST n. 0 < n \<and> m dvd (2^n-1)) \<le> cap
     then Some (LEAST n. 0 < n \<and> m dvd (2^n-1)) else None)"
proof -
  note boundary = binary_marked_reduced_boundary[OF residual reduced]
  have proper: "0 < p mod m" "p mod m < m" using boundary(2) residual by simp_all
  have scale: "0 < (2::nat)^a" by simp
  have budget: "((LEAST n. 0 < n \<and> m dvd (2^n-1)) \<le> cap-a) \<longleftrightarrow>
      (a+(LEAST n. 0 < n \<and> m dvd (2^n-1)) \<le> cap)"
    using prefix_cap by arith
  note exact = binary_marked_period_scan_exact_budget
    [where word=word and p="p mod m" and q=m and g=g and fuel="cap-a",
      OF digits zero one proper factor boundary(1) denominator numerator]
  note scaled = binary_marked_period_scan_scale
    [where scale="2^a" and q=m and boundary="p mod m" and remainder="p mod m" and fuel="cap-a", OF scale]
  show ?thesis using scaled exact budget by simp
qed

text \<open>These exact threshold tests match the rational and affine-root
arithmetic used to choose the marked third output. They concern the source
values, not Python execution, bounds checking, or band extraction.\<close>

lemma binary_marked_nonnegative_square_guard:
  fixes u v :: real
  assumes nonnegative: "0 \<le> v"
  shows "u \<le> v \<longleftrightarrow> (u \<le> 0 \<or> u^2 \<le> v^2)"
proof (cases "u \<le> 0")
  case True
  with nonnegative show ?thesis by auto
next
  case False
  then have pos: "0 \<le> u" by simp
  show ?thesis using False nonnegative pos by (auto intro: power_mono power2_le_imp_le)
qed

lemma binary_marked_fraction_threshold:
  fixes n d :: int
  assumes positive: "0 < d"
  shows "(3/2::real) \<le> of_int n / of_int d \<longleftrightarrow> 3*d \<le> 2*n"
proof -
  have dpos: "0 < (of_int d::real)" using positive by simp
  have real_guard: "(3/2::real) \<le> of_int n / of_int d \<longleftrightarrow>
      3*(of_int d::real) \<le> 2*of_int n"
    by (simp only: pos_le_divide_eq[OF dpos]; linarith)
  have cast_guard: "(3*(of_int d::real) \<le> 2*of_int n) \<longleftrightarrow> 3*d \<le> 2*n"
  proof -
    have "((of_int (3*d)::real) \<le> of_int (2*n)) \<longleftrightarrow> 3*d \<le> 2*n"
      by (rule of_int_le_iff)
    then show ?thesis by (simp only: of_int_mult of_int_numeral)
  qed
  show ?thesis using real_guard cast_guard by blast
qed

lemma binary_marked_fraction_root_threshold:
  fixes n d :: int
  assumes numerator: "0 \<le> n" and denominator: "0 < d"
  shows "(3/2::real) \<le> sqrt (of_int n/of_int d) \<longleftrightarrow> 9*d \<le> 4*n"
proof -
  have dpos: "0 < (of_int d::real)" using denominator by simp
  have nnonnegative: "0 \<le> (of_int n::real)" using numerator by simp
  have ratio: "0 \<le> (of_int n::real)/of_int d" using dpos nnonnegative by simp
  have sqrt_nonnegative: "0 \<le> sqrt ((of_int n::real)/of_int d)" by (rule real_sqrt_ge_zero[OF ratio])
  have square_guard: "(3/2::real) \<le> sqrt (of_int n/of_int d) \<longleftrightarrow>
      (3/2::real)^2 \<le> (sqrt (of_int n/of_int d))^2"
    using binary_marked_nonnegative_square_guard
      [where u="(3/2::real)" and v="sqrt (of_int n/of_int d)", OF sqrt_nonnegative] by simp
  have real_guard: "(9/4::real) \<le> of_int n / of_int d \<longleftrightarrow>
      9*(of_int d::real) \<le> 4*of_int n"
    by (simp only: pos_le_divide_eq[OF dpos]; linarith)
  have square_value: "(3/2::real)^2 = 9/4" by (simp add: power_divide)
  have root_square: "(sqrt ((of_int n::real)/of_int d))^2 = of_int n/of_int d"
    by (rule real_sqrt_pow2[OF ratio])
  have direct: "(3/2::real) \<le> sqrt (of_int n/of_int d) \<longleftrightarrow>
      (9/4::real) \<le> of_int n/of_int d"
    using square_guard square_value root_square by simp
  have cast_guard: "(9*(of_int d::real) \<le> 4*of_int n) \<longleftrightarrow> 9*d \<le> 4*n"
  proof -
    have "((of_int (9*d)::real) \<le> of_int (4*n)) \<longleftrightarrow> 9*d \<le> 4*n"
      by (rule of_int_le_iff)
    then show ?thesis by (simp only: of_int_mult of_int_numeral)
  qed
  show ?thesis using direct real_guard cast_guard by blast
qed

lemma binary_marked_affine_root_threshold:
  fixes a b c d :: int
  assumes b: "0 \<le> b" and c: "0 \<le> c" and d: "0 < d"
  shows "(3/2::real) \<le> (of_int a + of_int b * sqrt (of_int c)) / of_int d \<longleftrightarrow>
    (3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c)"
proof -
  let ?B = "3*d-2*a"
  let ?V = "2*(of_int b::real)*sqrt (of_int c)"
  have dpos: "0 < (of_int d::real)" using d by simp
  have vnonnegative: "0 \<le> ?V" using b c by simp
  have root_square: "(sqrt (of_int c::real))^2 = of_int c" using c by simp
  have vsquare: "?V^2 = (of_int (4*b*b*c)::real)"
  proof -
    have "?V^2 = 4*(of_int b::real)^2*(sqrt (of_int c::real))^2"
      by (simp add: power_mult_distrib)
    also have "... = (of_int (4*b*b*c)::real)"
      by (subst root_square) (simp only: of_int_mult of_int_numeral power2_eq_square mult.assoc)
    finally show ?thesis .
  qed
  have scalar_reals: "(3/2::real) \<le> (A+R)/D \<longleftrightarrow> 3*D-2*A \<le> 2*R"
    if "0 < D" for A R D :: real
  proof -
    have divide: "(3/2::real) \<le> (A+R)/D \<longleftrightarrow> (3/2)*D \<le> A+R"
      by (rule pos_le_divide_eq[OF that])
    show ?thesis using divide by linarith
  qed
  have cast_B: "(of_int ?B::real) = 3*of_int d-2*of_int a"
    by (simp only: of_int_diff of_int_mult of_int_numeral)
  have scalar: "(3/2::real) \<le> (of_int a + of_int b*sqrt (of_int c))/of_int d
      \<longleftrightarrow> (of_int ?B::real) \<le> ?V"
    using scalar_reals[OF dpos, where A="of_int a" and R="of_int b*sqrt (of_int c)"]
    by (simp only: cast_B mult.assoc)
  have integer_square: "((of_int (?B^2)::real) \<le> of_int (4*b*b*c)) \<longleftrightarrow>
      ?B^2 \<le> 4*b*b*c" by (rule of_int_le_iff)
  have square_cast: "((of_int ?B::real)^2 \<le> ?V^2) \<longleftrightarrow> ?B^2 \<le> 4*b*b*c"
    using integer_square by (simp only: vsquare of_int_power)
  have sign_cast: "((of_int ?B::real) \<le> 0) \<longleftrightarrow> ?B \<le> 0" by (simp only: of_int_le_0_iff)
  note square_guard = binary_marked_nonnegative_square_guard[where u="of_int ?B" and v="?V", OF vnonnegative]
  show ?thesis using scalar square_guard square_cast sign_cast by blast
qed

corollary binary_marked_affine_root_third_guard:
  fixes a b c d :: int and x :: real
  assumes b: "0 \<le> b" and c: "0 \<le> c" and d: "0 < d"
    and source: "x = (of_int a + of_int b*sqrt (of_int c))/of_int d"
  shows "(if x-1 < 1/2 then (5*x-3)/2 else 3*x) =
    (if 3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c then 3*x else (5*x-3)/2)"
proof -
  have test: "(3/2::real) \<le> x \<longleftrightarrow>
      (3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c)"
    unfolding source by (rule binary_marked_affine_root_threshold[OF b c d])
  have lower: "x-1 < 1/2 \<longleftrightarrow> \<not> (3/2 \<le> x)" by linarith
  show ?thesis
  proof (cases "x-1 < 1/2")
    case True
    have low: "\<not> (3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c)"
      using lower test True by blast
    show ?thesis by (simp only: if_P[OF True] if_not_P[OF low])
  next
    case False
    have high: "3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c"
      using lower test False by blast
    show ?thesis by (simp only: if_not_P[OF False] if_P[OF high])
  qed
qed

text \<open>The guarded result is the actual floor-prefix third-limit theorem
with its limiting branch rewritten by the exact affine-root source test.
The theorem does not identify the executable implementation or its budgets.\<close>

theorem binary_marked_affine_root_floor_third_limit:
  fixes a b c d :: int and x :: real and wide :: bool
  assumes b: "0 \<le> b" and c: "0 \<le> c" and d: "0 < d"
    and source: "x = (of_int a + of_int b*sqrt (of_int c))/of_int d"
    and range: "1 < x" "x < 2"
  obtains offset digit tail where
    "\<And>n. digit n=0 \<or> digit n=1"
    "\<And>n. set (tail n) \<subseteq> {0,1}"
    "\<And>n. length (tail n)=n+offset"
    "\<And>n. binary_coefficient_value (rev (digit n#tail n)) =
      \<lfloor>(2::real)^(Suc (n+offset))*(x-1)\<rfloor>"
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
      (if 3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c then 3*x else (5*x-3)/2)) sequentially"
proof -
  have positive: "0 < x-1" and below: "x-1 < 1" using range by linarith+
  have reconstruct: "1+(x-1) = x" by simp
  have branch: "(if x-1 < 1/2 then (5*(1+(x-1))-3)/2 else 3*(1+(x-1))) =
      (if 3*d-2*a \<le> 0 \<or> (3*d-2*a)^2 \<le> 4*b*b*c then 3*x else (5*x-3)/2)"
    by (simp only: reconstruct binary_marked_affine_root_third_guard[OF b c d source])
  show thesis
    apply (rule binary_marked_floor_source_third_limit[where wide=wide, OF positive below])
    apply (rule that)
        apply assumption
       apply assumption
      apply assumption
     apply assumption
    by (simp only: branch)
qed

ML \<open>
  val checked = @{thms binary_marked_floor_word_period_scan binary_marked_floor_period_scan_exists
    binary_marked_factor_scan.simps binary_marked_factor_scan_exact
    binary_marked_reduced_boundary binary_marked_factored_prefix_period_scan
    binary_marked_odd_factor_below_bits
    binary_marked_factor_scan_bit_bound binary_marked_reduced_finite_source
    binary_marked_least_bidirectional_cut binary_marked_second_source_period
    binary_marked_floor_period_third_limit binary_marked_floor_issued_word_cut
    binary_marked_complement_word_sum binary_marked_complement_mirror_successor
    binary_marked_complement_reduced_second binary_marked_period_scan_sound
    binary_marked_period_remainder_iter binary_marked_period_scan_exact_budget
    binary_marked_source_bit_budget
    binary_marked_prefixed_scan_exact_budget binary_marked_nonnegative_square_guard
    binary_marked_fraction_threshold binary_marked_fraction_root_threshold binary_marked_affine_root_threshold
    binary_marked_affine_root_third_guard binary_marked_affine_root_floor_third_limit};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted marked floor period scan";
\<close>
end
