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
  note scan = binary_marked_period_scan_source
    [where word=word and p=p and q=q and g=g and fuel=fuel,
      OF props ppos proper factor coprime denominator numerator budget]
  show "binary_marked_period_scan fuel q p p = Some (LEAST k. 0 < k \<and> q dvd (2^k-1))"
    by (rule scan(1))
  show "map (\<lambda>i. int ((2*((2^i*p) mod q)) div q))
       [0..<(LEAST k. 0 < k \<and> q dvd (2^k-1))] =
     take (LEAST k. 0 < k \<and> q dvd (2^k-1)) word"
    by (rule scan(3))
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

ML \<open>
  val checked = @{thms binary_marked_floor_word_period_scan binary_marked_floor_period_scan_exists};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted marked floor period scan";
\<close>
end
