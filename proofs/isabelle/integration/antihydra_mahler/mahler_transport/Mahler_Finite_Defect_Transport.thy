theory Mahler_Finite_Defect_Transport
  imports Mahler_Reachable_Repetition "Prefix_Effect_Core.Prefix_Effect"
    "Antihydra.Antihydra_Arithmetic_Cylinder_Lift"
begin

lemma mahler_checked_centered_root_residue:
  fixes gain innovation modulus :: nat
  assumes "(gain * (7 mod modulus) + innovation) mod modulus = 0"
  shows "(gain * 7 + innovation) mod modulus = 0"
  using assms mod_add_left_eq mod_mult_right_eq by metis

lemma physical_word_from_matching_source_residue:
  assumes "h mod 2 ^ m = r mod 2 ^ m"
  shows "antihydra_family_bits h m = antihydra_family_bits r m"
proof -
  have h: "h = h mod 2 ^ m + 2 ^ m * (h div 2 ^ m)"
    using mod_div_mult_eq[of h "2 ^ m"] by (simp add: mult.commute)
  have r: "r = r mod 2 ^ m + 2 ^ m * (r div 2 ^ m)"
    using mod_div_mult_eq[of r "2 ^ m"] by (simp add: mult.commute)
  have hb: "antihydra_family_bits h m = antihydra_family_bits (h mod 2 ^ m) m"
    using antihydra_family_bits_cylinder_transport[of "h mod 2 ^ m" m "h div 2 ^ m"] h
    by metis
  have rb: "antihydra_family_bits r m = antihydra_family_bits (r mod 2 ^ m) m"
    using antihydra_family_bits_cylinder_transport[of "r mod 2 ^ m" m "r div 2 ^ m"] r
    by metis
  show ?thesis using hb rb assms by simp
qed

lemma physical_source_block_equation:
  assumes same: "h mod 2 ^ m = r mod 2 ^ m"
  shows "int (2 ^ m) * int (antihydra_family_orbit h m) =
    int (3 ^ m) * int h + sk_J (skew_word (antihydra_family_bits r m))"
proof -
  have word: "antihydra_family_bits h m = antihydra_family_bits r m"
    by (rule physical_word_from_matching_source_residue[OF same])
  show ?thesis
    using antihydra_arithmetic_block_skew_application[of h m]
    by (simp add: antihydra_arithmetic_block_def skew_numerator_def word algebra_simps)
qed

lemma physical_ordered_blocks_compose:
  assumes blocks: "\<And>i. i < n \<Longrightarrow>
    antihydra_family_bits (antihydra_family_orbit h (i*m)) m = word"
  shows "antihydra_family_bits h (n*m) = concat (replicate n word)"
  using blocks
proof (induction n arbitrary: h)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have first: "antihydra_family_bits h m = word"
    using Suc.prems[of 0] by simp
  have tail_blocks: "antihydra_family_bits
      (antihydra_family_orbit (antihydra_family_orbit h m) (i*m)) m = word"
    if "i < n" for i
    using Suc.prems[of "Suc i"] that
    by (simp add: antihydra_family_orbit_add algebra_simps)
  have tail: "antihydra_family_bits (antihydra_family_orbit h m) (n*m) =
      concat (replicate n word)"
    by (rule Suc.IH[OF tail_blocks])
  show ?case using antihydra_family_bits_append[of h m "n*m"] first tail
    by (simp add: algebra_simps)
qed

lemma physical_ordered_blocks_with_tail:
  assumes blocks: "\<And>i. i < n \<Longrightarrow>
      antihydra_family_bits (antihydra_family_orbit h (i*m)) m = word"
    and tail: "antihydra_family_bits (antihydra_family_orbit h (n*m)) t = take t word"
  shows "antihydra_family_bits h (n*m+t) = concat (replicate n word) @ take t word"
  using antihydra_family_bits_append[of h "n*m" t]
    physical_ordered_blocks_compose[OF blocks] tail by simp

text \<open>A single authenticated physical block carries its exact defect to
its next source. The integer quotient is the source guard, not a count of
occurrences. This lemma alone does not certify repeated source clauses.\<close>

lemma mahler_guarded_block_defect_transport:
  fixes a q k x y z t :: int
  assumes q: "q \<noteq> 0"
    and endpoint: "q * y = a * x - k"
    and guard: "(a - q) * x - k = q * t * z"
  shows "y = x + t * z"
    and "(a - q) * y - k = a * t * z"
proof -
  have equal: "q * y = q * (x + t * z)"
    using endpoint guard by (simp add: algebra_simps; linarith)
  show receiving: "y = x + t * z" using equal q by simp
  show "(a - q) * y - k = a * t * z"
    using guard receiving by (simp add: algebra_simps; linarith)
qed

text \<open>The initial congruence binds the checked source word. Each full
block uses that same source clause; the finite defect supplies every
subsequent inlet, without searching a trajectory.\<close>

theorem mahler_finite_defect_certifies_block_inlets:
  fixes f :: "int \<Rightarrow> int" and q a k r x :: int
  assumes q: "q \<noteq> 0"
    and source: "x mod q = r"
    and nonnegative: "0 \<le> x"
    and closed: "\<And>h. 0 \<le> h \<Longrightarrow> 0 \<le> f h"
    and block: "\<And>h. 0 \<le> h \<Longrightarrow> h mod q = r \<Longrightarrow> q * f h = a * h - k"
    and defect: "q ^ n dvd (a - q) * x - k"
  shows "\<forall>i<n. ((f ^^ i) x) mod q = r"
  using source nonnegative defect
proof (induction n arbitrary: x)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain z where witness: "(a - q) * x - k = q ^ Suc n * z"
    using Suc.prems(3) unfolding dvd_def by blast
  have guard: "(a - q) * x - k = q * q ^ n * z"
    using witness by (simp add: power_Suc mult.assoc)
  have endpoint: "q * f x = a * x - k"
    by (rule block[OF Suc.prems(2) Suc.prems(1)])
  have transition: "f x = x + q ^ n * z"
    and new_defect: "(a - q) * f x - k = a * q ^ n * z"
    by (rule mahler_guarded_block_defect_transport[OF q endpoint guard])+
  show ?case
  proof (cases "n = 0")
    case True
    with Suc.prems(1) show ?thesis by simp
  next
    case False
    then obtain m where n_def: "n = Suc m" by (cases n) auto
    have multiple: "q dvd q ^ n * z"
      using n_def by (simp add: power_Suc)
    have zero: "(q ^ n * z) mod q = 0"
      using multiple by (simp add: dvd_eq_mod_eq_0)
    have reduced: "(x + q ^ n * z) mod q = (x + (q ^ n * z) mod q) mod q"
      by (rule mod_add_right_eq[symmetric])
    have next_source: "f x mod q = r"
      using transition reduced zero Suc.prems(1) by simp
    have next_nonnegative: "0 \<le> f x"
      by (rule closed[OF Suc.prems(2)])
    have next_defect: "q ^ n dvd (a - q) * f x - k"
      using new_defect by (auto simp: dvd_def algebra_simps)
    have tail: "\<forall>i<n. ((f ^^ i) (f x)) mod q = r"
      by (rule Suc.IH[OF next_source next_nonnegative next_defect])
    show ?thesis
    proof (intro allI impI)
      fix i
      assume bound: "i < Suc n"
      show "((f ^^ i) x) mod q = r"
      proof (cases i)
        case 0
        then show ?thesis using Suc.prems(1) by simp
      next
        case (Suc j)
        have "j < n" using bound Suc by simp
        then have target: "((f ^^ j) (f x)) mod q = r" using tail by blast
        show ?thesis using target Suc by (simp only: funpow_Suc_right o_apply)
      qed
    qed
  qed
qed

text \<open>Retain the residual precision after the last whole block. This is
needed for an authenticated clipped tail shorter than one motif.\<close>

theorem mahler_finite_defect_retains_tail_inlet:
  fixes f :: "int \<Rightarrow> int" and q a k r x t :: int
  assumes q: "q \<noteq> 0" and t: "t \<noteq> 0"
    and closed: "\<And>h. 0 \<le> h \<Longrightarrow> 0 \<le> f h"
    and block: "\<And>h. 0 \<le> h \<Longrightarrow> h mod q = r \<Longrightarrow> q * f h = a * h - k"
    and source: "x mod q = r" and nonnegative: "0 \<le> x"
    and defect: "q ^ n * t dvd (a - q) * x - k"
  shows "((f ^^ n) x) mod t = x mod t"
  using source nonnegative defect
proof (induction n arbitrary: x)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain z where witness: "(a - q) * x - k = (q ^ Suc n * t) * z"
    using Suc.prems(3) unfolding dvd_def by blast
  have guard: "(a - q) * x - k = q * (q ^ n * t) * z"
    using witness by (simp add: power_Suc algebra_simps)
  have endpoint: "q * f x = a * x - k"
    by (rule block[OF Suc.prems(2) Suc.prems(1)])
  have transition: "f x = x + (q ^ n * t) * z"
    and new_defect: "(a - q) * f x - k = a * (q ^ n * t) * z"
    by (rule mahler_guarded_block_defect_transport[OF q endpoint guard])+
  have congruent: "f x mod t = x mod t"
    using transition by (simp add: mod_add_eq algebra_simps)
  show ?case
  proof (cases "n = 0")
    case True
    with congruent show ?thesis by (simp add: funpow_Suc_right)
  next
    case False
    then obtain m where n_def: "n = Suc m" by (cases n) auto
    have multiple: "q dvd (q ^ n * t) * z"
      using n_def by (simp add: power_Suc)
    have zero: "((q ^ n * t) * z) mod q = 0"
      using multiple by (simp add: dvd_eq_mod_eq_0)
    have reduced: "(x + (q ^ n * t) * z) mod q = (x + ((q ^ n * t) * z) mod q) mod q"
      by (rule mod_add_right_eq[symmetric])
    have next_source: "f x mod q = r"
      using transition reduced zero Suc.prems(1) by simp
    have next_nonnegative: "0 \<le> f x"
      by (rule closed[OF Suc.prems(2)])
    have next_defect: "q ^ n * t dvd (a - q) * f x - k"
      using new_defect by (auto simp: dvd_def algebra_simps)
    have tail: "((f ^^ n) (f x)) mod t = f x mod t"
      by (rule Suc.IH[OF next_source next_nonnegative next_defect])
    show ?thesis using tail congruent by (simp only: funpow_Suc_right o_apply)
  qed
qed

text \<open>The concrete instantiation uses the physical inlet H, not its
centered H−1 chart; its signed correction is the exact issued source word.\<close>

theorem physical_defect_certifies_ordered_full_blocks:
  fixes h m n :: nat
  defines "word \<equiv> antihydra_family_bits h m"
    and "correction \<equiv> sk_J (skew_word (antihydra_family_bits h m))"
  assumes guard: "(int (2^m))^n dvd
      (int (3^m) - int (2^m)) * int h + correction"
  shows "antihydra_family_bits h (n*m) = concat (replicate n word)"
proof -
  let ?f = "\<lambda>x::int. int (antihydra_family_orbit (nat x) m)"
  have closed: "0 \<le> x \<Longrightarrow> 0 \<le> ?f x" for x by simp
  have block: "int (2^m) * ?f x = int (3^m) * x - (-correction)"
    if nonnegative: "0 \<le> x" and residue: "x mod int (2^m) = int h mod int (2^m)" for x
  proof -
    have cast_residue: "int (nat x mod 2^m) = int (h mod 2^m)"
      using residue nonnegative by (simp add: of_nat_mod)
    have natural_residue: "nat x mod 2^m = h mod 2^m"
      using cast_residue by simp
    have "int (2^m) * int (antihydra_family_orbit (nat x) m) =
        int (3^m) * int (nat x) + sk_J (skew_word (antihydra_family_bits h m))"
      by (rule physical_source_block_equation[OF natural_residue])
    then show ?thesis using nonnegative by (simp add: correction_def word_def)
  qed
  have inlets: "\<forall>i<n. ((?f ^^ i) (int h)) mod int (2^m) = int h mod int (2^m)"
    by (rule mahler_finite_defect_certifies_block_inlets[where q="int (2^m)" and
          a="int (3^m)" and k="-correction", OF _ _ _ closed block])
       (use guard in auto)
  have iterate: "(?f ^^ i) (int h) = int (antihydra_family_orbit h (i*m))" for i
  proof (induction i)
    case 0
    then show ?case by simp
  next
    case (Suc i)
    have "(?f ^^ Suc i) (int h) = ?f ((?f ^^ i) (int h))" by simp
    also have "\<dots> = int (antihydra_family_orbit (antihydra_family_orbit h (i*m)) m)"
      using Suc.IH by simp
    also have "\<dots> = int (antihydra_family_orbit h (Suc i*m))"
    proof -
      have time: "Suc i*m = i*m+m" by simp
      show ?thesis by (simp only: time antihydra_family_orbit_add)
    qed
    finally show ?case .
  qed
  have blocks: "antihydra_family_bits (antihydra_family_orbit h (i*m)) m = word"
    if "i<n" for i
  proof -
    have cast_residue: "int (antihydra_family_orbit h (i*m) mod 2^m) = int (h mod 2^m)"
      using inlets that iterate by (simp add: of_nat_mod)
    have residue: "antihydra_family_orbit h (i*m) mod 2^m = h mod 2^m"
      using cast_residue by simp
    show ?thesis using physical_word_from_matching_source_residue[OF residue]
      by (simp add: word_def)
  qed
  show ?thesis by (rule physical_ordered_blocks_compose[OF blocks])
qed

theorem physical_defect_retains_tail_word:
  fixes h m n t :: nat
  defines "correction \<equiv> sk_J (skew_word (antihydra_family_bits h m))"
  assumes guard: "(int (2^m))^n * int (2^t) dvd
      (int (3^m) - int (2^m)) * int h + correction"
  shows "antihydra_family_bits (antihydra_family_orbit h (n*m)) t =
    antihydra_family_bits h t"
proof -
  let ?f = "\<lambda>x::int. int (antihydra_family_orbit (nat x) m)"
  have closed: "0 \<le> x \<Longrightarrow> 0 \<le> ?f x" for x by simp
  have block: "int (2^m) * ?f x = int (3^m) * x - (-correction)"
    if nonnegative: "0 \<le> x" and residue: "x mod int (2^m) = int h mod int (2^m)" for x
  proof -
    have cast: "int (nat x mod 2^m) = int (h mod 2^m)"
      using residue nonnegative by (simp add: of_nat_mod)
    have natural: "nat x mod 2^m = h mod 2^m" using cast by simp
    show ?thesis using physical_source_block_equation[OF natural] nonnegative
      by (simp add: correction_def)
  qed
  have retained: "((?f ^^ n) (int h)) mod int (2^t) = int h mod int (2^t)"
    by (rule mahler_finite_defect_retains_tail_inlet[where q="int (2^m)" and
          a="int (3^m)" and k="-correction", OF _ _ closed block])
       (use guard in auto)
  have iterate: "(?f ^^ i) (int h) = int (antihydra_family_orbit h (i*m))" for i
  proof (induction i)
    case 0
    then show ?case by simp
  next
    case (Suc i)
    have "(?f ^^ Suc i) (int h) = ?f ((?f ^^ i) (int h))" by simp
    also have "\<dots> = int (antihydra_family_orbit (antihydra_family_orbit h (i*m)) m)"
      using Suc.IH by simp
    also have "\<dots> = int (antihydra_family_orbit h (Suc i*m))"
    proof -
      have time: "Suc i*m = i*m+m" by simp
      show ?thesis by (simp only: time antihydra_family_orbit_add)
    qed
    finally show ?case .
  qed
  have cast: "int (antihydra_family_orbit h (n*m) mod 2^t) = int (h mod 2^t)"
    using retained iterate by (simp add: of_nat_mod)
  have residue: "antihydra_family_orbit h (n*m) mod 2^t = h mod 2^t"
    using cast by simp
  show ?thesis by (rule physical_word_from_matching_source_residue[OF residue])
qed

lemma physical_word_prefix:
  assumes "t \<le> m"
  shows "take t (antihydra_family_bits h m) = antihydra_family_bits h t"
proof -
  have time: "m = t + (m-t)" using assms by simp
  have lifted: "antihydra_family_bits h m = antihydra_family_bits h (t + (m-t))"
    by (rule arg_cong[OF time])
  have split: "antihydra_family_bits h m = antihydra_family_bits h t @
      antihydra_family_bits (antihydra_family_orbit h t) (m-t)"
    by (rule trans[OF lifted antihydra_family_bits_append])
  show ?thesis using split by (simp add: antihydra_family_bits_length)
qed

theorem physical_defect_certifies_ordered_prefix:
  fixes h m n t :: nat
  defines "w \<equiv> antihydra_family_bits h m"
    and "D \<equiv> (int (3^m) - int (2^m)) * int h +
      sk_J (skew_word (antihydra_family_bits h m))"
  assumes guard: "int (2^m)^n * int (2^t) dvd D"
  shows "antihydra_family_bits h (n*m+t) =
    concat (replicate n w) @ antihydra_family_bits h t"
proof -
  have full: "int (2^m)^n dvd D"
    by (rule dvd_trans[OF _ guard]) simp
  have copies: "antihydra_family_bits h (n*m) = concat (replicate n w)"
    using physical_defect_certifies_ordered_full_blocks[where h=h and m=m and n=n] full
    unfolding D_def w_def by simp
  have tail: "antihydra_family_bits (antihydra_family_orbit h (n*m)) t =
    antihydra_family_bits h t"
    using physical_defect_retains_tail_word[where h=h and m=m and n=n and t=t] guard
    unfolding D_def w_def by simp
  show ?thesis by (simp only: antihydra_family_bits_append copies tail)
qed

text \<open>Ordered consumer refinement: the selected copy is the first
physical failure provided every preceding copy is safe and its local first
failure is k. The arithmetic selection of the copy is a separate obligation.\<close>

lemma mahler_repeated_word_first_negative:
  fixes weight :: "'a \<Rightarrow> int" and balance :: int and word :: "'a list"
  defines "delta \<equiv> fst (prefix_summary weight word)"
  assumes earlier: "\<And>j. j < copies \<Longrightarrow>
      first_negative weight (balance + int j * delta) word = None"
    and chosen: "first_negative weight (balance + int copies * delta) word = Some k"
  shows "first_negative weight balance (concat (replicate (Suc copies) word)) =
    Some (copies * length word + k)"
  using earlier chosen
proof (induction copies arbitrary: balance)
  case 0
  then show ?case by simp
next
  case (Suc copies)
  have first: "first_negative weight balance word = None"
    using Suc.prems(1)[of 0] by simp
  have earlier_tail: "first_negative weight ((balance + delta) + int j * delta) word = None"
    if "j < copies" for j
  proof -
    have "Suc j < Suc copies" using that by simp
    from Suc.prems(1)[OF this] show ?thesis by (simp add: algebra_simps)
  qed
  have chosen_tail:
    "first_negative weight ((balance + delta) + int copies * delta) word = Some k"
    using Suc.prems(2) by (simp add: algebra_simps)
  have tail: "first_negative weight (balance + delta)
      (concat (replicate (Suc copies) word)) = Some (copies * length word + k)"
    by (rule Suc.IH[OF earlier_tail chosen_tail])
  show ?case
    using first tail by (simp add: first_negative_append delta_def algebra_simps)
qed

lemma mahler_ordered_first_exclusion_from_minimum:
  fixes weight :: "'a \<Rightarrow> int" and balance :: int and word :: "'a list"
  defines "delta \<equiv> fst (prefix_summary weight word)"
    and "minimum \<equiv> snd (prefix_summary weight word)"
  assumes prior: "\<And>j. j < copies \<Longrightarrow> 0 \<le> balance + int j * delta + minimum"
    and chosen: "first_negative weight (balance + int copies * delta) word = Some k"
  shows "first_negative weight balance (concat (replicate (Suc copies) word)) =
    Some (copies * length word + k)"
proof -
  have minimum_nonpositive: "minimum \<le> 0"
    by (simp add: minimum_def)
  have earlier: "first_negative weight (balance + int j * delta) word = None"
    if "j < copies" for j
  proof -
    have nonnegative: "0 \<le> balance + int j * delta"
      using prior[OF that] minimum_nonpositive by linarith
    show ?thesis
      using first_negative_none_iff[OF nonnegative, of weight word] prior[OF that]
      by (simp add: prefix_summary_guard_iff minimum_def)
  qed
  have earlier': "first_negative weight (balance + int j * fst (prefix_summary weight word)) word = None"
    if "j < copies" for j
    using earlier[OF that] by (simp only: delta_def)
  have chosen': "first_negative weight (balance + int copies * fst (prefix_summary weight word)) word = Some k"
    using chosen by (simp only: delta_def)
  show ?thesis by (rule mahler_repeated_word_first_negative[OF earlier' chosen'])
qed

text \<open>Exact strict threshold for a negative block delta, expressed by
its Euclidean quotient and remainder. The case x < 0 selects copy zero.\<close>

lemma mahler_first_negative_copy_threshold:
  fixes x d z rem j :: int
  assumes positive: "0 < d" and quotient: "x = d * z + rem"
    and remainder: "0 \<le> rem" "rem < d"
    and prior: "j \<le> z"
  shows "0 \<le> x - j * d" and "x - (z + 1) * d < 0"
proof -
  have product: "0 \<le> d * (z - j)"
    using positive prior by (intro mult_nonneg_nonneg) auto
  have difference: "x - j * d = d * (z - j) + rem"
    unfolding quotient by (simp add: algebra_simps)
  have exclusion: "x - (z + 1) * d = rem - d"
    unfolding quotient by (simp add: algebra_simps)
  show "0 \<le> x - j * d" using product remainder difference by linarith
  show "x - (z + 1) * d < 0" using remainder exclusion by linarith
qed

ML \<open>
  val checked = @{thms physical_defect_certifies_ordered_prefix
    physical_word_prefix physical_ordered_blocks_with_tail
    physical_source_block_equation physical_ordered_blocks_compose
    physical_word_from_matching_source_residue mahler_checked_centered_root_residue
    mahler_guarded_block_defect_transport
    mahler_finite_defect_certifies_block_inlets mahler_finite_defect_retains_tail_inlet
    mahler_ordered_first_exclusion_from_minimum mahler_first_negative_copy_threshold};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Finite defect transport depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped finite defect transport proof" else ();
\<close>

end
