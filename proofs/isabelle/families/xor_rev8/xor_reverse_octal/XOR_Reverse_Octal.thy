theory XOR_Reverse_Octal
  imports Main
begin

unbundle bit_operations_syntax

text \<open>
Octal words are represented by three Boolean bitplanes indexed from the
least significant column. The Laurent index also allows the virtual source
used by the dyadic seam identity. Shift and reflected sheets are exact
functions, so these identities do not depend on a machine word width.
\<close>

type_synonym xor_oct_plane = "int \<Rightarrow> bool"
type_synonym xor_oct_triple = "xor_oct_plane * xor_oct_plane \<times> xor_oct_plane"

definition xor_oct_shift :: "xor_oct_plane \<Rightarrow> xor_oct_plane" where
  "xor_oct_shift a = (\<lambda>i. a (i - 1))"

definition xor_oct_sum :: "xor_oct_triple \<Rightarrow> xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_sum p q = (case p of (a,b,c) \<Rightarrow> case q of (d,e,f) \<Rightarrow>
      ((\<lambda>i. a i \<noteq> d i), (\<lambda>i. b i \<noteq> e i), (\<lambda>i. c i \<noteq> f i)))"

definition xor_oct_z :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_z p = (case p of (a,b,c) \<Rightarrow> (xor_oct_shift a, xor_oct_shift b, xor_oct_shift c))"

definition xor_oct_m :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_m p = (case p of (a,b,c) \<Rightarrow> (xor_oct_shift c, a, b))"

definition xor_oct_n :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_n p = (case p of (a,b,c) \<Rightarrow> (c, xor_oct_shift a, xor_oct_shift b))"

definition xor_oct_d :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_d p = xor_oct_m (xor_oct_n p)"

definition xor_oct_invariant :: "xor_oct_triple \<Rightarrow> bool" where
  "xor_oct_invariant p \<longleftrightarrow> (case p of (a,b,c) \<Rightarrow>
     (\<forall>i. (a i \<noteq> c i) = xor_oct_shift b i))"

definition xor_oct_step :: "xor_oct_triple * xor_oct_triple \<Rightarrow> xor_oct_triple \<times> xor_oct_triple" where
  "xor_oct_step s = (case s of (p,q) \<Rightarrow>
    (xor_oct_sum p (xor_oct_m q), xor_oct_sum (xor_oct_n p) (xor_oct_z q)))"

lemma xor_oct_rotor_cubic:
  "xor_oct_d (xor_oct_d (xor_oct_d p)) = xor_oct_z (xor_oct_z (xor_oct_z p))"
  by (cases p; auto simp: xor_oct_d_def xor_oct_m_def xor_oct_n_def xor_oct_z_def
       xor_oct_shift_def fun_eq_iff)

lemma xor_oct_sector_components:
  fixes a b c :: xor_oct_plane
  assumes relation: "\<And>i. (a i \<noteq> c i) = b (i - 1)"
  shows "xor_oct_sum (xor_oct_sum (xor_oct_d (xor_oct_d (a,b,c)))
      (xor_oct_z (xor_oct_d (a,b,c)))) (xor_oct_z (xor_oct_z (a,b,c))) =
      ((\<lambda>_. False), (\<lambda>_. False), (\<lambda>_. False))"
proof -
  have rep: "a = (\<lambda>i. b (i - 1) \<noteq> c i)"
    using relation by (intro ext) blast
  show ?thesis
    by (simp add: rep xor_oct_d_def xor_oct_m_def xor_oct_n_def
        xor_oct_z_def xor_oct_sum_def xor_oct_shift_def fun_eq_iff; blast)
qed

lemma xor_oct_boolean_ac:
  "((a::bool) \<noteq> b) \<noteq> c \<longleftrightarrow> a \<noteq> (b \<noteq> c)"
  "(a \<noteq> b) \<longleftrightarrow> (b \<noteq> a)"
  "(a \<noteq> (b \<noteq> c)) \<longleftrightarrow> (b \<noteq> (a \<noteq> c))"
  "(a \<noteq> (a \<noteq> c)) \<longleftrightarrow> c"
  by auto

lemma xor_oct_four_step_components:
  fixes a b c d e f :: xor_oct_plane
  assumes relation: "\<And>i. (a i \<noteq> c i) = b (i - 1)"
  defines "s1 \<equiv> xor_oct_step ((a,b,c),(d,e,f))"
  shows "fst (xor_oct_step (xor_oct_step (xor_oct_step s1))) =
    xor_oct_sum (xor_oct_sum (fst (xor_oct_step s1))
      (xor_oct_z (fst (xor_oct_step s1))))
      (xor_oct_sum (xor_oct_z (xor_oct_z (fst (xor_oct_step s1))))
        (xor_oct_sum (xor_oct_z (fst s1))
          (xor_oct_sum (xor_oct_z (xor_oct_z (fst s1)))
            (xor_oct_z (xor_oct_z (a,b,c))))))"
proof -
  have rep: "a = (\<lambda>i. b (i - 1) \<noteq> c i)"
    using relation by (intro ext) blast
  show ?thesis
    by (simp only: rep s1_def xor_oct_step_def xor_oct_d_def xor_oct_m_def
        xor_oct_n_def xor_oct_z_def xor_oct_sum_def xor_oct_shift_def
        case_prod_conv fst_conv prod.inject fun_eq_iff xor_oct_boolean_ac; simp)
qed

text \<open>
The cancellation lemma below connects an independently issued reflection
and disjoint source blocks to the claimed two-step translation. Its premises
are explicit so a finite-precision source observation cannot serve as an
unbounded reflection certificate.
\<close>

definition xor_oct_step3 :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_oct_step3 reflect x = x XOR (3 * reflect x)"

lemma xor_oct_three_disjoint_shift:
  fixes u :: nat
  assumes "(u AND (8 * u)) = 0"
  shows "u XOR (9 * u) = 8 * u"
proof -
  have "9 * u = u + 8 * u" by (simp add: algebra_simps)
  also have "... = u XOR (8 * u)" using assms by (rule disjunctive_add_eq_xor)
  finally have sum: "9 * u = u XOR (8 * u)" .
  have cancel: "u XOR (u XOR (8 * u)) = 8 * u"
    by (rule bit_eqI) (auto simp: bit_xor_iff)
  show ?thesis unfolding sum by (rule cancel)
qed

lemma xor_oct_three_translation:
  fixes reflect :: "nat \<Rightarrow> nat"
  assumes reflected_source: "reflect x = source"
    and reflected_next:
      "3 * reflect (x XOR (3 * source)) = (9 * motif) XOR (3 * source)"
    and source_shape: "x = motif"
    and no_overlap: "(motif XOR (9 * motif)) = shifted"
  shows "xor_oct_step3 reflect (xor_oct_step3 reflect x) = shifted"
proof -
  have cancel: "(motif XOR (3 * source)) XOR ((9 * motif) XOR (3 * source)) =
      motif XOR (9 * motif)"
    by (rule bit_eqI) (auto simp: bit_xor_iff)
  show ?thesis using assms cancel by (simp only: xor_oct_step3_def)
qed

lemma xor_oct_three_startup:
  assumes "reflect 1 = 1" "reflect 2 = 2" "reflect 4 = 4"
  shows "xor_oct_step3 reflect 1 = 2"
    and "xor_oct_step3 reflect 2 = 4"
    and "xor_oct_step3 reflect 4 = 8"
  using assms by (simp_all add: xor_oct_step3_def)

definition xor_oct_carry3 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_oct_carry3 d c = (3 * d + c) div 8"

lemma xor_oct_three_carry_cell:
  assumes "d < 8" "c < 3"
  shows "xor_oct_carry3 d c =
    (if d < 2 then 0
     else if d = 2 then (if c = 2 then 1 else 0)
     else if d < 5 then 1
     else if d = 5 then (if c = 0 then 1 else 2)
     else 2)"
proof -
  have digits: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7"
    using assms by presburger
  have carries: "c = 0 \<or> c = 1 \<or> c = 2"
    using assms by presburger
  show ?thesis using digits carries by (elim disjE; simp add: xor_oct_carry3_def)
qed

lemma xor_oct_three_carry_pair:
  assumes "c < 3"
  shows "xor_oct_carry3 2 (xor_oct_carry3 5 c) = (if c = 0 then 0 else 1)"
    and "xor_oct_carry3 5 (xor_oct_carry3 2 c) = (if c = 2 then 2 else 1)"
proof -
  have carries: "c = 0 \<or> c = 1 \<or> c = 2"
    using assms by presburger
  show "xor_oct_carry3 2 (xor_oct_carry3 5 c) = (if c = 0 then 0 else 1)"
    using carries by (elim disjE; simp add: xor_oct_carry3_def)
  show "xor_oct_carry3 5 (xor_oct_carry3 2 c) = (if c = 2 then 2 else 1)"
    using carries by (elim disjE; simp add: xor_oct_carry3_def)
qed


text \<open>
The following ordered block law uses units-first lists. Each source pair
contains a physical source digit and the aligned digit of its reversal.
The multiplication product is emitted before the XOR, so a high carry is
available to be appended before the next physical reflection.
\<close>

fun xor_oct_value :: "nat list \<Rightarrow> nat" where
  "xor_oct_value [] = 0"
| "xor_oct_value (d # ds) = d + 8 * xor_oct_value ds"

fun xor_oct_mul_block :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat list" where
  "xor_oct_mul_block m [] c = (c, [])"
| "xor_oct_mul_block m (d # ds) c =
     (case xor_oct_mul_block m ds ((m * d + c) div 8) of (out, rest) \<Rightarrow>
       (out, ((m * d + c) mod 8) # rest))"

definition xor_oct_block ::
  "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<times> nat list" where
  "xor_oct_block m pairs c =
    (case xor_oct_mul_block m (map snd pairs) c of (out, product) \<Rightarrow>
      (out, map (\<lambda>(x, d). x XOR d) (zip (map fst pairs) product)))"

lemma xor_oct_mul_length:
  "length (snd (xor_oct_mul_block m ds c)) = length ds"
proof (induction ds arbitrary: c)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  obtain out rest where result: "xor_oct_mul_block m ds ((m * d + c) div 8) = (out, rest)"
    by (cases "xor_oct_mul_block m ds ((m * d + c) div 8)") auto
  have "length rest = length ds" using Cons.IH[of "(m * d + c) div 8"] result by simp
  then show ?case by (simp add: result)
qed

lemma xor_oct_mul_append:
  "xor_oct_mul_block m (xs @ ys) c =
    (case xor_oct_mul_block m xs c of (mid, lo) \<Rightarrow>
      case xor_oct_mul_block m ys mid of (out, hi) \<Rightarrow> (out, lo @ hi))"
  by (induction xs arbitrary: c) (auto split: prod.splits)

lemma xor_oct_fixed_carry_run:
  assumes fixed: "(m * d + c) div 8 = c"
  shows "xor_oct_mul_block m (replicate n d) c =
    (c, replicate n ((m * d + c) mod 8))"
  using fixed by (induction n) simp_all

lemma xor_oct_fixed_carry_pair_run:
  assumes fixed: "(m * d + c) div 8 = c"
  shows "xor_oct_block m (replicate n (x,d)) c =
    (c, replicate n (x XOR ((m * d + c) mod 8)))"
  using xor_oct_fixed_carry_run[OF fixed, of n]
  by (simp add: xor_oct_block_def)

lemma xor_oct_block_append:
  "xor_oct_block m (xs @ ys) c =
    (case xor_oct_block m xs c of (mid, lo) \<Rightarrow>
      case xor_oct_block m ys mid of (out, hi) \<Rightarrow> (out, lo @ hi))"
proof -
  obtain mid lo where left: "xor_oct_mul_block m (map snd xs) c = (mid, lo)"
    by (cases "xor_oct_mul_block m (map snd xs) c") auto
  obtain out hi where right: "xor_oct_mul_block m (map snd ys) mid = (out, hi)"
    by (cases "xor_oct_mul_block m (map snd ys) mid") auto
  have length: "length (map fst xs) = length lo"
    using xor_oct_mul_length[of m "map snd xs" c] left by simp
  show ?thesis
    by (simp add: xor_oct_block_def xor_oct_mul_append left right zip_append[OF length])
qed


definition xor_oct_pair_block ::
  "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list" where
  "xor_oct_pair_block ds c9 c3 =
    (case xor_oct_mul_block 9 ds c9 of (out9, word9) \<Rightarrow>
     case xor_oct_mul_block 3 ds c3 of (out3, word3) \<Rightarrow>
      (out9, out3, map (\<lambda>(x, y). x XOR y) (zip word9 word3)))"

lemma xor_oct_pair_block_append:
  "xor_oct_pair_block (xs @ ys) c9 c3 =
    (case xor_oct_pair_block xs c9 c3 of (mid9, mid3, lo) \<Rightarrow>
     case xor_oct_pair_block ys mid9 mid3 of (out9, out3, hi) \<Rightarrow>
      (out9, out3, lo @ hi))"
proof -
  obtain m9 lo9 where a: "xor_oct_mul_block 9 xs c9 = (m9, lo9)"
    by (cases "xor_oct_mul_block 9 xs c9") auto
  obtain m3 lo3 where b: "xor_oct_mul_block 3 xs c3 = (m3, lo3)"
    by (cases "xor_oct_mul_block 3 xs c3") auto
  obtain o9 hi9 where c: "xor_oct_mul_block 9 ys m9 = (o9, hi9)"
    by (cases "xor_oct_mul_block 9 ys m9") auto
  obtain o3 hi3 where d: "xor_oct_mul_block 3 ys m3 = (o3, hi3)"
    by (cases "xor_oct_mul_block 3 ys m3") auto
  have length: "length lo9 = length lo3"
    using xor_oct_mul_length[of 9 xs c9] xor_oct_mul_length[of 3 xs c3] a b by simp
  show ?thesis
    by (simp add: xor_oct_pair_block_def xor_oct_mul_append a b c d zip_append[OF length])
qed

lemma xor_oct_product_cell_exact:
  fixes m d c :: nat
  shows "m * d + c = ((m * d + c) mod 8) + 8 * ((m * d + c) div 8)"
  by simp


lemma xor_oct_mul_exact:
  "m * xor_oct_value ds + c =
    xor_oct_value (snd (xor_oct_mul_block m ds c)) +
      8 ^ length ds * fst (xor_oct_mul_block m ds c)"
proof (induction ds arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  obtain out rest where result:
    "xor_oct_mul_block m ds ((m * d + c) div 8) = (out, rest)"
    by (cases "xor_oct_mul_block m ds ((m * d + c) div 8)") auto
  have ih: "m * xor_oct_value ds + (m * d + c) div 8 =
    xor_oct_value rest + 8 ^ length ds * out"
    using Cons.IH[of "(m * d + c) div 8"] result by simp
  have divide: "(m * d + c) mod 8 + 8 * ((m * d + c) div 8) = m * d + c"
    by simp
  have step: "m * (d + 8 * xor_oct_value ds) + c =
      (m * d + c) mod 8 + 8 * (m * xor_oct_value ds + (m * d + c) div 8)"
    using divide by (simp add: algebra_simps)
  show ?case using step ih
    by (simp only: xor_oct_value.simps xor_oct_mul_block.simps result case_prod_conv
        snd_conv fst_conv length_Cons power_Suc; simp add: algebra_simps)
qed

lemma xor_oct_product_carry_bound:
  fixes m d c :: nat
  assumes "m = 2 \<or> m = 3 \<or> m = 9" "d < 8" "c < m"
  shows "(m * d + c) div 8 < m"
  using assms by (auto simp: div_less_iff_less_mult; presburger)

lemma xor_oct_value_append:
  "xor_oct_value (xs @ ys) = xor_oct_value xs + 8 ^ length xs * xor_oct_value ys"
  by (induction xs) (simp_all add: algebra_simps)

lemma xor_oct_two_carry_digits:
  "xor_oct_value (ds @ [c mod 8, c div 8]) =
    xor_oct_value ds + 8 ^ length ds * c"
  by (simp add: xor_oct_value_append)

text \<open>
High zeroes are discarded only after output digits and the high carry digits
have been combined. The physical next source is reflected at the resulting
width, with no zero extension inside that width.
\<close>

definition xor_oct_trim :: "nat list \<Rightarrow> nat list" where
  "xor_oct_trim ds = rev (dropWhile ((=) 0) (rev ds))"

definition xor_oct_next_reflection :: "nat list \<Rightarrow> nat list" where
  "xor_oct_next_reflection ds = rev (xor_oct_trim ds)"

lemma xor_oct_next_reflection_exact:
  "xor_oct_next_reflection ds = dropWhile ((=) 0) (rev ds)"
  by (simp add: xor_oct_next_reflection_def xor_oct_trim_def)

lemma xor_oct_trim_append:
  "xor_oct_trim (xs @ ys) =
    (if \<forall>y \<in> set ys. y = 0
     then xor_oct_trim xs else xs @ xor_oct_trim ys)"
  by (auto simp: xor_oct_trim_def dropWhile_append)

lemma xor_oct_trim_append_zero:
  "xor_oct_trim (ds @ replicate n 0) = xor_oct_trim ds"
  by (simp add: xor_oct_trim_append)

lemma xor_oct_extent_append:
  "length (xor_oct_trim (xs @ ys)) =
    (if \<forall>y \<in> set ys. y = 0
     then length (xor_oct_trim xs) else length xs + length (xor_oct_trim ys))"
  using xor_oct_trim_append[of xs ys] by (cases "\<forall>y\<in>set ys. y = 0") auto

lemma xor_oct_physical_reflection_length:
  "length (zip ds (rev ds)) = length ds"
  by simp


lemma xor_oct_value_zeroes:
  assumes "\<forall>d\<in>set ds. d = 0"
  shows "xor_oct_value ds = 0"
  using assms by (induction ds) auto

lemma xor_oct_trim_value:
  "xor_oct_value (xor_oct_trim ds) = xor_oct_value ds"
proof -
  have prefix_zero:
    "xor_oct_value (rev (takeWhile ((=) 0) (rev ds))) = 0"
    by (rule xor_oct_value_zeroes) (auto dest: set_takeWhileD)
  have split:
    "ds = xor_oct_trim ds @ rev (takeWhile ((=) 0) (rev ds))"
    using takeWhile_dropWhile_id[of "((=) 0)" "rev ds"]
    by (metis rev_append rev_rev_ident xor_oct_trim_def)
  show ?thesis by (subst split) (simp add: xor_oct_value_append prefix_zero)
qed

lemma xor_oct_digit_bound:
  fixes x d :: nat
  assumes "x < 8" "d < 8"
  shows "x XOR d < 8"
proof -
  have x: "x = 0 \<or> x = 1 \<or> x = 2 \<or> x = 3 \<or> x = 4 \<or> x = 5 \<or> x = 6 \<or> x = 7"
    using assms by presburger
  have d: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7"
    using assms by presburger
  show ?thesis using x d by (elim disjE; simp)
qed

lemma xor_oct_next_reflection_width:
  "length (xor_oct_next_reflection ds) = length (xor_oct_trim ds)"
  by (simp add: xor_oct_next_reflection_def)

definition xor_oct_reverse_pairs :: "(nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "xor_oct_reverse_pairs pairs = map prod.swap (rev pairs)"

lemma xor_oct_reverse_pairs_physical:
  "xor_oct_reverse_pairs (zip ds (rev ds)) = zip ds (rev ds)"
proof -
  have reversed: "rev (zip ds (rev ds)) = zip (rev ds) ds"
    using zip_rev[of ds "rev ds"] by simp
  show ?thesis
    unfolding xor_oct_reverse_pairs_def reversed
    by (rule nth_equalityI) (simp_all add: nth_zip)
qed

lemma xor_oct_reflected_block_append:
  "xor_oct_block m (xor_oct_reverse_pairs (lo @ hi)) c =
    (case xor_oct_block m (xor_oct_reverse_pairs hi) c of (mid, back_hi) \<Rightarrow>
     case xor_oct_block m (xor_oct_reverse_pairs lo) mid of (out, back_lo) \<Rightarrow>
       (out, back_hi @ back_lo))"
  by (simp add: xor_oct_reverse_pairs_def xor_oct_block_append)

lemma xor_oct_reflected_width_transport:
  fixes width gain j :: int
  assumes width: "int (length (xor_oct_trim ds)) = width + gain"
    and index: "0 \<le> j" "j < width + gain"
  shows "xor_oct_next_reflection ds ! nat j =
     xor_oct_trim ds ! nat (width - 1 - (j - gain))"
proof -
  have nat_j: "int (nat j) = j" using index by simp
  have valid: "nat j < length (xor_oct_trim ds)"
    using index width nat_j by presburger
  then have "int (length (xor_oct_trim ds) - Suc (nat j)) = width - 1 - (j - gain)"
    using width nat_j by (simp add: of_nat_diff algebra_simps)
  then have reflected: "length (xor_oct_trim ds) - Suc (nat j) = nat (width - 1 - (j - gain))"
    by (metis nat_int)
  show ?thesis
    by (simp add: xor_oct_next_reflection_def rev_nth valid reflected)
qed

ML \<open>
  val checked = @{thms xor_oct_rotor_cubic xor_oct_sector_components xor_oct_four_step_components
    xor_oct_three_disjoint_shift
    xor_oct_three_translation
    xor_oct_three_startup xor_oct_three_carry_cell xor_oct_three_carry_pair
    xor_oct_mul_length xor_oct_mul_append xor_oct_fixed_carry_run xor_oct_fixed_carry_pair_run
    xor_oct_block_append xor_oct_pair_block_append xor_oct_product_cell_exact xor_oct_mul_exact
    xor_oct_product_carry_bound xor_oct_two_carry_digits xor_oct_next_reflection_exact
    xor_oct_trim_append_zero xor_oct_trim_append xor_oct_extent_append
    xor_oct_physical_reflection_length xor_oct_next_reflection_width xor_oct_trim_value
    xor_oct_digit_bound xor_oct_reverse_pairs_physical xor_oct_reflected_block_append
    xor_oct_reflected_width_transport};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Octal XOR arithmetic depends on an untrusted proof";
\<close>

end
