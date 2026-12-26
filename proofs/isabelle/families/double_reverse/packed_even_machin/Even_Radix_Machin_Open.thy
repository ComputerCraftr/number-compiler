theory Even_Radix_Machin_Open
  imports Even_Radix_Open_Pair.Even_Radix_Open_Pair
    Shared_Machin_Radix_Readout.Shared_Machin_Radix_Readout
begin

text \<open>A checked most-significant-first Machin word supplies the actual
four ordered digits of a bounded open two-pass pair.  The source word, its
quotient and both enclosing endpoints remain explicit.  This does not issue
an infinite exterior, prove the Python floor loop, or identify a normalized
finite integer with the open real-source window.\<close>

lemma even_open_triple_digit_bound:
  assumes m: "0 < m" and d: "0 < d"
    and b: "b < m*d" and c: "c < m*d"
  shows "even_open_triple m d a b c < m*d"
proof -
  have carry: "b div d < m" by (rule even_h_port_quotient_bound[OF d b])
  have intermediate: "m * (c mod d) + b div d < m*d"
    by (rule even_h_mixed_digit_bound[OF m d carry])
  have next_carry: "(m * (c mod d) + b div d) div d < m"
    by (rule even_h_port_quotient_bound[OF d intermediate])
  have bound: "m * ((m * (b mod d) + a div d) mod d) +
      (m * (c mod d) + b div d) div d < m*d"
    by (rule even_h_mixed_digit_bound[OF m d next_carry])
  show ?thesis using bound by (simp only: even_open_triple_def)
qed

definition even_open_source_band :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_open_source_band m d word = map (\<lambda>i.
    even_open_triple m d (word ! i) (word ! (i+1)) (word ! (i+2)))
    [0..<length word - 2]"

lemma even_open_source_band_length:
  "length (even_open_source_band m d word) = length word - 2"
  by (simp add: even_open_source_band_def)

lemma even_open_source_band_nth:
  assumes "i + 2 < length word"
  shows "even_open_source_band m d word ! i =
    hd (even_h_pair_digits m d (word ! i, word ! (i+1)) (word ! (i+2), 0))"
proof -
  have bound: "i < length word - 2" using assms by arith
  show ?thesis
    using bound by (simp add: even_open_source_band_def nth_map even_open_odd_tail)
qed

theorem machin_five_family_open_pair:
  fixes radix m digits extra offset n5 n239 scale divisor width i :: nat
    and lower upper quotient :: int and word :: "nat list"
  assumes scale_eq: "scale = radix^(digits+extra)"
    and divisor_eq: "divisor = radix^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and family: "(radix,m) \<in> {(10,2), (10,5), (6,2), (6,3), (14,2)}"
    and stop5: "scale < atan_divisor 5 n5"
    and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and width: "length word = width"
    and valid: "\<forall>x\<in>set word. x < radix"
    and checked: "lower div int divisor = quotient * int (radix^width) +
      int (horner_sum id radix (rev word))"
    and interior: "i + 2 < width"
  shows "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
    and "floor ((real radix)^digits * (real offset + pi)) div int (radix^width) = quotient"
    and "floor ((real radix)^digits * (real offset + pi)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    and "hd (even_h_pair_digits m (radix div m) (word ! i, word ! (i+1))
        (word ! (i+2), 0)) =
      even_open_triple m (radix div m) (word ! i) (word ! (i+1)) (word ! (i+2))"
    and "even_open_triple m (radix div m) (word ! i) (word ! (i+1)) (word ! (i+2)) < radix"
    and "i + 3 < width \<Longrightarrow> even_h_pair_digits m (radix div m) (word ! i, word ! (i+1))
        (word ! (i+2), word ! (i+3)) =
      [even_open_triple m (radix div m) (word ! i) (word ! (i+1)) (word ! (i+2)),
       even_open_triple m (radix div m) (word ! (i+1)) (word ! (i+2)) (word ! (i+3))]"
    and "i + 3 < width \<Longrightarrow> list_all (\<lambda>x. x < radix)
      (even_h_pair_digits m (radix div m) (word ! i, word ! (i+1))
        (word ! (i+2), word ! (i+3)))"
    and "length (even_open_source_band m (radix div m) word) = width - 2"
    and "list_all (\<lambda>x. x < radix) (even_open_source_band m (radix div m) word)"
    and "\<forall>j<width - 2. even_open_source_band m (radix div m) word ! j =
      hd (even_h_pair_digits m (radix div m) (word ! j, word ! (j+1)) (word ! (j+2), 0))"
proof -
  have domain: "1 < radix" "0 < m" "0 < radix div m" "radix = m * (radix div m)"
    using family by auto
  note source = machin_radix_checked_horner_readout[OF scale_eq divisor_eq lower_eq upper_eq
    domain(1) stop5 stop239 equal width valid checked]
  show "floor ((real radix)^digits * (real offset + pi)) = lower div int divisor"
    by (rule source(1))
  show "floor ((real radix)^digits * (real offset + pi)) div int (radix^width) = quotient"
    by (rule source(2))
  show "floor ((real radix)^digits * (real offset + pi)) mod int (radix^width) =
      int (horner_sum id radix (rev word))"
    by (rule source(3))
  have digit: "word ! k < radix" if "k < width" for k
    using valid nth_mem[of k word] width that by auto
  have inside1: "i + 1 < width" using interior by arith
  have bounds: "word ! (i+1) < m*(radix div m)" "word ! (i+2) < m*(radix div m)"
    using digit[OF inside1] digit[OF interior] domain(4) by metis+
  have first_bound: "even_open_triple m (radix div m) (word ! i) (word ! (i+1))
      (word ! (i+2)) < m*(radix div m)"
    by (rule even_open_triple_digit_bound[OF domain(2,3) bounds])
  have first: "even_open_triple m (radix div m) (word ! i) (word ! (i+1))
      (word ! (i+2)) < radix"
    using first_bound domain(4) by metis
  show "hd (even_h_pair_digits m (radix div m) (word ! i, word ! (i+1))
        (word ! (i+2), 0)) =
      even_open_triple m (radix div m) (word ! i) (word ! (i+1)) (word ! (i+2))"
    by (rule even_open_odd_tail)
  show "even_open_triple m (radix div m) (word ! i) (word ! (i+1)) (word ! (i+2)) < radix"
    by (rule first)
  show pair: "even_h_pair_digits m (radix div m) (word ! i, word ! (i+1))
        (word ! (i+2), word ! (i+3)) =
      [even_open_triple m (radix div m) (word ! i) (word ! (i+1)) (word ! (i+2)),
       even_open_triple m (radix div m) (word ! (i+1)) (word ! (i+2)) (word ! (i+3))]"
    if "i + 3 < width"
    by (rule even_open_two_adjacent)
  show "list_all (\<lambda>x. x < radix)
      (even_h_pair_digits m (radix div m) (word ! i, word ! (i+1))
        (word ! (i+2), word ! (i+3)))"
    if four: "i + 3 < width"
  proof -
    have last: "word ! (i+3) < m*(radix div m)"
      using digit[OF four] domain(4) by metis
    have second_bound: "even_open_triple m (radix div m) (word ! (i+1)) (word ! (i+2))
        (word ! (i+3)) < m*(radix div m)"
      by (rule even_open_triple_digit_bound[OF domain(2,3) bounds(2) last])
    have second: "even_open_triple m (radix div m) (word ! (i+1)) (word ! (i+2))
        (word ! (i+3)) < radix"
      using second_bound domain(4) by metis
    show ?thesis unfolding pair[OF four] using first second by simp
  qed
  show "length (even_open_source_band m (radix div m) word) = width - 2"
    using even_open_source_band_length[of m "radix div m" word] width by simp
  have all_bounds: "even_open_triple m (radix div m) (word ! j) (word ! (j+1))
      (word ! (j+2)) < radix" if j: "j < width - 2" for j
  proof -
    have one: "j+1 < width" and two: "j+2 < width" using j by arith+
    have b: "word ! (j+1) < m*(radix div m)"
      using digit[OF one] domain(4) by metis
    have c: "word ! (j+2) < m*(radix div m)"
      using digit[OF two] domain(4) by metis
    have "even_open_triple m (radix div m) (word ! j) (word ! (j+1))
        (word ! (j+2)) < m*(radix div m)"
      by (rule even_open_triple_digit_bound[OF domain(2,3) b c])
    then show ?thesis using domain(4) by metis
  qed
  show "list_all (\<lambda>x. x < radix) (even_open_source_band m (radix div m) word)"
    using all_bounds width by (auto simp: even_open_source_band_def list_all_iff)
  show "\<forall>j<width - 2. even_open_source_band m (radix div m) word ! j =
      hd (even_h_pair_digits m (radix div m) (word ! j, word ! (j+1)) (word ! (j+2), 0))"
  proof (intro allI impI)
    fix j assume j: "j < width - 2"
    have "j + 2 < length word" using j width by arith
    then show "even_open_source_band m (radix div m) word ! j =
      hd (even_h_pair_digits m (radix div m) (word ! j, word ! (j+1)) (word ! (j+2), 0))"
      by (rule even_open_source_band_nth)
  qed
qed

ML \<open>
  val checked = @{thms even_open_triple_digit_bound even_open_source_band_length
    even_open_source_band_nth machin_five_family_open_pair};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Machin open-pair source";
\<close>
end
