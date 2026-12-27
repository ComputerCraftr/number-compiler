theory XOR_Reverse_Octal_Enclosed_Source
  imports XOR_Reverse_Octal_Exact_Source_Sound.XOR_Reverse_Octal_Exact_Source_Sound
    Shared_Machin_Radix_Readout.Shared_Machin_Radix_Readout
    XOR_Imported_Word_Check.XOR_Imported_Word_Check
begin

text \<open>The enclosure must come from an independently established source.
The common issuer core checks the finite shape, product, carry and band.
An independently established enclosure additionally binds its encoded word
to the intended real source. This is not a refinement of the Python checker.\<close>

lemma octal_enclosure_floor:
  fixes x lo hi :: real
  assumes lower: "lo \<le> x" and upper: "x < hi"
    and cell_lower: "real r \<le> (8::real)^k * lo"
    and cell_upper: "(8::real)^k * hi \<le> real (Suc r)"
  shows "floor ((8::real)^k * x) = int r"
  using radix_enclosure_floor[where radix=8 and x=x and lo=lo and hi=hi and r=r and k=k]
    lower upper cell_lower cell_upper by simp

lemma octal_pi_offset_enclosure_floor:
  fixes lo hi :: real
  assumes "lo \<le> pi" "pi < hi"
    "real r \<le> (8::real)^k * (real offset + lo)"
    "(8::real)^k * (real offset + hi) \<le> real (Suc r)"
  shows "floor ((8::real)^k * (real offset + pi)) = int r"
  by (rule octal_enclosure_floor[where lo="real offset + lo" and hi="real offset + hi"])
    (use assms in auto)

corollary octal_pi_offset_issuer_sound:
  fixes lo hi x :: real
  assumes accepted: "octal_issuer_core m start count w"
    and nonneg: "0 \<le> real offset + pi"
    and lower: "lo \<le> pi" and upper: "pi < hi"
    and cell_lower: "real (octal_issuer_encoded w) \<le>
      (8::real)^(length (fraction_msd w)) * (real offset + lo)"
    and cell_upper: "(8::real)^(length (fraction_msd w)) * (real offset + hi) \<le>
      real (Suc (octal_issuer_encoded w))"
    and x_def: "x \<equiv> real offset + pi"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x))"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)))"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    and "length (returned_digits w) = count"
    and "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    and "\<And>n. n < count \<Longrightarrow> returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
proof -
  have nonneg_x: "0 \<le> x" using nonneg unfolding x_def .
  have floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    using octal_pi_offset_enclosure_floor[OF lower upper cell_lower cell_upper]
    unfolding x_def .
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF accepted nonneg_x floor])
  show "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    by (rule octal_issuer_integer_width_from_floor[OF accepted nonneg_x floor])
  show "length (returned_digits w) = count"
    by (rule octal_issuer_exact_source_sound(1)[OF accepted digits octal_integer_digit_bound])
  show "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w))))"
    using octal_issuer_exact_source_sound(2)[OF accepted digits octal_integer_digit_bound]
    unfolding first_def reflected_def by simp
  fix n assume n: "n < count"
  show "returned_digits w ! n = octal_band_digit m first reflected start
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^(length (lower_prefix_msd w)))) n"
    using octal_issuer_exact_source_sound(3)[OF accepted digits octal_integer_digit_bound n]
    unfolding first_def reflected_def by simp
qed

lemma octal_enclosure_positive_control:
  "floor ((8::real)^0 * (3/2)) = (1::int)"
  using octal_enclosure_floor[where lo=1 and hi=2 and r=1 and x="3/2" and k=0] by simp

lemma octal_enclosure_crossing_negative:
  "(1::real) \<le> 5/2 \<and> (5/2::real) < 3 \<and> floor (5/2::real) \<noteq> (1::int)"
  by simp

lemma octal_pi_offset_positive_control:
  "floor ((8::real)^0 * (real (120::nat) + pi)) = (123::int)"
proof -
  have sine: "sin (pi/6) \<le> pi/6" by (rule sin_x_le_x) simp
  have lower: "3 \<le> pi" using sine unfolding sin_30 by linarith
  note result = octal_pi_offset_enclosure_floor[OF lower pi_less_4,
    where k=0 and r=123 and offset=120]
  show ?thesis using result by simp
qed

lemma octal_pi_offset_negative_control:
  "floor (real (120::nat) + pi) \<noteq> (122::int)"
  using octal_pi_offset_positive_control by simp

lemma octal_encode_horner:
  "octal_encode xs = horner_sum id (8::nat) (rev xs)"
  unfolding octal_encode_def by (rule radix_horner_foldl)

lemma octal_issuer_encoded_fraction_split:
  "octal_issuer_encoded w = octal_encode (rev (whole_lsd w)) * 8^(length (fraction_msd w)) +
    horner_sum id 8 (rev (fraction_msd w))"
  unfolding octal_issuer_encoded_def octal_encode_horner
  by (simp add: horner_sum_append algebra_simps)

corollary machin_octal_checked_source:
  fixes offset extra n5 n239 scale divisor :: nat and lower upper :: int
  assumes scale_eq: "scale = 8^(length (fraction_msd w)+extra)" and divisor_eq: "divisor = 8^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and core: "octal_issuer_core m start count w"
    and stop5: "scale < atan_divisor 5 n5" and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and encoded: "lower div int divisor = int (octal_issuer_encoded w)"
  shows "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    and "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) div
      int (8^(length (fraction_msd w))) = int (octal_encode (rev (whole_lsd w)))"
    and "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) mod
      int (8^(length (fraction_msd w))) = int (horner_sum id 8 (rev (fraction_msd w)))"
proof -
  have radix: "1 < (8::nat)" by simp
  have word_valid: "\<forall>d\<in>set (fraction_msd w). d < 8"
    using core by (auto simp: octal_issuer_core_def list_all_iff Let_def)
  have split: "lower div int divisor =
      int (octal_encode (rev (whole_lsd w))) * int (8^(length (fraction_msd w))) +
      int (horner_sum id 8 (rev (fraction_msd w)))"
    using encoded octal_issuer_encoded_fraction_split[of w] by simp
  have width: "length (fraction_msd w) = length (fraction_msd w)" by (rule refl)
  note source = machin_radix_checked_horner_readout[
    OF scale_eq divisor_eq lower_eq upper_eq radix stop5 stop239 equal width word_valid split]
  have floor: "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) =
      int (octal_issuer_encoded w)"
    using source(1) encoded by simp
  have nonneg: "0 \<le> real offset + pi" using pi_gt_zero by simp
  have digits: "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule octal_issuer_source_digits_from_floor[OF core nonneg floor])
  show "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule digits)
  show "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    by (rule octal_issuer_integer_width_from_floor[OF core nonneg floor])
  show "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule octal_issuer_checked_band_transfer[OF core octal_issuer_checked_source_binding[OF core digits]])
  show "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) div
      int (8^(length (fraction_msd w))) = int (octal_encode (rev (whole_lsd w)))"
    using source(2) by simp
  show "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) mod
      int (8^(length (fraction_msd w))) = int (horner_sum id 8 (rev (fraction_msd w)))"
    using source(3) by simp
qed

ML \<open>
  val checked = @{thms octal_enclosure_floor octal_pi_offset_enclosure_floor
    octal_pi_offset_issuer_sound octal_enclosure_positive_control octal_enclosure_crossing_negative
    octal_pi_offset_positive_control octal_pi_offset_negative_control
    octal_encode_horner octal_issuer_encoded_fraction_split machin_octal_checked_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted enclosed-source issuer bridge";
\<close>

subsection \<open>Constructing a checked band from an encoded prefix\<close>

text \<open>The constructor checks the encoded input against the issuer core.
The executable implementation still requires a separate refinement proof.\<close>

fun octal_witness_product :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "octal_witness_product m carry [] = []"
| "octal_witness_product m carry (digit#rest) =
    octal_product_digit m digit carry #
      octal_witness_product m (octal_carry_step m digit carry) rest"

lemma octal_witness_product_checked:
  "octal_issuer_product_check m carry source (octal_witness_product m carry source)"
  by (induction source arbitrary: carry) simp_all

definition octal_witness_produce ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> octal_issuer_witness option" where
  "octal_witness_produce m encoded width fractional start count lower_count =
    (if width > 4096 \<or> fractional > 4096 \<or> count = 0 \<or> count > 128 \<or>
        lower_count = 0 \<or> lower_count > 512 \<or> (m \<noteq> 2 \<and> m \<noteq> 3)
     then None else
     (let whole = map (\<lambda>i. (encoded div 8^(fractional+i)) mod 8) [0..<width];
          fraction = rev (map (\<lambda>i. (encoded div 8^i) mod 8) [0..<fractional]);
          source = rev whole @ fraction;
          product = octal_witness_product m 0 (take (Suc width) source);
          provisional = \<lparr>whole_lsd = whole, fraction_msd = fraction,
            first_product_lsd = product, lower_prefix_msd = [], band_pairs = [],
            returned_digits = [], incoming_carry = 0\<rparr>;
          prefix_options = map (\<lambda>i. octal_issuer_reflected provisional (start-1-int i)) [0..<lower_count];
          pair_options = map (\<lambda>i. (octal_issuer_first provisional (start+int i),
            octal_issuer_reflected provisional (start+int i))) [0..<count]
      in if None \<in> set prefix_options \<or>
          (\<exists>a b. (a,b) \<in> set pair_options \<and> (a=None \<or> b=None))
         then None else
         (let prefix = map the prefix_options;
              pairs = map (\<lambda>(a,b). (the a,the b)) pair_options;
              carry = (m * octal_encode prefix) div (8^length prefix);
              proposal = provisional\<lparr>lower_prefix_msd := prefix, band_pairs := pairs,
                incoming_carry := carry, returned_digits := octal_emit_pairs m carry pairs\<rparr>
          in if octal_issuer_encoded proposal = encoded \<and> octal_issuer_core m start count proposal
             then Some proposal else None)))"

lemma octal_witness_produce_checked:
  assumes "octal_witness_produce m encoded width fractional start count lower_count = Some w"
  shows "octal_issuer_encoded w = encoded" "octal_issuer_core m start count w"
  using assms unfolding octal_witness_produce_def
  by (auto simp: Let_def split: if_splits)

lemma octal_witness_produce_source_fields:
  assumes "octal_witness_produce m encoded width fractional start count lower_count = Some w"
  shows "whole_lsd w = map (\<lambda>i. (encoded div 8^(fractional+i)) mod 8) [0..<width]"
    "fraction_msd w = rev (map (\<lambda>i. (encoded div 8^i) mod 8) [0..<fractional])"
proof -
  let ?out = "octal_witness_produce m encoded width fractional start count lower_count"
  let ?fields = "\<lambda>v. (whole_lsd v, fraction_msd v)"
  let ?whole = "map (\<lambda>i. (encoded div 8^(fractional+i)) mod 8) [0..<width]"
  let ?fraction = "rev (map (\<lambda>i. (encoded div 8^i) mod 8) [0..<fractional])"
  have projected: "map_option ?fields ?out =
      (if ?out = None then None else Some (?whole, ?fraction))"
    unfolding octal_witness_produce_def
    by (simp add: Let_def split: if_splits)
  have both: "whole_lsd w = ?whole \<and> fraction_msd w = ?fraction"
    using projected by (simp only: assms option.map option.distinct if_False option.inject prod.inject)
  show "whole_lsd w = ?whole" by (rule conjunct1[OF both])
  show "fraction_msd w = ?fraction" by (rule conjunct2[OF both])
qed

lemma octal_produced_incoming_bound:
  assumes produced: "octal_witness_produce m encoded width fractional start count lower_count = Some w"
  shows "incoming_carry w < m"
proof -
  have core: "octal_issuer_core m start count w"
    by (rule octal_witness_produce_checked(2)[OF produced])
  have mode: "m = 2 \<or> m = 3"
    and valid: "\<forall>d\<in>set (lower_prefix_msd w). d < 8"
    and incoming: "incoming_carry w =
      (m * octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w))"
    using core unfolding octal_issuer_core_def Let_def by (auto simp: list_all_iff)
  have prefix_bound: "octal_encode (lower_prefix_msd w) < 8^length (lower_prefix_msd w)"
    using radix_horner_digits_bound[where word="rev (lower_prefix_msd w)" and radix=8] valid
    by (simp add: octal_encode_def radix_horner_foldl)
  have positive: "0 < m" using mode by auto
  have product: "m * octal_encode (lower_prefix_msd w) < m * 8^length (lower_prefix_msd w)"
    by (rule mult_less_mono2[OF prefix_bound positive])
  show ?thesis unfolding incoming using product
    by (simp add: div_less_iff_less_mult mult.commute)
qed

text \<open>Each checked source pair determines the corresponding imported row
and next carry. The row relation assumes a checked producer result.
Native issuer execution and machine code require separate verification.\<close>

theorem octal_produced_ordered_imported_rows:
  assumes produced: "octal_witness_produce m encoded width fractional start count lower_count = Some w"
    and index: "i < count"
  defines "carry \<equiv> octal_carry_run m (\<lambda>j. snd (band_pairs w ! j)) (incoming_carry w) i"
  shows "length (returned_digits w) = count"
    "clang_xor_word_digits (fst (band_pairs w ! i)) (snd (band_pairs w ! i)) m carry 7 =
      returned_digits w ! i"
    "clang_xor_word_outlet (snd (band_pairs w ! i)) m carry 3 =
      octal_carry_run m (\<lambda>j. snd (band_pairs w ! j)) (incoming_carry w) (Suc i)"
proof -
  have core: "octal_issuer_core m start count w"
    by (rule octal_witness_produce_checked(2)[OF produced])
  have mode: "m = 2 \<or> m = 3"
    and pair_digits: "\<forall>pair\<in>set (band_pairs w). fst pair < 8 \<and> snd pair < 8"
    using core unfolding octal_issuer_core_def Let_def
    by (auto simp: list_all_iff split: prod.splits)
  have length_pairs: "length (band_pairs w) = count"
    by (rule octal_issuer_core_components(2)[OF core])
  have within: "i < length (band_pairs w)" using index length_pairs by simp
  have carry_bound: "octal_carry_run m (\<lambda>j. snd (band_pairs w ! j)) (incoming_carry w) j < m"
    if bound: "j \<le> count" for j
    using bound
  proof (induction j)
    case 0
    show ?case by (simp add: octal_produced_incoming_bound[OF produced])
  next
    case (Suc j)
    have pos: "j < length (band_pairs w)" using Suc.prems length_pairs by simp
    have digit: "snd (band_pairs w ! j) < 8"
      using pair_digits nth_mem[OF pos] by blast
    have previous: "octal_carry_run m (\<lambda>j. snd (band_pairs w ! j)) (incoming_carry w) j < m"
      by (rule Suc.IH) (use Suc.prems in simp)
    show ?case using mode previous digit octal_carry2_range octal_carry3_range by auto
  qed
  have a: "fst (band_pairs w ! i) < 8" and b: "snd (band_pairs w ! i) < 8"
    using pair_digits nth_mem[OF within] by blast+
  have inlet: "carry < m" unfolding carry_def by (rule carry_bound) (use index in simp)
  note row = clang_xor_one_row_single_column[OF a b mode inlet]
  have returned: "returned_digits w = octal_emit_pairs m (incoming_carry w) (band_pairs w)"
    by (rule octal_issuer_core_components(5)[OF core])
  have digit: "returned_digits w ! i = fst (band_pairs w ! i) XOR
      octal_product_digit m (snd (band_pairs w ! i)) carry"
    using octal_emit_pairs_nth[where n=i and xs="band_pairs w" and m=m and carry="incoming_carry w", OF within]
      returned unfolding carry_def by simp
  show "length (returned_digits w) = count"
    by (rule octal_issuer_core_components(3)[OF core])
  show "clang_xor_word_digits (fst (band_pairs w ! i)) (snd (band_pairs w ! i)) m carry 7 =
      returned_digits w ! i" using row(1) digit by simp
  show "clang_xor_word_outlet (snd (band_pairs w ! i)) m carry 3 =
      octal_carry_run m (\<lambda>j. snd (band_pairs w ! j)) (incoming_carry w) (Suc i)"
    using row(2) unfolding carry_def by simp
qed

text \<open>A successful proposal is still bound to the intended source by
the independent Machin enclosure. No concrete witness, literal digit list,
or implementation-refinement assumption is needed in this interface.\<close>

corollary machin_octal_produced_source:
  fixes offset extra n5 n239 scale divisor encoded :: nat and lower upper :: int
  assumes produced: "octal_witness_produce m encoded width fractional start count lower_count = Some w"
    and scale_eq: "scale = 8^(length (fraction_msd w)+extra)"
    and divisor_eq: "divisor = 8^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and stop5: "scale < atan_divisor 5 n5" and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and source: "lower div int divisor = int encoded"
  shows "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
proof -
  have encoded: "octal_issuer_encoded w = encoded"
    by (rule octal_witness_produce_checked(1)[OF produced])
  have core: "octal_issuer_core m start count w"
    by (rule octal_witness_produce_checked(2)[OF produced])
  have matched: "lower div int divisor = int (octal_issuer_encoded w)"
    using source encoded by simp
  note bound = machin_octal_checked_source[OF scale_eq divisor_eq lower_eq upper_eq core
    stop5 stop239 equal matched]
  show "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule bound(1))
  show "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    by (rule bound(2))
  show "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule bound(3))
qed

lemma octal_witness_produce_rejects_empty:
  "octal_witness_produce m encoded width fractional start 0 lower_count = None"
  by (simp add: octal_witness_produce_def)

lemma octal_witness_produce_rejects_factor:
  assumes "m \<noteq> 2" "m \<noteq> 3"
  shows "octal_witness_produce m encoded width fractional start count lower_count = None"
  using assms by (simp add: octal_witness_produce_def)

subsection \<open>Both multipliers at the same Machin cell\<close>

lemma octal_pi_120_cell:
  "34661276924282184 = int 120 * int 281474976710656 + machin_integer_lower 281474976710656 9 3"
  "34661276924282360 = int 120 * int 281474976710656 + machin_integer_upper 281474976710656 9 3"
  "281474976710656 < atan_divisor 5 9"
  "281474976710656 < atan_divisor 239 3"
  "(34661276924282184::int) div int 16777216 = 34661276924282360 div int 16777216"
proof -
  have one: "(\<Sum>j<(1::nat). f j) = f 0" for f :: "nat \<Rightarrow> int"
    by (simp add: sum.lessThan_Suc)
  have step: "(\<Sum>j<numeral n. f j) =
      (\<Sum>j<pred_numeral n. f j) + f (pred_numeral n)" for n and f :: "nat \<Rightarrow> int"
    by (subst numeral_eq_Suc, rule sum.lessThan_Suc)
  show "34661276924282184 = int 120 * int 281474976710656 + machin_integer_lower 281474976710656 9 3"
    "34661276924282360 = int 120 * int 281474976710656 + machin_integer_upper 281474976710656 9 3"
    by (simp_all add: machin_integer_lower_def machin_integer_upper_def atan_integer_lower_def
      atan_integer_upper_def atan_signed_lower_def atan_signed_upper_def step one atan_ceiling_def
      atan_divisor_def)
  show "281474976710656 < atan_divisor 5 9" "281474976710656 < atan_divisor 239 3"
    by (simp_all add: atan_divisor_def)
  show "(34661276924282184::int) div int 16777216 = 34661276924282360 div int 16777216" by simp
qed

lemma octal_pi_120_producer_fields:
  "\<exists>w. octal_witness_produce 2 2065973098 3 8 0 1 1 = Some w \<and>
    whole_lsd w = [3,7,1] \<and> fraction_msd w = [1,1,0,3,7,5,5,2] \<and>
    lower_prefix_msd w = [2] \<and> band_pairs w = [(1,6)] \<and> returned_digits w = [5]"
  "\<exists>w. octal_witness_produce 3 2065973098 3 8 0 1 1 = Some w \<and>
    lower_prefix_msd w = [4] \<and> band_pairs w = [(0,2)] \<and> returned_digits w = [7]"
  by (simp_all add: octal_witness_produce_def octal_issuer_core_def octal_issuer_encoded_def
      octal_encode_def octal_issuer_reflected_def octal_issuer_first_def
      octal_product_digit_def octal_carry_step_def octal_issuer_upt_one octal_issuer_upt_three
      upt_conv_Cons list_all_iff Let_def)

definition octal_pi_120_witness2 :: octal_issuer_witness where
  "octal_pi_120_witness2 = (SOME w. octal_witness_produce 2 2065973098 3 8 0 1 1 = Some w)"

definition octal_pi_120_witness3 :: octal_issuer_witness where
  "octal_pi_120_witness3 = (SOME w. octal_witness_produce 3 2065973098 3 8 0 1 1 = Some w)"

lemma octal_pi_120_produced:
  "octal_witness_produce 2 2065973098 3 8 0 1 1 = Some octal_pi_120_witness2"
  "octal_witness_produce 3 2065973098 3 8 0 1 1 = Some octal_pi_120_witness3"
  unfolding octal_pi_120_witness2_def octal_pi_120_witness3_def
  by (rule someI_ex; use octal_pi_120_producer_fields in blast)+

lemma octal_pi_120_fields:
  "whole_lsd octal_pi_120_witness2 = [3,7,1]"
  "fraction_msd octal_pi_120_witness2 = [1,1,0,3,7,5,5,2]"
  "lower_prefix_msd octal_pi_120_witness2 = [2]"
  "band_pairs octal_pi_120_witness2 = [(1,6)]"
  "returned_digits octal_pi_120_witness2 = [5]"
  "whole_lsd octal_pi_120_witness3 = [3,7,1]"
  "fraction_msd octal_pi_120_witness3 = [1,1,0,3,7,5,5,2]"
  "lower_prefix_msd octal_pi_120_witness3 = [4]"
  "band_pairs octal_pi_120_witness3 = [(0,2)]"
  "returned_digits octal_pi_120_witness3 = [7]"
  using octal_pi_120_producer_fields octal_pi_120_produced
    octal_witness_produce_source_fields[OF octal_pi_120_produced(1)]
    octal_witness_produce_source_fields[OF octal_pi_120_produced(2)]
  by auto

lemma octal_pi_120_issued_band:
  "octal_checked_issued_band 2
      (octal_first_xor_sheet 2 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 2 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [2] [(1,6)] [5] = Some [5]"
  "octal_checked_issued_band 3
      (octal_first_xor_sheet 3 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 3 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [4] [(0,2)] [7] = Some [7]"
proof -
  have three: "Suc (Suc (Suc 0)) = (3::nat)" by presburger
  have scale2: "281474976710656 = (8::nat)^(length (fraction_msd octal_pi_120_witness2)+8)"
    by (simp add: octal_pi_120_fields)
  have scale3: "281474976710656 = (8::nat)^(length (fraction_msd octal_pi_120_witness3)+8)"
    by (simp add: octal_pi_120_fields)
  have divisor: "16777216 = (8::nat)^8" by simp
  have source: "(34661276924282184::int) div int 16777216 = int (2065973098::nat)" by simp
  note issued2 = machin_octal_produced_source(3)
    [OF octal_pi_120_produced(1) scale2 divisor octal_pi_120_cell(1,2,3,4,5) source]
  note issued3 = machin_octal_produced_source(3)
    [OF octal_pi_120_produced(2) scale3 divisor octal_pi_120_cell(1,2,3,4,5) source]
  show "octal_checked_issued_band 2
      (octal_first_xor_sheet 2 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 2 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [2] [(1,6)] [5] = Some [5]"
    using issued2 by (simp add: octal_pi_120_fields three)
  show "octal_checked_issued_band 3
      (octal_first_xor_sheet 3 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 3 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [4] [(0,2)] [7] = Some [7]"
    using issued3 by (simp add: octal_pi_120_fields three)
qed

lemma octal_pi_120_produced_outputs:
  "map_option returned_digits (octal_witness_produce 2 2065973098 3 8 0 1 1) = Some [5]"
  "map_option returned_digits (octal_witness_produce 3 2065973098 3 8 0 1 1) = Some [7]"
  using octal_pi_120_produced
  by (simp_all add: octal_pi_120_fields)

lemma octal_pi_120_produced_wrong_output:
  "map_option returned_digits (octal_witness_produce 2 2065973098 3 8 0 1 1) \<noteq> Some [6]"
  "map_option returned_digits (octal_witness_produce 3 2065973098 3 8 0 1 1) \<noteq> Some [6]"
proof -
  show "map_option returned_digits (octal_witness_produce 2 2065973098 3 8 0 1 1) \<noteq> Some [6]"
    by (subst octal_pi_120_produced_outputs(1)) simp
  show "map_option returned_digits (octal_witness_produce 3 2065973098 3 8 0 1 1) \<noteq> Some [6]"
    by (subst octal_pi_120_produced_outputs(2)) simp
qed

lemma octal_pi_120_eight_place_floor:
  "floor ((8::real)^8 * (120 + pi)) = (2065973098::int)"
  using machin_radix_equal_quotient_floor[where radix=8 and digits=8 and extra=8
    and divisor=16777216, OF _ _ octal_pi_120_cell(1,2) _ octal_pi_120_cell(3-5)]
  by simp

lemma octal_pi_120_reversed_marker:
  "floor ((8::real)^8 * (120 + pi)) \<noteq>
    int (octal_issuer_encoded (octal_pi_120_witness2\<lparr>whole_lsd := [1,7,3]\<rparr>))"
  using octal_pi_120_eight_place_floor
  by (simp add: octal_pi_120_fields octal_issuer_encoded_def octal_encode_def)

lemma octal_pi_120_wrong_prefix:
  "floor ((8::real)^8 * (120 + pi)) \<noteq> (2065973099::int)"
  using octal_pi_120_eight_place_floor by simp

ML \<open>
  val checked = @{thms octal_witness_product_checked octal_witness_produce_def octal_witness_produce_checked octal_witness_produce_source_fields octal_produced_incoming_bound
    octal_produced_ordered_imported_rows machin_octal_produced_source
    octal_witness_produce_rejects_empty octal_witness_produce_rejects_factor octal_pi_120_cell octal_pi_120_eight_place_floor
    octal_pi_120_witness2_def octal_pi_120_witness3_def
    octal_pi_120_producer_fields octal_pi_120_fields octal_pi_120_produced
    octal_pi_120_issued_band octal_pi_120_produced_outputs octal_pi_120_produced_wrong_output
    octal_pi_120_reversed_marker octal_pi_120_wrong_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted pi witness bridge";
\<close>

end
