theory XOR_Reverse_Octal_Observed_Sync
  imports XOR_Reverse_Octal_Issuer_Check.XOR_Reverse_Octal_Issuer_Check
begin

unbundle bit_operations_syntax

text \<open>The finite equality is checked on the issued prefix, including its
actual offset above the marker. This is a HOL witness check, not a theorem
about the Python checker or its resource accounting.\<close>

definition octal_issuer_shifted_sync ::
  "nat \<Rightarrow> octal_issuer_witness \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "octal_issuer_shifted_sync m w offset n \<longleftrightarrow>
    offset + n \<le> length (fraction_msd w) \<and>
    octal_carry_run m (\<lambda>j. fraction_msd w ! (offset+j))
      (octal_carry_run m (\<lambda>j. (rev (whole_lsd w) @ fraction_msd w) ! j)
        0 (length (whole_lsd w)+offset)) n =
    octal_carry_run m (\<lambda>j. fraction_msd w ! (offset+j)) (incoming_carry w) n"

text \<open>A checked high pair contains the first product residue and the
common source digit. The checked output is that residue XOR the second one.
The finite bounds below are the admitted octal multiplier and carry bounds;
no claim about unchecked native output or source issuance is made.\<close>

lemma octal_checked_high_residue:
  assumes mode: "m = 2 \<or> m = 3" and digit: "d < 8"
    and carries: "a < m" "b < m"
  shows "(octal_product_digit m d a XOR octal_product_digit m d b = 0) \<longleftrightarrow> a = b"
    and "(octal_product_digit m d a + 8 - (m*d mod 8)) mod 8 = a"
proof -
  have bounds: "a < 8" "b < 8" using mode carries by presburger+
  have cancel: "(x XOR y = 0) \<longleftrightarrow> x = y" for x y :: nat
  proof
    assume eq: "x XOR y = 0"
    show "x = y"
    proof (rule bit_eqI)
      fix n
      have "\<not> bit (x XOR y) n" by (simp add: eq)
      then show "bit x n = bit y n" by (simp add: bit_xor_iff)
    qed
  qed simp
  let ?r = "m*d mod 8"
  have small: "?r < 8" by simp
  have shift: "?r+c+(8-?r) = c+8" for c using small by arith
  have recover: "(octal_product_digit m d c + 8 - ?r) mod 8 = c" if le: "c < 8" for c
  proof -
    have "(octal_product_digit m d c + 8 - ?r) mod 8 =
          ((?r+c) mod 8 + (8-?r)) mod 8"
      unfolding octal_product_digit_def using small
      by (simp only: mod_add_left_eq add_diff_assoc[OF less_imp_le[OF small]])
    also have "... = (?r+c+(8-?r)) mod 8" by (rule mod_add_left_eq)
    also have "... = (c+8) mod 8" by (simp only: shift)
    also have "... = c" using le by simp
    finally show ?thesis .
  qed
  show "(octal_product_digit m d a XOR octal_product_digit m d b = 0) \<longleftrightarrow> a = b"
    unfolding cancel using recover[OF bounds(1)] recover[OF bounds(2)] by metis
  show "(octal_product_digit m d a + 8 - ?r) mod 8 = a" by (rule recover[OF bounds(1)])
qed

lemma octal_checked_high_outlets:
  assumes mode: "m = 2 \<or> m = 3" and digit: "d < 8"
    and carries: "a < m" "b < m"
  defines "left \<equiv> octal_product_digit m d a"
    and "out \<equiv> octal_product_digit m d a XOR octal_product_digit m d b"
    and "recover \<equiv> (\<lambda>r. (r + 8 - (m*d mod 8)) mod 8)"
  shows "(out = 0) \<longleftrightarrow> a = b"
    and "octal_carry_step m d a = (m*d + recover left) div 8"
    and "octal_carry_step m d b = (m*d + recover (left XOR out)) div 8"
proof -
  show "(out = 0) \<longleftrightarrow> a = b"
    unfolding out_def by (rule octal_checked_high_residue(1)[OF mode digit carries])
  have first: "recover left = a"
    unfolding recover_def left_def by (rule octal_checked_high_residue(2)[OF mode digit carries])
  have second_residue: "left XOR out = octal_product_digit m d b"
    unfolding out_def left_def by (rule bit_eqI) (auto simp: bit_xor_iff)
  have second: "recover (left XOR out) = b"
    unfolding recover_def second_residue
    by (rule octal_checked_high_residue(2)[OF mode digit carries(2) carries(1)])
  show "octal_carry_step m d a = (m*d + recover left) div 8"
    by (simp add: first octal_carry_step_def)
  show "octal_carry_step m d b = (m*d + recover (left XOR out)) div 8"
    by (simp add: second octal_carry_step_def)
qed

lemma octal_issuer_shifted_whole_carry:
  assumes digits: "octal_issuer_source_digits w x integer"
    and bound: "offset \<le> length (fraction_msd w)"
  shows "octal_carry_run m (\<lambda>j. (rev (whole_lsd w) @ fraction_msd w) ! j)
      0 (length (whole_lsd w)+offset) =
    octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer) (int j))
      0 (length (whole_lsd w)+offset)"
proof (rule octal_carry_run_prefix_cong)
  fix j assume "j < length (whole_lsd w)+offset"
  then have "j < length (rev (whole_lsd w) @ fraction_msd w)" using bound by simp
  then show "(rev (whole_lsd w) @ fraction_msd w) ! j =
      octal_fixed_reflect (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer) (int j)"
    by (rule octal_issuer_input_source[OF digits])
qed

lemma octal_issuer_shifted_sync_runs:
  assumes digits: "octal_issuer_source_digits w x integer"
    and checked: "octal_issuer_shifted_sync m w offset n"
  shows "octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
      (octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer) (int j))
        0 (length (whole_lsd w)+offset)) n =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) (incoming_carry w) n"
proof -
  have bound: "offset+n \<le> length (fraction_msd w)"
    using checked unfolding octal_issuer_shifted_sync_def by blast
  have prefix: "\<And>j. j<n \<Longrightarrow> fraction_msd w ! (offset+j) = octal_source_digit x (offset+j)"
    using digits bound unfolding octal_issuer_source_digits_def by auto
  have first: "octal_carry_run m (\<lambda>j. fraction_msd w ! (offset+j))
      (octal_carry_run m (\<lambda>j. (rev (whole_lsd w) @ fraction_msd w) ! j)
        0 (length (whole_lsd w)+offset)) n =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
      (octal_carry_run m (\<lambda>j. (rev (whole_lsd w) @ fraction_msd w) ! j)
        0 (length (whole_lsd w)+offset)) n"
    by (rule octal_carry_run_prefix_cong[OF prefix])
  have second: "octal_carry_run m (\<lambda>j. fraction_msd w ! (offset+j)) (incoming_carry w) n =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) (incoming_carry w) n"
    by (rule octal_carry_run_prefix_cong[OF prefix])
  have whole: "octal_carry_run m (\<lambda>j. (rev (whole_lsd w) @ fraction_msd w) ! j)
      0 (length (whole_lsd w)+offset) =
    octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer) (int j))
      0 (length (whole_lsd w)+offset)"
    by (rule octal_issuer_shifted_whole_carry[OF digits]) (use bound in linarith)
  show ?thesis using checked first second whole unfolding octal_issuer_shifted_sync_def by simp
qed

lemma octal_issuer_incoming_prefix:
  assumes accepted: "octal_issuer_core m start count w"
    and digits: "octal_issuer_source_digits w x integer"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer)"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer))"
  shows "incoming_carry w = (m * octal_lower_prefix (octal_lower_at start reflected)
      (length (lower_prefix_msd w))) div (8^length (lower_prefix_msd w))"
proof -
  have binding: "octal_issuer_source_binding w first reflected start"
    using octal_issuer_checked_source_binding[OF accepted digits]
    unfolding reflected_def first_def by simp
  have issued: "octal_checked_issued_band m first reflected start count
      (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule octal_issuer_checked_band_transfer[OF accepted binding])
  have prefix: "lower_prefix_msd w = map (octal_lower_at start reflected) [0..<length (lower_prefix_msd w)]"
    by (rule octal_checked_issued_band_sound(1)[OF issued])
  have encoded: "octal_encode (lower_prefix_msd w) =
      octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))"
    unfolding octal_encode_def by (subst prefix, rule octal_fold_lower_prefix)
  have incoming: "incoming_carry w = (m * octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w))"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  show ?thesis by (simp only: incoming encoded)
qed

lemma octal_issuer_incoming_exact:
  assumes accepted: "octal_issuer_core m start count w"
    and digits: "octal_issuer_source_digits w x integer"
    and integer_bound: "\<And>j. integer j < 8"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer)"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w))
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer))"
  shows "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected)) (incoming_carry w)"
  using octal_issuer_exact_source_sound(2)[OF accepted digits integer_bound]
    octal_issuer_incoming_prefix[OF accepted digits]
  unfolding reflected_def first_def by simp

lemma octal_issuer_shifted_sync_future:
  assumes digits: "octal_issuer_source_digits w x integer"
    and checked: "octal_issuer_shifted_sync m w offset n" and later: "n \<le> k"
  shows "octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
      (octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) integer) (int j))
        0 (length (whole_lsd w)+offset)) k =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) (incoming_carry w) k"
  by (rule octal_carry_equal_forever[OF octal_issuer_shifted_sync_runs[OF digits checked] later])

theorem octal_issuer_shifted_sync_from_floor:
  fixes x :: real
  assumes accepted: "octal_issuer_core m start count w"
    and nonneg: "0 \<le> x"
    and floor: "floor ((8::real)^(length (fraction_msd w)) * x) = int (octal_issuer_encoded w)"
    and start: "start = int (length (whole_lsd w) + offset)"
    and checked: "octal_issuer_shifted_sync m w offset n"
    and later: "n \<le> k"
  shows "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    and "octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
      (octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)) (int j))
        0 (length (whole_lsd w)+offset)) k =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) (incoming_carry w) k"
proof -
  have digits: "octal_issuer_source_digits w x (octal_integer_digit x)"
    by (rule octal_issuer_source_digits_from_floor[OF accepted nonneg floor])
  show "octal_canonical_width (nat (floor x)) (length (whole_lsd w))"
    by (rule octal_issuer_integer_width_from_floor[OF accepted nonneg floor])
  show "octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
      (octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
        (octal_source_sheet x (length (whole_lsd w)) (octal_integer_digit x)) (int j))
        0 (length (whole_lsd w)+offset)) k =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) (incoming_carry w) k"
    by (rule octal_issuer_shifted_sync_future[OF digits checked later])
qed

text \<open>The shifted high band reads one common source digit on both
sides. This identity is mathematical source binding; it does not claim that
an executable producer has been refined to the HOL issuer.\<close>

lemma octal_shifted_band_product:
  "octal_band_digit m
      (octal_first_xor_sheet m width (octal_source_sheet x width integer))
      (octal_fixed_reflect width (octal_first_xor_sheet m width
        (octal_source_sheet x width integer)))
      (int (width+offset)) incoming k =
    (octal_product_digit m (octal_source_digit x (offset+k))
       (octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
         (octal_carry_run m (\<lambda>j. octal_fixed_reflect width
           (octal_source_sheet x width integer) (int j)) 0 (width+offset)) k)
     XOR octal_product_digit m (octal_source_digit x (offset+k))
       (octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) incoming k))"
proof -
  let ?source = "octal_source_sheet x width integer"
  let ?first = "octal_first_xor_sheet m width ?source"
  let ?reflected = "octal_fixed_reflect width ?first"
  let ?start = "int (width+offset)"
  let ?original = "\<lambda>j. octal_fixed_reflect width ?source (int j)"
  let ?common = "\<lambda>j. octal_source_digit x (offset+j)"
  have coord: "\<And>j::nat. ?start + int j = int width + int (offset+j)" by (simp add: add.assoc)
  have second: "\<And>j::nat. ?reflected (?start + int j) = ?common j"
    by (simp only: coord octal_second_input_common_high)
  have shifted: "(\<lambda>j. ?original (width+j)) = octal_source_digit x"
    by (rule ext) (simp add: octal_fixed_reflect_source_high)
  have before: "octal_carry_run m ?original 0 (width+offset) =
      octal_carry_run m (octal_source_digit x) (octal_carry_run m ?original 0 width) offset"
    by (subst octal_carry_run_shift, simp only: shifted)
  have empty: "?source (int width + int (offset+k)) = 0" by (simp add: octal_source_sheet_def)
  have zero: "\<And>a::nat. 0 XOR a = a" by simp
  have first_digit: "?first (?start + int k) = octal_product_digit m (?common k)
      (octal_carry_run m ?common (octal_carry_run m ?original 0 (width+offset)) k)"
    unfolding octal_first_xor_sheet_def
    by (simp only: empty zero coord octal_first_product_source_high before
        octal_carry_run_shift[where w=offset and n=k])
  show ?thesis unfolding octal_band_digit_def by (simp only: first_digit second)
qed

theorem octal_issuer_shifted_checked_zero_iff:
  assumes accepted: "octal_issuer_core m (int (length (whole_lsd w)+offset)) count w"
    and digits: "octal_issuer_source_digits w x integer"
    and integer_bound: "\<And>j. integer j < 8"
    and within: "k < count"
  shows "(returned_digits w ! k = 0) \<longleftrightarrow>
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j))
       (octal_carry_run m (\<lambda>j. octal_fixed_reflect (length (whole_lsd w))
         (octal_source_sheet x (length (whole_lsd w)) integer) (int j))
         0 (length (whole_lsd w)+offset)) k =
    octal_carry_run m (\<lambda>j. octal_source_digit x (offset+j)) (incoming_carry w) k"
proof -
  let ?width = "length (whole_lsd w)"
  let ?source = "octal_source_sheet x ?width integer"
  let ?first = "octal_first_xor_sheet m ?width ?source"
  let ?reflected = "octal_fixed_reflect ?width ?first"
  let ?start = "int (?width+offset)"
  note incoming = octal_issuer_incoming_prefix[OF accepted digits]
  have returned: "returned_digits w ! k = octal_band_digit m ?first ?reflected ?start (incoming_carry w) k"
    by (subst incoming, rule octal_issuer_exact_source_sound(3)[OF accepted digits integer_bound within])
  have mode: "m = 2 \<or> m = 3" using accepted unfolding octal_issuer_core_def Let_def by auto
  let ?common = "\<lambda>j. octal_source_digit x (offset+j)"
  let ?original = "\<lambda>j. octal_fixed_reflect ?width ?source (int j)"
  have run: "octal_carry_run m ?common c k < m" if inlet: "c < m" for c
    using inlet
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have d: "?common k < 8" by (rule octal_source_digit_bound)
    show ?case using mode Suc.IH[OF inlet] octal_carry2_range[OF d] octal_carry3_range[OF d] by auto
  qed
  have origin: "octal_carry_run m ?original 0 (?width+offset) < m"
    using mode octal_first_carry2_bound[where w="?width" and x=x and k="?width+offset", OF integer_bound]
      octal_first_carry3_bound[where w="?width" and x=x and k="?width+offset", OF integer_bound] by auto
  have inlet: "incoming_carry w < m"
    using mode octal_issuer_incoming_exact[OF accepted digits integer_bound]
      octal_exact_lower_carry_bound2 octal_exact_lower_carry_bound3 by metis
  note first_bound = run[OF origin]
  note second_bound = run[OF inlet]
  show ?thesis using octal_checked_high_residue(1)[OF mode octal_source_digit_bound[of x "offset+k"] first_bound second_bound]
    by (simp only: returned octal_shifted_band_product)
qed

theorem octal_checked_zero_fixes_high_tail:
  assumes accepted: "octal_issuer_core m (int (length (whole_lsd w)+offset)) count w"
    and digits: "octal_issuer_source_digits w x integer"
    and integer_bound: "\<And>j. integer j < 8"
    and within: "k < count" and observed: "returned_digits w ! k = 0"
    and later: "k \<le> j"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer)"
  shows "octal_band_digit m first (octal_fixed_reflect (length (whole_lsd w)) first)
    (int (length (whole_lsd w)+offset)) (incoming_carry w) j = 0"
proof -
  note equal = octal_issuer_shifted_checked_zero_iff[OF accepted digits integer_bound within,
    THEN iffD1, OF observed]
  show ?thesis unfolding first_def
    by (simp only: octal_shifted_band_product octal_carry_equal_forever[OF equal later] xor_self_eq)
qed

lemma octal_shifted_sync_high_zero:
  assumes digits: "octal_issuer_source_digits w x integer"
    and checked: "octal_issuer_shifted_sync m w offset n"
    and later: "n \<le> k"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer)"
  shows "octal_band_digit m first (octal_fixed_reflect (length (whole_lsd w)) first)
    (int (length (whole_lsd w)+offset)) (incoming_carry w) k = 0"
  unfolding first_def
  by (simp only: octal_shifted_band_product
      octal_issuer_shifted_sync_future[OF digits checked later] xor_self_eq)

theorem octal_issuer_shifted_sync_band_zero:
  assumes accepted: "octal_issuer_core m (int (length (whole_lsd w)+offset)) count w"
    and digits: "octal_issuer_source_digits w x integer"
    and integer_bound: "\<And>j. integer j < 8"
    and checked: "octal_issuer_shifted_sync m w offset n"
    and later: "n \<le> k" and within: "k < count"
  shows "returned_digits w ! k = 0"
proof -
  let ?width = "length (whole_lsd w)"
  let ?source = "octal_source_sheet x ?width integer"
  let ?first = "octal_first_xor_sheet m ?width ?source"
  let ?reflected = "octal_fixed_reflect ?width ?first"
  let ?start = "int (?width+offset)"
  note incoming = octal_issuer_incoming_prefix[OF accepted digits]
  have returned: "returned_digits w ! k = octal_band_digit m ?first ?reflected ?start (incoming_carry w) k"
    by (subst incoming, rule octal_issuer_exact_source_sound(3)[OF accepted digits integer_bound within])
  show ?thesis by (subst returned, rule octal_shifted_sync_high_zero[OF digits checked later])
qed

ML \<open>
  val checked = @{thms octal_checked_high_residue octal_checked_high_outlets
    octal_issuer_shifted_whole_carry octal_issuer_shifted_sync_runs
    octal_issuer_shifted_sync_future octal_issuer_shifted_sync_from_floor
    octal_issuer_incoming_prefix octal_issuer_incoming_exact octal_shifted_band_product
    octal_issuer_shifted_checked_zero_iff octal_checked_zero_fixes_high_tail
    octal_shifted_sync_high_zero
    octal_issuer_shifted_sync_band_zero};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted observed XOR synchronization";
\<close>
end
