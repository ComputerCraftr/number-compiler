theory XOR_Reverse_Octal_Observed_Sync
  imports XOR_Reverse_Octal_Issuer_Check.XOR_Reverse_Octal_Issuer_Check
begin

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

lemma octal_issuer_incoming_exact:
  assumes accepted: "octal_issuer_core m start count w"
    and digits: "octal_issuer_source_digits w x integer"
    and integer_bound: "\<And>j. integer j < 8"
  defines "first \<equiv> octal_first_xor_sheet m (length (whole_lsd w))
      (octal_source_sheet x (length (whole_lsd w)) integer)"
    and "reflected \<equiv> octal_fixed_reflect (length (whole_lsd w)) first"
  shows "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected)) (incoming_carry w)"
proof -
  have binding: "octal_issuer_source_binding w first reflected start"
    using octal_issuer_checked_source_binding[OF accepted digits]
    unfolding first_def reflected_def by simp
  have issued: "octal_checked_issued_band m first reflected start count
      (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule octal_issuer_checked_band_transfer[OF accepted binding])
  have prefix: "lower_prefix_msd w = map (octal_lower_at start reflected) [0..<length (lower_prefix_msd w)]"
    by (rule octal_checked_issued_band_sound(1)[OF issued])
  have encoded: "octal_encode (lower_prefix_msd w) =
      octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))"
    unfolding octal_encode_def prefix by (rule octal_fold_lower_prefix)
  have incoming: "incoming_carry w = (m * octal_encode (lower_prefix_msd w)) div (8^length (lower_prefix_msd w))"
    using accepted unfolding octal_issuer_core_def Let_def by auto
  have exact: "octal_exact_lower_carry m (octal_tail_value (octal_lower_at start reflected))
      ((m * octal_lower_prefix (octal_lower_at start reflected) (length (lower_prefix_msd w))) div (8^length (lower_prefix_msd w)))"
    using octal_issuer_exact_source_sound(2)[OF accepted digits integer_bound]
    unfolding first_def reflected_def by simp
  show ?thesis using exact incoming encoded by simp
qed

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
  let ?original = "\<lambda>j. octal_fixed_reflect ?width ?source (int j)"
  let ?common = "\<lambda>j. octal_source_digit x (offset+j)"
  have binding: "octal_issuer_source_binding w ?first ?reflected ?start"
    using octal_issuer_checked_source_binding[OF accepted digits] by simp
  have issued: "octal_checked_issued_band m ?first ?reflected ?start count
      (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule octal_issuer_checked_band_transfer[OF accepted binding])
  have prefix: "lower_prefix_msd w = map (octal_lower_at ?start ?reflected) [0..<length (lower_prefix_msd w)]"
    by (rule octal_checked_issued_band_sound(1)[OF issued])
  have encoded: "octal_encode (lower_prefix_msd w) =
      octal_lower_prefix (octal_lower_at ?start ?reflected) (length (lower_prefix_msd w))"
    unfolding octal_encode_def prefix by (rule octal_fold_lower_prefix)
  have incoming: "incoming_carry w = (m * octal_lower_prefix (octal_lower_at ?start ?reflected)
      (length (lower_prefix_msd w))) div (8^length (lower_prefix_msd w))"
    using accepted encoded unfolding octal_issuer_core_def Let_def by auto
  have output: "returned_digits w ! k = octal_band_digit m ?first ?reflected ?start (incoming_carry w) k"
    using octal_issuer_exact_source_sound(3)[OF accepted digits integer_bound within] incoming by simp
  have second: "(\<lambda>j. ?reflected (?start + int j)) = ?common"
    by (rule ext) (simp add: octal_second_input_common_high add.assoc)
  have first: "?first (?start + int k) = octal_product_digit m (?common k)
      (octal_carry_run m ?common (octal_carry_run m ?original 0 (?width+offset)) k)"
    using octal_first_product_source_high[where m=m and w=?width and x=x and integer=integer and n="offset+k"]
      octal_carry_run_shift[where m=m and ds=?original and c=0 and w="?width+offset" and n=k]
    by (simp add: octal_first_xor_sheet_def octal_source_sheet_def
        octal_fixed_reflect_source_high add.assoc)
  have equal: "octal_carry_run m ?common (octal_carry_run m ?original 0 (?width+offset)) k =
      octal_carry_run m ?common (incoming_carry w) k"
    by (rule octal_issuer_shifted_sync_future[OF digits checked later])
  show ?thesis using output first second equal
    by (simp add: octal_band_digit_def)
qed

ML \<open>
  val checked = @{thms octal_issuer_shifted_whole_carry octal_issuer_shifted_sync_runs
    octal_issuer_shifted_sync_future octal_issuer_shifted_sync_from_floor
    octal_issuer_incoming_exact octal_issuer_shifted_sync_band_zero};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted observed XOR synchronization";
\<close>
end
