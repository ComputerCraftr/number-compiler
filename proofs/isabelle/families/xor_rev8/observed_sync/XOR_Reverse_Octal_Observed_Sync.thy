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

ML \<open>
  val checked = @{thms octal_issuer_shifted_whole_carry octal_issuer_shifted_sync_runs
    octal_issuer_shifted_sync_future octal_issuer_shifted_sync_from_floor};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted observed XOR synchronization";
\<close>
end
