theory Mahler_CF_Cut4_Action
  imports Mahler_CF_Modular_Temporal Mahler_CF_Rational_Rotor
begin

text \<open>The concrete suffix response is conditioned on the issued dyadic
inlet.  Its two possible suffixes are ordered independently of the wrap.\<close>

definition cf_cut4_digit_matrix :: "int \<Rightarrow> int ordered_matrix2" where
  "cf_cut4_digit_matrix a = Ordered_Matrix2 a 1 1 0"

definition cf_cut4_literal_row :: "nat \<Rightarrow> int ordered_matrix2" where
  "cf_cut4_literal_row y = ordered_matrix2_multiply
    (ordered_matrix2_multiply
      (ordered_matrix2_multiply
        (cf_cut4_digit_matrix (int ((5*y+1) div 2)+1))
        (cf_cut4_digit_matrix (if even y then 7 else 2)))
      (cf_cut4_digit_matrix 3)) (cf_cut4_digit_matrix 6)"

definition cf_cut4_compiled_row :: "nat \<Rightarrow> int ordered_matrix2" where
  "cf_cut4_compiled_row y =
    (let a = int ((5*y+1) div 2)+1;
         t = (if even y then 139 else 44);
         r = (if even y then 22 else 7)
     in Ordered_Matrix2 (t*a+19) (r*a+3) t r)"

lemma cf_cut4_ordered_row_exact:
  "cf_cut4_literal_row y = cf_cut4_compiled_row y"
  by (cases "even y") (simp_all add: cf_cut4_literal_row_def
    cf_cut4_compiled_row_def cf_cut4_digit_matrix_def algebra_simps)

theorem cf_cut4_source_to_ordered_row:
  fixes n :: nat
  defines "y \<equiv> n mod 4"
  shows "(5::nat)^(4+n) mod 10000 =
      1000*((5*y+1) div 2) + (if even y then 625 else 125) \<and>
    cf_cut4_literal_row y = cf_cut4_compiled_row y"
  using cf_pow5_cut4_physical_source[of n]
    cf_pow5_cut4_decimal_row[of "n mod 4"]
    cf_cut4_ordered_row_exact[of "n mod 4"]
  by (simp add: y_def)

text \<open>When the signed guard certifies the rotor digits, the full
dyadic row may supply the same ordered action. The lower word and upper
word remain in their original positions for every chronological row.\<close>

lemma cf_guarded_rotor_ordered_splice:
  fixes upper lower rotor physical :: "nat \<Rightarrow> int ordered_matrix2 list"
    and row_count :: nat
  assumes "\<And>i. i < row_count \<Longrightarrow> rotor i = physical i"
  shows "ordered_matrix2_word
      (concat (map (\<lambda>i. upper i @ rotor i @ lower i) [0..<row_count])) =
    ordered_matrix2_word
      (concat (map (\<lambda>i. upper i @ physical i @ lower i) [0..<row_count]))"
proof -
  have "map (\<lambda>i. upper i @ rotor i @ lower i) [0..<row_count] =
      map (\<lambda>i. upper i @ physical i @ lower i) [0..<row_count]"
    using assms by (intro map_cong) auto
  then show ?thesis
    by (rule arg_cong[where f = "\<lambda>rows. ordered_matrix2_word (concat rows)"])
qed

ML \<open>
  val checked = @{thms cf_cut4_ordered_row_exact cf_cut4_source_to_ordered_row
    cf_guarded_rotor_ordered_splice};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Cut-four source action depends on an untrusted proof";
\<close>

end
