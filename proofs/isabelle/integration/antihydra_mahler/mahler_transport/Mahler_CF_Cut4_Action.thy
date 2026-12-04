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

theorem cf_settled_alternate_inlet:
  fixes c w s rows turns tail :: nat
  assumes cut: "4 \<le> c" and width: "w \<le> c"
    and split: "s+rows = turns*2^(c-2)+tail"
  defines "P \<equiv> (2::nat)^(c-2)"
  defines "F \<equiv> \<lambda>n h. mahler_cf_integer_word (mahler_cf_temporal_word c w n h)"
  shows "F (c+s) rows =
    ordered_matrix2_multiply
      (ordered_matrix2_multiply (mahler_cf_integer_adjugate (s*w) (F c s))
        (ordered_matrix2_power (F c P) turns))
      (F c tail)"
proof -
  let ?M = "ordered_matrix2_multiply"
  let ?I = "mahler_cf_integer_adjugate (s*w) (F c s)"
  let ?A = "ordered_matrix2_power (F c P) turns"
  let ?B = "F c tail"
  have inv: "?M ?I (F c s) = ordered_matrix2_identity"
    unfolding F_def
    by (rule mahler_cf_integer_adjugate_inverse_left[OF mahler_cf_temporal_word_length[OF width]])
  have period: "F c (turns*P) = ?A"
    unfolding F_def P_def by (rule mahler_cf_temporal_power[OF cut le_refl])
  have remainder: "F (c+turns*P) tail = ?B"
    unfolding F_def P_def
    by (simp only: mahler_cf_temporal_word_period_multiple[OF cut le_refl])
  have joined: "F c (turns*P+tail) = ?M ?A ?B"
    using period remainder unfolding F_def
    by (simp only: mahler_cf_temporal_word_append mahler_cf_integer_word_append)
  have selected: "F c (s+rows) = ?M (F c s) (F (c+s) rows)"
    unfolding F_def by (simp only: mahler_cf_temporal_word_append mahler_cf_integer_word_append)
  have "F (c+s) rows = ?M ?I (F c (s+rows))"
    by (simp only: selected ordered_matrix2_multiply_associative[symmetric]
      inv ordered_matrix2_identity_left)
  also have "... = ?M ?I (?M ?A ?B)"
    using split joined by (simp only: P_def)
  finally show ?thesis by (simp only: ordered_matrix2_multiply_associative)
qed

ML \<open>
  val checked = @{thms cf_cut4_ordered_row_exact cf_cut4_source_to_ordered_row
    cf_guarded_rotor_ordered_splice cf_settled_alternate_inlet};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Cut-four source action depends on an untrusted proof";
\<close>

end
