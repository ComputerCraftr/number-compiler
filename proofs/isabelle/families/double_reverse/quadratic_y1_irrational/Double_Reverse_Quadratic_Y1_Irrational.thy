theory Double_Reverse_Quadratic_Y1_Irrational
  imports Double_Reverse_Quadratic_Y123_Source.Double_Reverse_Quadratic_Y123_Source
begin

text \<open>A nonperiodic decimal stream has arbitrarily late digits below nine.
The strict bound excludes the alternate eventually-nine representation.\<close>
lemma nonperiodic_decimal_has_non_nine:
  assumes ap: "\<And>p n. 0 < p \<Longrightarrow> \<not> tail_period p n b"
    and digits: "\<And>j. b j < 10"
  shows "\<exists>j\<ge>n. b j < 9"
proof (rule ccontr)
  assume "\<not> (\<exists>j\<ge>n. b j < 9)"
  then have all: "b j = 9" if "n \<le> j" for j using digits[of j] that by auto
  have "tail_period 1 n b" unfolding tail_period_def using all by auto
  then show False using ap[of 1 n] by simp
qed

lemma nonperiodic_decimal_field_decodes:
  assumes digits: "\<And>j. b j < 10"
    and ap: "\<And>p n. 0 < p \<Longrightarrow> \<not> tail_period p n b"
  defines "x \<equiv> field_value b / 10"
  shows "0 \<le> x" "x < 1" "source_digit x = b"
proof -
  let ?row = "\<lambda>n k. b (n+k)"
  let ?val = "\<lambda>n. field_value (?row n) / 10"
  have bound: "?row n k < 10" for n k by (rule digits)
  have range: "0 \<le> ?val n \<and> ?val n < 1" for n
  proof -
    have s: "summable (place (?row n))" by (rule place_summable[OF bound])
    have lo: "0 \<le> field_value (?row n)" unfolding field_value_def
      by (rule suminf_nonneg[OF s]) (simp add: place_def)
    let ?g = "\<lambda>j. 9*(1/10::real)^j - place (?row n) j"
    have geom: "summable (\<lambda>j. 9*(1/10::real)^j)"
      by (rule summable_mult) simp
    have sg: "summable ?g" by (rule summable_diff[OF geom s])
    have nonneg: "0 \<le> ?g j" for j
    proof -
      have d: "real (?row n j) \<le> 9" using bound[of n j] by simp
      show ?thesis unfolding place_def
        by (rule diff_ge_0_iff_ge[THEN iffD2], rule mult_right_mono[OF d]) simp
    qed
    obtain j where ge: "n \<le> j" and lt: "b j < 9"
      using nonperiodic_decimal_has_non_nine[OF ap digits, of n] by blast
    have positive: "0 < ?g (j-n)"
    proof -
      have d: "real (?row n (j-n)) < 9" using ge lt by simp
      show ?thesis unfolding place_def
        by (rule diff_gt_0_iff_gt[THEN iffD2], rule mult_strict_right_mono[OF d]) simp
    qed
    have sum_pos: "0 < (\<Sum>j. ?g j)" by (rule suminf_pos2[OF sg nonneg positive])
    have diff_sum: "(\<Sum>j. ?g j) = (\<Sum>j. 9*(1/10::real)^j) - (\<Sum>j. place (?row n) j)"
      by (rule suminf_diff[symmetric, OF geom s])
    have sum: "(\<Sum>j. ?g j) = 10 - field_value (?row n)"
      using diff_sum unfolding field_value_def by (simp add: suminf_mult suminf_geometric)
    show ?thesis using lo sum_pos sum by linarith
  qed
  have unit: "0 \<le> x \<and> x < 1" using range[of 0] by (simp add: x_def)
  show "0 \<le> x" "x < 1" using unit by auto
  have step: "?val (Suc n) = 10 * ?val n - real (b n)" for n
  proof -
    have row: "?row (Suc n) = ?row n \<circ> Suc" by (rule ext) simp
    show ?thesis by (subst row, subst field_shift[where x="?row n", OF bound]) (simp add: field_simps)
  qed
  have digit: "source_digit x n = b n" if "tail_frac x n = ?val n" for n
  proof -
    have "floor (10 * tail_frac x n) = int (b n)"
      using range[of "Suc n"] step[of n] that by (simp only: floor_eq_iff of_int_of_nat_eq; linarith)
    then show ?thesis unfolding source_digit_def by simp
  qed
  have aligned: "tail_frac x n = ?val n" for n
  proof (induction n)
    case 0 show ?case using unit by (simp add: tail_frac_def frac_eq x_def)
  next
    case (Suc n)
    show ?case by (simp only: tail_shift step digit[OF Suc.IH] Suc.IH)
  qed
  show "source_digit x = b" by (rule ext, rule digit[OF aligned])
qed

abbreviation y1_padded_output_stream :: digit_stream where
  "y1_padded_output_stream \<equiv> tail_pass False (tail_pass True
    (quadratic_padded_source 0 2 (source_digit (2^1*sqrt 2))))"

lemma y1_padded_output_stream_aperiodic:
  assumes positive: "0 < p"
  shows "\<not> tail_period p n y1_padded_output_stream"
proof
  assume periodic: "tail_period p n y1_padded_output_stream"
  let ?source = "source_digit (2^1*sqrt 2)"
  have shift: "quadratic_padded_source 0 2 ?source (j+3) = ?source j" for j
    by (simp add: quadratic_padded_source_def)
  have shift1: "quadratic_padded_source 0 2 ?source (Suc (j+3)) = ?source (Suc j)" for j
    using shift[of "Suc j"] by simp
  have shift2: "quadratic_padded_source 0 2 ?source (Suc (Suc (j+3))) = ?source (Suc (Suc j))" for j
    using shift[of "Suc (Suc j)"] by simp
  have orbit: "tail_orbit ?source 1 = tail_pass False (tail_pass True ?source)" by simp
  have output_shift: "y1_padded_output_stream (j+3) = tail_orbit ?source 1 j" for j
    unfolding orbit tail_pass_def by (simp only: if_True if_False shift shift1 shift2)
  have "tail_period p n (tail_orbit ?source 1)"
  proof (unfold tail_period_def, intro allI impI)
    fix j assume ge: "n \<le> j"
    have shifted: "n \<le> j+3" using ge by simp
    have eq: "y1_padded_output_stream ((j+3)+p) = y1_padded_output_stream (j+3)"
      using periodic shifted unfolding tail_period_def by blast
    have index: "(j+3)+p = (j+p)+3" by (simp add: add.assoc add.commute add.left_commute)
    show "tail_orbit ?source 1 (j+p) = tail_orbit ?source 1 j"
      using eq unfolding index output_shift .
  qed
  moreover obtain k where "p = Suc k" using positive by (cases p) auto
  ultimately show False using scaled_root_open_tail(2)[where i=1 and p=k and n=n and k=1] by simp
qed

corollary y1_padded_output_nonterminating:
  "\<exists>j\<ge>n. y1_padded_output_stream j \<noteq> 0"
proof (rule ccontr)
  assume "\<not> (\<exists>j\<ge>n. y1_padded_output_stream j \<noteq> 0)"
  then have "tail_period 1 n y1_padded_output_stream"
    unfolding tail_period_def by auto
  then show False using y1_padded_output_stream_aperiodic[of 1 n] by simp
qed

theorem y1_padded_output_irrational:
  "quadratic_seed_output 1 0 2 \<notin> \<rat>"
proof -
  let ?b = y1_padded_output_stream
  let ?x = "field_value ?b / 10"
  have digits: "?b j < 10" for j by (rule tail_pass_decimal)
  note decoded = nonperiodic_decimal_field_decodes[where b="?b", OF digits y1_padded_output_stream_aperiodic]
  have irr: "?x \<notin> \<rat>"
  proof
    assume "?x \<in> \<rat>"
    then obtain a q :: nat where nz: "q \<noteq> 0" and e: "abs ?x = real a / real q"
      and cop: "coprime a q" by (rule Rats_abs_nat_div_natE)
    have pos: "0 < q" using nz by simp
    have val: "?x = real a / real q" using decoded(1) e by simp
    obtain n p where pp: "0 < p" and rep: "tail_period p n (source_digit ?x)"
      using rational_source_cycle[OF pos, of a] by (simp only: val; blast)
    show False using rep decoded(3) y1_padded_output_stream_aperiodic[OF pp, of n] by simp
  qed
  have output_value: "quadratic_seed_output 1 0 2 = 100 * ?x"
    by (simp only: quadratic_seed_output_def; simp)
  show ?thesis
  proof
    assume "quadratic_seed_output 1 0 2 \<in> \<rat>"
    then have "quadratic_seed_output 1 0 2 / 100 \<in> \<rat>" by simp
    then show False using irr output_value by simp
  qed
qed

ML \<open>
  val checked = @{thms nonperiodic_decimal_has_non_nine nonperiodic_decimal_field_decodes
    y1_padded_output_stream_aperiodic y1_padded_output_nonterminating y1_padded_output_irrational};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 irrationality bridge";
\<close>
end
