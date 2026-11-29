theory Comma_Symbolic_N2_Writer_Seams
  imports Comma_Symbolic_N2_Three_Decades
begin

text \<open>Chronological scalar cuts through the checked N2 prefix. The point
is chosen by physical elapsed weight, not by an occurrence list or a Future
class rank. The final cut stops before either fork edge.\<close>

definition comma_symbolic_n2_writer_point :: "nat \<Rightarrow> nat" where
  "comma_symbolic_n2_writer_point j =
    (if j \<le> 1493080993 then
       comma_symbolic_round_point 10 (comma_finite_initial (Comma_N,2,10)) j
     else if j \<le> 20119111317 then
       comma_symbolic_round_point 11 (Comma_Entry 1 0 19) (j-1493080993)
     else comma_symbolic_round_point 12 (Comma_Entry 1 0 70) (j-20119111317))"

lemma comma_symbolic_n2_writer_cut10:
  assumes "j \<le> 1493080993"
  shows "comma_literal_path j 19999999999
      (comma_symbolic_round_point 10 (comma_finite_initial (Comma_N,2,10)) j) \<and>
    comma_literal_path (1493080993-j)
      (comma_symbolic_round_point 10 (comma_finite_initial (Comma_N,2,10)) j) 100000000019"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial (Comma_N,2,10))"
    by (simp add: comma_finite_initial_def)
  have exponent: "5 \<le> (10::nat)" by simp
  have bound: "j \<le> fst (comma_symbolic_round_receipt 10 (comma_finite_initial (Comma_N,2,10)))"
    using assms comma_symbolic_n2_first_crossing by simp
  note cut = comma_symbolic_round_cut_exact[OF admitted exponent bound]
  show ?thesis using cut comma_symbolic_n2_first_crossing
    by (tactic \<open>Comma_N2_Packet.scope "writer" 10
      (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
        (@{context} |> Simplifier.add_simps @{thms comma_finite_initial_def comma_chart_value_def}) 1)\<close>)
qed

lemma comma_symbolic_n2_writer_cut11:
  assumes "j \<le> 18626030324"
  shows "comma_literal_path j 100000000019
      (comma_symbolic_round_point 11 (Comma_Entry 1 0 19) j) \<and>
    comma_literal_path (18626030324-j)
      (comma_symbolic_round_point 11 (Comma_Entry 1 0 19) j) 1000000000070"
proof -
  have admitted: "comma_round_admitted (Comma_Entry 1 0 19)" by simp
  have exponent: "5 \<le> (11::nat)" by simp
  have bound: "j \<le> fst (comma_symbolic_round_receipt 11 (Comma_Entry 1 0 19))"
    using assms comma_symbolic_n2_phase11_round_from_1 by simp
  note cut = comma_symbolic_round_cut_exact[OF admitted exponent bound]
  show ?thesis using cut comma_symbolic_n2_phase11_round_from_1
    by (tactic \<open>Comma_N2_Packet.scope "writer" 11
      (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
        (@{context} |> Simplifier.add_simps @{thms comma_chart_value_def}) 1)\<close>)
qed

lemma comma_symbolic_n2_writer_cut12:
  assumes "j \<le> 123178894375"
  shows "comma_literal_path j 1000000000070
      (comma_symbolic_round_point 12 (Comma_Entry 1 0 70) j) \<and>
    comma_literal_path (123178894375-j)
      (comma_symbolic_round_point 12 (Comma_Entry 1 0 70) j) 6999999999963"
proof -
  have admitted: "comma_round_admitted (Comma_Entry 1 0 70)" by simp
  have exponent: "5 \<le> (12::nat)" by simp
  have bound: "j \<le> fst (comma_symbolic_round_receipt 12 (Comma_Entry 1 0 70))"
    using assms comma_symbolic_n2_phase12_round_from_1 by simp
  note cut = comma_symbolic_round_cut_exact[OF admitted exponent bound]
  show ?thesis using cut comma_symbolic_n2_phase12_round_from_1
    by (tactic \<open>Comma_N2_Packet.scope "writer" 12
      (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
        (@{context} |> Simplifier.add_simps @{thms comma_chart_value_def}) 1)\<close>)
qed

lemma comma_symbolic_n2_writer_full_rounds:
  "comma_literal_path 1493080993 19999999999 100000000019"
  "comma_literal_path 18626030324 100000000019 1000000000070"
  "comma_literal_path 123178894375 1000000000070 6999999999963"
proof -
  have e10: "5 \<le> (10::nat)" and e11: "5 \<le> (11::nat)" and e12: "5 \<le> (12::nat)" by simp_all
  have a10: "comma_round_admitted (comma_finite_initial (Comma_N,2,10))"
    by (simp add: comma_finite_initial_def)
  have a11: "comma_round_admitted (Comma_Entry 1 0 19)" and a12: "comma_round_admitted (Comma_Entry 1 0 70)" by simp_all
  show "comma_literal_path 1493080993 19999999999 100000000019"
    using comma_symbolic_round_receipt_physical[OF e10 a10] comma_symbolic_n2_first_crossing
    by (simp add: comma_finite_initial_def comma_chart_value_def)
  show "comma_literal_path 18626030324 100000000019 1000000000070"
    using comma_symbolic_round_receipt_physical[OF e11 a11] comma_symbolic_n2_phase11_round_from_1
    by (simp add: comma_chart_value_def)
  show "comma_literal_path 123178894375 1000000000070 6999999999963"
    using comma_symbolic_round_receipt_physical[OF e12 a12] comma_symbolic_n2_phase12_round_from_1
    by (simp add: comma_chart_value_def)
qed

theorem comma_symbolic_n2_writer_cut_exact:
  assumes bound: "j \<le> 143298005692"
  shows "comma_literal_path j 19999999999 (comma_symbolic_n2_writer_point j) \<and>
    comma_literal_path (143298005692-j) (comma_symbolic_n2_writer_point j) 6999999999963"
proof (cases "j \<le> 1493080993")
  case True
  note cut = comma_symbolic_n2_writer_cut10[OF True]
  have tail: "comma_literal_path (143298005692-j)
      (comma_symbolic_round_point 10 (comma_finite_initial (Comma_N,2,10)) j) 6999999999963"
    using comma_literal_path_append[OF comma_literal_path_append[OF conjunct2[OF cut]
      comma_symbolic_n2_writer_full_rounds(2)] comma_symbolic_n2_writer_full_rounds(3)] True by simp
  show ?thesis using cut tail True by (simp add: comma_symbolic_n2_writer_point_def)
next
  case False
  note past_first = False
  show ?thesis
  proof (cases "j \<le> 20119111317")
    case True
    have local_bound: "j-1493080993 \<le> 18626030324" using True by arith
    note cut = comma_symbolic_n2_writer_cut11[OF local_bound]
    have prefix: "comma_literal_path j 19999999999
        (comma_symbolic_round_point 11 (Comma_Entry 1 0 19) (j-1493080993))"
      using comma_literal_path_append[OF comma_symbolic_n2_writer_full_rounds(1) conjunct1[OF cut]] past_first by simp
    have tail: "comma_literal_path (143298005692-j)
        (comma_symbolic_round_point 11 (Comma_Entry 1 0 19) (j-1493080993)) 6999999999963"
      using comma_literal_path_append[OF conjunct2[OF cut] comma_symbolic_n2_writer_full_rounds(3)] past_first True by simp
    show ?thesis using prefix tail past_first True by (simp add: comma_symbolic_n2_writer_point_def)
  next
    case False2: False
    have local_bound: "j-20119111317 \<le> 123178894375" using bound by arith
    note cut = comma_symbolic_n2_writer_cut12[OF local_bound]
    have prefix: "comma_literal_path j 19999999999
        (comma_symbolic_round_point 12 (Comma_Entry 1 0 70) (j-20119111317))"
      using comma_literal_path_append[OF comma_literal_path_append[OF comma_symbolic_n2_writer_full_rounds(1)
        comma_symbolic_n2_writer_full_rounds(2)] conjunct1[OF cut]] False2 by simp
    have tail: "comma_literal_path (143298005692-j)
        (comma_symbolic_round_point 12 (Comma_Entry 1 0 70) (j-20119111317)) 6999999999963"
      using conjunct2[OF cut] False2 bound by simp
    show ?thesis using prefix tail past_first False2 by (simp add: comma_symbolic_n2_writer_point_def)
  qed
qed

theorem comma_symbolic_n2_writer_seams:
  "comma_symbolic_n2_writer_point 1493080993 = 100000000019"
  "comma_symbolic_n2_writer_point 20119111317 = 1000000000070"
  "comma_symbolic_n2_writer_point 143298005692 = 6999999999963"
proof -
  have first: "comma_symbolic_round_point 10 (comma_finite_initial (Comma_N,2,10)) 1493080993 = 100000000019"
    using comma_symbolic_n2_writer_cut10[of 1493080993]
    by (auto elim: comma_literal_path.cases)
  have second: "comma_symbolic_round_point 11 (Comma_Entry 1 0 19) 18626030324 = 1000000000070"
    using comma_symbolic_n2_writer_cut11[of 18626030324]
    by (auto elim: comma_literal_path.cases)
  have third: "comma_symbolic_round_point 12 (Comma_Entry 1 0 70) 123178894375 = 6999999999963"
    using comma_symbolic_n2_writer_cut12[of 123178894375]
    by (auto elim: comma_literal_path.cases)
  show "comma_symbolic_n2_writer_point 1493080993 = 100000000019"
    using first by (simp add: comma_symbolic_n2_writer_point_def)
  show "comma_symbolic_n2_writer_point 20119111317 = 1000000000070"
    using second by (simp add: comma_symbolic_n2_writer_point_def)
  show "comma_symbolic_n2_writer_point 143298005692 = 6999999999963"
    using third by (simp add: comma_symbolic_n2_writer_point_def)
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_writer_cut10 comma_symbolic_n2_writer_cut11
    comma_symbolic_n2_writer_cut12 comma_symbolic_n2_writer_cut_exact
    comma_symbolic_n2_writer_seams};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 writer cuts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 writer";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 writer proof" else ();
\<close>

end
