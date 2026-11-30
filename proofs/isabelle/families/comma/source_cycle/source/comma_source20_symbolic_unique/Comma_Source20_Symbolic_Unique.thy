theory Comma_Source20_Symbolic_Unique
  imports Comma_Source20_Symbolic_Packets.Comma_Source20_Symbolic_Rounds
    Comma_Symbolic_Round_Unique.Comma_Symbolic_Round_Unique
    Comma_Source20_Prelude.Comma_Source20_Prelude
begin

lemma comma_source20_round_unique_5:
  "comma_unique_literal_path 17204 100003 1000068"
proof -
  have exponent: "5 \<le> (5::nat)" by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 3)" by simp
  show ?thesis using comma_symbolic_round_receipt_unique[OF exponent admitted]
    comma_source20_round_receipts(1)
    by (simp add: comma_chart_value_def)
qed

lemma comma_source20_round_unique_6:
  "comma_unique_literal_path 179836 1000068 10000079"
proof -
  have exponent: "5 \<le> (6::nat)" by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 68)" by simp
  show ?thesis using comma_symbolic_round_receipt_unique[OF exponent admitted]
    comma_source20_round_receipts(10)
    by (simp add: comma_chart_value_def)
qed

lemma comma_source20_round_unique_7:
  "comma_unique_literal_path 1782971 10000079 100000090"
proof -
  have exponent: "5 \<le> (7::nat)" by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 79)" by simp
  show ?thesis using comma_symbolic_round_receipt_unique[OF exponent admitted]
    comma_source20_round_receipts(19)
    by (simp add: comma_chart_value_def)
qed

lemma comma_source20_round_unique_8:
  "comma_unique_literal_path 17371823 100000090 1000000027"
proof -
  have exponent: "5 \<le> (8::nat)" by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 90)" by simp
  show ?thesis using comma_symbolic_round_receipt_unique[OF exponent admitted]
    comma_source20_round_receipts(28)
    by (simp add: comma_chart_value_def)
qed

lemma comma_source20_round_unique_9:
  "comma_unique_literal_path 176242784 1000000027 10000000047"
proof -
  have exponent: "5 \<le> (9::nat)" by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 27)" by simp
  show ?thesis using comma_symbolic_round_receipt_unique[OF exponent admitted]
    comma_source20_round_receipts(37)
    by (simp add: comma_chart_value_def)
qed

lemma comma_source20_round_unique_10:
  "comma_unique_literal_path 217391301 10000000047 19999999918"
proof -
  have exponent: "5 \<le> (10::nat)" by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 47)" by simp
  show ?thesis using comma_symbolic_round_receipt_unique[OF exponent admitted]
    comma_source20_round_receipts(46)
    by (simp add: comma_chart_value_def)
qed

theorem comma_source20_symbolic_tail_unique:
  "comma_unique_literal_path 412985919 100003 19999999918"
  using comma_unique_literal_path_append
    [OF comma_unique_literal_path_append
      [OF comma_unique_literal_path_append
        [OF comma_unique_literal_path_append
          [OF comma_unique_literal_path_append
            [OF comma_source20_round_unique_5 comma_source20_round_unique_6]
            comma_source20_round_unique_7] comma_source20_round_unique_8]
          comma_source20_round_unique_9] comma_source20_round_unique_10]
  by simp

theorem comma_source20_symbolic_prelude_unique:
  "comma_unique_literal_path 412987858 20 19999999918"
  using comma_unique_literal_path_append
    [OF comma_source20_to_p5_unique comma_source20_symbolic_tail_unique] by simp

lemma comma_source20_symbolic_north_literal_path:
  "comma_literal_path 412987859 20 19999999999"
proof -
  have edge: "comma_child 19999999918 19999999999"
    by (simp add: comma_source20_first_fork_children)
  show ?thesis
    using comma_literal_path_snoc
      [OF comma_unique_literal_path_literal[OF comma_source20_symbolic_prelude_unique] edge]
    by simp
qed

theorem comma_source20_symbolic_first_choice:
  fixes stream :: "nat \<Rightarrow> nat"
  assumes initial: "stream 0 = 20"
    and edges: "\<And>i. comma_child (stream i) (stream (Suc i))"
    and zero_dead: "\<not> comma_literal_unbounded 20000000000"
  shows "stream 412987859 = 19999999999"
proof -
  have prefix: "comma_literal_path 412987858 20 (stream 412987858)"
    using comma_infinite_literal_prefix[where path=stream and n=412987858, OF edges] initial by simp
  have at_fork: "stream 412987858 = 19999999918"
    by (rule comma_unique_literal_path_endpoint[OF comma_source20_symbolic_prelude_unique prefix])
  have edge: "comma_child 19999999918 (stream 412987859)"
    using edges[of 412987858] at_fork by simp
  have alternatives: "stream 412987859 = 19999999999 \<or> stream 412987859 = 20000000000"
    using edge by (simp add: comma_source20_first_fork_children)
  have rejects_zero: "stream 412987859 \<noteq> 20000000000"
  proof
    assume zero: "stream 412987859 = 20000000000"
    let ?tail = "\<lambda>i. stream (412987859+i)"
    have start: "?tail 0 = 20000000000" using zero by simp
    have tail: "comma_child (?tail i) (?tail (Suc i))" for i
      using edges[of "412987859+i"] by (simp only: add_Suc_right)
    have "comma_literal_unbounded 20000000000"
      by (rule comma_literal_infinite_path_unbounded[where path="?tail", OF start tail])
    with zero_dead show False by contradiction
  qed
  show ?thesis using alternatives rejects_zero by blast
qed

ML \<open>
  val checked = @{thms comma_source20_symbolic_tail_unique comma_source20_symbolic_prelude_unique
    comma_source20_symbolic_north_literal_path comma_source20_symbolic_first_choice};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source20 symbolic unique tail" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source20 symbolic unique tail" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
