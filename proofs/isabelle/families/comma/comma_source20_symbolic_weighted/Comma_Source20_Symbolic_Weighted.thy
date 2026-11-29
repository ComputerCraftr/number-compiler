theory Comma_Source20_Symbolic_Weighted
  imports Comma_Source20_Symbolic_Unique.Comma_Source20_Symbolic_Unique
    Comma_Symbolic_Source_Writer_Atom.Comma_Symbolic_Source_Writer_Atom
begin

text \<open>The actual writer observes cuts after the exponent-five prelude.
The five receiver joins retain the concrete first Fork and its total
physical duration.\<close>

lemma comma_source20_writer_atom_5:
  "comma_writer_duration comma_source_round_writer (5,Comma_Entry 1 0 3,None) = 17204"
  "comma_writer_advance comma_source_round_writer (5,Comma_Entry 1 0 3,None) = (6,Comma_Entry 1 0 68,None)"
proof -
  show "comma_writer_duration comma_source_round_writer (5,Comma_Entry 1 0 3,None) = 17204"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(1); simp)
  show "comma_writer_advance comma_source_round_writer (5,Comma_Entry 1 0 3,None) = (6,Comma_Entry 1 0 68,None)"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(1); simp)
qed

lemma comma_source20_writer_atom_6:
  "comma_writer_duration comma_source_round_writer (6,Comma_Entry 1 0 68,None) = 179836"
  "comma_writer_advance comma_source_round_writer (6,Comma_Entry 1 0 68,None) = (7,Comma_Entry 1 0 79,None)"
proof -
  show "comma_writer_duration comma_source_round_writer (6,Comma_Entry 1 0 68,None) = 179836"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(10); simp)
  show "comma_writer_advance comma_source_round_writer (6,Comma_Entry 1 0 68,None) = (7,Comma_Entry 1 0 79,None)"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(10); simp)
qed

lemma comma_source20_writer_atom_7:
  "comma_writer_duration comma_source_round_writer (7,Comma_Entry 1 0 79,None) = 1782971"
  "comma_writer_advance comma_source_round_writer (7,Comma_Entry 1 0 79,None) = (8,Comma_Entry 1 0 90,None)"
proof -
  show "comma_writer_duration comma_source_round_writer (7,Comma_Entry 1 0 79,None) = 1782971"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(19); simp)
  show "comma_writer_advance comma_source_round_writer (7,Comma_Entry 1 0 79,None) = (8,Comma_Entry 1 0 90,None)"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(19); simp)
qed

lemma comma_source20_writer_atom_8:
  "comma_writer_duration comma_source_round_writer (8,Comma_Entry 1 0 90,None) = 17371823"
  "comma_writer_advance comma_source_round_writer (8,Comma_Entry 1 0 90,None) = (9,Comma_Entry 1 0 27,None)"
proof -
  show "comma_writer_duration comma_source_round_writer (8,Comma_Entry 1 0 90,None) = 17371823"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(28); simp)
  show "comma_writer_advance comma_source_round_writer (8,Comma_Entry 1 0 90,None) = (9,Comma_Entry 1 0 27,None)"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(28); simp)
qed

lemma comma_source20_writer_atom_9:
  "comma_writer_duration comma_source_round_writer (9,Comma_Entry 1 0 27,None) = 176242784"
  "comma_writer_advance comma_source_round_writer (9,Comma_Entry 1 0 27,None) = (10,Comma_Entry 1 0 47,None)"
proof -
  show "comma_writer_duration comma_source_round_writer (9,Comma_Entry 1 0 27,None) = 176242784"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(37); simp)
  show "comma_writer_advance comma_source_round_writer (9,Comma_Entry 1 0 27,None) = (10,Comma_Entry 1 0 47,None)"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(37); simp)
qed

lemma comma_source20_writer_atom_10:
  "comma_writer_duration comma_source_round_writer (10,Comma_Entry 1 0 47,None) = 217391301"
  "comma_writer_advance comma_source_round_writer (10,Comma_Entry 1 0 47,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
proof -
  show "comma_writer_duration comma_source_round_writer (10,Comma_Entry 1 0 47,None) = 217391301"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(46); simp)
  show "comma_writer_advance comma_source_round_writer (10,Comma_Entry 1 0 47,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case comma_round_result.case comma_source_continuation_base.simps
      comma_round_delta.simps
      comma_source20_round_receipts(46); simp)
qed

lemma comma_source20_writer_level_1_at_5:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 197040"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (7,Comma_Entry 1 0 79,None)"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 197040"
    by (simp only: comma_symbolic_writer_dyadic.simps(1) comma_symbolic_writer_dyadic.simps(2)[where k=0] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_atom_5 comma_source20_writer_atom_6; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (7,Comma_Entry 1 0 79,None)"
    by (simp only: comma_symbolic_writer_dyadic.simps(1) comma_symbolic_writer_dyadic.simps(2)[where k=0] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_atom_5 comma_source20_writer_atom_6; simp)
qed

lemma comma_source20_writer_level_1_at_7:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (7,Comma_Entry 1 0 79,None) = 19154794"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (7,Comma_Entry 1 0 79,None) = (9,Comma_Entry 1 0 27,None)"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (7,Comma_Entry 1 0 79,None) = 19154794"
    by (simp only: comma_symbolic_writer_dyadic.simps(1) comma_symbolic_writer_dyadic.simps(2)[where k=0] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_atom_7 comma_source20_writer_atom_8; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (7,Comma_Entry 1 0 79,None) = (9,Comma_Entry 1 0 27,None)"
    by (simp only: comma_symbolic_writer_dyadic.simps(1) comma_symbolic_writer_dyadic.simps(2)[where k=0] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_atom_7 comma_source20_writer_atom_8; simp)
qed

lemma comma_source20_writer_level_1_at_9:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = 393634085"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = 393634085"
    by (simp only: comma_symbolic_writer_dyadic.simps(1) comma_symbolic_writer_dyadic.simps(2)[where k=0] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_atom_9 comma_source20_writer_atom_10; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc 0) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    by (simp only: comma_symbolic_writer_dyadic.simps(1) comma_symbolic_writer_dyadic.simps(2)[where k=0] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_atom_9 comma_source20_writer_atom_10; simp)
qed

lemma comma_source20_writer_level_2_at_5:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 19351834"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (9,Comma_Entry 1 0 27,None)"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 19351834"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (0)"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_1_at_5 comma_source20_writer_level_1_at_7; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (9,Comma_Entry 1 0 27,None)"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (0)"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_1_at_5 comma_source20_writer_level_1_at_7; simp)
qed

lemma comma_source20_writer_level_2_at_9:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = 393634085"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = 393634085"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (0)"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_1_at_9 comma_source_dyadic_writer_stopped; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc 0)) comma_source_round_writer) (9,Comma_Entry 1 0 27,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (0)"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_1_at_9 comma_source_dyadic_writer_stopped; simp)
qed

lemma comma_source20_writer_level_3_at_5:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc (Suc 0))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 412985919"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc (Suc 0))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc (Suc 0))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 412985919"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (Suc (0))"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_2_at_5 comma_source20_writer_level_2_at_9; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc (Suc 0))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (Suc (0))"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_2_at_5 comma_source20_writer_level_2_at_9; simp)
qed

lemma comma_source20_writer_level_4_at_5:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc 0)))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 412985919"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc 0)))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc 0)))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 412985919"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (Suc (Suc (0)))"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_3_at_5 comma_source_dyadic_writer_stopped; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc 0)))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (Suc (Suc (0)))"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_3_at_5 comma_source_dyadic_writer_stopped; simp)
qed

lemma comma_source20_writer_level_5_at_5:
  "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc (Suc 0))))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 412985919"
  "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc (Suc 0))))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
proof -
  show "comma_writer_duration (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc (Suc 0))))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = 412985919"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (Suc (Suc (Suc (0))))"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_4_at_5 comma_source_dyadic_writer_stopped; simp)
  show "comma_writer_advance (comma_symbolic_writer_dyadic (Suc (Suc (Suc (Suc (Suc 0))))) comma_source_round_writer) (5,Comma_Entry 1 0 3,None) = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    by (simp only: comma_symbolic_writer_dyadic.simps(2)[where k="Suc (Suc (Suc (Suc (0))))"] Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs
      comma_source20_writer_level_4_at_5 comma_source_dyadic_writer_stopped; simp)
qed

definition comma_source20_after_p5_point :: "nat \<Rightarrow> nat" where
  "comma_source20_after_p5_point i =
    comma_writer_point (comma_symbolic_writer_dyadic 5 comma_source_round_writer)
      (5,Comma_Entry 1 0 3,None) i"

theorem comma_source20_after_p5_cut:
  assumes cut: "i \<le> 412985919"
  shows "comma_literal_path (1939+i) 20 (comma_source20_after_p5_point i)"
    and "comma_literal_path (412985919-i) (comma_source20_after_p5_point i) 19999999918"
proof -
  let ?writer = "comma_symbolic_writer_dyadic 5 comma_source_round_writer"
  let ?initial = "(5,Comma_Entry 1 0 3,None)"
  have level: "(5::nat) = Suc (Suc (Suc (Suc (Suc (0)))))" by simp
  have duration: "comma_writer_duration ?writer ?initial = 412985919"
    using comma_source20_writer_level_5_at_5(1) by (simp only: level)
  have advance: "comma_writer_advance ?writer ?initial = (10,Comma_Near 1 0 82,Some (Comma_Round_Fork 2 0))"
    using comma_source20_writer_level_5_at_5(2) by (simp only: level)
  have admitted: "comma_source_writer_admitted ?initial"
    by (simp add: comma_source_writer_admitted_def)
  have bound: "i \<le> comma_writer_duration ?writer ?initial" using cut by (simp only: duration)
  note sound = comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound, of 5]
  note paths = comma_symbolic_writer_checked_cut[OF sound admitted bound]
  have prefix: "comma_literal_path i 100003 (comma_source20_after_p5_point i)"
    using paths(1) by (simp add: comma_source20_after_p5_point_def
      comma_source_writer_value_def comma_chart_value_def)
  show "comma_literal_path (1939+i) 20 (comma_source20_after_p5_point i)"
    by (rule comma_literal_path_append[OF comma_source20_to_p5 prefix])
  have endpoint: "comma_source_writer_value (comma_writer_advance ?writer ?initial) = 19999999918"
    by (simp only: advance comma_source_writer_value_def prod.case comma_chart_value_def
      comma_finite_position.case; simp)
  show "comma_literal_path (412985919-i) (comma_source20_after_p5_point i) 19999999918"
    using paths(2) by (simp only: duration endpoint comma_source20_after_p5_point_def)
qed

ML \<open>
  val checked = @{thms comma_source20_writer_level_5_at_5 comma_source20_after_p5_cut};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source20 physical writer cuts" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 physical writer cuts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
