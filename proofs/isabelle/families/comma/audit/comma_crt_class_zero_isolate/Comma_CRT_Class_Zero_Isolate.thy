theory Comma_CRT_Class_Zero_Isolate
  imports Comma_CRT_Head_N2_Lane.Comma_CRT_Head_N2_Lane
    Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
begin

text \<open>This small scope checks the actual first class row without invoking
the complete ordered-class graph checker. The separate N2 source theorem is
retained as the physical admission ancestor for the same proposal input.
This is an isolate, not a replacement for complete graph closure.\<close>

lemma comma_crt_n2_stop_semantics_from_projection:
  assumes phase: "r < 924"
    and projection: "comma_crt_chart_projection r
      (comma_summary_chart_control r (comma_finite_initial (Comma_N,2,r))) =
        Comma_Summary_Stop Comma_Terminal_Landmine"
  shows "comma_boundary_summary_semantics (Comma_N,2,r) (Comma_Landmine_At 0)"
proof -
  have valid: "comma_boundary_valid (Comma_N,2,r)"
    using phase by (simp add: comma_boundary_valid_def)
  obtain count source_position event where close:
    "comma_round_close r (comma_finite_initial (Comma_N,2,r)) =
      (count,source_position,event)"
    by (cases "comma_round_close r (comma_finite_initial (Comma_N,2,r))") auto
  have chart: "comma_summary_chart_control r (comma_finite_initial (Comma_N,2,r)) = event"
    by (simp only: comma_summary_chart_control_refines close snd_conv)
  have terminal: "event = Comma_Round_Landmine 0"
  proof (cases event)
    case (Comma_Round_Fork a delta)
    then show ?thesis using projection chart
      by (cases delta)
        (simp_all add: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps)
  next
    case (Comma_Round_Landmine delta)
    then show ?thesis using projection chart
      by (cases delta)
        (simp_all add: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps)
  next
    case (Comma_Round_Cross target)
    then show ?thesis using projection chart
      by (cases target)
        (auto simp: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps split: if_splits)
  next
    case Comma_Round_Invalid
    then show ?thesis using projection chart
      by (simp add: comma_crt_chart_projection_def comma_decade_decode.simps
        comma_project_summary_control.simps)
  qed
  show ?thesis
    using valid close terminal
    by (simp add: comma_boundary_summary_semantics_def comma_finite_initial_def)
qed

lemma comma_crt_indexed_less_two_iff:
  "(i::nat) < 2 \<longleftrightarrow> i = 0 \<or> i = 1"
  by arith

lemma comma_crt_indexed_key_two:
  fixes row_at :: "nat \<Rightarrow> nat comma_future_class_row"
  assumes row_zero: "comma_future_class_key (row_at 0) = 0"
    and row_one: "comma_future_class_key (row_at 1) = 1"
  shows "i < 2 \<Longrightarrow> comma_future_class_key (row_at i) = i"
proof -
  assume bound: "i < 2"
  then have "i = 0 \<or> i = 1"
    using comma_crt_indexed_less_two_iff by blast
  then show "comma_future_class_key (row_at i) = i"
    using row_zero row_one by auto
qed

lemma comma_crt_indexed_map_of:
  "map_of (map (\<lambda>i. (i,value i)) xs) q =
    (if q \<in> set xs then Some (value q) else None)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons i xs)
  then show ?case by (cases "i=q") auto
qed

lemma comma_crt_indexed_class_lookup:
  assumes key: "\<And>i. i < bound \<Longrightarrow>
      comma_future_class_key (row_at i) = i"
  shows "comma_future_class_lookup (map row_at [0..<bound]) q =
    (if q < bound then Some (comma_future_class_live (row_at q),
      comma_future_class_slots (row_at q)) else None)"
proof -
  have pairs:
    "map (\<lambda>row. (comma_future_class_key row,
        (comma_future_class_live row, comma_future_class_slots row)))
      (map row_at [0..<bound]) =
     map (\<lambda>i. (i, (comma_future_class_live (row_at i),
        comma_future_class_slots (row_at i)))) [0..<bound]"
  proof -
    have "map (\<lambda>row. (comma_future_class_key row,
        (comma_future_class_live row, comma_future_class_slots row)))
        (map row_at [0..<bound]) =
      map (\<lambda>i. (comma_future_class_key (row_at i),
        (comma_future_class_live (row_at i), comma_future_class_slots (row_at i))))
        [0..<bound]"
      by (simp only: map_map comp_def)
    also have "... = map (\<lambda>i. (i,
        (comma_future_class_live (row_at i), comma_future_class_slots (row_at i))))
        [0..<bound]"
    proof (rule map_cong[OF refl])
      fix i assume "i \<in> set [0..<bound]"
      then show "(comma_future_class_key (row_at i),
          (comma_future_class_live (row_at i), comma_future_class_slots (row_at i))) =
        (i, (comma_future_class_live (row_at i), comma_future_class_slots (row_at i)))"
        using key by auto
    qed
    finally show ?thesis .
  qed
  show ?thesis
    unfolding comma_future_class_lookup_def pairs
    by (simp add: comma_crt_indexed_map_of)
qed

definition comma_crt_n2_head_gate where
  "comma_crt_n2_head_gate read kind digit c =
    (if kind = Comma_N \<and> digit = 2 then read c else None)"

lemma comma_crt_n2_head_selected:
  "comma_crt_n2_head_gate read Comma_N 2 c = read c"
  by (simp add: comma_crt_n2_head_gate_def)

lemma comma_crt_n2_checked_stop_projection:
  assumes control: "control Comma_N 2 (comma_summary_clock_of p) =
    Some (Comma_Summary_Stop Comma_Terminal_Landmine)"
    and source: "comma_crt_chart_projection p
      (comma_summary_chart_control p (comma_finite_initial (Comma_N,2,p))) =
      Comma_Summary_Stop Comma_Terminal_Landmine"
    and emit: "emit Comma_N 2 (comma_summary_clock_of p) =
      Some (0,Comma_Terminal_Landmine)"
  shows "comma_crt_projected_head_readout summary control emit (Comma_N,2,p)"
  using assms by (auto simp: comma_crt_projected_head_readout_def)

lemma comma_crt_n2_checked_terminal_row:
  fixes rows :: "nat comma_future_labeled_class_row list"
  assumes selected: "read Comma_N 2 (comma_summary_clock_of p) = Some 0"
    and emit: "emit Comma_N 2 (comma_summary_clock_of p) = Some (0,Comma_Terminal_Landmine)"
    and label: "comma_future_labeled_output_lookup rows 0 = Some (0,Comma_Terminal_Landmine)"
    and row: "comma_future_class_lookup (comma_future_labeled_graph_rows rows) 0 =
      Some (False,(None,None))"
  shows "comma_future_head_row_binding rows read emit (Comma_N,2,p)"
  using assms by (auto simp: comma_future_head_row_binding_def
    comma_future_class_children_def comma_summary_outcome.simps)

ML_file "../comma_crt_ordered_real_future/crt_future_class_graph_verifier.ML"
ML_file "crt_class_zero_isolate.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
    val proofs = Comma_CRT_Class_Zero_Isolate.run ctxt proposal
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_class_zero_isolate",[]),proofs) lthy) end
\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
    val (proofs,updated) = Comma_CRT_Class_Zero_Isolate.indexed_table_fixture lthy proposal
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_class_indexed_table_fixture",[]),proofs) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_class_zero_isolate comma_crt_class_indexed_table_fixture};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "N2 class-zero and indexed table fixture" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "N2 class-zero/indexed table fixture depends on an oracle or skipped proof";
\<close>

end
