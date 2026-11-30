theory Comma_Symbolic_Source_Fork_Class
  imports Comma_Symbolic_Future_Class_Table.Comma_M204_Candidate_Table
    Comma_Symbolic_Future_Candidate.Comma_M204_Rankfree_Candidate
    Comma_Source_Action_Writer_Bridge.Comma_Source_Action_Writer_Bridge
begin

text \<open>This checker compares the actual typed source stop with both
candidate MDD child classes in their physical North/Zero order. The stop
elapsed field counts complete decades; it shifts the physical exponent phase,
not a source class identifier. Failure remains explicit.\<close>

definition comma_m204_source_fork_class_check ::
  "comma_boundary_state \<Rightarrow> comma_guarded_decade \<Rightarrow> bool" where
  "comma_m204_source_fork_class_check q action \<longleftrightarrow>
    comma_boundary_valid q \<and>
    (case action of Comma_Guarded_Stop elapsed (Comma_Terminal_Fork a) \<Rightarrow>
      (case (comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q,
          comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
            (Comma_N,a,(snd (snd q)+elapsed) mod 924),
          comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
            (Comma_Z,a,(snd (snd q)+elapsed) mod 924)) of
        (Some source_class,Some north_cid,Some zero_cid) \<Rightarrow>
          comma_m204_graph_children source_class = [north_cid,zero_cid]
      | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

theorem comma_m204_source_fork_class_check_exact:
  assumes checked: "comma_m204_source_fork_class_check q action"
  obtains elapsed a source_class north_cid zero_cid where
    "comma_boundary_valid q"
    "action = Comma_Guarded_Stop elapsed (Comma_Terminal_Fork a)"
    "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some source_class"
    "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
      (Comma_N,a,(snd (snd q)+elapsed) mod 924) = Some north_cid"
    "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
      (Comma_Z,a,(snd (snd q)+elapsed) mod 924) = Some zero_cid"
    "comma_m204_graph_children source_class = [north_cid,zero_cid]"
  using checked
  by (auto simp: comma_m204_source_fork_class_check_def
    split: comma_guarded_decade.splits comma_decade_terminal.splits option.splits)

lemma comma_guard_round_fork_exact:
  assumes "comma_guard_round_result outcome = Comma_Guarded_Stop 0 (Comma_Terminal_Fork a)"
  shows "outcome = Comma_Round_Fork a 0"
proof (cases outcome)
  case (Comma_Round_Cross position)
  then show ?thesis using assms
    by (cases position) (auto simp: comma_guard_round_result_def split: if_splits)
qed (use assms in \<open>auto simp: comma_guard_round_result_def split: if_splits\<close>)

theorem comma_source_atom_fork_order:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and action: "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop 0 (Comma_Terminal_Fork a)"
  obtains elapsed terminal where
    "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) =
      (elapsed,terminal,Comma_Round_Fork a 0)"
    "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value p terminal)"
    "comma_large_children (comma_sector_number terminal) p (comma_chart_value p terminal) =
      [comma_boundary_value (Comma_N,a,p mod 924) p,
       comma_boundary_value (Comma_Z,a,p mod 924) p]"
proof -
  obtain elapsed terminal result where receipt:
    "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) = (elapsed,terminal,result)"
    by (cases "comma_symbolic_round_receipt p (Comma_Entry 1 0 x)") auto
  have guarded: "comma_guard_round_result result = Comma_Guarded_Stop 0 (Comma_Terminal_Fork a)"
    using comma_source_writer_decade_atom[OF offset, of p] action receipt by simp
  have result: "result = Comma_Round_Fork a 0" by (rule comma_guard_round_fork_exact[OF guarded])
  have admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using offset by simp
  have physical: "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value p terminal)"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] receipt by simp
  have order: "comma_large_children (comma_sector_number terminal) p (comma_chart_value p terminal) =
      [comma_boundary_value (Comma_N,a,p mod 924) p,
       comma_boundary_value (Comma_Z,a,p mod 924) p]"
    using comma_symbolic_round_fork_order[OF exponent admitted,
      where elapsed=elapsed and terminal=terminal and a=a and delta=0]
      receipt result
    by (simp add: comma_boundary_value_def comma_near_boundary_def comma_zero_boundary_def)
  note exact = receipt[unfolded result]
  show thesis by (rule that[OF exact physical order])
qed

ML \<open>
  val checked = @{thms comma_m204_source_fork_class_check_exact comma_guard_round_fork_exact
    comma_source_atom_fork_order};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Typed source fork classes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in source fork classes";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped source fork classes" else ();
\<close>

end
