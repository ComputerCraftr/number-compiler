theory Comma_Source_Round_Guards
  imports Comma_Source_Clock_Partition
begin

unbundle bit_operations_syntax

text \<open>
A symbolic round intersects the receiving phase support with the current
program's local clock. Each surviving guard either follows a strictly
decreasing sector transition or returns the ordered round result.
\<close>

fun comma_guard_terminal :: "comma_phase_program_step \<Rightarrow> comma_round_result" where
  "comma_guard_terminal (Comma_Program_Exit target shift) =
    Comma_Round_Cross (comma_shift_position shift target)"
| "comma_guard_terminal (Comma_Program_Fork a shift) = Comma_Round_Fork a shift"
| "comma_guard_terminal (Comma_Program_Landmine shift) = Comma_Round_Landmine shift"
| "comma_guard_terminal _ = Comma_Round_Invalid"

function comma_guarded_round_rows ::
  "comma_semantic_port_program \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
     (nat \<times> comma_round_result) list"
where
  "comma_guarded_round_rows program shift support =
    concat (map (\<lambda>slot.
      let guard = support AND comma_guard_residue (comma_guard_program_period program) slot
      in if guard=0 then [] else
        (case comma_phase_program_step_at program slot shift of
          Comma_Program_Goto child child_shift \<Rightarrow>
            comma_guarded_round_rows child child_shift guard
        | terminal \<Rightarrow> [(guard, comma_guard_terminal terminal)]))
      [0..<comma_guard_program_period program])"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(program,shift,support). 9-comma_phase_program_sector program)")
    (auto intro: comma_phase_program_step_goto_decreases_from_packet
      comma_phase_program_step_goto_structural)

declare comma_guarded_round_rows.simps [simp del]

lemma comma_guarded_round_rows_support:
  assumes member: "(g, out) \<in> set (comma_guarded_round_rows program shift support)"
    and active: "bit g i"
  shows "bit support i"
  using member active
proof (induction program shift support arbitrary: g out i
    rule: comma_guarded_round_rows.induct)
  case (1 program shift support)
  from "1.prems"(1) obtain slot where
    slot: "slot \<in> set [0..<comma_guard_program_period program]"
    and row: "(g,out) \<in> set (
      let guard = support AND comma_guard_residue (comma_guard_program_period program) slot
      in if guard=0 then [] else
        (case comma_phase_program_step_at program slot shift of
          Comma_Program_Goto child child_shift \<Rightarrow>
            comma_guarded_round_rows child child_shift guard
        | terminal \<Rightarrow> [(guard, comma_guard_terminal terminal)]))"
    by (subst (asm) comma_guarded_round_rows.simps) auto
  let ?guard = "support AND comma_guard_residue (comma_guard_program_period program) slot"
  have nonzero: "?guard \<noteq> 0" using row by (auto simp: Let_def split: if_splits)
  have "bit ?guard i"
  proof (cases "comma_phase_program_step_at program slot shift")
    case (Comma_Program_Goto child child_shift)
    have "(g,out) \<in> set (comma_guarded_round_rows child child_shift ?guard)"
      using row nonzero Comma_Program_Goto by (simp add: Let_def)
    with "1.IH" slot nonzero Comma_Program_Goto "1.prems"(2) show ?thesis
      by metis
  qed (use row "1.prems"(2) in \<open>auto simp: Let_def split: if_splits\<close>)
  then show ?case by (simp add: bit_and_iff)
qed

lemma comma_guarded_round_rows_point:
  assumes phase: "phase < 924"
  shows "((\<exists>g. (g, out) \<in> set (comma_guarded_round_rows program shift support)
             \<and> bit g phase) =
          (bit support phase \<and> out = comma_semantic_phase_program_round phase program shift))"
proof (induction program shift support rule: comma_guarded_round_rows.induct)
  case (1 program shift support)
  let ?T = "comma_guard_program_period program"
  let ?slot = "phase mod ?T"
  let ?guard = "\<lambda>s. support AND comma_guard_residue ?T s"
  let ?step = "\<lambda>s. comma_phase_program_step_at program s shift"
  let ?rows = "\<lambda>s. if ?guard s = 0 then [] else
     (case ?step s of Comma_Program_Goto child child_shift \<Rightarrow>
        comma_guarded_round_rows child child_shift (?guard s)
      | terminal \<Rightarrow> [(?guard s, comma_guard_terminal terminal)])"
  have bound: "?slot < ?T" by (simp add: comma_guard_program_clock)
  have step: "?step phase = ?step ?slot" by (rule comma_guard_select_local_port)
  have rows: "comma_guarded_round_rows program shift support =
    concat (map ?rows [0..<?T])"
    by (subst comma_guarded_round_rows.simps) (simp only: Let_def)
  have row_guard: "bit (?guard s) phase"
    if member: "(g, out) \<in> set (?rows s)" and active: "bit g phase" for g s
  proof (cases "?step s")
    case (Comma_Program_Goto child child_shift)
    have "(g,out) \<in> set (comma_guarded_round_rows child child_shift (?guard s))"
      using member Comma_Program_Goto by (auto split: if_splits)
    from comma_guarded_round_rows_support[OF this active] show ?thesis .
  qed (use member active in \<open>auto split: if_splits\<close>)
  have only_slot: "s = ?slot"
    if in_range: "s < ?T" and member: "(g,out) \<in> set (?rows s)"
      and active: "bit g phase" for s g
    using row_guard[OF member active] comma_guard_residue_bit[OF comma_guard_program_clock phase in_range]
    by (simp add: bit_and_iff)
  have reduce: "(\<exists>g. (g,out) \<in> set (comma_guarded_round_rows program shift support)
                  \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set (?rows ?slot) \<and> bit g phase)"
  proof
    assume "\<exists>g. (g,out) \<in> set (comma_guarded_round_rows program shift support)
      \<and> bit g phase"
    then obtain g where member: "(g,out) \<in> set (comma_guarded_round_rows program shift support)"
      and active: "bit g phase" by blast
    from member[unfolded rows set_concat set_map] obtain s
      where slot: "s \<in> set [0..<?T]" and local_row: "(g,out) \<in> set (?rows s)"
      by blast
    from slot have "s < ?T" by simp
    from only_slot[OF this local_row active] local_row active
    show "\<exists>g. (g,out) \<in> set (?rows ?slot) \<and> bit g phase" by blast
  next
    assume "\<exists>g. (g,out) \<in> set (?rows ?slot) \<and> bit g phase"
    then obtain g where local_row: "(g,out) \<in> set (?rows ?slot)" and active: "bit g phase"
      by blast
    from bound have "?slot \<in> set [0..<?T]" by simp
    then have listed: "?rows ?slot \<in> set (map ?rows [0..<?T])"
      unfolding set_map by (rule imageI)
    have "(g,out) \<in> set (comma_guarded_round_rows program shift support)"
      unfolding rows set_concat by (rule UN_I[where B=set, OF listed local_row])
    with active show "\<exists>g. (g,out) \<in> set (comma_guarded_round_rows program shift support)
      \<and> bit g phase" by blast
  qed
  have active: "bit (?guard ?slot) phase = bit support phase"
    by (simp add: bit_and_iff comma_guard_residue_bit[OF comma_guard_program_clock phase bound])
  have result: "comma_semantic_phase_program_round phase program shift =
    (case ?step ?slot of Comma_Program_Goto child child_shift \<Rightarrow>
       comma_semantic_phase_program_round phase child child_shift
     | Comma_Program_Exit target target_shift \<Rightarrow>
       Comma_Round_Cross (comma_shift_position target_shift target)
     | Comma_Program_Fork a target_shift \<Rightarrow> Comma_Round_Fork a target_shift
     | Comma_Program_Landmine target_shift \<Rightarrow> Comma_Round_Landmine target_shift
     | Comma_Program_Invalid \<Rightarrow> Comma_Round_Invalid)"
    using comma_semantic_phase_program_round_unfold[of phase program shift]
    by (simp only: step)
  have local_exact: "(\<exists>g. (g,out) \<in> set (?rows ?slot) \<and> bit g phase) =
      (bit support phase \<and> out = comma_semantic_phase_program_round phase program shift)"
  proof (cases "?guard ?slot = 0")
    case True
    then have "\<not> bit support phase" using active by simp
    with True show ?thesis by simp
  next
    case False
    show ?thesis
    proof (cases "?step ?slot")
      case (Comma_Program_Goto child child_shift)
      have recursion: "(\<exists>g. (g,out) \<in> set
        (comma_guarded_round_rows child child_shift (?guard ?slot)) \<and> bit g phase) =
        (bit (?guard ?slot) phase \<and>
          out = comma_semantic_phase_program_round phase child child_shift)"
      proof -
        have in_slots: "?slot \<in> set [0..<?T]" using bound by simp
        show ?thesis by (rule "1.IH"[OF in_slots refl False Comma_Program_Goto])
      qed
      show ?thesis unfolding result using False Comma_Program_Goto active recursion
        by simp
    qed (simp_all add: result False active, blast+)
  qed
  show ?case using reduce local_exact by (rule trans)
qed

ML \<open>
  val checked = @{thms comma_guarded_round_rows_support comma_guarded_round_rows_point};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "unexpected oracle in source round guards";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped source round guards" else ();
\<close>
end
