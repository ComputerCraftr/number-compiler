theory Comma_Representative_Summary
  imports Comma_Decade_Orbit.Comma_Decade_Orbit_Summary
begin

text \<open>The exact summary observes ordered crossing count and terminal event.
The normalized candidate is consulted on both the source and receiving states.
This generic proof carries no claim that an unexamined candidate table is valid.\<close>

fun comma_summary_orbit_state :: "comma_decade_state \<Rightarrow> comma_decade_state" where
  "comma_summary_orbit_state (Comma_Decade r x) =
    Comma_Decade r (comma_offset_representative x)"

lemma comma_offset_representative_idempotent [simp]:
  "comma_offset_representative (comma_offset_representative x) = comma_offset_representative x"
proof -
  have orbit: "comma_offset_orbit (comma_offset_representative x) = comma_offset_orbit x"
    by (rule comma_offset_representative_admitted(2))
  have "comma_offset_representatives ! comma_offset_orbit (comma_offset_representative x) =
    comma_offset_representatives ! comma_offset_orbit x"
    by (simp only: orbit)
  then show ?thesis by (simp only: comma_offset_representative_def[THEN sym])
qed

lemma comma_offset_representative_in_list:
  "comma_offset_representative x \<in> set comma_offset_representatives"
proof -
  have len: "length comma_offset_representatives = 46"
    by (simp add: comma_offset_representatives_def)
  have "comma_offset_orbit x < length comma_offset_representatives"
    using comma_offset_orbit_bound[of x] by (simp only: len)
  then show ?thesis unfolding comma_offset_representative_def by (rule nth_mem)
qed

lemma comma_exact_summary_representative_iff:
  assumes phase: "r < 924" and offset: "x \<le> 90"
  shows "comma_decade_exact_summary (Comma_Decade r x) h label =
    comma_decade_exact_summary (Comma_Decade r (comma_offset_representative x)) h label"
proof -
  have target: "comma_offset_representative x \<le> 90"
    by (rule comma_offset_representative_admitted(1))
  have same: "comma_offset_orbit x = comma_offset_orbit (comma_offset_representative x)"
    by (simp only: comma_offset_representative_admitted(2))
  show ?thesis
    using comma_semantic_future_exact_summary_orbit_transport[OF phase offset target same]
      comma_semantic_future_exact_summary_orbit_transport[OF phase target offset same[symmetric]]
    by blast
qed

text \<open>Both candidates are read from a representative, including a
continuing transition's receiving coordinate. Neither equality between
redundant table cells nor equality of arbitrary external labels is assumed.\<close>

theorem comma_representative_summary_recurrence_sound:
  assumes representative: "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
    comma_decade_summary_step
      (h \<circ> comma_summary_orbit_state) (label \<circ> comma_summary_orbit_state)
      (Comma_Decade r x)"
    and admitted: "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (h (comma_summary_orbit_state s))
    (label (comma_summary_orbit_state s))"
proof -
  have recurrence: "\<And>q. comma_decade_admitted q \<Longrightarrow>
    comma_decade_summary_step
      (h \<circ> comma_summary_orbit_state) (label \<circ> comma_summary_orbit_state) q"
  proof -
    fix q assume valid: "comma_decade_admitted q"
    obtain r x where q: "q = Comma_Decade r x" by (cases q) auto
    from valid have r: "r < 924" and x: "x \<le> 90" by (simp_all add: q)
    have step: "comma_decade_summary_step
        (h \<circ> comma_summary_orbit_state) (label \<circ> comma_summary_orbit_state)
        (Comma_Decade r (comma_offset_representative x))"
      by (rule representative[OF r comma_offset_representative_in_list])
    have transport: "comma_decade_summary_step
        (h \<circ> comma_summary_orbit_state) (label \<circ> comma_summary_orbit_state)
        (Comma_Decade r x) =
      comma_decade_summary_step
        (h \<circ> comma_summary_orbit_state) (label \<circ> comma_summary_orbit_state)
        (Comma_Decade r (comma_offset_representative x))"
      by (simp only: comma_decade_summary_step_def comma_decade_summary_step_for_def
          comma_decade_control_orbit_representative[OF x] comp_apply
          comma_summary_orbit_state.simps comma_offset_representative_idempotent)
    show "comma_decade_summary_step
        (h \<circ> comma_summary_orbit_state) (label \<circ> comma_summary_orbit_state) q"
      using step transport by (simp only: q)
  qed
  show ?thesis
    using comma_decade_summary_recurrence_sound[OF recurrence admitted]
    by (simp only: comp_apply)
qed

ML \<open>
  val published = @{thms comma_offset_representative_idempotent
    comma_offset_representative_in_list comma_exact_summary_representative_iff
    comma_representative_summary_recurrence_sound};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "representative source recurrence" published;
\<close>

end
