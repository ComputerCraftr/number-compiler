theory Comma_CRT_Selector_Clock_Bridge
  imports Comma_CRT_Summary_Interface.Comma_CRT_Summary_Interface
    Comma_CRT_Selector_Coverage.Comma_CRT_Selector_Coverage
begin

text \<open>The record is only a change of representation: the signed CRT
projections and the source selector remain the existing definitions.\<close>

definition comma_crt_clock_record :: "comma_summary_clock \<Rightarrow> comma_cyclotomic_clock" where
  "comma_crt_clock_record c = (case c of (a,b,d,e) \<Rightarrow>
    \<lparr>comma_clock_mod4 = a, comma_clock_mod3 = b,
      comma_clock_mod7 = d, comma_clock_mod11 = e\<rparr>)"

lemma comma_crt_clock_record_of [simp]:
  "comma_crt_clock_record (comma_summary_clock_of r) = comma_cyclotomic_clock_of r"
  by (simp add: comma_crt_clock_record_def comma_summary_clock_of_def
    comma_cyclotomic_clock_of_def)

lemma comma_crt_tuple_selector_source:
  assumes "P \<in> comma_cycle_displacements"
  shows "comma_crt_entry_selector P (comma_crt_clock_record (comma_summary_clock_of r)) shift =
    comma_power_residue P (r + shift)"
  by (simp add: comma_crt_entry_selector_exact[OF assms])

text \<open>A selector of period six, 22 or 28 uses coordinate zero and
one further coordinate; period three needs only coordinate one, period two
only coordinate zero, and period one none. The equalities below are sufficient
on any guarded tuple, including tuples not obtained from a natural phase.\<close>

definition comma_crt_selector_agrees ::
    "nat \<Rightarrow> comma_summary_clock \<Rightarrow> comma_summary_clock \<Rightarrow> bool" where
  "comma_crt_selector_agrees T c d \<longleftrightarrow>
    (if T = 1 then True
     else if T = 2 then comma_crt_axis c 0 = comma_crt_axis d 0
     else if T = 3 then comma_crt_axis c 1 = comma_crt_axis d 1
     else if T = 6 then comma_crt_axis c 0 = comma_crt_axis d 0 \<and>
       comma_crt_axis c 1 = comma_crt_axis d 1
     else if T = 22 then comma_crt_axis c 0 = comma_crt_axis d 0 \<and>
       comma_crt_axis c 3 = comma_crt_axis d 3
     else if T = 28 then comma_crt_axis c 0 = comma_crt_axis d 0 \<and>
       comma_crt_axis c 2 = comma_crt_axis d 2
     else False)"


lemma comma_crt_record_axes:
  "comma_clock_mod4 (comma_crt_clock_record c) = comma_crt_axis c 0"
  "comma_clock_mod3 (comma_crt_clock_record c) = comma_crt_axis c 1"
  "comma_clock_mod7 (comma_crt_clock_record c) = comma_crt_axis c 2"
  "comma_clock_mod11 (comma_crt_clock_record c) = comma_crt_axis c 3"
  by (cases c; simp_all add: comma_crt_clock_record_def comma_crt_axis_def split: prod.splits)+

lemma comma_crt_tuple_selector_cong:
  assumes period: "comma_short_period P \<in> {1,2,3,6,22,28}"
    and agree: "comma_crt_selector_agrees (comma_short_period P) c d"
  shows "comma_crt_entry_selector P (comma_crt_clock_record c) shift =
    comma_crt_entry_selector P (comma_crt_clock_record d) shift"
proof -
  let ?T = "comma_short_period P"
  have phases:
    "comma_cyclotomic_phase (comma_crt_clock_record c) ?T shift =
      comma_cyclotomic_phase (comma_crt_clock_record d) ?T shift"
    using period agree
    by (elim insertE singletonE; simp add: comma_crt_selector_agrees_def
      comma_crt_record_axes comma_cyclotomic_phase_def)
  show ?thesis by (simp add: comma_crt_entry_selector_def phases)
qed

lemma comma_crt_tuple_selector_guard_constant:
  assumes period: "comma_short_period P \<in> {1,2,3,6,22,28}"
    and guard: "\<And>c. c \<in> G \<Longrightarrow> comma_crt_selector_agrees (comma_short_period P) c anchor"
    and at_anchor: "comma_crt_entry_selector P (comma_crt_clock_record anchor) shift = residue"
  shows "\<forall>c\<in>G. comma_crt_entry_selector P (comma_crt_clock_record c) shift = residue"
  using comma_crt_tuple_selector_cong[OF period] guard at_anchor by blast

definition comma_crt_selector_clock ::
  "nat \<Rightarrow> comma_summary_clock \<Rightarrow> comma_summary_clock" where
  "comma_crt_selector_clock T c =
    (if T \<in> {2,6,22} then (fst c mod 2,snd c) else c)"

lemma comma_crt_difference_parity:
  "(int (a mod 2) - int b) mod 2 = (int a - int b) mod 2"
  by (simp add: zmod_int mod_diff_left_eq)

lemma comma_crt_selector_clock_read:
  "comma_crt_entry_selector P (comma_crt_clock_record
    (comma_crt_selector_clock (comma_short_period P) c)) shift =
    comma_crt_entry_selector P (comma_crt_clock_record c) shift"
proof -
  let ?T = "comma_short_period P"
  have phases:
    "comma_cyclotomic_phase (comma_crt_clock_record (comma_crt_selector_clock ?T c)) ?T shift =
      comma_cyclotomic_phase (comma_crt_clock_record c) ?T shift"
  proof (cases "?T \<in> {2,6,22}")
    case True
    then show ?thesis
      by (elim insertE singletonE; cases c; simp add: comma_crt_selector_clock_def
        comma_crt_clock_record_def comma_cyclotomic_phase_def comma_crt_difference_parity
        split: prod.splits)
  next
    case False
    then show ?thesis by (simp add: comma_crt_selector_clock_def)
  qed
  show ?thesis by (simp add: comma_crt_entry_selector_def phases)
qed

lemma comma_crt_tuple_selector_projected_cong:
  assumes order: "comma_short_period P \<in> {1,2,3,6,22,28}"
    and agrees: "comma_crt_selector_agrees (comma_short_period P)
      (comma_crt_selector_clock (comma_short_period P) c)
      (comma_crt_selector_clock (comma_short_period P) d)"
  shows "comma_crt_entry_selector P (comma_crt_clock_record c) shift =
    comma_crt_entry_selector P (comma_crt_clock_record d) shift"
  using comma_crt_tuple_selector_cong[OF order agrees, of shift]
  by (simp only: comma_crt_selector_clock_read)

lemma comma_crt_selector_clock_axes:
  "comma_crt_axis (comma_crt_selector_clock T c) 0 =
    (if T \<in> {2,6,22} then comma_crt_axis c 0 mod 2 else comma_crt_axis c 0)"
  "comma_crt_axis (comma_crt_selector_clock T c) 1 = comma_crt_axis c 1"
  "comma_crt_axis (comma_crt_selector_clock T c) 2 = comma_crt_axis c 2"
  "comma_crt_axis (comma_crt_selector_clock T c) 3 = comma_crt_axis c 3"
  by (cases c; simp_all add: comma_crt_selector_clock_def comma_crt_axis_def split: prod.splits)+

lemma comma_crt_guarded_observation:
  assumes "c \<in> comma_crt_box masks" "i < 4"
    and "\<forall>v\<in>masks ! i. observe v = value"
  shows "observe (comma_crt_axis c i) = value"
  using assms by (auto simp: comma_crt_box_def)

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT selector clock and guarded source equality"
    @{thms comma_crt_clock_record_of comma_crt_tuple_selector_source comma_crt_record_axes
      comma_crt_tuple_selector_cong comma_crt_tuple_selector_guard_constant
      comma_crt_selector_clock_read comma_crt_tuple_selector_projected_cong
      comma_crt_selector_clock_axes comma_crt_guarded_observation};
\<close>

end
