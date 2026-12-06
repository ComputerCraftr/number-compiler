theory Comma_CRT_Summary_Interface
  imports Comma_Decade_Orbit.Comma_Decade_Orbit_Summary
begin

text \<open>These equations specify the complete output of a symbolic decade
summary. The clock tuple is an input to the graph. Crossings retain the
absolute phase through addition before the four residues are selected.
The summary height is the number of decade crossings and the terminal
retains the complete fork label or landmine.\<close>

type_synonym comma_summary_clock = "nat \<times> nat \<times> nat \<times> nat"

definition comma_summary_clock_of :: "nat \<Rightarrow> comma_summary_clock" where
  "comma_summary_clock_of p = (p mod 4, p mod 3, p mod 7, p mod 11)"

definition comma_summary_clock_admitted :: "comma_summary_clock \<Rightarrow> bool" where
  "comma_summary_clock_admitted c \<longleftrightarrow>
    fst c < 4 \<and> fst (snd c) < 3 \<and> fst (snd (snd c)) < 7 \<and> snd (snd (snd c)) < 11"

lemma comma_summary_clock_of_admitted [simp]:
  "comma_summary_clock_admitted (comma_summary_clock_of p)"
  by (simp add: comma_summary_clock_admitted_def comma_summary_clock_of_def)

lemma comma_summary_clock_succ:
  "comma_summary_clock_of (Suc p) =
    ((p mod 4 + 1) mod 4, (p mod 3 + 1) mod 3,
     (p mod 7 + 1) mod 7, (p mod 11 + 1) mod 11)"
  by (simp add: comma_summary_clock_of_def mod_Suc_eq)

lemma comma_summary_clock_924:
  "comma_summary_clock_of (p mod 924) = comma_summary_clock_of p"
  by (simp add: comma_summary_clock_of_def mod_mod_cancel)

definition comma_summary_clock_next :: "comma_summary_clock \<Rightarrow> comma_summary_clock" where
  "comma_summary_clock_next c =
    ((fst c + 1) mod 4, (fst (snd c) + 1) mod 3,
     (fst (snd (snd c)) + 1) mod 7, (snd (snd (snd c)) + 1) mod 11)"

lemma comma_summary_clock_next_exact:
  "comma_summary_clock_next (comma_summary_clock_of r) =
    comma_summary_clock_of ((r + 1) mod 924)"
  by (simp add: comma_summary_clock_next_def comma_summary_clock_of_def
      mod_add_left_eq mod_mod_cancel mod_Suc_eq)


lemma comma_summary_clock_advance:
  "(comma_summary_clock_next ^^ k) (comma_summary_clock_of p) =
    comma_summary_clock_of (p + k)"
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  then show ?case
    by (simp add: funpow_Suc_right comma_summary_clock_next_exact
      comma_summary_clock_924 add.assoc)
qed

datatype comma_summary_control =
    Comma_Summary_Cross nat
  | Comma_Summary_Stop comma_decade_terminal
  | Comma_Summary_Invalid

fun comma_project_summary_control :: "comma_decade_outcome \<Rightarrow> comma_summary_control" where
  "comma_project_summary_control (Comma_Decade_Continue (Comma_Decade r x)) =
    Comma_Summary_Cross (comma_offset_representative x)"
| "comma_project_summary_control (Comma_Decade_Fork a 0) =
    Comma_Summary_Stop (Comma_Terminal_Fork a)"
| "comma_project_summary_control (Comma_Decade_Landmine 0) =
    Comma_Summary_Stop Comma_Terminal_Landmine"
| "comma_project_summary_control _ = Comma_Summary_Invalid"

definition comma_graph_summary_height ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow>
    comma_decade_state \<Rightarrow> nat" where
  "comma_graph_summary_height summary s =
    (case s of Comma_Decade r x \<Rightarrow>
      fst (summary (comma_summary_clock_of r) (comma_offset_representative x)))"

definition comma_graph_summary_terminal ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow>
    comma_decade_state \<Rightarrow> comma_decade_terminal" where
  "comma_graph_summary_terminal summary s =
    (case s of Comma_Decade r x \<Rightarrow>
      snd (summary (comma_summary_clock_of r) (comma_offset_representative x)))"

lemma comma_offset_representative_in_list:
  "comma_offset_representative x \<in> set comma_offset_representatives"
  unfolding comma_offset_representative_def
  by (rule nth_mem) (use comma_offset_orbit_bound[of x] in
    \<open>simp add: comma_offset_representatives_def\<close>)

definition comma_summary_graph_step ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> comma_summary_control) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow>
   comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_summary_graph_step control summary c x \<longleftrightarrow>
    (case control c x of
       Comma_Summary_Cross y \<Rightarrow>
         y \<in> set comma_offset_representatives \<and>
         fst (summary c x) = Suc (fst (summary (comma_summary_clock_next c) y)) \<and>
         snd (summary c x) = snd (summary (comma_summary_clock_next c) y)
     | Comma_Summary_Stop terminal \<Rightarrow>
         summary c x = (0, terminal)
     | Comma_Summary_Invalid \<Rightarrow> False)"

definition comma_summary_graph_state_region ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    comma_decade_state \<Rightarrow> bool" where
  "comma_summary_graph_state_region region s =
    (case s of Comma_Decade r x \<Rightarrow>
      region (comma_summary_clock_of r) (comma_offset_representative x))"

text \<open>The control producer composes local Entry and Near actions in
physical chart order. It stops at the first reflected sector crossing or
terminal event, retaining the exact fork label and chart offset. The ordinary
round measure proves termination from the action, rather than an iteration
limit or retained occurrence history.\<close>

function comma_summary_chart_control ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_round_result" where
  "comma_summary_chart_control residue position =
    (case comma_finite_step (residue mod 924) position of
       Comma_Next target \<Rightarrow>
         if comma_round_crossing position target then Comma_Round_Cross target
         else comma_summary_chart_control residue target
     | Comma_Fork a delta \<Rightarrow> Comma_Round_Fork a delta
     | Comma_Landmine delta \<Rightarrow> Comma_Round_Landmine delta
     | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"
  by pat_completeness auto
termination
  by (relation "measure (comma_round_measure \<circ> snd)")
    (auto intro: comma_round_next_decreases)

lemma comma_summary_chart_control_refines:
  "comma_summary_chart_control r position = snd (snd (comma_round_close r position))"
proof (induction r position rule: comma_summary_chart_control.induct)
  case (1 r position)
  note chart = comma_summary_chart_control.simps[of r position]
  note close = comma_round_close.simps[of r position]
  show ?case
  proof (cases "comma_finite_step (r mod 924) position")
    case (Comma_Next target)
    show ?thesis
    proof (cases "comma_round_crossing position target")
      case True
      show ?thesis using chart close
        by (simp only: Comma_Next comma_finite_move.case True if_True prod.sel)
    next
      case False
      have ih: "comma_summary_chart_control r target = snd (snd (comma_round_close r target))"
        using "1.IH" Comma_Next False by blast
      obtain k u event where tail: "comma_round_close r target = (k,u,event)"
        by (cases "comma_round_close r target") auto
      show ?thesis using chart close
        by (simp only: Comma_Next comma_finite_move.case False if_False
          ih tail Let_def prod.case prod.sel)
    qed
  qed (use chart close in
    \<open>auto simp only: comma_finite_move.case prod.sel\<close>)+
qed

definition comma_summary_chart_decade_control :: "nat \<Rightarrow> nat \<Rightarrow> comma_summary_control" where
  "comma_summary_chart_decade_control r x =
    comma_project_summary_control
      (comma_decade_decode r (comma_summary_chart_control r (Comma_Entry 1 0 x)))"

lemma comma_summary_chart_decade_control_exact:
  "comma_summary_chart_decade_control r x =
    comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
proof -
  obtain n t result where close:
    "comma_round_close r (Comma_Entry 1 0 x) = (n,t,result)"
    by (cases "comma_round_close r (Comma_Entry 1 0 x)") auto
  show ?thesis
    by (simp only: comma_summary_chart_decade_control_def
      comma_summary_chart_control_refines comma_decade_control.simps
      close prod.sel prod.case)
qed

text \<open>The checker establishes a single graph recurrence for every clock
valuation and representative, plus the source-derived local control equation.
The theorem below then supplies the existing exact-summary consumer.\<close>

theorem comma_summary_graph_recurrence_on_region:
  fixes region :: "comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool"
  assumes control:
      "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        region (comma_summary_clock_of r) x \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and recurrence:
      "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        region c x \<Longrightarrow>
        comma_summary_graph_step control summary c x"
    and in_region: "comma_summary_graph_state_region region s"
    and admitted: "comma_decade_admitted s"
  shows "comma_decade_summary_step (comma_graph_summary_height summary)
    (comma_graph_summary_terminal summary) s"
proof -
  obtain r x where state: "s = Comma_Decade r x" by (cases s) auto
  have bounds: "r < 924" "x \<le> 90" using admitted by (simp_all add: state)
  let ?y = "comma_offset_representative x"
  have y: "?y \<in> set comma_offset_representatives"
    by (rule comma_offset_representative_in_list)
  have y_bound: "?y \<le> 90" by (rule comma_offset_representative_admitted(1))
  have in_region_y: "region (comma_summary_clock_of r) ?y"
    using in_region by (simp add: state comma_summary_graph_state_region_def)
  have equal_control: "comma_decade_control (Comma_Decade r x) =
      comma_decade_control (Comma_Decade r ?y)"
    by (rule comma_decade_control_orbit_representative[OF bounds(2)])
  have graph: "comma_summary_graph_step control summary (comma_summary_clock_of r) ?y"
    by (rule recurrence[OF comma_summary_clock_of_admitted y in_region_y])
  have matching: "control (comma_summary_clock_of r) ?y =
      comma_project_summary_control (comma_decade_control (Comma_Decade r ?y))"
    by (rule control[OF bounds(1) y in_region_y])
  have valid: "comma_decade_admitted (Comma_Decade r x)"
    using bounds by simp
  have helix: "\<And>r' x'. comma_decade_control (Comma_Decade r x) =
      Comma_Decade_Continue (Comma_Decade r' x') \<Longrightarrow>
      r' = (r + 1) mod 924 \<and> x' \<le> 90"
    using comma_decade_continue_helix[OF valid] by blast
  have terminal: "\<And>a d. comma_decade_control (Comma_Decade r x) =
      Comma_Decade_Fork a d \<Longrightarrow> d = 0"
    "\<And>d. comma_decade_control (Comma_Decade r x) =
      Comma_Decade_Landmine d \<Longrightarrow> d = 0"
    using comma_decade_terminal_delta[OF valid] by blast+
  show ?thesis
    using graph matching equal_control bounds y_bound helix terminal
    by (cases "comma_decade_control (Comma_Decade r x)";
      auto simp: state comma_summary_graph_step_def comma_decade_summary_step_def
        comma_decade_summary_step_for_def comma_graph_summary_height_def
        comma_graph_summary_terminal_def comma_summary_clock_next_exact
        split: comma_decade_state.splits nat.splits)
qed

theorem comma_summary_graph_recurrence:
  assumes control:
      "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and recurrence:
      "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        comma_summary_graph_step control summary c x"
    and admitted: "comma_decade_admitted s"
  shows "comma_decade_summary_step (comma_graph_summary_height summary)
    (comma_graph_summary_terminal summary) s"
proof -
  have control_region:
    "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
      (\<lambda>_ _. True) (comma_summary_clock_of r) x \<Longrightarrow>
      control (comma_summary_clock_of r) x =
        comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    by (rule control) simp
  have recurrence_region:
    "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
      x \<in> set comma_offset_representatives \<Longrightarrow>
      (\<lambda>_ _. True) c x \<Longrightarrow> comma_summary_graph_step control summary c x"
    by (rule recurrence) simp
  have in_region: "comma_summary_graph_state_region (\<lambda>_ _. True) s"
    by (cases s) (simp add: comma_summary_graph_state_region_def)
  show ?thesis
    by (rule comma_summary_graph_recurrence_on_region
      [where region="\<lambda>_ _. True", OF control_region recurrence_region in_region admitted])
qed

theorem comma_summary_graph_exact:
  assumes "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        comma_summary_graph_step control summary c x"
    and "comma_decade_admitted s"
  shows "comma_decade_exact_summary s
    (comma_graph_summary_height summary s) (comma_graph_summary_terminal summary s)"
  by (rule comma_decade_summary_recurrence_sound[OF
    comma_summary_graph_recurrence[OF assms(1,2)] assms(3)])


ML \<open>
  val checked = @{thms comma_summary_clock_of_admitted comma_summary_clock_succ
    comma_summary_clock_924 comma_summary_clock_next_exact comma_summary_clock_advance
    comma_offset_representative_in_list comma_summary_chart_control_refines
    comma_summary_chart_decade_control_exact comma_summary_graph_recurrence_on_region
    comma_summary_graph_recurrence comma_summary_graph_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT chart and summary certificate" checked;
\<close>

end
