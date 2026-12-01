theory Double_Reverse_Selected_Width
  imports Double_Reverse_Temporal_Refinement.Double_Reverse_Mixed_Adic_Quotient
begin

text \<open>
The selected width action keeps the physical phase as its semantic state.
The selection word is a query projection and is not a source action key.
The admission premise owns the actual source border and the inward carry.
\<close>

lemma double_reverse_selected_width_physical_step:
  assumes canonical: "double_reverse_canonical_source source"
    and long: "4 \<le> length source"
    and edge: "double_reverse_word_border source \<in> double_reverse_closed_border"
  obtains successor inward where
    "inward < 2"
    "double_reverse_canonical_source successor"
    "double_reverse_msf_value successor = double_reverse_T (double_reverse_msf_value source)"
    "double_reverse_word_border successor =
      double_reverse_border_target (double_reverse_word_border source) inward"
    "double_reverse_word_border successor \<in> double_reverse_closed_border"
    "double_reverse_border_phase (double_reverse_word_border successor) =
      (double_reverse_border_phase (double_reverse_word_border source) + 1) mod 4"
    "decimal_digit_count (double_reverse_msf_value successor) =
      decimal_digit_count (double_reverse_msf_value source) +
        double_reverse_outer_growth (double_reverse_border_phase (double_reverse_word_border source))"
proof -
  obtain a b interior y z where shape: "source = [a,b] @ interior @ [y,z]"
    by (rule double_reverse_word_four_split[OF long]) blast
  have border: "double_reverse_word_border source = (a,b,y,z)"
    by (simp add: double_reverse_word_border_def shape)
  have member: "(a,b,y,z) \<in> double_reverse_closed_border"
    using edge border by simp
  obtain successor inward where admitted: "inward < 2"
    "double_reverse_canonical_source successor"
    "double_reverse_msf_value successor = double_reverse_T (double_reverse_msf_value source)"
    "double_reverse_word_border successor = double_reverse_border_target (a,b,y,z) inward"
    using double_reverse_canonical_successor_border[OF shape canonical member] by blast
  have closed: "double_reverse_word_border successor \<in> double_reverse_closed_border"
    using double_reverse_closed_border_ingress_closed[OF member admitted(1)] admitted(4) by simp
  have phase: "double_reverse_border_phase (double_reverse_word_border successor) =
      (double_reverse_border_phase (double_reverse_word_border source) + 1) mod 4"
    using double_reverse_closed_border_phase_step[OF member admitted(1)] admitted(4) border by simp
  have last: "last source = z" using shape by simp
  have growth: "threshold5_digit z = double_reverse_outer_growth (double_reverse_border_phase (a,b,y,z))"
    using double_reverse_closed_border_growth_matches_mixed_clock[OF member]
    by (simp add: double_reverse_border_width_growth_def threshold5_digit_def)
  have width: "decimal_digit_count (double_reverse_msf_value successor) =
      decimal_digit_count (double_reverse_msf_value source) +
        double_reverse_outer_growth (double_reverse_border_phase (double_reverse_word_border source))"
    using double_reverse_canonical_source_step_width[OF canonical]
      double_reverse_canonical_source_word_width[OF canonical] admitted(3) border last growth by simp
  show thesis using that[OF admitted(1,2,3) _ closed phase width] admitted(4) border by simp
qed

lemma double_reverse_selected_width_bisimulation:
  assumes left: "left \<in> double_reverse_closed_border"
    and right: "right \<in> double_reverse_closed_border"
    and phase: "double_reverse_border_phase left = double_reverse_border_phase right"
    and inward: "u < 2" "v < 2"
  shows "double_reverse_border_width_growth left = double_reverse_border_width_growth right"
    and "double_reverse_border_phase (double_reverse_border_target left u) =
      double_reverse_border_phase (double_reverse_border_target right v)"
    and "double_reverse_border_target left u \<in> double_reverse_closed_border"
    and "double_reverse_border_target right v \<in> double_reverse_closed_border"
  using double_reverse_closed_border_growth_matches_mixed_clock[OF left]
    double_reverse_closed_border_growth_matches_mixed_clock[OF right]
    double_reverse_closed_border_phase_step[OF left inward(1)]
    double_reverse_closed_border_phase_step[OF right inward(2)]
    double_reverse_closed_border_ingress_closed[OF left inward(1)]
    double_reverse_closed_border_ingress_closed[OF right inward(2)] phase by simp_all

fun double_reverse_selected_width_action :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "double_reverse_selected_width_action [] phase = (phase mod 4, 0)"
| "double_reverse_selected_width_action (selected#tail) phase =
    (case double_reverse_selected_width_action tail ((phase+1) mod 4) of
       (successor, weight) \<Rightarrow>
         (successor, (weight + (if selected then double_reverse_outer_growth phase else 0)) mod 9))"

lemma double_reverse_selected_width_action_bounds:
  "snd (double_reverse_selected_width_action word phase) < 9"
  by (induction word arbitrary: phase) (auto split: prod.splits)

lemma double_reverse_selected_width_action_compose:
  assumes phase: "phase < 4"
  shows "double_reverse_selected_width_action (first @ second) phase =
    (case double_reverse_selected_width_action first phase of
       (middle, amount) \<Rightarrow>
         (case double_reverse_selected_width_action second middle of
            (successor, extra) \<Rightarrow> (successor,(amount+extra) mod 9)))"
  using phase
proof (induction first arbitrary: phase)
  case Nil
  then show ?case using double_reverse_selected_width_action_bounds[of second phase] by (auto split: prod.splits)
next
  case (Cons selected first)
  have next_phase: "(phase+1) mod 4 < 4" by simp
  show ?case using Cons.IH[OF next_phase]
    by (simp add: mod_add_left_eq mod_add_right_eq add.assoc add.commute add.left_commute
        split: prod.splits)
qed

lemma double_reverse_growth_word_observes_order:
  "map double_reverse_outer_growth [0,1,2,3] = [1,0,0,1]"
  "map double_reverse_outer_growth [1,2,3,0] = [0,0,1,1]"
  "map double_reverse_outer_growth [2,3,0,1] = [0,1,1,0]"
  "map double_reverse_outer_growth [3,0,1,2] = [1,1,0,0]"
  by (simp_all add: double_reverse_outer_growth_def)

ML \<open>
  val checked = @{thms double_reverse_selected_width_physical_step
    double_reverse_selected_width_bisimulation double_reverse_selected_width_action_compose
    double_reverse_growth_word_observes_order};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Selected 2rev10 width used an untrusted proof";
\<close>

end
