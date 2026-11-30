theory Antihydra_Literal_Suffix
  imports Antihydra_Macro_Grammar
begin

text \<open>The interval at the end of suffix V leaves the B head on the
separator for an even source and on the adjacent mark for an odd source.
These lemmas check the following literal writes and halt boundary.\<close>


definition suffix_v_exit ::
  "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "suffix_v_exit s a k e c \<longleftrightarrow>
     ah_control c = StateB \<and> \<not> ah_halted c \<and>
     ah_head c = s+int e \<and>
     ah_ones c = {i. s-int a \<le> i \<and> i < s} \<union>
       {i. s+1 \<le> i \<and> i \<le> s+int e} \<union>
       {i. s+2+int e \<le> i \<and> i \<le> s+3*int k+int e+1}"


lemma suffix_v_exit_of_west:
  assumes "0 < k"
    "ah_sweep_west_shape s a (s+2+int e) (k-1) c"
  shows "suffix_v_exit s a k e c"
proof -
  have eq: "int (3*(k-1)) = 3*int k-3"
  proof -
    have one: "1 \<le> k" using assms(1) by simp
    have "int (k-1) = int k-1" using of_nat_diff[OF one] by simp
    then show ?thesis by simp
  qed
  have natural_bound: "3 \<le> k*3" using assms(1) by linarith
  have eq2: "int (k*3-3) = int k*3-3"
    using of_nat_diff[OF natural_bound] by simp
  have middle:
    "{i::int. s < i \<and> i \<le> s+int e} =
     {i. s+1 \<le> i \<and> i \<le> s+int e}"
    by (rule set_eqI; auto; linarith)
  show ?thesis using assms(2) middle
    by (simp add: ah_sweep_west_shape_def suffix_v_exit_def eq eq2 algebra_simps)
qed

lemma odd_v_live_turn:
  assumes exit: "suffix_v_exit s a k 1 c" and a: "0 < a"
  defines "d \<equiv> ah_step (ah_step (ah_step c))"
  shows "literal_replay [PB1, PE0, PF1] c = Some d"
    "\<not> ah_halted d"
    "ah_control d = StateA"
    "ah_head d = s"
    "ah_ones d = {i. s-int a \<le> i \<and> i < s-1} \<union>
       {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
proof -
  have shape: "ah_control c = StateB" "\<not> ah_halted c"
    "ah_head c = s+1"
    using exit by (simp_all add: suffix_v_exit_def)
  have singleton: "{i::int. s+1 \<le> i \<and> i \<le> s+1} = {s+1}"
    by auto
  have tape: "ah_ones c = {i. s-int a \<le> i \<and> i < s} \<union>
       {s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    using exit singleton by (simp add: suffix_v_exit_def algebra_simps)
  have right_mark: "s+1 \<in> ah_ones c" using tape by simp
  have separator_blank: "s \<notin> ah_ones c" using tape by auto
  have left_mark: "s-1 \<in> ah_ones c"
    using tape a by (auto; presburger)
  have obs: "observed_port c = PB1"
    "observed_port (ah_step c) = PE0" "\<not> ah_halted (ah_step c)"
    "observed_port (ah_step (ah_step c)) = PF1"
    "\<not> ah_halted (ah_step (ah_step c))"
    using shape right_mark separator_blank left_mark
    by (auto simp: ah_step_def ah_read_def ah_write_def)+
  show "literal_replay [PB1, PE0, PF1] c = Some d"
    using shape obs by (simp add: d_def)
  show "\<not> ah_halted d" "ah_control d = StateA" "ah_head d = s"
    using shape right_mark separator_blank left_mark obs
    by (auto simp: d_def ah_step_def ah_read_def ah_write_def)+
  have changed: "ah_ones d = insert s (ah_ones c - {s-1})"
    using shape right_mark separator_blank left_mark obs
    by (auto simp: d_def ah_step_def ah_read_def ah_write_def)
  have low_difference:
    "{i. s-int a \<le> i \<and> i < s} - {s-1} =
     {i. s-int a \<le> i \<and> i < s-1}"
    by (rule set_eqI; simp; presburger)
  have right_unaffected:
    "{i. s+3 \<le> i \<and> i \<le> s+3*int k+2} - {s-1} =
     {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    by (rule set_eqI; auto)
  have singleton_unaffected: "{s+1} - {s-1} = {s+1}"
    by simp
  show "ah_ones d = {i. s-int a \<le> i \<and> i < s-1} \<union>
       {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    unfolding changed tape
    apply (simp only: Un_Diff low_difference right_unaffected singleton_unaffected)
    by (rule set_eqI; simp only: insert_iff Un_iff singleton_iff; blast)

qed

lemma literal_A0_B1_to_E:
  assumes control: "ah_control c = StateA"
    and live: "\<not> ah_halted c"
    and cells: "ah_head c \<notin> ah_ones c"
      "ah_head c+1 \<in> ah_ones c"
  defines "d \<equiv> ah_step (ah_step c)"
  shows "literal_replay [PA0, PB1] c = Some d"
    "\<not> ah_halted d"
    "ah_control d = StateE"
    "ah_head d = ah_head c"
    "ah_ones d = insert (ah_head c) (ah_ones c)"
proof -
  have obs: "observed_port c = PA0" "observed_port (ah_step c) = PB1"
    "\<not> ah_halted (ah_step c)"
    using control live cells by (auto simp: ah_step_def ah_read_def ah_write_def)
  show "literal_replay [PA0, PB1] c = Some d"
    using live obs by (simp add: d_def)
  show "\<not> ah_halted d" "ah_control d = StateE" "ah_head d = ah_head c"
    "ah_ones d = insert (ah_head c) (ah_ones c)"
    using control live cells obs
    by (auto simp: d_def ah_step_def ah_read_def ah_write_def)
qed



lemma section_marks_left_of_head:
  assumes "ah_section s a b c" "x \<in> ah_ones c"
  shows "x < ah_head c"
proof -
  have head: "ah_head c = s + int b + 1"
    using assms(1) by (simp add: ah_section_def)
  have tape: "ah_ones c = {i. s-int a \<le> i \<and> i < s} \<union>
    {i. s < i \<and> i \<le> s+int b}"
    using assms(1) by (simp add: ah_section_def)
  have "x < s \<or> x \<le> s+int b"
    using assms(2) tape by auto
  then show ?thesis using head by linarith
qed

lemma odd_v_intermediate_no_section:
  assumes exit: "suffix_v_exit s a k 1 c"
  shows "literal_replay [PB1] c = Some (ah_step c)"
    "observed_port (ah_step c) = PE0"
    "ah_head (ah_step c) = s"
    "s+1 \<in> ah_ones (ah_step c)"
    "\<not> ah_section separator left right (ah_step c)"
proof -
  have state: "ah_control c = StateB" "\<not> ah_halted c" "ah_head c = s+1"
    using exit by (simp_all add: suffix_v_exit_def)
  have marked: "s+1 \<in> ah_ones c"
    using exit by (auto simp: suffix_v_exit_def)
  have blank: "s \<notin> ah_ones c"
    using exit by (auto simp: suffix_v_exit_def)
  have obs: "observed_port c = PB1"
    using state marked by (simp add: ah_read_def)
  have next_state:
    "ah_control (ah_step c) = StateE" "ah_head (ah_step c) = s"
    "ah_ones (ah_step c) = ah_ones c"
    using state marked by (simp_all add: ah_step_def ah_read_def ah_write_def insert_absorb)
  show "literal_replay [PB1] c = Some (ah_step c)" using state obs by simp
  show "observed_port (ah_step c) = PE0" using next_state blank by (simp add: ah_read_def)
  show "ah_head (ah_step c) = s" using next_state by simp
  show right: "s+1 \<in> ah_ones (ah_step c)" using next_state marked by simp
  show "\<not> ah_section separator left right (ah_step c)"
  proof
    assume section_assm: "ah_section separator left right (ah_step c)"
    have "s+1 < ah_head (ah_step c)"
      by (rule section_marks_left_of_head[OF section_assm right])
    then show False using next_state by linarith
  qed
qed

definition odd_terminal_v_shape ::
  "int \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "odd_terminal_v_shape s k c \<longleftrightarrow>
     ah_control c = StateB \<and> \<not> ah_halted c \<and>
     ah_head c = s+1 \<and>
     ah_ones c = {s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"


lemma odd_zero_west_terminal_shape:
  assumes west: "ah_sweep_west_shape s 0 (s+3) (k-1) c" and k: "0 < k"
  shows "odd_terminal_v_shape s k c"
proof -
  have exit: "suffix_v_exit s 0 k 1 c"
    using suffix_v_exit_of_west[OF k, of s 0 1 c] west by (simp add: add.commute)
  have singleton: "{i::int. s+1 \<le> i \<and> i \<le> s+1} = {s+1}"
    by auto
  have empty: "{i::int. s \<le> i \<and> i < s} = {}" by auto
  show ?thesis using exit singleton empty
    by (simp add: suffix_v_exit_def odd_terminal_v_shape_def algebra_simps)
qed

theorem odd_terminal_v_literal:
  assumes source: "odd_terminal_v_shape s k c" and k: "0 < k"
  defines "d \<equiv> ah_step (ah_step c)"
  shows "literal_replay [PB1, PE0] c = Some d"
    "\<not> ah_halted d"
    "observed_port d = PF0"
    "ah_head d = s-1"
    "ah_ones d = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
proof -
  have shape: "ah_control c = StateB" "\<not> ah_halted c"
    "ah_head c = s+1"
    "ah_ones c = {s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    using source by (auto simp: odd_terminal_v_shape_def)
  have first: "observed_port c = PB1"
    "ah_control (ah_step c) = StateE"
    "ah_head (ah_step c) = s"
    "\<not> ah_halted (ah_step c)"
    "ah_ones (ah_step c) = ah_ones c"
    using shape by (auto simp: ah_step_def ah_read_def ah_write_def)
  have second: "observed_port (ah_step c) = PE0"
    using shape first by (auto simp: ah_read_def)
  show "literal_replay [PB1, PE0] c = Some d"
    using shape first second by (simp add: d_def)
  show "\<not> ah_halted d" "observed_port d = PF0" "ah_head d = s-1"
    using shape first second
    by (auto simp: d_def ah_step_def ah_read_def ah_write_def; presburger)+
  show "ah_ones d = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    using shape first second
    by (auto simp: d_def ah_step_def ah_read_def ah_write_def; presburger)
qed

corollary odd_terminal_v_no_step:
  assumes "odd_terminal_v_shape s k c" "0 < k"
  defines "d \<equiv> ah_step (ah_step c)"
  shows "ah_head (ah_step d) = ah_head d"
    "ah_ones (ah_step d) = ah_ones d"
    "ah_left (ah_step d) = ah_left d"
    "ah_right (ah_step d) = ah_right d"
    "ah_halted (ah_step d)"
proof -
  have obs: "observed_port d = PF0" and live: "\<not> ah_halted d"
    using odd_terminal_v_literal[OF assms(1,2)] by (simp_all add: d_def)
  have "ah_control d = StateF" "ah_read d = Blank"
    using observed_port_components[of d] obs by auto
  then show "ah_head (ah_step d) = ah_head d"
    "ah_ones (ah_step d) = ah_ones d"
    "ah_left (ah_step d) = ah_left d"
    "ah_right (ah_step d) = ah_right d"
    "ah_halted (ah_step d)"
    using halt_boundary_does_not_move_or_write[OF _ _ live] by simp_all
qed


theorem literal_odd_terminal_macro:
  assumes sec: "ah_section s 0 (2*k+1) c" and positive: "1 \<le> k"
  shows "\<exists>d. literal_terminal_admitted (odd_terminal_word k) c d \<and>
    ah_head d = s-1 \<and>
    ah_ones d = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
proof -
  obtain v where v:
      "literal_replay (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some v"
      "ah_sweep_west_shape s 0 (s+3) (k-1) v"
    using literal_sweep_prefix_and_V[of s 0 k 1 c] sec positive by (auto simp: add.commute)
  have shape: "odd_terminal_v_shape s k v"
    using odd_zero_west_terminal_shape[OF v(2)] positive by simp
  define d where "d = ah_step (ah_step v)"
  have terminal:
    "literal_replay [PB1,PE0] v = Some d" "\<not> ah_halted d"
    "observed_port d = PF0" "ah_head d = s-1"
    "ah_ones d = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    using odd_terminal_v_literal[OF shape] positive by (simp_all add: d_def)
  have joined:
    "literal_replay ((expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) @ [PB1,PE0]) c = Some d"
    by (subst literal_replay_append, subst v(1), simp only: option.simps terminal(1))
  have word:
    "expand_word (odd_terminal_word k) =
     (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) @ [PB1,PE0]"
    by (simp add: odd_terminal_word_def odd_terminal_suffix_def expand_word_def)
  have replay: "literal_replay (expand_word (odd_terminal_word k)) c = Some d"
    unfolding word by (rule joined)
  show ?thesis using replay terminal
    by (auto simp: literal_terminal_admitted_def)
qed

ML \<open>
  val checked = @{thms section_marks_left_of_head odd_v_intermediate_no_section suffix_v_exit_of_west odd_v_live_turn literal_A0_B1_to_E odd_zero_west_terminal_shape literal_odd_terminal_macro odd_terminal_v_literal odd_terminal_v_no_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra literal suffix proof depends on an oracle";
\<close>
end
