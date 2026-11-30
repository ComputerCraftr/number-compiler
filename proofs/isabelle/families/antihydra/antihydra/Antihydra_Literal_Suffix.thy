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



theorem odd_live_tail_admitted:
  assumes exit: "suffix_v_exit s a k 1 c" and positive: "0 < a" "0 < k"
  shows "\<exists>d. literal_replay (expand_word ([(PB1,1)] @ suffix_w True k)) c = Some d \<and>
    ah_section (s-1) (a-1) (3*k+3) d"
proof -
  define u where "u = ah_step (ah_step (ah_step c))"
  have turn:
    "literal_replay [PB1,PE0,PF1] c = Some u"
    "\<not> ah_halted u" "ah_control u = StateA" "ah_head u = s"
    "ah_ones u = {i. s-int a \<le> i \<and> i < s-1} \<union>
       {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    using odd_v_live_turn[OF exit positive(1)] by (simp_all add: u_def)
  have cells: "\<And>i. i<2 \<Longrightarrow> ah_head u + int i \<in> ah_ones u"
    using turn by (auto; presburger)
  obtain v where vr:
    "literal_replay (replicate 2 PA1) u = Some v"
    "ah_control v = StateA" "ah_ones v = ah_ones u"
    "ah_head v = ah_head u+2" "\<not> ah_halted v"
    using right_mark_run_admitted[of StateA PA1 u 2] turn cells by auto
  have seam: "ah_head v \<notin> ah_ones v" "ah_head v+1 \<in> ah_ones v"
    using vr turn positive by (auto; presburger)+
  define w where "w = ah_step (ah_step v)"
  have ab:
    "literal_replay [PA0,PB1] v = Some w" "\<not> ah_halted w"
    "ah_control w = StateE" "ah_head w = s+2"
    "ah_ones w = insert (s+2) (ah_ones u)"
    using literal_A0_B1_to_E[OF vr(2) vr(5) seam] vr turn
    by (simp_all add: w_def)
  have high: "s+3 \<le> s+3*int k+2"
    using positive(2) by linarith
  have joint:
    "insert (s+2) ({s,s+1} \<union>
        {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}) =
       {i. s \<le> i \<and> i \<le> s+3*int k+2}"
  proof (rule set_eqI)
    fix x
    show "x \<in> insert (s+2) ({s,s+1} \<union>
      {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}) \<longleftrightarrow>
      x \<in> {i. s \<le> i \<and> i \<le> s+3*int k+2}"
      using high by (auto; linarith)
  qed
  have wtape:
    "ah_ones w = {i. s-int a \<le> i \<and> i < s-1} \<union>
       {i. s \<le> i \<and> i \<le> s+3*int k+2}"
    unfolding ab(5) turn(5)
    using joint by blast
  have endcells: "\<And>i. i<3*k+1 \<Longrightarrow>
       ah_head w + int i \<in> ah_ones w"
  proof -
    fix i assume small: "i<3*k+1"
    have nat_bound: "i \<le> 3*k" using small by simp
    have bound: "int i \<le> 3*int k" using nat_bound by simp
    show "ah_head w + int i \<in> ah_ones w"
      using wtape ab(4) bound by auto
  qed
  obtain d where dr:
    "literal_replay (replicate (3*k+1) PE1) w = Some d"
    "ah_control d = StateE" "ah_ones d = ah_ones w"
    "ah_head d = ah_head w+int (3*k+1)" "\<not> ah_halted d"
    using right_mark_run_admitted[of StateE PE1 w "3*k+1"] ab endcells by auto
  have cast: "int (a-1) = int a-1"
  proof -
    have "1 \<le> a" using positive(1) by simp
    then show ?thesis using of_nat_diff by simp
  qed
  have low:
    "{i. (s-1)-int (a-1) \<le> i \<and> i < s-1} =
     {i. s-int a \<le> i \<and> i < s-1}"
    using cast by (simp add: algebra_simps)
  have high_run:
    "{i::int. s-1 < i \<and> i \<le> s-1+int (3*k+3)} =
     {i. s \<le> i \<and> i \<le> s+3*int k+2}"
    by (rule set_eqI; auto; linarith)
  have target_head: "ah_head d = (s-1)+int (3*k+3)+1"
    using dr(4) ab(4) by simp
  have target_tape:
    "ah_ones d = {i. (s-1)-int (a-1) \<le> i \<and> i < s-1} \<union>
      {i. s-1 < i \<and> i \<le> (s-1)+int (3*k+3)}"
    using dr(3) wtape low high_run by simp
  have target_section: "ah_section (s-1) (a-1) (3*k+3) d"
    unfolding ah_section_def
    using dr(2,5) target_head target_tape by blast
  have word: "expand_word ([(PB1,1)] @ suffix_w True k) =
    [PB1,PE0,PF1] @ replicate 2 PA1 @ [PA0,PB1] @ replicate (3*k+1) PE1"
    by (simp add: suffix_w_def expand_word_def)
  have replay: "literal_replay (expand_word ([(PB1,1)] @ suffix_w True k)) c = Some d"
    using turn(1) vr(1) ab(1) dr(1)
    by (simp only: word literal_replay_append option.simps)
  show ?thesis using replay target_section by blast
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


lemma odd_live_tail_no_internal_section:
  assumes exit: "suffix_v_exit s a k 1 c" and positive: "0 < a" "0 < k"
    and after: "0<t"
    and before: "t < length (expand_word ([(PB1,1)] @ suffix_w True k))"
  shows "\<not> ah_section separator left right ((ah_step ^^ t) c)"
proof -
  let ?xs = "[PB1]"
  let ?ys = "[PE0,PF1] @ replicate 2 PA1 @ [PA0,PB1] @ replicate (3*k+1) PE1"
  have word: "expand_word ([(PB1,1)] @ suffix_w True k) = ?xs @ ?ys"
    by (simp add: suffix_w_def expand_word_def)
  obtain d where total:
      "literal_replay (?xs @ ?ys) c = Some d"
    using odd_live_tail_admitted[OF exit positive] by (simp only: word; blast)
  have first: "literal_replay ?xs c = Some (ah_step c)"
    using odd_v_intermediate_no_section[OF exit] by simp
  have second: "literal_replay ?ys (ah_step c) = Some d"
    using total by (subst (asm) literal_replay_append, subst (asm) first, simp)
  have first_internal: "\<And>n x y z. 0<n \<Longrightarrow> n<length ?xs \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ n) c)"
    by simp
  have second_internal: "\<And>n x y z. 0<n \<Longrightarrow> n<length ?ys \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ n) (ah_step c))"
  proof -
    fix n x y z assume nonzero: "0<n" and bound: "n<length ?ys"
    show "\<not> ah_section x y z ((ah_step ^^ n) (ah_step c))"
      by (rule literal_replay_no_internal_section[OF second nonzero bound])
        simp
  qed
  have boundary: "\<And>x y z. 0 < length ?xs \<Longrightarrow>
      \<not> ah_section x y z (ah_step c)"
    using odd_v_intermediate_no_section[OF exit] by blast
  have bound: "t < length (?xs @ ?ys)" using before word by simp
  show ?thesis
    by (rule literal_replay_append_no_internal_section[OF first second
      first_internal second_internal boundary after bound])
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


theorem literal_odd_terminal_no_internal_section:
  assumes sec: "ah_section s 0 (2*k+1) c" and positive: "1 \<le> k"
    and after: "0<t" and before: "t < word_ticks (odd_terminal_word k)"
  shows "\<not> ah_section separator left right ((ah_step ^^ t) c)"
proof -
  let ?xs = "expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)"
  let ?ys = "[PB1,PE0]"
  obtain v where first:
      "literal_replay ?xs c = Some v"
      "ah_sweep_west_shape s 0 (s+3) (k-1) v"
    using literal_sweep_prefix_and_V[of s 0 k 1 c] sec positive
    by (auto simp: add.commute)
  have exit: "suffix_v_exit s 0 k 1 v"
    using suffix_v_exit_of_west[of k s 0 1 v] positive first(2)
    by (simp add: add.commute)
  have word: "expand_word (odd_terminal_word k) = ?xs @ ?ys"
    by (simp add: odd_terminal_word_def odd_terminal_suffix_def expand_word_def)
  obtain d where total: "literal_replay (?xs @ ?ys) c = Some d"
    using literal_odd_terminal_macro[OF sec positive]
    by (auto simp only: literal_terminal_admitted_def word)
  have second: "literal_replay ?ys v = Some d"
    using total by (subst (asm) literal_replay_append, subst (asm) first(1), simp)
  have first_internal: "\<And>n x y z. 0<n \<Longrightarrow> n<length ?xs \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ n) c)"
    by (rule literal_sweep_prefix_and_V_no_internal_section[OF sec positive]) simp_all
  have second_internal: "\<And>n x y z. 0<n \<Longrightarrow> n<length ?ys \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ n) v)"
  proof -
    fix n x y z assume "0<n" "n<length ?ys"
    then have "n=1" by simp
    then show "\<not> ah_section x y z ((ah_step ^^ n) v)"
      using odd_v_intermediate_no_section[OF exit] by simp
  qed
  have boundary: "\<And>x y z. 0 < length ?xs \<Longrightarrow>
      \<not> ah_section x y z v"
    using first(2) by (auto simp: ah_sweep_west_shape_def ah_section_def)
  have bound: "t < length (?xs @ ?ys)"
    using before word expand_word_length[of "odd_terminal_word k"] by simp
  show ?thesis
    by (rule literal_replay_append_no_internal_section[OF first(1) second
      first_internal second_internal boundary after bound])
qed

ML \<open>
  val checked = @{thms odd_live_tail_admitted odd_live_tail_no_internal_section section_marks_left_of_head odd_v_intermediate_no_section suffix_v_exit_of_west odd_v_live_turn literal_A0_B1_to_E odd_zero_west_terminal_shape literal_odd_terminal_macro literal_odd_terminal_no_internal_section odd_terminal_v_literal odd_terminal_v_no_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra literal suffix proof depends on an oracle";
\<close>
end
