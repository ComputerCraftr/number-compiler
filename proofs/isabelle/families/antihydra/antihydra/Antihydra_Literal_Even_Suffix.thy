theory Antihydra_Literal_Even_Suffix
  imports Antihydra_Macro_Grammar
begin

definition even_v_shape ::
  "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "even_v_shape s a k c \<longleftrightarrow>
    ah_control c = StateB \<and> \<not> ah_halted c \<and> ah_head c = s \<and>
    ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"

lemma even_v_left_run:
  assumes shape: "even_v_shape s a k c"
  shows "\<exists>d. literal_replay ([PB0] @ replicate a PC1) c = Some d \<and>
    ah_control d = StateC \<and> \<not> ah_halted d \<and>
    ah_head d = s - int a - 1 \<and> ah_ones d = ah_ones c"
proof -
  have source: "ah_control c = StateB" "\<not> ah_halted c"
    "ah_head c = s"
    "ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"
    using shape by (auto simp: even_v_shape_def)
  have blank: "ah_read c = Blank" using source by (auto simp: ah_read_def)
  have obs: "observed_port c = PB0" using source blank by simp
  have step: "ah_control (ah_step c) = StateC"
    "\<not> ah_halted (ah_step c)"
    "ah_head (ah_step c) = s-1"
    "ah_ones (ah_step c) = ah_ones c"
    using source blank
    by (auto simp: ah_step_def ah_write_def ah_read_def)
  have cells: "\<And>i. i<a \<Longrightarrow>
    ah_head (ah_step c) - int i \<in> ah_ones (ah_step c)"
    using source step by (auto; presburger)
  obtain d where run:
    "literal_replay (replicate a PC1) (ah_step c) = Some d"
    "ah_control d = StateC" "\<not> ah_halted d"
    "ah_head d = s-1-int a" "ah_ones d = ah_ones c"
    using left_C1_mark_run_admitted[where n=a, OF step(1,2) cells] step by auto
  show ?thesis using source obs run
    by (intro exI[of _ d]) (simp add: algebra_simps)
qed


definition even_left_end_shape ::
  "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "even_left_end_shape s a k c \<longleftrightarrow>
    ah_control c = StateC \<and> \<not> ah_halted c \<and>
    ah_head c = s-int a-1 \<and>
    ah_ones c = {i. s-int a \<le> i \<and> i<s} \<union>
      {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"

definition even_expanded_shape ::
  "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "even_expanded_shape s a k c \<longleftrightarrow>
    ah_control c = StateE \<and> \<not> ah_halted c \<and> ah_head c = s \<and>
    ah_ones c = {i. s-int a-3 \<le> i \<and> i<s} \<union>
      {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"

lemma even_left_turn_and_return:
  assumes shape: "even_left_end_shape s a k c"
  shows "\<exists>d. literal_replay ([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) c = Some d
    \<and> even_expanded_shape s a k d"
proof -
  let ?t = "s-int a-1"
  let ?c1 = "ah_step c"
  let ?c2 = "ah_step ?c1"
  let ?c3 = "ah_step ?c2"
  let ?c4 = "ah_step ?c3"
  have src: "ah_control c = StateC" "\<not> ah_halted c" "ah_head c = ?t"
    "ah_ones c = {i. s-int a \<le> i \<and> i<s} \<union>
      {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"
    using shape by (auto simp: even_left_end_shape_def)
  have blanks: "?t \<notin> ah_ones c" "?t-1 \<notin> ah_ones c"
    "?t-2 \<notin> ah_ones c"
    using src by auto
  have one: "observed_port c = PC0" "ah_control ?c1 = StateD"
    "\<not> ah_halted ?c1" "ah_head ?c1 = ?t-1"
    "ah_ones ?c1 = insert ?t (ah_ones c)"
    using src blanks by (auto simp: ah_read_def ah_step_def ah_write_def)
  have two: "observed_port ?c1 = PD0" "ah_control ?c2 = StateA"
    "\<not> ah_halted ?c2" "ah_head ?c2 = ?t-2"
    "ah_ones ?c2 = insert (?t-1) (insert ?t (ah_ones c))"
    using one blanks by (auto simp: ah_read_def ah_step_def ah_write_def)
  have three: "observed_port ?c2 = PA0" "ah_control ?c3 = StateB"
    "\<not> ah_halted ?c3" "ah_head ?c3 = ?t-1"
    "ah_ones ?c3 = insert (?t-2) (insert (?t-1) (insert ?t (ah_ones c)))"
    using two blanks by (auto simp: ah_read_def ah_step_def ah_write_def)
  have four: "observed_port ?c3 = PB1" "ah_control ?c4 = StateE"
    "\<not> ah_halted ?c4" "ah_head ?c4 = ?t-2" "ah_ones ?c4 = ah_ones ?c3"
    using three by (auto simp: ah_read_def ah_step_def ah_write_def)
  have interval: "ah_ones ?c4 =
    {i. s-int a-3 \<le> i \<and> i<s} \<union>
      {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"
  proof -
    have sets: "insert (?t-2) (insert (?t-1) (insert ?t
        ({i. s-int a \<le> i \<and> i<s} \<union>
         {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}))) =
      {i. s-int a-3 \<le> i \<and> i<s} \<union>
         {i. s+2 \<le> i \<and> i \<le> s+3*int k+1}"
      by (auto; presburger)
    show ?thesis using src(4) three(5) four(5) sets by simp
  qed
  have cells: "\<And>i. i<a+3 \<Longrightarrow>
    ah_head ?c4 + int i \<in> ah_ones ?c4"
    using four interval by (auto; presburger)
  obtain d where run:
    "literal_replay (replicate (a+3) PE1) ?c4 = Some d"
    "ah_control d = StateE" "\<not> ah_halted d"
    "ah_head d = s" "ah_ones d = ah_ones ?c4"
    using right_mark_run_admitted[where q=StateE and p=PE1 and n="a+3",
      OF _ four(2,3) cells] four by (auto simp: algebra_simps)
  have prefix: "literal_replay [PC0,PD0,PA0,PB1] c = Some ?c4"
    using src one two three four by simp
  have joined: "literal_replay
      ([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) c = Some d"
    by (simp only: literal_replay_append prefix option.simps run(1))
  have expanded: "even_expanded_shape s a k d"
    using run(2,3,4,5) interval by (simp add: even_expanded_shape_def)
  show ?thesis using joined expanded by blast
qed


lemma even_expanded_is_not_section:
  assumes shape: "even_expanded_shape s a k c" and positive: "0 < k"
  shows "\<not> ah_section t u v c"
proof
  assume sec: "ah_section t u v c"
  have mark: "s+2 \<in> ah_ones c"
    using shape positive by (auto simp: even_expanded_shape_def)
  have head: "ah_head c = s" using shape by (simp add: even_expanded_shape_def)
  have "s+2 < ah_head c" by (rule section_marks_left_of_head[OF sec mark])
  then show False using head by simp
qed

lemma even_literal_B1:
  assumes control: "ah_control c = StateB" and live: "\<not> ah_halted c"
    and marked: "ah_head c \<in> ah_ones c"
  shows "observed_port c = PB1" "ah_control (ah_step c) = StateE"
    "\<not> ah_halted (ah_step c)"
    "ah_head (ah_step c) = ah_head c-1"
    "ah_ones (ah_step c) = ah_ones c"
  using control live marked
  by (simp_all add: ah_read_def ah_step_def ah_write_def insert_absorb)

lemma even_suffix_W_literal:
  assumes shape: "even_expanded_shape s a k c" and positive: "0 < k"
  shows "\<exists>d. literal_replay (expand_word (suffix_w False k)) c = Some d
    \<and> ah_section (s-1) (a+2) (3*k+2) d"
proof -
  let ?l = "{i::int. s-int a-3 \<le> i \<and> i<s}"
  let ?r = "{i::int. s+2 \<le> i \<and> i \<le> s+3*int k+1}"
  let ?c2 = "ah_step (ah_step c)"
  have src: "ah_control c = StateE" "\<not> ah_halted c" "ah_head c = s"
    "ah_ones c = ?l \<union> ?r"
    using shape by (auto simp: even_expanded_shape_def)
  have blank: "ah_head c \<notin> ah_ones c"
    and left: "ah_head c - 1 \<in> ah_ones c"
    using src by auto
  have east:
    "literal_replay [PE0,PF1] c = Some ?c2"
    "ah_control ?c2 = StateA" "\<not> ah_halted ?c2"
    "ah_head ?c2 = s" "ah_ones ?c2 = insert s (ah_ones c - {s-1})"
    using literal_east_turn[OF src(2,1) blank left] src by simp_all
  have first_cell: "\<And>i. i<1 \<Longrightarrow> ah_head ?c2 + int i \<in> ah_ones ?c2"
    using east by auto
  obtain c3 where arun:
    "literal_replay (replicate 1 PA1) ?c2 = Some c3"
    "ah_control c3 = StateA" "\<not> ah_halted c3"
    "ah_head c3 = s+1" "ah_ones c3 = ah_ones ?c2"
    using right_mark_run_admitted[where q=StateA and p=PA1 and n=1,
      OF _ east(2,3) first_cell] east by auto
  let ?c4 = "ah_step c3"
  let ?c5 = "ah_step ?c4"
  have bounds: "s+1 \<notin> ah_ones c" "s+2 \<in> ah_ones c"
    using src positive by auto
  have blank3: "s+1 \<notin> ah_ones c3"
    using arun(5) east(5) bounds(1) by auto
  have mark3: "s+2 \<in> ah_ones c3"
    using arun(5) east(5) bounds(2) by auto
  have step4: "observed_port c3 = PA0" "ah_control ?c4 = StateB"
    "\<not> ah_halted ?c4" "ah_head ?c4 = s+2"
    "ah_ones ?c4 = insert (s+1) (ah_ones c3)"
    using arun(2,3,4) blank3 by (simp_all add: ah_read_def ah_step_def ah_write_def)
  have mark4: "ah_head ?c4 \<in> ah_ones ?c4"
    using step4(4,5) mark3 by simp
  have step5: "observed_port ?c4 = PB1" "ah_control ?c5 = StateE"
    "\<not> ah_halted ?c5" "ah_head ?c5 = s+1" "ah_ones ?c5 = ah_ones ?c4"
    using even_literal_B1[OF step4(2,3) mark4] step4(4) by simp_all
  have interval: "ah_ones ?c5 =
    {i. s-int a-3 \<le> i \<and> i<s-1} \<union>
      {i. s \<le> i \<and> i \<le> s+3*int k+1}"
  proof -
    have left_part: "?l - {s-1} = {i. s-int a-3 \<le> i \<and> i<s-1}"
      by (auto; presburger)
    have right_part: "insert (s+1) (insert s ?r) =
        {i. s \<le> i \<and> i \<le> s+3*int k+1}"
      using positive by (auto; presburger)
    have right_unchanged: "s-1 \<notin> ?r" by auto
    have tape: "ah_ones ?c5 = insert (s+1) (insert s ((?l \<union> ?r) - {s-1}))"
      by (simp only: step5(5) step4(5) arun(5) east(5) src(4))
    have setjoin: "insert (s+1) (insert s ((?l \<union> ?r) - {s-1})) =
        {i. s-int a-3 \<le> i \<and> i<s-1} \<union>
        {i. s \<le> i \<and> i \<le> s+3*int k+1}"
      using left_part right_part right_unchanged by blast
    show ?thesis by (simp only: tape setjoin)
  qed
  have cells: "\<And>i. i<3*k+1 \<Longrightarrow>
      ah_head ?c5 + int i \<in> ah_ones ?c5"
    using step5 interval by (auto; presburger)
  obtain d where erun:
    "literal_replay (replicate (3*k+1) PE1) ?c5 = Some d"
    "ah_control d = StateE" "\<not> ah_halted d"
    "ah_head d = s+3*int k+2" "ah_ones d = ah_ones ?c5"
    using right_mark_run_admitted[where q=StateE and p=PE1 and n="3*k+1",
      OF _ step5(2,3) cells] step5 by (auto simp: algebra_simps)
  have prefix: "literal_replay [PA0,PB1] c3 = Some ?c5"
    using arun step4 step5 by simp
  have target_section: "ah_section (s-1) (a+2) (3*k+2) d"
    using erun(2,3,4,5) interval by (simp add: ah_section_def algebra_simps)
  have rest: "literal_replay ([PA0,PB1] @ replicate (3*k+1) PE1) c3 = Some d"
    apply (subst literal_replay_append)
    by (simp only: prefix option.simps erun(1))
  have middle: "literal_replay
      (replicate 1 PA1 @ ([PA0,PB1] @ replicate (3*k+1) PE1)) ?c2 = Some d"
    apply (subst literal_replay_append)
    by (simp only: arun(1) option.simps rest)
  have joined: "literal_replay
      ([PE0,PF1] @ (replicate 1 PA1 @
        ([PA0,PB1] @ replicate (3*k+1) PE1))) c = Some d"
    apply (subst literal_replay_append)
    by (simp only: east(1) option.simps middle)
  have word: "expand_word (suffix_w False k) =
      [PE0,PF1] @ (replicate 1 PA1 @
        ([PA0,PB1] @ replicate (3*k+1) PE1))"
    by (simp add: expand_word_def suffix_w_def)
  show ?thesis
    apply (rule exI[of _ d])
    apply (rule conjI)
     apply (simp only: word joined)
    by (rule target_section)
qed

theorem even_post_V_literal:
  assumes source: "even_v_shape s a k c" and positive: "0 < k"
  shows "\<exists>d. literal_replay
      (expand_word ([(PB0,1),(PC1,a),(PC0,1),(PD0,1),
        (PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k)) c = Some d
     \<and> ah_section (s-1) (a+2) (3*k+2) d"
proof -
  obtain c1 where left:
    "literal_replay ([PB0] @ replicate a PC1) c = Some c1"
    "ah_control c1 = StateC" "\<not> ah_halted c1"
    "ah_head c1 = s-int a-1" "ah_ones c1 = ah_ones c"
    using even_v_left_run[OF source] by auto
  have shape1: "even_left_end_shape s a k c1"
    using source left(2,3,4,5)
    by (auto simp: even_v_shape_def even_left_end_shape_def)
  obtain c2 where west:
    "literal_replay ([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) c1 = Some c2"
    "even_expanded_shape s a k c2"
    using even_left_turn_and_return[OF shape1] by auto
  obtain d where right:
    "literal_replay (expand_word (suffix_w False k)) c2 = Some d"
    "ah_section (s-1) (a+2) (3*k+2) d"
    using even_suffix_W_literal[OF west(2) positive] by auto
  have rest: "literal_replay
      (([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) @
        expand_word (suffix_w False k)) c1 = Some d"
    apply (subst literal_replay_append)
    by (simp only: west(1) option.simps right(1))
  have joined: "literal_replay
      (([PB0] @ replicate a PC1) @
       (([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) @
        expand_word (suffix_w False k))) c = Some d"
    apply (subst literal_replay_append)
    by (simp only: left(1) option.simps rest)
  have word: "expand_word ([(PB0,1),(PC1,a),(PC0,1),(PD0,1),
      (PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k) =
      ([PB0] @ replicate a PC1) @
       (([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) @
        expand_word (suffix_w False k))"
    by (simp add: expand_word_def)
  show ?thesis
    apply (rule exI[of _ d])
    apply (rule conjI)
     apply (simp only: word joined)
    by (rule right(2))
qed


theorem even_post_V_no_early_section:
  assumes source: "even_v_shape s a k c" and positive: "0 < k"
    and bound: "j < word_ticks ([(PB0,1),(PC1,a),(PC0,1),(PD0,1),
        (PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k)"
  shows "\<not> ah_section t u v ((ah_step ^^ j) c)"
proof -
  let ?pre = "([PB0] @ replicate a PC1) @
    ([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1)"
  let ?post = "expand_word (suffix_w False k)"
  obtain c1 where left:
    "literal_replay ([PB0] @ replicate a PC1) c = Some c1"
    "ah_control c1 = StateC" "\<not> ah_halted c1"
    "ah_head c1 = s-int a-1" "ah_ones c1 = ah_ones c"
    using even_v_left_run[OF source] by auto
  have shape1: "even_left_end_shape s a k c1"
    using source left(2,3,4,5)
    by (auto simp: even_v_shape_def even_left_end_shape_def)
  obtain c2 where west:
    "literal_replay ([PC0,PD0,PA0,PB1] @ replicate (a+3) PE1) c1 = Some c2"
    "even_expanded_shape s a k c2"
    using even_left_turn_and_return[OF shape1] by auto
  obtain d where suffix:
    "literal_replay ?post c2 = Some d"
    using even_suffix_W_literal[OF west(2) positive] by auto
  have prefix: "literal_replay ?pre c = Some c2"
    apply (subst literal_replay_append)
    by (simp only: left(1) option.simps west(1))
  have pre_no: "PE0 \<notin> set (tl ?pre)" by simp
  have post_no: "PE0 \<notin> set (tl ?post)"
    by (simp add: expand_word_def suffix_w_def)
  have first_internal: "\<And>n x y z. 0<n \<Longrightarrow> n<length ?pre \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ n) c)"
    using literal_replay_no_internal_section[OF prefix _ _ pre_no] by blast
  have second_internal: "\<And>n x y z. 0<n \<Longrightarrow> n<length ?post \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ n) c2)"
    using literal_replay_no_internal_section[OF suffix _ _ post_no] by blast
  have boundary: "\<And>x y z. 0 < length ?pre \<Longrightarrow> \<not> ah_section x y z c2"
    by (rule even_expanded_is_not_section[OF west(2) positive])
  have word: "expand_word ([(PB0,1),(PC1,a),(PC0,1),(PD0,1),
        (PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k) = ?pre @ ?post"
    by (simp add: expand_word_def)
  have len: "j < length (?pre @ ?post)"
    using bound expand_word_length[of "[(PB0,1),(PC1,a),(PC0,1),(PD0,1),
      (PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k"]
    by (simp only: word)
  show ?thesis
  proof (cases "j=0")
    case True
    have control: "ah_control c = StateB"
      using source by (simp add: even_v_shape_def)
    have not_E0: "observed_port c \<noteq> PE0"
      using observed_port_components(1)[of c] control by auto
    have "\<not> ah_section t u v c"
      by (rule non_E0_port_is_not_section[OF not_E0])
    then show ?thesis using True by simp
  next
    case False
    have j0: "0<j" using False by simp
    show ?thesis
      by (rule literal_replay_append_no_internal_section
          [OF prefix suffix first_internal second_internal boundary j0 len])
  qed
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms even_v_left_run even_left_turn_and_return
      even_expanded_is_not_section even_suffix_W_literal even_post_V_literal
      even_post_V_no_early_section}) andalso
    not (Thm_Deps.has_skip_proof
      @{thms even_v_left_run even_left_turn_and_return
        even_expanded_is_not_section even_suffix_W_literal even_post_V_literal
      even_post_V_no_early_section}) then ()
    else error "Antihydra even suffix depends on an oracle";
\<close>
end
