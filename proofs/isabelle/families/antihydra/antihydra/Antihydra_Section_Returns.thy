theory Antihydra_Section_Returns
  imports Antihydra_Literal_Suffix Antihydra_Literal_Even_Suffix
begin

lemma even_v_shape_from_west:
  assumes west: "ah_sweep_west_shape s a (s+2) (k-1) c" and k: "1 \<le> k"
  shows "even_v_shape s a k c"
proof -
  have positive: "0 < k" using k by simp
  have ready: "ah_sweep_west_shape s a (s+2+int (0::nat)) (k-1) c"
    using west by simp
  have exit: "suffix_v_exit s a k 0 c"
    by (rule suffix_v_exit_of_west[OF positive ready])
  let ?left = "{i::int. s-int a \<le> i \<and> i<s}"
  let ?middle = "{i::int. s+1 \<le> i \<and> i\<le>s}"
  let ?right = "{i::int. s+2 \<le> i \<and> i\<le>s+3*int k+1}"
  have empty: "?middle = {}" by (rule set_eqI; auto)
  have fields: "ah_control c = StateB" "\<not> ah_halted c" "ah_head c = s"
    and tape: "ah_ones c = ?left \<union> ?middle \<union> ?right"
    using exit by (simp_all add: suffix_v_exit_def)
  have "ah_ones c = ?left \<union> ?right"
    using tape by (simp only: empty Un_empty_right)
  then show ?thesis using fields by (simp add: even_v_shape_def)
qed

lemma section_V_append_no_internal_return:
  assumes sec: "ah_section s a (2*k+e) c" and k: "1 \<le> k" and e: "e \<le> 1"
    and prefix: "literal_replay
      (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some mid"
    and west: "ah_sweep_west_shape s a (s+2+int e) (k-1) mid"
    and tail: "literal_replay ys mid = Some d"
    and inner_tail: "\<And>i u v w. 0 < i \<Longrightarrow> i < length ys \<Longrightarrow>
      \<not> ah_section u v w ((ah_step ^^ i) mid)"
    and after: "0 < j"
    and before: "j < length
      ((expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) @ ys)"
  shows "\<not> ah_section s' a' b' ((ah_step ^^ j) c)"
proof (rule literal_replay_append_no_internal_section[OF prefix tail _ inner_tail _ after before])
  fix i u v w
  assume "0 < i" "i < length (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k))"
  then show "\<not> ah_section u v w ((ah_step ^^ i) c)"
    by (rule literal_sweep_prefix_and_V_no_internal_section[OF sec k e])
next
  fix u v w
  assume "0 < length (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k))"
  show "\<not> ah_section u v w mid"
    using west by (auto simp: ah_sweep_west_shape_def ah_section_def)
qed

theorem literal_section_even_return:
  assumes source: "ah_section s a (2*k) c" and k: "2 \<le> k"
  shows "\<exists>d. literal_replay (expand_word (even_macro_word a k)) c = Some d \<and>
    ah_section (s-1) (a+2) (3*k+2) d \<and>
    ah_head d = ah_head c + (int k+1) \<and>
    (ah_left d-ah_left c) + (ah_right d-ah_right c) = 2*a+3*k^2+12*k+11 \<and>
    2*int (ah_left d-ah_left c) = int (2*a+3*k^2+12*k+11) - (int k+1) \<and>
    2*int (ah_right d-ah_right c) = int (2*a+3*k^2+12*k+11) + (int k+1) \<and>
    (\<forall>j<word_ticks (even_macro_word a k). 0 < j \<longrightarrow>
      (\<forall>u v w. \<not> ah_section u v w ((ah_step ^^ j) c)))"
proof -
  have source0: "ah_section s a (2*k+0) c" using source by simp
  have one: "1 \<le> k" and pos: "0 < k" using k by simp_all
  obtain mid where prefix:
    "literal_replay (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some mid"
    "ah_sweep_west_shape s a (s+2) (k-1) mid"
    using literal_sweep_prefix_and_V[OF source0 one] by auto
  have west0: "ah_sweep_west_shape s a (s+2+int (0::nat)) (k-1) mid" using prefix(2) by simp
  have ready: "even_v_shape s a k mid" by (rule even_v_shape_from_west[OF prefix(2) one])
  from even_post_V_literal[OF ready pos]
  obtain d where tail:
    "literal_replay (expand_word ([(PB0,1),(PC1,a),(PC0,1),(PD0,1),
        (PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k)) mid = Some d"
    "ah_section (s-1) (a+2) (3*k+2) d" by blast
  let ?prefix = "expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)"
  let ?tail = "expand_word ([(PB0,1),(PC1,a),(PC0,1),(PD0,1),(PA0,1),(PB1,1),(PE1,a+3)] @ suffix_w False k)"
  have joined: "literal_replay (?prefix @ ?tail) c = Some d"
    by (subst literal_replay_append, subst prefix(1), simp only: option.simps tail(1))
  have word: "expand_word (even_macro_word a k) = ?prefix @ ?tail"
    by (simp only: even_macro_word_def even_suffix_def expand_word_append append.assoc)
  have no_return: "\<not> ah_section u v w ((ah_step ^^ j) c)"
    if "0 < j" "j < word_ticks (even_macro_word a k)" for j u v w
  proof -
    have e: "(0::nat) \<le> 1" by simp
    have inner: "\<not> ah_section x y z ((ah_step ^^ i) mid)"
      if "0 < i" "i < length ?tail" for i x y z
      using even_post_V_no_early_section[OF ready pos] that(2)
      by (auto simp only: expand_word_length)
    have before: "j < length (?prefix @ ?tail)"
      using that(2) word by (simp only: expand_word_length[symmetric])
    show ?thesis
      by (rule section_V_append_no_internal_return[OF source0 one e prefix(1) west0
          tail(1) inner that(1) before])
  qed
  have run: "literal_replay (expand_word (even_macro_word a k)) c = Some d"
    unfolding word by (rule joined)
  have formula: "word_ticks (even_macro_word a k) = 2*a+3*k^2+12*k+11"
    "word_shift (even_macro_word a k) = int k+1"
    using macro_grammar_clock_roofs(5,6)[OF one] by simp_all
  have clocks: "ah_head d = ah_head c + (int k+1)"
    "(ah_left d-ah_left c) + (ah_right d-ah_right c) = 2*a+3*k^2+12*k+11"
    "2*int (ah_left d-ah_left c) = int (2*a+3*k^2+12*k+11) - (int k+1)"
    "2*int (ah_right d-ah_right c) = int (2*a+3*k^2+12*k+11) + (int k+1)"
    using admitted_literal_macro_has_length_and_shift(2)[OF run]
      admitted_literal_macro_has_physical_clock(3)[OF run]
      literal_admitted_directional_outputs[OF run] by (simp_all only: formula)
  show ?thesis using run tail(2) clocks no_return by blast
qed

theorem literal_section_odd_return:
  assumes source: "ah_section s a (2*k+1) c" and k: "1 \<le> k" and a: "0 < a"
  shows "\<exists>d. literal_replay (expand_word (odd_macro_word k)) c = Some d \<and>
    ah_section (s-1) (a-1) (3*k+3) d \<and>
    ah_head d = ah_head c + (int k+1) \<and>
    (ah_left d-ah_left c) + (ah_right d-ah_right c) = 3*k^2+12*k+5 \<and>
    2*int (ah_left d-ah_left c) = int (3*k^2+12*k+5) - (int k+1) \<and>
    2*int (ah_right d-ah_right c) = int (3*k^2+12*k+5) + (int k+1) \<and>
    (\<forall>j<word_ticks (odd_macro_word k). 0 < j \<longrightarrow>
      (\<forall>u v w. \<not> ah_section u v w ((ah_step ^^ j) c)))"
proof -
  have pos: "0 < k" using k by simp
  obtain mid where prefix:
    "literal_replay (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some mid"
    "ah_sweep_west_shape s a (s+2+int 1) (k-1) mid"
    using literal_sweep_prefix_and_V[OF source k] by auto
  have exit: "suffix_v_exit s a k 1 mid" by (rule suffix_v_exit_of_west[OF pos prefix(2)])
  from odd_live_tail_admitted[OF exit a pos] obtain d where tail:
    "literal_replay (expand_word ([(PB1,1)] @ suffix_w True k)) mid = Some d"
    "ah_section (s-1) (a-1) (3*k+3) d" by blast
  let ?prefix = "expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)"
  let ?tail = "expand_word ([(PB1,1)] @ suffix_w True k)"
  have joined: "literal_replay (?prefix @ ?tail) c = Some d"
    by (subst literal_replay_append, subst prefix(1), simp only: option.simps tail(1))
  have word: "expand_word (odd_macro_word k) = ?prefix @ ?tail"
    by (simp only: odd_macro_word_def odd_suffix_def expand_word_append append.assoc)
  have no_return: "\<not> ah_section u v w ((ah_step ^^ j) c)"
    if "0 < j" "j < word_ticks (odd_macro_word k)" for j u v w
  proof -
    have e: "(1::nat) \<le> 1" by simp
    have inner: "\<not> ah_section x y z ((ah_step ^^ i) mid)"
      if "0 < i" "i < length ?tail" for i x y z
      by (rule odd_live_tail_no_internal_section[OF exit a pos that])
    have before: "j < length (?prefix @ ?tail)"
      using that(2) word by (simp only: expand_word_length[symmetric])
    show ?thesis
      by (rule section_V_append_no_internal_return[OF source k e prefix(1) prefix(2)
          tail(1) inner that(1) before])
  qed
  have run: "literal_replay (expand_word (odd_macro_word k)) c = Some d"
    unfolding word by (rule joined)
  have formula: "word_ticks (odd_macro_word k) = 3*k^2+12*k+5"
    "word_shift (odd_macro_word k) = int k+1"
    using macro_grammar_clock_roofs(1,2)[OF k] by simp_all
  have clocks: "ah_head d = ah_head c + (int k+1)"
    "(ah_left d-ah_left c) + (ah_right d-ah_right c) = 3*k^2+12*k+5"
    "2*int (ah_left d-ah_left c) = int (3*k^2+12*k+5) - (int k+1)"
    "2*int (ah_right d-ah_right c) = int (3*k^2+12*k+5) + (int k+1)"
    using admitted_literal_macro_has_length_and_shift(2)[OF run]
      admitted_literal_macro_has_physical_clock(3)[OF run]
      literal_admitted_directional_outputs[OF run] by (simp_all only: formula)
  show ?thesis using run tail(2) clocks no_return by blast
qed

ML \<open>
  val checked = @{thms even_v_shape_from_west section_V_append_no_internal_return literal_section_even_return literal_section_odd_return};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra section return depends on an untrusted proof";
\<close>

end
