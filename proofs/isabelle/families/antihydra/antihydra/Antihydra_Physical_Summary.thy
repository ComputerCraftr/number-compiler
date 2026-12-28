theory Antihydra_Physical_Summary
  imports Antihydra_Return_Refinement
begin

text \<open>Every physical move contributes one to a directional clock.
A live endpoint excludes the undefined F/0 instruction at earlier times.\<close>

lemma literal_live_clocks:
  assumes live: "\<not> ah_halted ((ah_step ^^ n) ah_blank)"
  shows "ah_left ((ah_step ^^ n) ah_blank) + ah_right ((ah_step ^^ n) ah_blank) = n \<and>
    ah_head ((ah_step ^^ n) ah_blank) =
      int (ah_right ((ah_step ^^ n) ah_blank)) - int (ah_left ((ah_step ^^ n) ah_blank))"
  using live
proof (induction n)
  case 0
  then show ?case by (simp_all add: ah_blank_def)
next
  case (Suc n)
  let ?c = "(ah_step ^^ n) ah_blank"
  have previous: "\<not> ah_halted ?c" and not_F: "observed_port ?c \<noteq> PF0"
    using literal_live_end_excludes_earlier_halt[OF Suc.prems, of n] by simp_all
  have clocks: "ah_left (ah_step ?c) = ah_left ?c + port_left (observed_port ?c) \<and>
      ah_right (ah_step ?c) = ah_right ?c + port_right (observed_port ?c)"
    using literal_table_has_directional_clock[OF previous not_F] .
  have motion: "ah_head (ah_step ?c) = ah_head ?c + port_move (observed_port ?c)"
    using literal_table_has_port_move[OF previous] .
  have count: "port_left (observed_port ?c) + port_right (observed_port ?c) = 1"
    using one_nonhalt_port_direction[OF not_F] .
  have displacement: "port_move (observed_port ?c) =
      int (port_right (observed_port ?c)) - int (port_left (observed_port ?c))"
    by (cases "observed_port ?c"; simp add: port_left_def port_right_def)
  have last: "(ah_step ^^ Suc n) ah_blank = ah_step ?c"
    by (simp add: funpow_Suc_right)
  show ?case
    unfolding last using Suc.IH[OF previous] clocks count motion displacement
    by simp

qed

theorem antihydra_blank_physical_summary:
  assumes safe: "antihydra_block_safe 8 0 n"
  defines "t \<equiv> 11 + literal_return_time 8 0 n"
    and "c \<equiv> (ah_step ^^ (11 + literal_return_time 8 0 n)) ah_blank"
  shows "ah_section (-4-int n) (nat (antihydra_family_balance 8 0 n))
      (antihydra_family_orbit 8 n-4) c"
    "ah_head c = -4-int n + int (antihydra_family_orbit 8 n-4) + 1"
    "ah_left c + ah_right c = t"
    "ah_head c = int (ah_right c) - int (ah_left c)"
    "\<And>j. j<t \<Longrightarrow> \<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
      observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0"
proof -
  have sec: "ah_section (-4-int n) (nat (antihydra_family_balance 8 0 n))
      (antihydra_family_orbit 8 n-4) c"
    using antihydra_blank_safe_returns[OF safe] by (simp add: c_def t_def)
  then have live: "\<not> ah_halted c" by (simp add: ah_section_def)
  show "ah_section (-4-int n) (nat (antihydra_family_balance 8 0 n))
      (antihydra_family_orbit 8 n-4) c" by (rule sec)
  show "ah_head c = -4-int n + int (antihydra_family_orbit 8 n-4) + 1"
    using sec by (simp add: ah_section_def)
  show "ah_left c + ah_right c = t"
    "ah_head c = int (ah_right c) - int (ah_left c)"
    using literal_live_clocks[of t] live by (simp_all add: c_def t_def)
  show "\<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
      observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0" if "j<t" for j
    using literal_live_end_excludes_earlier_halt[of t ah_blank j] live that
    by (simp add: c_def t_def)
qed

lemma antihydra_first_three_safe:
  "antihydra_block_safe 8 0 3"
  unfolding antihydra_block_safe_def antihydra_family_minimum_def
    antihydra_family_step_def by code_simp

lemma antihydra_three_return_time:
  "literal_return_time 8 0 3 = 408"
  unfolding continuing_section_word_def antihydra_family_step_def
    even_macro_word_def even_suffix_def sweep_word_def
    suffix_v_def suffix_w_def word_ticks_def by code_simp

theorem antihydra_blank_physical_three:
  defines "c \<equiv> (ah_step ^^ 419) ah_blank"
  shows "ah_control c = StateE \<and> \<not> ah_halted c \<and>
    ah_read c = Blank \<and> ah_head c = 17 \<and>
    ah_ones c = {i. -13 \<le> i \<and> i \<le> -8} \<union>
      {i. -6 \<le> i \<and> i \<le> 16} \<and>
    ah_left c = 201 \<and> ah_right c = 218"
proof -
  have orbit: "antihydra_family_orbit 8 3 = 27"
    unfolding antihydra_family_step_def by code_simp
  have balance: "antihydra_family_balance 8 0 3 = 6"
    unfolding antihydra_family_balance_def antihydra_family_step_def by code_simp
  have time: "11 + literal_return_time 8 0 3 = 419"
    by (simp add: antihydra_three_return_time)
  note summary = antihydra_blank_physical_summary[OF antihydra_first_three_safe]
  have sec: "ah_section (-7) 6 23 c"
    using summary(1) unfolding c_def
    by (simp only: time orbit balance; simp)
  have clocks: "ah_left c + ah_right c = 419"
    "ah_head c = int (ah_right c) - int (ah_left c)"
    using summary(3,4) unfolding c_def
    by (simp_all only: time)
  have head: "ah_head c = 17" using sec by (simp add: ah_section_def)
  have left: "ah_left c = 201" and right: "ah_right c = 218"
    using head clocks by linarith+
  have control: "ah_control c = StateE" and live: "\<not> ah_halted c"
    using sec unfolding ah_section_def by simp_all
  have tape0: "ah_ones c = {i. -7 - int (6::nat) \<le> i \<and> i < -7} \<union>
      {i. -7 < i \<and> i \<le> -7 + int (23::nat)}"
    using sec unfolding ah_section_def by simp
  have tape_intervals: "{i::int. -7 - int (6::nat) \<le> i \<and> i < -7} \<union>
      {i. -7 < i \<and> i \<le> -7 + int (23::nat)} =
      {i. -13 \<le> i \<and> i \<le> -8} \<union>
      {i. -6 \<le> i \<and> i \<le> 16}"
    by (rule set_eqI; simp only: Un_iff mem_Collect_eq; linarith)
  have tape: "ah_ones c = {i. -13 \<le> i \<and> i \<le> -8} \<union>
      {i. -6 \<le> i \<and> i \<le> 16}"
    using tape0 tape_intervals by (rule trans)
  have blank: "ah_read c = Blank"
    using tape head by (simp add: ah_read_def)
  show ?thesis using control live blank head tape left right by blast

qed

ML \<open>
  val checked = @{thms literal_live_clocks antihydra_blank_physical_summary
    antihydra_first_three_safe antihydra_three_return_time antihydra_blank_physical_three};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra physical summary depends on an untrusted proof";
\<close>

end
