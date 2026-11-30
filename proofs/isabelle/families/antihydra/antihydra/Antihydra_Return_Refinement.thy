theory Antihydra_Return_Refinement
  imports Antihydra_Section_Returns Antihydra_Family_Iteration
begin

definition continuing_section_word :: "nat \<Rightarrow> nat \<Rightarrow> port_word" where
  "continuing_section_word a b =
    (if even b then even_macro_word a (b div 2) else odd_macro_word (b div 2))"

fun literal_return_time :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat" where
  "literal_return_time H balance 0 = 0"
| "literal_return_time H balance (Suc n) =
    word_ticks (continuing_section_word (nat balance) (H-4)) +
      literal_return_time (antihydra_family_step H)
        (balance + (2 - 3 * int (H mod 2))) n"

lemma literal_run_append:
  "(ah_step ^^ (p+q)) c = (ah_step ^^ q) ((ah_step ^^ p) c)"
  by (subst add.commute) (simp add: funpow_add)

lemma literal_halted_absorbing:
  "ah_halted c \<Longrightarrow> (ah_step ^^ n) c = c"
  by (induction n) (simp_all add: ah_step_def)

lemma literal_live_end_excludes_earlier_halt:
  assumes live: "\<not> ah_halted ((ah_step ^^ t) c)" and before: "j<t"
  shows "\<not> ah_halted ((ah_step ^^ j) c)"
    "observed_port ((ah_step ^^ j) c) \<noteq> PF0"
proof -
  let ?at = "\<lambda>i. (ah_step ^^ i) c"
  show live_j: "\<not> ah_halted (?at j)"
  proof
    assume "ah_halted (?at j)"
    then have "ah_halted (?at (j+(t-j)))"
      by (simp only: literal_run_append literal_halted_absorbing)
    then show False using live before by simp
  qed
  show "observed_port (?at j) \<noteq> PF0"
  proof
    assume halt: "observed_port (?at j) = PF0"
    have "ah_control (?at j) = StateF" "ah_read (?at j) = Blank"
      using observed_port_components[of "?at j"] halt by simp_all
    from halt_boundary_does_not_move_or_write(5)[OF this live_j] have "ah_halted (?at (Suc j))"
      by simp
    then have "ah_halted (?at (Suc j+(t-Suc j)))"
      by (simp only: literal_run_append literal_halted_absorbing)
    then show False using live before by simp
  qed
qed

lemma continuing_motion:
  assumes sec: "ah_section s a b c" and width: "3 \<le> b"
    and guard: "even b \<or> 0 < a"
  shows "ah_section (s-1) (if even b then a+2 else a-1)
    (if even b then 3*(b div 2)+2 else 3*(b div 2)+3)
    ((ah_step ^^ word_ticks (continuing_section_word a b)) c)"
proof (cases b rule: nat_mod_two_cases)
  case (1 k)
  have k: "2 \<le> k" using width 1 by presburger
  have source: "ah_section s a (2*k) c" using sec 1 by simp
  obtain d where run: "literal_replay (expand_word (even_macro_word a k)) c = Some d"
    and target: "ah_section (s-1) (a+2) (3*k+2) d"
    using literal_section_even_return[OF source k] by blast
  have time: "(ah_step ^^ word_ticks (even_macro_word a k)) c = d"
    using literal_replay_is_physical_run[OF run] by (simp only: expand_word_length)
  show ?thesis using target time unfolding 1 by (simp add: continuing_section_word_def)
next
  case (2 k)
  have k: "1 \<le> k" using width 2 by presburger
  have a: "0 < a" using guard 2 by simp
  have source: "ah_section s a (2*k+1) c" using sec 2 by simp
  obtain d where run: "literal_replay (expand_word (odd_macro_word k)) c = Some d"
    and target: "ah_section (s-1) (a-1) (3*k+3) d"
    using literal_section_odd_return[OF source k a] by blast
  have time: "(ah_step ^^ word_ticks (odd_macro_word k)) c = d"
    using literal_replay_is_physical_run[OF run] by (simp only: expand_word_length)
  show ?thesis using target time unfolding 2 by (simp add: continuing_section_word_def)
qed

lemma stopping_motion:
  assumes sec: "ah_section s 0 b c" and width: "3 \<le> b" and odd: "odd b"
  shows "observed_port ((ah_step ^^ word_ticks (odd_terminal_word (b div 2))) c) = PF0 \<and>
    \<not> ah_halted ((ah_step ^^ word_ticks (odd_terminal_word (b div 2))) c)"
proof -
  obtain k where b: "b = 2*k+1" using odd by (cases b rule: nat_mod_two_cases) auto
  have k: "1 \<le> k" using width b by presburger
  have source: "ah_section s 0 (2*k+1) c" using sec b by simp
  obtain d where admitted: "literal_terminal_admitted (odd_terminal_word k) c d"
    using literal_odd_terminal_macro[OF source k] by blast
  then have run: "literal_replay (expand_word (odd_terminal_word k)) c = Some d"
    unfolding literal_terminal_admitted_def by simp
  have time: "(ah_step ^^ word_ticks (odd_terminal_word k)) c = d"
    using literal_replay_is_physical_run[OF run] by (simp only: expand_word_length)
  show ?thesis using admitted time unfolding b
    by (simp add: literal_terminal_admitted_def)
qed

theorem antihydra_literal_safe_prefix:
  assumes sec: "ah_section s (nat initial) (H-4) c"
    and width: "7 \<le> H"
    and safe: "antihydra_block_safe H initial n"
  shows "ah_section (s - int n) (nat (antihydra_family_balance H initial n))
    (antihydra_family_orbit H n - 4) ((ah_step ^^ literal_return_time H initial n) c)"
  using sec width safe
proof (induction n arbitrary: s H initial c)
  case 0
  then show ?case by (simp add: antihydra_family_balance_def)
next
  case (Suc n)
  let ?b = "H-4"
  let ?a = "nat initial"
  let ?next_H = "antihydra_family_step H"
  let ?next_balance = "initial + (2 - 3 * int (H mod 2))"
  let ?time = "word_ticks (continuing_section_word ?a ?b)"
  let ?next = "(ah_step ^^ ?time) c"
  have width: "3 \<le> ?b" using Suc.prems(2) by simp
  have H: "H = ?b+4" using Suc.prems(2) by simp
  have initial: "0 \<le> initial" and safe_tail: "antihydra_block_safe ?next_H ?next_balance n"
    using Suc.prems(3) unfolding antihydra_block_safe_Suc by auto
  then have balance_tail: "0 \<le> ?next_balance"
    using antihydra_block_safe_iff_balances[of ?next_H ?next_balance n, THEN iffD1]
    by (force simp: antihydra_family_balance_def)
  have "H mod 2 = (?b+4) mod 2"
    using H by metis
  also have "\<dots> = ?b mod 2"
    by (subst mod_add_right_eq[symmetric]) simp
  finally have parity: "H mod 2 = ?b mod 2" .
  have admissible: "even ?b \<or> 0 < ?a"
    using balance_tail parity by (cases "even ?b") (auto simp: odd_iff_mod_2_eq_one)
  have ledger: "(if even ?b then ?a+2 else ?a-1) = nat ?next_balance"
  proof (cases "even ?b")
    case True
    have bit: "H mod 2 = 0" using parity True by (metis even_iff_mod_2_eq_zero)
    have amount: "nat ?next_balance = ?a+2"
      unfolding bit using initial by (simp add: nat_add_distrib)
    show ?thesis using amount by (simp only: True if_True)
  next
    case False
    have bit: "H mod 2 = 1" using parity False by (metis odd_iff_mod_2_eq_one)
    have amount: "nat ?next_balance = ?a-1"
      unfolding bit using initial by (simp add: nat_diff_distrib')
    show ?thesis using amount by (simp only: False if_False)
  qed
  have next_width: "7 \<le> ?next_H"
    using Suc.prems(2) unfolding antihydra_family_step_def by arith
  have extent_step: "(if even b then 3*(b div 2)+2 else 3*(b div 2)+3)+4 =
      antihydra_family_step (b+4)" for b
  proof -
    have m: "(b+4) mod 2 = b mod 2"
      by (subst mod_add_right_eq[symmetric]) simp
    have "((b+2)+2) div 2 = b div 2+2" by (simp add: div_add_self2)
    then have q: "(b+4) div 2 = b div 2+2" by (simp add: algebra_simps)
    have "antihydra_family_step (b+4) = 3*(b div 2)+b mod 2+6"
      by (simp only: antihydra_family_step_is_total_skew antihydra_h_step_quotient q m; arith)
    then show ?thesis by (cases "even b") (simp_all add: odd_iff_mod_2_eq_one algebra_simps)
  qed
  have extent: "(if even ?b then 3*(?b div 2)+2 else 3*(?b div 2)+3) = ?next_H-4"
    using extent_step[of ?b] Suc.prems(2) by simp
  have target: "ah_section (s-1) (nat ?next_balance) (?next_H-4) ?next"
    using continuing_motion[OF Suc.prems(1) width admissible] ledger extent by simp
  have preserved:
    "ah_section ((s-1)-int n) (nat (antihydra_family_balance ?next_H ?next_balance n))
      (antihydra_family_orbit ?next_H n-4)
      ((ah_step ^^ literal_return_time ?next_H ?next_balance n) ?next)"
    by (rule Suc.IH[OF target next_width safe_tail])
  show ?case
    using preserved by (simp add: antihydra_family_balance_Suc literal_run_append algebra_simps)
qed

corollary antihydra_blank_safe_returns:
  assumes "antihydra_block_safe 8 0 n"
  shows "ah_section (-4-int n) (nat (antihydra_family_balance 8 0 n))
    (antihydra_family_orbit 8 n-4) ((ah_step ^^ (11 + literal_return_time 8 0 n)) ah_blank)"
proof -
  have initial: "ah_section (-4) (nat 0) ((8::nat)-4) ah_startup_section"
    using startup_section_invariant by simp
  show ?thesis
    using antihydra_literal_safe_prefix[OF initial _ assms]
    by (simp add: literal_run_append blank_startup_is_eleven_steps)
qed

definition literal_failed_return_time :: "nat \<Rightarrow> nat" where
  "literal_failed_return_time n =
    11 + literal_return_time 8 0 n +
      word_ticks (odd_terminal_word ((antihydra_family_orbit 8 n - 4) div 2))"

theorem antihydra_blank_first_physical_failure:
  assumes before: "antihydra_block_safe 8 0 n"
    and failed: "\<not> antihydra_block_safe 8 0 (Suc n)"
  shows "let c = (ah_step ^^ literal_failed_return_time n) ah_blank in
      observed_port c = PF0 \<and> \<not> ah_halted c \<and>
        ah_halted (ah_step c) \<and> ah_head (ah_step c) = ah_head c \<and>
        ah_ones (ah_step c) = ah_ones c \<and> ah_left (ah_step c) = ah_left c \<and>
        ah_right (ah_step c) = ah_right c"
    "\<And>j. j < literal_failed_return_time n \<Longrightarrow>
      \<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
        observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0"
proof -
  let ?H = "antihydra_family_orbit 8 n"
  let ?c = "(ah_step ^^ literal_failed_return_time n) ah_blank"
  let ?start = "(ah_step ^^ (11 + literal_return_time 8 0 n)) ah_blank"
  have bnd: "8 \<le> antihydra_family_orbit h k" if "8 \<le> h" for h k
    using that
  proof (induction k arbitrary: h)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    have "8 \<le> antihydra_family_step h"
      using Suc.prems unfolding antihydra_family_step_def by arith
    then show ?case using Suc.IH by simp
  qed
  have "8 \<le> ?H" using bnd[where h=8 and k=n] by simp
  then have width: "3 \<le> ?H-4" by simp
  have ledger: "antihydra_family_balance 8 0 n = 0" and odd: "odd ?H"
    using antihydra_first_failed_step[OF before failed] by simp_all
  have H_form: "(?H-4)+4 = ?H" using width by simp
  have odd_run: "odd (?H-4)"
    using arg_cong[OF H_form, of odd] odd by simp
  have sec: "ah_section (-4-int n) 0 (?H-4) ?start"
    using antihydra_blank_safe_returns[OF before] ledger by simp
  have hit: "observed_port ?c = PF0" and live: "\<not> ah_halted ?c"
    using stopping_motion[OF sec width odd_run]
    by (simp_all add: literal_failed_return_time_def
        literal_run_append[of "11 + literal_return_time 8 0 n"])
  have stop: "ah_control ?c = StateF" "ah_read ?c = Blank"
    using hit observed_port_components[of ?c] by simp_all
  show "let c = (ah_step ^^ literal_failed_return_time n) ah_blank in
      observed_port c = PF0 \<and> \<not> ah_halted c \<and>
        ah_halted (ah_step c) \<and> ah_head (ah_step c) = ah_head c \<and>
        ah_ones (ah_step c) = ah_ones c \<and> ah_left (ah_step c) = ah_left c \<and>
        ah_right (ah_step c) = ah_right c"
    using hit live halt_boundary_does_not_move_or_write[OF stop live] by simp
  show "\<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
      observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0"
    if "j < literal_failed_return_time n" for j
    using literal_live_end_excludes_earlier_halt[OF live that] by blast
qed

ML \<open>
  val checked = @{thms literal_run_append literal_halted_absorbing literal_live_end_excludes_earlier_halt
    continuing_motion stopping_motion antihydra_literal_safe_prefix
    antihydra_blank_safe_returns antihydra_blank_first_physical_failure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra return refinement depends on an untrusted proof";
\<close>

end
