theory Antihydra_Physical_Clock
  imports Antihydra_Physical_Summary
begin

text \<open>These equations match the per-return polynomials and terminal
formula used by the arithmetic cylinder. They are conditional on the
physical section guard and preserve the separate no-move F/0 boundary.\<close>

theorem antihydra_even_return_roof:
  assumes "2 \<le> k"
  shows "4 * int (word_ticks (even_macro_word a k)) =
    3 * int (2*k+4)^2 + 8 * int a - 4"
proof -
  have one: "1 \<le> k" using assms by simp
  show ?thesis using macro_grammar_clock_roofs(5)[OF one, of a]
    by (simp add: power2_eq_square algebra_simps)
qed

theorem antihydra_odd_return_roof:
  assumes "1 \<le> k"
  shows "4 * int (word_ticks (odd_macro_word k)) =
    3 * int (2*k+5)^2 - 6 * int (2*k+5) - 25"
  using macro_grammar_clock_roofs(1)[OF assms]
  by (simp add: power2_eq_square algebra_simps)

theorem antihydra_terminal_roof:
  assumes "1 \<le> k"
  shows "4 * int (word_ticks (odd_terminal_word k)) =
    3 * int (2*k+5)^2 - 12 * int (2*k+5) - 19"
    "word_shift (odd_terminal_word k) = 2 - int (2*k+5)"
proof -
  have pos: "(1::nat) \<le> 3*k^2+9*k" using assms by simp
  show "4 * int (word_ticks (odd_terminal_word k)) =
      3 * int (2*k+5)^2 - 12 * int (2*k+5) - 19"
    using macro_grammar_clock_roofs(3)[OF assms] pos
    by (simp add: of_nat_diff power2_eq_square algebra_simps)
  show "word_shift (odd_terminal_word k) = 2 - int (2*k+5)"
    using macro_grammar_clock_roofs(4)[OF assms] .
qed

lemma physical_roof_even_coefficient_update:
  fixes Q L C K slope q u a delta :: int
  shows "(Q+3*slope^2)*u^2 + (L+6*slope*q)*u + (C+8)*a +
      (K+3*q^2-4+8*delta) =
    Q*u^2 + L*u + C*a + K + 3*(q+slope*u)^2 + 8*(a+delta) - 4"
  by (simp add: power2_eq_square algebra_simps)

lemma physical_roof_odd_coefficient_update:
  fixes Q L C K slope q u a :: int
  shows "(Q+3*slope^2)*u^2 + (L+6*slope*(q-1))*u + C*a +
      (K+3*q^2-6*q-25) =
    Q*u^2 + L*u + C*a + K + 3*(q+slope*u)^2 - 6*(q+slope*u) - 25"
  by (simp add: power2_eq_square algebra_simps)

lemma continuing_has_no_internal_section:
  assumes sec: "ah_section s a b c" and width: "3 \<le> b"
    and guard: "even b \<or> 0 < a"
    and after: "0 < j" and before: "j < word_ticks (continuing_section_word a b)"
  shows "\<not> ah_section u v w ((ah_step ^^ j) c)"
proof (cases b rule: nat_mod_two_cases)
  case (1 k)
  have k: "2 \<le> k" using width 1 by presburger
  have source: "ah_section s a (2*k) c" using sec 1 by simp
  have earlier: "j < word_ticks (even_macro_word a k)"
    using before 1 by (simp add: continuing_section_word_def)
  show ?thesis
    using literal_section_even_return[OF source k] after earlier by blast
next
  case (2 k)
  have k: "1 \<le> k" using width 2 by presburger
  have a: "0 < a" using guard 2 by simp
  have source: "ah_section s a (2*k+1) c" using sec 2 by simp
  have earlier: "j < word_ticks (odd_macro_word k)"
    using before 2 by (simp add: continuing_section_word_def)
  show ?thesis
    using literal_section_odd_return[OF source k a] after earlier by blast
qed

lemma literal_return_time_append:
  "literal_return_time H balance (m+n) =
    literal_return_time H balance m +
      literal_return_time (antihydra_family_orbit H m)
        (antihydra_family_balance H balance m) n"
  by (induction m arbitrary: H balance)
     (simp_all add: antihydra_family_balance_def antihydra_family_balance_Suc algebra_simps)


theorem antihydra_blank_failed_terminal_shape:
  assumes before: "antihydra_block_safe 8 0 n"
    and failed: "\<not> antihydra_block_safe 8 0 (Suc n)"
  defines "H \<equiv> antihydra_family_orbit 8 n"
    and "s \<equiv> -4-int n"
    and "k \<equiv> (antihydra_family_orbit 8 n - 4) div 2"
    and "t \<equiv> literal_failed_return_time n"
    and "c \<equiv> (ah_step ^^ literal_failed_return_time n) ah_blank"
  shows "ah_head c = s-1"
    "ah_ones c = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    "ah_left c + ah_right c = t"
    "ah_head c = int (ah_right c) - int (ah_left c)"
    "observed_port c = PF0 \<and> \<not> ah_halted c"
    "ah_halted (ah_step c) \<and> ah_head (ah_step c) = ah_head c \<and>
      ah_ones (ah_step c) = ah_ones c \<and> ah_left (ah_step c) = ah_left c \<and>
      ah_right (ah_step c) = ah_right c"
    "\<And>j. j<t \<Longrightarrow> \<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
      observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0"
    "H = 2*k+5"
    "antihydra_family_balance 8 0 n = 0"
proof -
  let ?H = "antihydra_family_orbit 8 n"
  let ?s = "-4-int n"
  let ?k = "(?H-4) div 2"
  let ?start = "(ah_step ^^ (11 + literal_return_time 8 0 n)) ah_blank"
  have large: "8 \<le> antihydra_family_orbit h j" if "8 \<le> h" for h j
    using that
    by (induction j arbitrary: h) (auto simp: antihydra_family_step_def)
  have width: "3 \<le> ?H-4" using large[of 8 n] by simp
  have ledger: "antihydra_family_balance 8 0 n = 0" and odd: "odd ?H"
    using antihydra_first_failed_step[OF before failed] by simp_all
  have b: "?H-4 = 2*?k+1" and k: "1 \<le> ?k"
    using odd width by presburger+
  have sec: "ah_section ?s 0 (2*?k+1) ?start"
    using antihydra_blank_safe_returns[OF before] ledger b by simp
  obtain d where admitted: "literal_terminal_admitted (odd_terminal_word ?k) ?start d"
    and head: "ah_head d = ?s-1"
    and tape: "ah_ones d = {?s,?s+1} \<union>
      {i. ?s+3 \<le> i \<and> i \<le> ?s+3*int ?k+2}"
    using literal_odd_terminal_macro[OF sec k] by blast
  have replay: "literal_replay (expand_word (odd_terminal_word ?k)) ?start = Some d"
    using admitted by (simp add: literal_terminal_admitted_def)
  have run: "(ah_step ^^ word_ticks (odd_terminal_word ?k)) ?start = d"
    using literal_replay_is_physical_run[OF replay] by (simp only: expand_word_length)
  have same: "c=d"
    unfolding c_def literal_failed_return_time_def
    using run by (simp only: literal_run_append)
  have live: "\<not> ah_halted c" using admitted same
    by (simp add: literal_terminal_admitted_def)
  show "ah_head c = s-1" using head same by (simp only: s_def)
  show "ah_ones c = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"
    using tape same by (simp only: s_def k_def)
  have live_step: "\<not> ah_halted ((ah_step ^^ literal_failed_return_time n) ah_blank)"
    using live unfolding c_def .
  note clocks = literal_live_clocks[OF live_step]
  show "ah_left c + ah_right c = t"
    "ah_head c = int (ah_right c) - int (ah_left c)"
    using clocks unfolding c_def t_def by blast+
  show "observed_port c = PF0 \<and> \<not> ah_halted c"
    using admitted same by (simp add: literal_terminal_admitted_def)
  show "ah_halted (ah_step c) \<and> ah_head (ah_step c) = ah_head c \<and>
      ah_ones (ah_step c) = ah_ones c \<and> ah_left (ah_step c) = ah_left c \<and>
      ah_right (ah_step c) = ah_right c"
    using antihydra_blank_first_physical_failure(1)[OF before failed]
    by (simp only: c_def Let_def)
  show "\<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
      observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0" if "j<t" for j
    using antihydra_blank_first_physical_failure(2)[OF before failed] that by (simp add: t_def)
  show "H = 2*k+5" using b width by (simp add: H_def k_def)
  show "antihydra_family_balance 8 0 n = 0" by (rule ledger)
qed

ML \<open>
  val checked = @{thms antihydra_even_return_roof antihydra_odd_return_roof
    antihydra_terminal_roof physical_roof_even_coefficient_update
    physical_roof_odd_coefficient_update continuing_has_no_internal_section
    literal_return_time_append
    antihydra_blank_failed_terminal_shape};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra physical clock proof depends on an untrusted proof";
\<close>

end
