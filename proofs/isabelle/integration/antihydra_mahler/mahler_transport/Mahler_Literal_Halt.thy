theory Mahler_Literal_Halt
  imports Mahler_Conditional_Halt "Antihydra.Antihydra_Physical_Clock"
begin

text \<open>A compatible all-future real tail may join at a reachable live
section. The source orbit supplies the actual ledger at that point. The
result below does not assert that such a tail or join exists.\<close>

theorem antihydra_z_safe_live_join_terminal_shape:
  fixes y :: real
  assumes live: "antihydra_block_safe 8 0 m"
    and join: "floor y = int (antihydra_family_orbit 8 m - 1)"
    and safe: "z_candidate y"
  shows "ah_section (-4-int m) (nat (antihydra_family_balance 8 0 m))
      (antihydra_family_orbit 8 m-4)
      ((ah_step ^^ (11+literal_return_time 8 0 m)) ah_blank) \<and>
    (\<exists>n. m < Suc n \<and>
    antihydra_family_balance 8 0 (Suc n) < 0 \<and>
    (let c = (ah_step ^^ literal_failed_return_time n) ah_blank;
         s = -4-int n;
         k = (antihydra_family_orbit 8 n - 4) div 2
     in observed_port c = PF0 \<and> \<not> ah_halted c \<and>
       ah_head c = s-1 \<and>
       ah_ones c = {s,s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2} \<and>
       ah_left c + ah_right c = literal_failed_return_time n \<and>
       ah_head c = int (ah_right c) - int (ah_left c) \<and>
       ah_halted (ah_step c) \<and> ah_head (ah_step c) = ah_head c \<and>
       ah_ones (ah_step c) = ah_ones c \<and>
       ah_left (ah_step c) = ah_left c \<and> ah_right (ah_step c) = ah_right c) \<and>
    (\<forall>j<literal_failed_return_time n.
       \<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
       observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0))"
proof -
  have live_section: "ah_section (-4-int m) (nat (antihydra_family_balance 8 0 m))
      (antihydra_family_orbit 8 m-4)
      ((ah_step ^^ (11+literal_return_time 8 0 m)) ah_blank)"
    using antihydra_blank_safe_returns[OF live] .
  obtain extra where after_join: "0 < extra"
    and negative: "antihydra_family_balance 8 0 (m+extra) < 0"
    and prior: "\<forall>j<m+extra. 0 \<le> antihydra_family_balance 8 0 j"
    using antihydra_z_safe_later_join_first_failure[OF live join safe] by blast
  obtain n where attempted: "m+extra = Suc n" using after_join by (cases "m+extra") auto
  have before: "antihydra_block_safe 8 0 n"
    using prior unfolding attempted antihydra_block_safe_iff_balances by simp
  have failed: "\<not> antihydra_block_safe 8 0 (Suc n)"
    using negative unfolding attempted antihydra_block_safe_iff_balances
    by (auto dest: spec)
  have later: "m < Suc n" using after_join attempted by arith
  from antihydra_blank_failed_terminal_shape[OF before failed] later negative live_section
  show ?thesis unfolding attempted by (auto simp only: Let_def)
qed

theorem antihydra_z_safe_live_join_literal_halt:
  fixes y :: real
  assumes live: "antihydra_block_safe 8 0 m"
    and join: "floor y = int (antihydra_family_orbit 8 m - 1)"
    and safe: "z_candidate y"
  shows "\<exists>n. m < Suc n \<and>
    antihydra_family_balance 8 0 (Suc n) < 0 \<and>
    (let c = (ah_step ^^ literal_failed_return_time n) ah_blank in
      observed_port c = PF0 \<and> \<not> ah_halted c \<and> ah_halted (ah_step c) \<and>
      ah_head (ah_step c) = ah_head c \<and> ah_ones (ah_step c) = ah_ones c \<and>
      ah_left (ah_step c) = ah_left c \<and> ah_right (ah_step c) = ah_right c) \<and>
    (\<forall>j<literal_failed_return_time n. \<not> ah_halted ((ah_step ^^ j) ah_blank) \<and>
       observed_port ((ah_step ^^ j) ah_blank) \<noteq> PF0)"
  using antihydra_z_safe_live_join_terminal_shape[OF live join safe]
  unfolding Let_def by blast

ML \<open>
  val checked = @{thms antihydra_z_safe_live_join_terminal_shape
    antihydra_z_safe_live_join_literal_halt};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra conditional literal halt depends on an untrusted proof";
\<close>

end
