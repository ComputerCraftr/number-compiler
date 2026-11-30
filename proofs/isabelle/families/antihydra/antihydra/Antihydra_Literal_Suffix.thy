theory Antihydra_Literal_Suffix
  imports Antihydra_Macro_Grammar
begin

text \<open>The interval at the end of suffix V leaves the B head on the
separator for an even source and on the adjacent mark for an odd source.
These lemmas check the following literal writes and halt boundary.\<close>

definition odd_terminal_v_shape ::
  "int \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "odd_terminal_v_shape s k c \<longleftrightarrow>
     ah_control c = StateB \<and> \<not> ah_halted c \<and>
     ah_head c = s+1 \<and>
     ah_ones c = {s+1} \<union> {i. s+3 \<le> i \<and> i \<le> s+3*int k+2}"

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

ML \<open>
  val checked = @{thms odd_terminal_v_literal odd_terminal_v_no_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra literal suffix proof depends on an oracle";
\<close>
end
