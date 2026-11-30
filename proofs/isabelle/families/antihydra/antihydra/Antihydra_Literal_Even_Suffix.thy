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


ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms even_v_left_run}) andalso
    not (Thm_Deps.has_skip_proof @{thms even_v_left_run}) then ()
    else error "Antihydra even suffix depends on an oracle";
\<close>
end
