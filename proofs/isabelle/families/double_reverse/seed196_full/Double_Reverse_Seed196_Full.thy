theory Double_Reverse_Seed196_Full
  imports Double_Reverse_Seed196_Half.Double_Reverse_Seed196_Half
begin

lemma rail4_return:
  "rail4_closed"
proof -
  have size: "(192::nat) = 96 + 96" by simp
  show ?thesis
    unfolding rail4_closed_def
    apply (subst size)
    apply (subst rail4_run_split)
    apply (simp only: rail4_midpoint Option.bind.simps)
    by code_simp
qed

theorem seed196_cut152_physical_return:
  assumes "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
  by (rule rail4_closed_sound[OF rail4_return assms])

ML \<open>
  val checked = @{thms rail4_return seed196_cut152_physical_return};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical return";
\<close>
end
