theory Double_Reverse_Seed196_Samples
  imports Double_Reverse_Seed196_Observe.Double_Reverse_Seed196_Observe
begin

text \<open>Check only the words separating the maximal proper divisor lags
and the predecessor. Reuse the derived midpoint for the later observations.\<close>

definition rail4_observed where
  "rail4_observed k word = (case rail4_run k 0 rail4_initial of None \<Rightarrow> False
    | Some V \<Rightarrow> list_all (\<lambda>w. aperture_signature_word
        (aperture_emission_signature w) (rail4_port k) = word) (V ! 0))"

lemma rail4_observed_sound:
  assumes "rail4_observed k word"
  shows "[seed196_152_sample k 0, seed196_152_sample k 1,
    seed196_152_sample k 2, seed196_152_sample k 3] = word"
proof -
  obtain V where run: "rail4_run k 0 rail4_initial = Some V" and words:
    "list_all (\<lambda>w. aperture_signature_word (aperture_emission_signature w)
      (rail4_port k) = word) (V ! 0)"
    using assms unfolding rail4_observed_def by (cases "rail4_run k 0 rail4_initial") auto
  show ?thesis by (rule seed196_sparse_observation[OF run words])
qed

lemma rail4_sample0: "rail4_observed 0 [5,1,3,6]"
  by code_simp

lemma rail4_sample64: "rail4_observed 64 [0,0,1,3]"
  by code_simp

lemma rail4_sample160: "rail4_observed 160 [0,0,0,1]"
  unfolding rail4_observed_def
  apply (subst rail4_run_split[of 96 64, simplified])
  apply (simp only: rail4_midpoint Option.bind.simps)
  by code_simp

lemma rail4_sample191: "rail4_observed 191 [9,9,8,6]"
  unfolding rail4_observed_def
  apply (subst rail4_run_split[of 96 95, simplified])
  apply (simp only: rail4_midpoint Option.bind.simps)
  by code_simp

ML \<open>
 val checked = @{thms rail4_observed_sound rail4_sample0 rail4_sample64 rail4_sample160 rail4_sample191};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted physical samples";
\<close>
end
