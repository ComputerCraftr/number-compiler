theory Double_Reverse_Seed196_Observe
  imports Double_Reverse_Seed196_Full.Double_Reverse_Seed196_Full
begin

lemma seed196_cover_reachable:
  "length (seed196_152_aperture (seed196_152_row k) 0) = 18 \<and>
   take 17 (seed196_152_aperture (seed196_152_row k) 0) \<in>
     seed196_cover (rail4_iterate k)"
proof (rule seed196_symbolic_reachable[where invariant=
    "\<lambda>k ds. length ds = 18 \<and> take 17 ds \<in> seed196_cover (rail4_iterate k)"])
  show "length (seed196_152_aperture (seed196_152_row 0) 0) = 18 \<and>
    take 17 (seed196_152_aperture (seed196_152_row 0) 0) \<in> seed196_cover (rail4_iterate 0)"
    using seed196_anchor_entry by (simp add: seed196_3016_literal_aperture numeral_eq_Suc)
next
  fix k :: nat and ds :: "nat list" and exterior :: nat
  assume h: "length ds = 18 \<and> take 17 ds \<in> seed196_cover (rail4_iterate k)"
    and exterior: "exterior < 2"
  obtain bit where small: "bit < 2" and eq:
    "take 17 (fst (aperture_four ds (seed196_physical_port k) exterior)) =
     fst (aperture_four (take 17 ds) (seed196_physical_port k) bit)"
    using aperture_four_projection[OF h[THEN conjunct1], of "seed196_physical_port k" exterior] by blast
  have nz: "ds \<noteq> []" using h by auto
  show "length (fst (aperture_four ds (seed196_physical_port k) exterior)) = 18 \<and>
    take 17 (fst (aperture_four ds (seed196_physical_port k) exterior)) \<in>
      seed196_cover (rail4_iterate (Suc k))"
    using h rail4_block_sound[OF h[THEN conjunct2] small, of "seed196_physical_port k"]
    by (simp only: aperture_four_length[OF nz] eq rail4_iterate.simps)
qed

lemma seed196_sparse_observation:
  assumes run: "rail4_run k 0 rail4_initial = Some V"
    and words: "list_all (\<lambda>w. aperture_signature_word (aperture_emission_signature w)
      (rail4_port k) = word) (V ! 0)"
  shows "[seed196_152_sample k 0, seed196_152_sample k 1,
    seed196_152_sample k 2, seed196_152_sample k 3] = word"
proof -
  let ?ds = "seed196_152_aperture (seed196_152_row k) 0"
  have known: "map set V = rail4_iterate k \<and> length V = 14"
    using rail4_run_sound[OF run] by (simp add: rail4_cert_def rail4_initial_exact rail4_initial_length)
  have member: "take 17 ?ds \<in> seed196_cover (map set V)"
    using seed196_cover_reachable[of k] known by simp
  have head: "rail4 (take 17 ?ds) 0 \<in> set (V ! 0)"
    using rail4_member[OF member, of 0] known[THEN conjunct2] by simp
  have observed: "aperture_signature_word (aperture_emission_signature (rail4 (take 17 ?ds) 0))
      (rail4_port k) = word"
    using words unfolding list_all_iff by (rule bspec) (rule head)
  have signature_eq: "aperture_emission_signature (rail4 (take 17 ?ds) 0) = aperture_emission_signature ?ds"
    using seed196_cover_reachable[of k]
    by (simp add: aperture_emission_signature_def nth_take)
  have emitted: "snd (aperture_four ?ds (seed196_physical_port k) (seed196_exterior_bit k)) = word"
    using observed signature_eq seed196_cover_reachable[of k]
    by (simp add: aperture_emission_signature_factor seed196_port_executable)
  show ?thesis using emitted by (simp only: seed196_block_physical_action snd_conv)
qed

ML \<open>
 val checked = @{thms seed196_cover_reachable seed196_sparse_observation};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted sparse observation";
\<close>
end
