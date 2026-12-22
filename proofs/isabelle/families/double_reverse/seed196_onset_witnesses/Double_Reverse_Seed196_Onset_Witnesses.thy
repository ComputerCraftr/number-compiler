theory Double_Reverse_Seed196_Onset_Witnesses
  imports Double_Reverse_Seed196_Samples.Double_Reverse_Seed196_Samples
    Double_Reverse_Seed196_3015_Witness.Double_Reverse_Seed196_3015_Witness
    Double_Reverse_Readout_Period.Double_Reverse_Readout_Period
begin

text \<open>The physical period comes from the overlapping cover. Four
sparse observations exclude the two maximal proper divisor lags and
compare the predecessor to its image one full period later.\<close>

lemma seed196_cut152_split256_samples:
  "seed196_152_sample 0 0 = 5" "seed196_152_sample 64 0 = 0"
  using rail4_observed_sound[OF rail4_sample0] rail4_observed_sound[OF rail4_sample64]
  by simp_all

lemma seed196_cut152_split384_samples:
  "seed196_152_sample 64 2 = 1" "seed196_152_sample 160 2 = 0"
  using rail4_observed_sound[OF rail4_sample64] rail4_observed_sound[OF rail4_sample160]
  by simp_all

lemma seed196_cut152_predecessor_pair:
  "rail_digit True 152 ((reflected_physical_word 2 ^^ 3015) [6,9,1]) 3015 \<noteq>
    rail_digit True 152 ((reflected_physical_word 2 ^^ 3783) [6,9,1]) 3783"
proof -
  have sample: "seed196_152_sample 191 3 = 6"
    using rail4_observed_sound[OF rail4_sample191] by simp
  have "rail_digit True 152 ((reflected_physical_word 2 ^^ 3783) [6,9,1]) 3783 = 6"
    using sample seed196_152_sample_physical[of 191 3] by simp
  then show ?thesis using seed196_3015_cut152 by simp
qed

lemma seed196_cut152_split256:
  "rail_digit True 152 ((reflected_physical_word 2 ^^ 3016) [6,9,1]) 3016 \<noteq>
    rail_digit True 152 ((reflected_physical_word 2 ^^ 3272) [6,9,1]) 3272"
  using seed196_cut152_split256_samples seed196_152_sample_physical[of 0 0]
    seed196_152_sample_physical[of 64 0] by simp

lemma seed196_cut152_split384:
  "rail_digit True 152 ((reflected_physical_word 2 ^^ 3274) [6,9,1]) 3274 \<noteq>
    rail_digit True 152 ((reflected_physical_word 2 ^^ 3658) [6,9,1]) 3658"
  using seed196_cut152_split384_samples seed196_152_sample_physical[of 64 2]
    seed196_152_sample_physical[of 160 2] by simp

definition seed196_cut152_stream :: "nat \<Rightarrow> nat" where
  "seed196_cut152_stream k = rail_digit True 152
    ((reflected_physical_word 2 ^^ (3016+k)) [6,9,1]) (3016+k)"

lemma seed196_cut152_stream_period:
  "seed196_cut152_stream (k+768) = seed196_cut152_stream k"
  using seed196_cut152_physical_return[of "3016+k"]
  by (simp add: seed196_cut152_stream_def add.assoc)

lemma seed196_cut152_stream_split256:
  "seed196_cut152_stream (0+256) \<noteq> seed196_cut152_stream 0"
  using seed196_cut152_split256
  by (simp add: seed196_cut152_stream_def; blast)

lemma seed196_cut152_stream_split384:
  "seed196_cut152_stream (258+384) \<noteq> seed196_cut152_stream 258"
  using seed196_cut152_split384
  by (simp add: seed196_cut152_stream_def; blast)

lemma proper_factor_768:
  assumes "d dvd (768::nat)" "d < 768"
  shows "d dvd 384 \<or> d dvd 256"
proof -
  obtain q where e: "768 = d*q" using assms by (auto simp: dvd_def)
  have div: "q dvd 768" using e by (metis dvd_triv_right)
  have "2 dvd q \<or> 3 dvd q"
  proof (rule ccontr)
    assume neg: "\<not>(2 dvd q \<or> 3 dvd q)"
    have m2: "q mod 2 = 1" and m3: "q mod 3 = 1 \<or> q mod 3 = 2"
      using neg by presburger+
    have c2: "coprime q 2" by (simp add: coprime_iff_gcd_eq_1 gcd_non_0_nat m2)
    have c3: "coprime q 3" using m3 by (auto simp: coprime_iff_gcd_eq_1 gcd_non_0_nat)
    have factor: "(2::nat)^8 * 3 = 768" by (simp add: power_numeral_reduce)
    have "coprime q (2^8 * 3)" using c2 c3
      by (auto simp only: coprime_mult_right_iff coprime_power_right_iff)
    then have "coprime q 768" by (simp only: factor)
    then have "q=1" using div by (simp add: coprime_iff_gcd_eq_1 gcd_proj1_if_dvd)
    then show False using e assms by simp
  qed
  then show ?thesis
  proof
    assume "2 dvd q"
    then obtain z where "q=2*z" by (auto simp: dvd_def)
    then have "768 = 2*(d*z)" using e by (simp add: ac_simps)
    then show ?thesis by (intro disjI1 dvdI[where k=z]) arith
  next
    assume "3 dvd q"
    then obtain z where "q=3*z" by (auto simp: dvd_def)
    then have "768 = 3*(d*z)" using e by (simp add: ac_simps)
    then show ?thesis by (intro disjI2 dvdI[where k=z]) arith
  qed
qed

theorem seed196_cut152_primitive:
  assumes p: "\<And>k. seed196_cut152_stream (k+p) = seed196_cut152_stream k" and positive: "0 < p"
  shows "768 \<le> p"
proof (rule ccontr)
  assume "\<not>768 \<le> p"
  then have small: "gcd p 768 < 768" using gcd_le1_nat[of p 768] positive by arith
  note g = period_gcd[OF p seed196_cut152_stream_period]
  show False using proper_factor_768[OF gcd_dvd2 small]
    by (meson period_multiple[where f=seed196_cut152_stream and p="gcd p 768", OF g]
      seed196_cut152_stream_split256 seed196_cut152_stream_split384)
qed

theorem seed196_cut152_least_start:
  assumes period: "\<And>t. start \<le> t \<Longrightarrow>
    rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
  shows "3016 \<le> start"
proof (rule ccontr)
  assume "\<not>3016 \<le> start"
  then have "start \<le> 3015" by arith
  then have eq: "rail_digit True 152 ((reflected_physical_word 2 ^^ (3015+768)) [6,9,1]) (3015+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ 3015) [6,9,1]) 3015"
    by (rule period)
  have normalized: "rail_digit True 152 ((reflected_physical_word 2 ^^ 3783) [6,9,1]) 3783 =
    rail_digit True 152 ((reflected_physical_word 2 ^^ 3015) [6,9,1]) 3015"
    using eq by simp
  show False by (rule seed196_cut152_predecessor_pair[THEN notE, OF normalized[symmetric]])
qed

ML \<open>
 val checked = @{thms seed196_cut152_split256 seed196_cut152_split384
   seed196_cut152_predecessor_pair
   seed196_cut152_primitive seed196_cut152_least_start};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted onset witnesses";
\<close>
end
