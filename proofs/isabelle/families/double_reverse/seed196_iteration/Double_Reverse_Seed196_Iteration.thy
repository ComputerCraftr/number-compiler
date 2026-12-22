theory Double_Reverse_Seed196_Iteration
  imports Double_Reverse_Seed196_Image.Double_Reverse_Seed196_Image
begin

fun rail4_iterate :: "nat \<Rightarrow> nat list set list" where
  "rail4_iterate 0 = seed196_anchor"
| "rail4_iterate (Suc k) = rail4_block (seed196_physical_port k) (rail4_iterate k)"

definition rail4_uniform :: "nat list set list \<Rightarrow> bool" where
  "rail4_uniform U \<longleftrightarrow> (\<forall>u\<in>U ! 0. \<forall>v\<in>U ! 0.
    aperture_emission_signature u = aperture_emission_signature v)"

definition rail4_label :: "nat list set list \<Rightarrow> nat \<times> nat" where
  "rail4_label U = (THE s. \<exists>u\<in>U ! 0. aperture_emission_signature u = s)"

lemma rail4_label_eq:
  assumes same: "rail4_uniform U" and u: "u \<in> U ! 0"
  shows "aperture_emission_signature u = rail4_label U"
  unfolding rail4_label_def
proof (rule sym, rule the_equality)
  show "\<exists>v\<in>U ! 0. aperture_emission_signature v = aperture_emission_signature u"
    by (rule bexI[OF refl u])
next
  fix d assume "\<exists>v\<in>U ! 0. aperture_emission_signature v = d"
  then obtain v where v: "v \<in> U ! 0" and eq: "aperture_emission_signature v = d" by blast
  have "aperture_emission_signature v = aperture_emission_signature u"
    by (rule same[unfolded rail4_uniform_def, rule_format, OF v u])
  then show "d = aperture_emission_signature u" by (simp only: eq)
qed

lemma rail4_anchor_uniform: "rail4_uniform (rail4_iterate 0)"
  by (auto simp: rail4_uniform_def seed196_anchor_def aperture_emission_signature_def
    aperture_carry_def double_reverse_first_pass_cell_def threshold5_digit_def)

theorem seed196_period_from_computed_cover:
  assumes uniform: "\<And>i. 0 < i \<Longrightarrow> i < 192 \<Longrightarrow> rail4_uniform (rail4_iterate i)"
    and ret: "seed196_cover (rail4_iterate 192) \<subseteq> seed196_cover seed196_anchor"
    and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  let ?labels = "map (\<lambda>i. rail4_label (rail4_iterate i)) [0..<192]"
  have span: "length ?labels = 192" by simp
  have seg: "seed196_segment 0 ?labels (seed196_cover seed196_anchor) (seed196_cover seed196_anchor)"
  proof (unfold seed196_segment_def, intro exI[where x="\<lambda>k. seed196_cover (rail4_iterate k)"] conjI)
    show "seed196_cover seed196_anchor \<subseteq> seed196_cover (rail4_iterate 0)" by simp
    show "seed196_cover (rail4_iterate (length ?labels)) \<subseteq> seed196_cover seed196_anchor"
      using ret by (simp only: span)
    show "\<forall>i<length ?labels. \<forall>xs\<in>seed196_cover (rail4_iterate i).
        aperture_emission_signature xs = ?labels ! i \<and>
        (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (0+i)) bit)
          \<in> seed196_cover (rail4_iterate (Suc i)))"
    proof (intro allI impI ballI)
      fix i :: nat and xs :: "nat list"
      assume ix: "i < length ?labels" and m: "xs \<in> seed196_cover (rail4_iterate i)"
      have bound: "i < 192" using ix by simp
      have same: "rail4_uniform (rail4_iterate i)"
        by (cases "i=0") (simp only: rail4_anchor_uniform, rule uniform, simp, rule bound)
      have sig: "aperture_emission_signature xs = rail4_label (rail4_iterate i)"
        by (rule seed196_cover_signature[OF m rail4_label_eq[OF same]])
      show "aperture_emission_signature xs = ?labels ! i \<and>
        (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (0+i)) bit)
          \<in> seed196_cover (rail4_iterate (Suc i)))"
        using bound sig by (simp add: rail4_block_sound[OF m])
    qed
  qed
  show ?thesis by (rule seed196_period_from_cover_return[OF seg span start])
qed

ML \<open>
 val checked = @{thms rail4_label_eq rail4_anchor_uniform seed196_period_from_computed_cover};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted cover iteration";
\<close>
end
