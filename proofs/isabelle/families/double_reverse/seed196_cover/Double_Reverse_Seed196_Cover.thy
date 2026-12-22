theory Double_Reverse_Seed196_Cover
  imports Double_Reverse_Seed196_Projection.Double_Reverse_Seed196_Projection
begin

text \<open>Each bucket constrains four adjacent digits. The first bucket
allows both the literal entry and a different returning head. Both give
the same emission signature, even though the second digits differ.\<close>

definition seed196_anchor :: "nat list set list" where
  "seed196_anchor =
    [{[5,3,0,0],[5,7,4,6]},
    {[3,0,0,0],[7,4,6,0]},
    {[0,0,0,4],[4,6,0,7]},
    {[0,0,4,9],[6,0,7,2]},
    {[0,4,9,8],[0,4,9,9],[0,7,2,9]},
    {[4,9,8,5],[4,9,9,3],[7,2,9,3]},
    {[2,9,3,7],[9,8,5,4],[9,9,3,2]},
    {[8,5,4,3],[9,3,2,1],[9,3,7,5]},
    {[3,2,1,9],[3,7,5,3],[5,4,3,4]},
    {[2,1,9,4],[4,3,4,0],[7,5,3,0]},
    {[1,9,4,2],[3,4,0,5],[3,4,0,8],[5,3,0,9]},
    {[3,0,9,4],[4,0,5,0],[4,0,8,7],[9,4,2,4]},
    {[0,5,0,3],[0,5,0,6],[0,5,0,7],[0,8,7,6],[0,9,4,4],[4,2,4,4],[4,2,4,5]},
    {[2,4,4,2],[2,4,4,3],[2,4,5,8],[5,0,3,0],[5,0,6,8],[5,0,7,2],[8,7,6,5],[8,7,6,9],[9,4,4,5]}]"

definition seed196_cover :: "nat list set list \<Rightarrow> nat list set" where
  "seed196_cover buckets = {xs. length xs = 17 \<and>
    (\<forall>i<14. take 4 (drop i xs) \<in> buckets ! i)}"

lemma seed196_anchor_entry:
  "[5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5] \<in> seed196_cover seed196_anchor"
proof -
  have all: "list_all (\<lambda>i. take 4 (drop i [5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5])
    \<in> seed196_anchor ! i) [0..<14]" by code_simp
  show ?thesis using all by (simp add: seed196_cover_def list_all_iff)
qed

lemma seed196_cover_signature:
  assumes member: "xs \<in> seed196_cover buckets"
    and uniform: "\<And>w. w \<in> buckets ! 0 \<Longrightarrow> aperture_emission_signature w = label"
  shows "aperture_emission_signature xs = label"
proof -
  have len: "length xs = 17" and windows: "\<forall>i<14. take 4 (drop i xs) \<in> buckets ! i"
    using member unfolding seed196_cover_def by auto
  have w: "take 4 xs \<in> buckets ! 0" using windows[rule_format, of 0] by simp
  show ?thesis using uniform[OF w] len
    by (simp add: aperture_emission_signature_def nth_take)
qed

lemma seed196_anchor_signature:
  assumes "xs \<in> seed196_cover seed196_anchor"
  shows "aperture_emission_signature xs = (5,1)"
  by (rule seed196_cover_signature[OF assms])
    (auto simp: seed196_anchor_def aperture_emission_signature_def aperture_carry_def
       double_reverse_first_pass_cell_def threshold5_digit_def)

definition seed196_segment ::
  "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list set \<Rightarrow> nat list set \<Rightarrow> bool" where
  "seed196_segment k labels A B \<longleftrightarrow>
    (\<exists>states. A \<subseteq> states 0 \<and> states (length labels) \<subseteq> B \<and>
      (\<forall>i<length labels. \<forall>xs\<in>states i.
        aperture_emission_signature xs = labels ! i \<and>
        (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (k+i)) bit)
          \<in> states (Suc i))))"

lemma seed196_segment_compose:
  assumes left: "seed196_segment k us A B"
    and right: "seed196_segment (k+length us) vs B C"
  shows "seed196_segment k (us @ vs) A C"
proof -
  obtain L where enter: "A \<subseteq> L 0" and meet: "L (length us) \<subseteq> B"
    and l: "\<forall>i<length us. \<forall>xs\<in>L i. aperture_emission_signature xs = us ! i \<and>
      (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (k+i)) bit) \<in> L (Suc i))"
    using left unfolding seed196_segment_def by blast
  obtain R where start: "B \<subseteq> R 0" and finish: "R (length vs) \<subseteq> C"
    and r: "\<forall>i<length vs. \<forall>xs\<in>R i. aperture_emission_signature xs = vs ! i \<and>
      (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (k+length us+i)) bit) \<in> R (Suc i))"
    using right unfolding seed196_segment_def by blast
  let ?S = "\<lambda>i. if i < length us then L i else R (i-length us)"
  have bridge: "L i \<subseteq> ?S i" if "i \<le> length us" for i
    using that meet start by (cases "i = length us") auto
  show ?thesis unfolding seed196_segment_def
  proof (intro exI[where x="?S"] conjI)
    show "A \<subseteq> ?S 0" using enter bridge[of 0] by auto
    show "?S (length (us @ vs)) \<subseteq> C" using finish by simp
    show "\<forall>i<length (us @ vs). \<forall>xs\<in>?S i.
      aperture_emission_signature xs = (us @ vs) ! i \<and>
      (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (k+i)) bit) \<in> ?S (Suc i))"
    proof (intro allI impI ballI)
      fix i xs assume bound: "i < length (us @ vs)" and mem: "xs \<in> ?S i"
      show "aperture_emission_signature xs = (us @ vs) ! i \<and>
        (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port (k+i)) bit) \<in> ?S (Suc i))"
      proof (cases "i < length us")
        case True
        have sub: "L (Suc i) \<subseteq> ?S (Suc i)" using True by (intro bridge) simp
        have here: "xs \<in> L i" using True mem by simp
        show ?thesis using l[rule_format, OF True here] sub by (simp only: nth_append True if_True; blast)
      next
        case False
        have j: "i - length us < length vs" using bound False by (simp; arith)
        have here: "xs \<in> R (i-length us)" using False mem by simp
        have shift: "k+length us+(i-length us) = k+i" "Suc i-length us = Suc (i-length us)"
          using False by arith+
        show ?thesis using r[rule_format, OF j here] False
          by (simp add: nth_append shift)
      qed
    qed
  qed
qed

theorem seed196_period_from_cover_return:
  assumes loop: "seed196_segment 0 labels (seed196_cover seed196_anchor) (seed196_cover seed196_anchor)"
    and span: "length labels = 192"
    and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  obtain states where entry: "seed196_cover seed196_anchor \<subseteq> states 0"
    and final: "states 192 \<subseteq> seed196_cover seed196_anchor"
    and action: "\<forall>i<192. \<forall>xs\<in>states i. aperture_emission_signature xs = labels ! i \<and>
      (\<forall>bit<2. fst (aperture_four xs (seed196_physical_port i) bit) \<in> states (Suc i))"
    using loop unfolding seed196_segment_def by (simp only: span add_0; blast)
  show ?thesis
  proof (rule seed196_projected_signature_period[where
      cover="\<lambda>k xs. xs \<in> states (k mod 192)" and labels="\<lambda>p. labels ! p"])
    show "[5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5] \<in> states (0 mod 192)"
      using entry seed196_anchor_entry by auto
  next
    fix k bit :: nat and xs :: "nat list"
    assume member: "xs \<in> states (k mod 192)" and b: "bit < 2"
    have small: "k mod 192 < 192" by simp
    have step: "fst (aperture_four xs (seed196_physical_port k) bit) \<in> states (Suc (k mod 192))"
      using action[rule_format, OF small member] b by (simp only: seed196_port_mod192; blast)
    have sub: "states (Suc (k mod 192)) \<subseteq> states (Suc k mod 192)"
    proof -
      have eq: "Suc k mod 192 = Suc (k mod 192) mod 192"
        by (metis mod_Suc_eq)
      show ?thesis
      proof (cases "Suc (k mod 192) = 192")
        case True
        then show ?thesis using final entry by (subst eq; simp only: True; simp; blast)
      next
        case False
        then have "Suc (k mod 192) < 192" using small by arith
        then show ?thesis by (subst eq; simp)
      qed
    qed
    show "fst (aperture_four xs (seed196_physical_port k) bit) \<in> states (Suc k mod 192)"
      using step sub by blast
  next
    fix k :: nat and xs :: "nat list"
    assume m: "xs \<in> states (k mod 192)"
    have sm: "k mod 192 < 192" by simp
    show "aperture_emission_signature xs = labels ! (k mod 192)"
      using action[rule_format, OF sm m] by blast
  next
    show "3016 \<le> t" by (rule start)
  qed
qed

ML \<open>
 val checked = @{thms seed196_anchor_entry seed196_cover_signature seed196_anchor_signature
   seed196_segment_compose seed196_period_from_cover_return};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted cover";
\<close>
end
