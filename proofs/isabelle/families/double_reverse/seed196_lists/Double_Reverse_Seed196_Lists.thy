theory Double_Reverse_Seed196_Lists
  imports Double_Reverse_Seed196_Iteration.Double_Reverse_Seed196_Iteration
begin

text \<open>Represent a cover by finite buckets. Duplicate elimination is local
to each image and preserves every possible overlap, including both choices
of the far inlet. Only the current cover is needed between passes.\<close>

type_synonym rail4_lists = "nat list list list"

definition rail4_pairs where
  "rail4_pairs right us vs = remdups (concat (map (\<lambda>u.
      map (\<lambda>v. if right then aperture_row u (v ! 3) True else aperture_row v (hd u) False)
        (filter (\<lambda>v. tl u = take 3 v) vs)) us))"

lemma rail4_pairs_exact:
  "set (rail4_pairs right us vs) = rail4_join right (set us) (set vs)"
  by (auto simp: rail4_pairs_def rail4_join_def; blast)

definition rail4_outer where
  "rail4_outer us = remdups (concat (map (\<lambda>u.
    [aperture_row u 0 True, aperture_row u 5 True]) us))"

lemma rail4_outer_exact:
  "set (rail4_outer us) =
    {w. \<exists>u\<in>set us. \<exists>b<2. w = aperture_row u (5*b) True}"
proof -
  have bits: "(\<exists>b<2. P b) = (P 0 \<or> P 1)" for P :: "nat \<Rightarrow> bool"
    by (simp add: numeral_2_eq_2 less_Suc_eq; blast)
  show ?thesis by (auto simp: rail4_outer_def bits; blast)
qed

definition rail4_pass :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> rail4_lists \<Rightarrow> rail4_lists" where
  "rail4_pass right grow edge U = map (\<lambda>i.
    if right \<and> \<not> grow then
      if i = 13 then rail4_outer (U ! 13)
      else rail4_pairs True (U ! i) (U ! Suc i)
    else if i = 0 then
      map (if grow then (\<lambda>u. (2*edge + threshold5_digit (hd u)) #
        take 3 (aperture_row u 0 True)) else (\<lambda>u. aperture_row u edge False)) (U ! 0)
    else rail4_pairs right (U ! (i-1)) (U ! i)) [0..<14]"

lemma rail4_pass_length [simp]: "length (rail4_pass r g e U) = 14"
  by (simp add: rail4_pass_def)

lemma rail4_pass_exact:
  assumes width: "length U = 14"
  shows "map set (rail4_pass r g e U) = rail4_image r g e (map set U)"
  unfolding rail4_pass_def rail4_image_def map_map
  apply (rule map_cong[OF refl])
  subgoal for i
    apply (cases "i = 13")
     apply (simp add: width rail4_outer_exact rail4_pairs_exact)
    subgoal
      apply (subgoal_tac "Suc i < 14" "i - 1 < 14")
        apply (simp add: width rail4_outer_exact rail4_pairs_exact)
       apply (simp; arith)
      apply (simp; arith)
      done
    done
  done

definition rail4_transfer where
  "rail4_transfer port U =
    (let (a,b,c,d) = port;
         H = rail4_pass False False (5*a) U;
         Y = rail4_pass True False 0 H;
         V = rail4_pass False False (5*c) Y
     in rail4_pass True True d V)"

lemma rail4_transfer_exact:
  assumes "length U = 14"
  shows "map set (rail4_transfer port U) = rail4_block port (map set U)"
  using assms by (cases port; simp add: rail4_transfer_def rail4_block_def Let_def
    rail4_pass_exact split: prod.splits)

definition rail4_agrees :: "rail4_lists \<Rightarrow> bool" where
  "rail4_agrees U = list_all (\<lambda>u. list_all (\<lambda>v.
    aperture_emission_signature u = aperture_emission_signature v) (U ! 0)) (U ! 0)"

lemma rail4_agrees_exact:
  "length U = 14 \<Longrightarrow> rail4_agrees U = rail4_uniform (map set U)"
  by (simp add: rail4_agrees_def rail4_uniform_def list_all_iff)

ML \<open>
 val checked = @{thms rail4_pass_exact rail4_transfer_exact rail4_agrees_exact};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted finite cover refinement";
\<close>
end
