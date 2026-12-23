theory Double_Reverse_Seed37_Five_Local
  imports Double_Reverse_Seed37_Five.Double_Reverse_Seed37_Five
begin

text \<open>Adjacent five-cell windows overlap on four digits. The list
combinators calculate each image directly from compatible windows; no whole
aperture search or occurrence history is used. Both free inlet bits are
included at the outer boundary.\<close>

lemma seed37_five_windows_overlap:
  "tl (seed37_five_window xs i) = take 4 (seed37_five_window xs (Suc i))"
  by (simp add: seed37_five_window_def tl_take drop_Suc drop_tl)

lemma seed37_admitted_adjacent:
  assumes "seed37_five_admits (map set src) xs" "i < 16"
  shows "seed37_five_window xs i \<in> set (src ! i) \<and>
    seed37_five_window xs (Suc i) \<in> set (src ! Suc i) \<and>
    tl (seed37_five_window xs i) = take 4 (seed37_five_window xs (Suc i))"
  using assms seed37_five_windows_overlap[of xs i]
  unfolding seed37_five_admits_def by (auto simp: nth_map)

definition seed37_pair_list :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "seed37_pair_list p left right = concat (map (\<lambda>u. map (\<lambda>v.
    if p mod 4 = 0 \<or> p mod 4 = 2 then aperture_row u (v ! 4) True
    else aperture_row v (hd u) False) (filter (\<lambda>v. tl u = take 4 v) right)) left)"

definition seed37_bucket_list ::
  "nat \<Rightarrow> nat \<Rightarrow> nat list list list \<Rightarrow> nat \<Rightarrow> nat list list" where
  "seed37_bucket_list p edge src j =
    (if p mod 4 = 0 \<and> j = 0 then map (\<lambda>w. take 5 (aperture_row (edge # w) 0 True)) (src ! 0)
     else if p mod 4 = 2 \<and> j = 16 then concat (map (\<lambda>u. map (\<lambda>b.
       aperture_row u (if b then 5 else 0) True) [False, True]) (src ! 16))
     else if p mod 4 \<noteq> 0 \<and> p mod 4 \<noteq> 2 \<and> j = 0 then
       map (\<lambda>w. aperture_row w edge False) (src ! 0)
     else if p mod 4 = 2 then seed37_pair_list p (src ! j) (src ! Suc j)
     else seed37_pair_list p (src ! (j-1)) (src ! j))"

definition seed37_cover_list ::
  "nat \<Rightarrow> nat \<Rightarrow> nat list list list \<Rightarrow> nat list list list" where
  "seed37_cover_list p edge src = map (remdups \<circ> seed37_bucket_list p edge src) [0..<17]"

lemma seed37_pair_transfer:
  assumes "u \<in> set left" "v \<in> set right" "tl u = take 4 v"
  shows "(if p mod 4 = 0 \<or> p mod 4 = 2 then aperture_row u (v ! 4) True
    else aperture_row v (hd u) False) \<in> set (seed37_pair_list p left right)"
  using assms unfolding seed37_pair_list_def by auto

lemma seed37_local_pair_transfer:
  assumes "length src = 17" "i < 16" "u \<in> set (src ! i)"
    "v \<in> set (src ! Suc i)" "tl u = take 4 v"
  shows "(if p mod 4 = 0 \<or> p mod 4 = 2 then aperture_row u (v ! 4) True
    else aperture_row v (hd u) False) \<in>
      set (seed37_cover_list p edge src ! (if p mod 4 = 2 then i else Suc i))"
  using assms seed37_pair_transfer[OF assms(3,4,5), of p]
  unfolding seed37_cover_list_def seed37_bucket_list_def
  by (auto simp: nth_map nth_upt; arith)

lemma seed37_local_growth_boundary:
  assumes "length src = 17" "p mod 4 = 0" "w \<in> set (src ! 0)"
  shows "take 5 (aperture_row (edge # w) 0 True) \<in> set (seed37_cover_list p edge src ! 0)"
  using assms unfolding seed37_cover_list_def seed37_bucket_list_def by simp

lemma seed37_local_right_boundary:
  assumes "length src = 17" "p mod 4 = 2" "w \<in> set (src ! 16)"
  shows "aperture_row w (if b then 5 else 0) True \<in> set (seed37_cover_list p edge src ! 16)"
  using assms unfolding seed37_cover_list_def seed37_bucket_list_def by (cases b) auto

lemma seed37_local_left_boundary:
  assumes "length src = 17" "p mod 4 \<noteq> 0" "p mod 4 \<noteq> 2" "w \<in> set (src ! 0)"
  shows "aperture_row w edge False \<in> set (seed37_cover_list p edge src ! 0)"
  using assms unfolding seed37_cover_list_def seed37_bucket_list_def by simp

definition seed37_anchor_list :: "nat list list list" where
  "seed37_anchor_list = map (\<lambda>i. [seed37_five_window seed37_five_initial i]) [0..<17]"

lemma seed37_anchor_list_set: "map set seed37_anchor_list = seed37_five_anchor"
  by (simp add: seed37_anchor_list_def seed37_five_anchor_def map_map)

lemma seed37_anchor_first_local_image:
  "length (seed37_cover_list 1 edge seed37_anchor_list) = 17"
  by (simp add: seed37_cover_list_def)

ML \<open>
  val checked = @{thms seed37_five_windows_overlap seed37_admitted_adjacent seed37_pair_transfer seed37_local_pair_transfer
    seed37_local_growth_boundary seed37_local_right_boundary seed37_local_left_boundary
    seed37_anchor_list_set seed37_anchor_first_local_image};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed 37 local overlap";
\<close>
end
