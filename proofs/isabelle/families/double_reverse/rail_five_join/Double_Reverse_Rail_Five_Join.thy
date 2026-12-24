theory Double_Reverse_Rail_Five_Join
  imports Double_Reverse_Seed196_Aperture_Check.Double_Reverse_Seed196_Aperture_Check
    Double_Reverse_Seed37_Anchor.Double_Reverse_Seed37_Anchor
begin

text \<open>Join ordered windows only on their shared four digits.
The phase selects the carry direction, independently of the cover size.\<close>

lemma rail_five_windows_overlap:
  "tl (seed37_five_window xs i) = take 4 (seed37_five_window xs (Suc i))"
  by (simp add: seed37_five_window_def tl_take drop_Suc drop_tl)

definition rail_five_pair_list :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "rail_five_pair_list p left right = concat (map (\<lambda>u. map (\<lambda>v.
    if p mod 4 = 0 \<or> p mod 4 = 2 then aperture_row u (v ! 4) True
    else aperture_row v (hd u) False) (filter (\<lambda>v. tl u = take 4 v) right)) left)"

lemma rail_five_pair_transfer:
  assumes "u \<in> set left" "v \<in> set right" "tl u = take 4 v"
  shows "(if p mod 4 = 0 \<or> p mod 4 = 2 then aperture_row u (v ! 4) True
    else aperture_row v (hd u) False) \<in> set (rail_five_pair_list p left right)"
  using assms unfolding rail_five_pair_list_def by auto

ML \<open>
  val checked = @{thms rail_five_windows_overlap rail_five_pair_list_def rail_five_pair_transfer};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted five-digit overlap";
\<close>

end
