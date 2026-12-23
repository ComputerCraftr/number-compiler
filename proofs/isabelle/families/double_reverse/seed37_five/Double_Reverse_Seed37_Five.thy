theory Double_Reverse_Seed37_Five
  imports Double_Reverse_Seed196_Reduction.Double_Reverse_Seed196_Reduction
begin

text \<open>Five-cell overlapping windows for a 21-cell aperture. This
conditional action constructs a successor cover from all admitted words.
The example word is not bound to a physical seed here. The theory does not
assert cover closure or continuation of the sampled driver.\<close>

definition seed37_five_window :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "seed37_five_window xs i = take 5 (drop i xs)"

definition seed37_five_admits :: "nat list set list \<Rightarrow> nat list \<Rightarrow> bool" where
  "seed37_five_admits cover xs \<longleftrightarrow> length cover = 17 \<and> length xs = 21 \<and>
    (\<forall>i<17. seed37_five_window xs i \<in> cover ! i)"

definition seed37_five_step :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> nat list" where
  "seed37_five_step phase edge xs inlet =
    (if phase mod 4 = 0 then aperture_carry edge (hd xs) # take 20 (aperture_row xs 0 True)
     else if phase mod 4 = 2 then aperture_row xs (if inlet then 5 else 0) True
     else aperture_row xs edge False)"

definition seed37_five_image :: "nat \<Rightarrow> nat \<Rightarrow> nat list set list \<Rightarrow> nat list set list" where
  "seed37_five_image phase edge cover = map (\<lambda>i.
    {seed37_five_window (seed37_five_step phase edge xs b) i | xs b.
      seed37_five_admits cover xs}) [0..<17]"

lemma seed37_five_step_length:
  assumes "length xs = 21"
  shows "length (seed37_five_step phase edge xs b) = 21"
  using assms by (simp add: seed37_five_step_def aperture_row_def)

lemma seed37_five_image_sound:
  assumes "seed37_five_admits cover xs"
  shows "seed37_five_admits (seed37_five_image phase edge cover)
    (seed37_five_step phase edge xs b)"
  using assms seed37_five_step_length[of xs phase edge b]
  unfolding seed37_five_admits_def seed37_five_image_def
  by (auto simp: nth_map nth_upt)

definition seed37_five_initial :: "nat list" where
  "seed37_five_initial = [9,5,7,1,7,8,4,5,3,1,2,1,6,2,7,0,0,4,8,8,9]"

definition seed37_five_anchor :: "nat list set list" where
  "seed37_five_anchor = map (\<lambda>i. {seed37_five_window seed37_five_initial i}) [0..<17]"

ML \<open>
  val checked = @{thms seed37_five_step_length seed37_five_image_sound
    seed37_five_anchor_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed 37 five-window binding";
\<close>
end
