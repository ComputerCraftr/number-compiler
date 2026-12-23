theory Double_Reverse_Seed37_Anchor
  imports Double_Reverse_Cut_Guards.Double_Reverse_Chunk_Driver
begin

definition seed37_five_window :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "seed37_five_window xs i = take 5 (drop i xs)"

definition seed37_five_admits :: "nat list set list \<Rightarrow> nat list \<Rightarrow> bool" where
  "seed37_five_admits cover xs \<longleftrightarrow> length cover = 17 \<and> length xs = 21 \<and>
    (\<forall>i<17. seed37_five_window xs i \<in> cover ! i)"

definition seed37_five_initial :: "nat list" where
  "seed37_five_initial = [9,5,7,1,7,8,4,5,3,1,2,1,6,2,7,0,0,4,8,8,9]"

definition seed37_five_anchor :: "nat list set list" where
  "seed37_five_anchor = map (\<lambda>i. {seed37_five_window seed37_five_initial i}) [0..<17]"

lemma seed37_initial_admitted: "seed37_five_admits seed37_five_anchor seed37_five_initial"
  unfolding seed37_five_admits_def seed37_five_anchor_def
  by (simp add: nth_map nth_upt seed37_five_initial_def)

ML \<open>
  val checked = @{thms seed37_initial_admitted seed37_five_anchor_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed 37 anchor";
\<close>
end
