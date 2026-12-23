theory Double_Reverse_Seed37_Five_Windows
  imports Double_Reverse_Seed37_Five_Local.Double_Reverse_Seed37_Five_Local
begin

text \<open>A local row of five output digits depends on exactly the five
matching input digits and one boundary digit. The boundary is selected from
the next input position, the preceding input position, or the supplied
external inlet. No source orbit or period is assumed.\<close>

definition seed37_window_inlet :: "nat list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat" where
  "seed37_window_inlet xs inlet right i =
    (if right then (if i+5 < length xs then xs ! (i+5) else inlet)
     else if i=0 then inlet else xs ! (i-1))"

lemma seed37_five_row_window:
  assumes fit: "i + 5 \<le> length xs"
  shows "seed37_five_window (aperture_row xs inlet right) i =
    aperture_row (seed37_five_window xs i) (seed37_window_inlet xs inlet right i) right"
proof (rule nth_equalityI)
  have len: "length (seed37_five_window xs i) = 5"
    using fit by (simp add: seed37_five_window_def)
  show "length (seed37_five_window (aperture_row xs inlet right) i) =
      length (aperture_row (seed37_five_window xs i) (seed37_window_inlet xs inlet right i) right)"
    using fit by (simp add: seed37_five_window_def aperture_row_def)
  fix j assume "j < length (seed37_five_window (aperture_row xs inlet right) i)"
  then have cases: "j = 0 \<or> j = 1 \<or> j = 2 \<or> j = 3 \<or> j = 4"
    using fit by (simp add: seed37_five_window_def aperture_row_def; arith)
  have pos: "0 < length xs" using fit by arith
  show "seed37_five_window (aperture_row xs inlet right) i ! j =
      aperture_row (seed37_five_window xs i) (seed37_window_inlet xs inlet right i) right ! j"
    using cases fit len pos
    by (auto simp: seed37_five_window_def seed37_window_inlet_def
        aperture_row_def nth_take nth_drop nth_map add.commute add.left_commute
        split: if_splits)
qed

lemma seed37_window_neighbor_right:
  assumes "i + 6 \<le> length xs"
  shows "seed37_five_window xs (Suc i) ! 4 = xs ! (i+5)"
  using assms by (simp add: seed37_five_window_def nth_take nth_drop add.commute)

lemma seed37_window_neighbor_left:
  assumes "i + 5 \<le> length xs"
  shows "hd (seed37_five_window xs i) = xs ! i"
  using assms by (simp add: seed37_five_window_def hd_drop_conv_nth)

lemma seed37_right_overlap_image:
  assumes fit: "i + 6 \<le> length xs"
  shows "seed37_five_window (aperture_row xs inlet True) i =
    aperture_row (seed37_five_window xs i) (seed37_five_window xs (Suc i) ! 4) True"
  using seed37_five_row_window[of i xs inlet True] seed37_window_neighbor_right[OF fit] fit
  by (simp add: seed37_window_inlet_def)

lemma seed37_left_overlap_image:
  assumes fit: "i + 6 \<le> length xs"
  shows "seed37_five_window (aperture_row xs inlet False) (Suc i) =
    aperture_row (seed37_five_window xs (Suc i)) (hd (seed37_five_window xs i)) False"
  using seed37_five_row_window[of "Suc i" xs inlet False] seed37_window_neighbor_left[of i xs] fit
  by (simp add: seed37_window_inlet_def)

lemma seed37_right_exterior_image:
  assumes fit: "i + 5 = length xs"
  shows "seed37_five_window (aperture_row xs inlet True) i =
    aperture_row (seed37_five_window xs i) inlet True"
  using seed37_five_row_window[of i xs inlet True] fit by (simp add: seed37_window_inlet_def)

lemma seed37_left_boundary_image:
  assumes fit: "5 \<le> length xs"
  shows "seed37_five_window (aperture_row xs inlet False) 0 =
    aperture_row (seed37_five_window xs 0) inlet False"
  using seed37_five_row_window[of 0 xs inlet False] fit by (simp add: seed37_window_inlet_def)

ML \<open>
 val checked = @{thms seed37_five_row_window seed37_window_neighbor_right
   seed37_window_neighbor_left seed37_right_overlap_image seed37_left_overlap_image
   seed37_right_exterior_image seed37_left_boundary_image};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted Seed 37 window transfer";
\<close>
end
