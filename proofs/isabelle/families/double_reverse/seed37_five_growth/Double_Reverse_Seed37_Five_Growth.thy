theory Double_Reverse_Seed37_Five_Growth
  imports Double_Reverse_Seed37_Five_Windows.Double_Reverse_Seed37_Five_Windows
begin

text \<open>A rightward row does not inspect the exterior inlet until its
last cell. The growth rule adds one leading cell and retains 20 row cells.\<close>

lemma seed37_growth_first_window:
  assumes phase: "p mod 4 = 0" and size: "length xs = 21"
  shows "seed37_five_window (seed37_five_step p edge xs inlet) 0 =
    take 5 (aperture_row (edge # seed37_five_window xs 0) 0 True)"
proof (rule nth_equalityI)
  show "length (seed37_five_window (seed37_five_step p edge xs inlet) 0) =
      length (take 5 (aperture_row (edge # seed37_five_window xs 0) 0 True))"
    by (simp add: seed37_five_window_def seed37_five_step_def phase size aperture_row_def)
  have ne: "xs \<noteq> []" using size by auto
  fix j assume "j < length (seed37_five_window (seed37_five_step p edge xs inlet) 0)"
  then have bound: "j < 5" unfolding seed37_five_window_def by simp
  show "seed37_five_window (seed37_five_step p edge xs inlet) 0 ! j =
      take 5 (aperture_row (edge # seed37_five_window xs 0) 0 True) ! j"
    using bound size
    by (cases j; simp add: seed37_five_window_def seed37_five_step_def phase size
        aperture_row_def nth_take nth_map hd_conv_nth[OF ne])
qed

lemma seed37_growth_interior_window:
  assumes phase: "p mod 4 = 0" and size: "length xs = 21" and ix: "Suc i < 17"
  shows "seed37_five_window (seed37_five_step p edge xs inlet) (Suc i) =
    aperture_row (seed37_five_window xs i) (seed37_five_window xs (Suc i) ! 4) True"
proof -
  have room: "5 \<le> 20 - i" and fit: "i + 6 \<le> length xs" using ix size by arith+
  have "seed37_five_window (seed37_five_step p edge xs inlet) (Suc i) =
      seed37_five_window (aperture_row xs 0 True) i"
    by (simp add: seed37_five_window_def seed37_five_step_def phase drop_take min.absorb1 room)
  also have "... = aperture_row (seed37_five_window xs i) (seed37_five_window xs (Suc i) ! 4) True"
    by (rule seed37_right_overlap_image[OF fit])
  finally show ?thesis .
qed

ML \<open>
 val checked = @{thms seed37_growth_first_window
   seed37_growth_interior_window};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted seed 37 growth windows";
\<close>
end
