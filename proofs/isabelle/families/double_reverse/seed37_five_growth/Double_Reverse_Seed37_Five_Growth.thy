theory Double_Reverse_Seed37_Five_Growth
  imports Double_Reverse_Seed37_Five_Windows.Double_Reverse_Seed37_Five_Windows
begin

text \<open>A rightward row does not inspect the exterior inlet until its
last cell. The growth rule adds one leading cell and retains 20 row cells.\<close>

lemma seed37_right_prefix_inlet_independent:
  assumes "n < length xs"
  shows "take n (aperture_row_right xs a) = take n (aperture_row_right xs b)"
  using assms
proof (induction n arbitrary: xs a b)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using Suc.prems by simp
  next
    case (Cons d ds)
    note outer = Cons
    show ?thesis
    proof (cases ds)
      case Nil
      then show ?thesis using Suc.prems outer by simp
    next
      case (Cons e es)
      have size: "n < length (e # es)" using Suc.prems outer Cons by simp
      have rec: "take n (aperture_row_right (e # es) a) =
        take n (aperture_row_right (e # es) b)"
        using Suc.IH[OF size, of a b] .
      show ?thesis using rec outer Cons by simp
    qed
  qed
qed

lemma seed37_growth_first_window:
  assumes phase: "p mod 4 = 0" and size: "length xs = 21"
  shows "seed37_five_window (seed37_five_step p edge xs inlet) 0 =
    take 5 (aperture_row (edge # seed37_five_window xs 0) 0 True)"
proof -
  have fit: "0 + 5 \<le> length xs" using size by simp
  have windows: "seed37_five_window (aperture_row xs 0 True) 0 =
      aperture_row (seed37_five_window xs 0) (seed37_window_inlet xs 0 True 0) True"
    by (rule seed37_five_row_window[OF fit])
  have window_length: "length (seed37_five_window xs 0) = 5"
    using size by (simp add: seed37_five_window_def)
  have unchanged: "take 4 (aperture_row (seed37_five_window xs 0)
       (seed37_window_inlet xs 0 True 0) True) =
      take 4 (aperture_row (seed37_five_window xs 0) 0 True)"
    unfolding aperture_row_linear by (simp add: seed37_right_prefix_inlet_independent window_length)
  have first_four: "take 4 (aperture_row xs 0 True) =
      take 4 (aperture_row (seed37_five_window xs 0) 0 True)"
    using arg_cong[where f="take 4", OF windows] unchanged
    by (simp add: seed37_five_window_def)
  have ne: "xs \<noteq> []" and win_ne: "seed37_five_window xs 0 \<noteq> []"
    using size window_length by auto
  show ?thesis using phase first_four ne win_ne
    by (cases xs; simp add: seed37_five_step_def seed37_five_window_def
        aperture_row_linear)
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
 val checked = @{thms seed37_right_prefix_inlet_independent seed37_growth_first_window
   seed37_growth_interior_window};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted seed 37 growth windows";
\<close>
end
