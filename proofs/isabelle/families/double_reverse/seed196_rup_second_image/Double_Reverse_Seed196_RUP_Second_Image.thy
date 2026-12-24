theory Double_Reverse_Seed196_RUP_Second_Image
  imports Double_Reverse_Seed196_RUP_First_Image.Double_Reverse_Seed196_RUP_First_Image
begin

text \<open>The second physical phase reads the previous chart from the left.
The first image retains both possible exterior bits; this leaf transfers
them without asserting either a later return or a periodic driver.\<close>

lemma rail_left_zero_prefix:
  assumes dec: "reflected_decimal w" and input_width: "cut \<le> length w"
    and output_width: "cut \<le> length (reflected_physical_word 2 w)"
  shows "take cut (reflected_physical_word 2 w) =
    aperture_row (take cut (rev w)) 0 False"
proof (rule nth_equalityI)
  show "length (take cut (reflected_physical_word 2 w)) =
      length (aperture_row (take cut (rev w)) 0 False)"
    using input_width output_width by (simp add: aperture_row_def)
next
  fix i assume i: "i < length (take cut (reflected_physical_word 2 w))"
  have icut: "i < cut" using i by simp
  have wi: "i < length w" and oi: "i < length (reflected_physical_word 2 w)"
    using icut input_width output_width by arith+
  note digit = double_reverse_physical_interior_digit[OF dec wi oi]
  show "take cut (reflected_physical_word 2 w) ! i =
      aperture_row (take cut (rev w)) 0 False ! i"
    using digit icut input_width
    by (auto simp: aperture_row_def aperture_carry_def double_reverse_first_pass_cell_def
      threshold5_digit_def t_carry_def decimal_double_bit_def nth_take nth_map
      split: if_splits)
qed

definition seed196_rup_first_bucket :: "nat \<Rightarrow> nat list list" where
  "seed196_rup_first_bucket i =
    (if i < 5 then rail_five_pair_list 2
      (snd (rail_196_151_source_decoded_rows ! i))
      (snd (rail_196_151_source_decoded_rows ! Suc i))
     else concat (map (\<lambda>u. [aperture_row u 0 True, aperture_row u 5 True])
      (snd (rail_196_151_source_decoded_rows ! 5))))"

lemma seed196_first_bucket_physical:
  assumes ix: "i < 6"
  shows "seed37_five_window (rev (reflected_physical_word 2 nested_origin)) (150+i)
    \<in> set (seed196_rup_first_bucket i)"
proof (cases "i < 5")
  case True
  show ?thesis using seed196_rup_first_joined_image[OF True]
    by (simp only: seed196_rup_first_bucket_def True if_True seed37_five_window_def)
next
  case False
  have "i = 5" using ix False by arith
  then show ?thesis using seed196_rup_first_exterior_image
    by (simp add: seed196_rup_first_bucket_def seed37_five_window_def)
qed

lemma rail_left_joined_membership:
  assumes dec: "reflected_decimal w"
    and input_width: "base + 6 \<le> length w"
    and output_width: "base + 6 \<le> length (reflected_physical_word 2 w)"
    and left: "seed37_five_window (rev w) base \<in> set lefts"
    and right: "seed37_five_window (rev w) (Suc base) \<in> set rights"
  shows "seed37_five_window (reflected_physical_word 2 w) (Suc base) \<in>
    set (rail_five_pair_list 1 lefts rights)"
proof -
  let ?u = "seed37_five_window (rev w) base"
  let ?v = "seed37_five_window (rev w) (Suc base)"
  have overlap: "tl ?u = take 4 ?v" by (rule rail_five_windows_overlap)
  have edge: "(rev w) ! base = hd ?u"
    using input_width by (simp add: seed37_five_window_def hd_take hd_drop_conv_nth)
  have positive: "0 < Suc base" by simp
  have input_width': "Suc base + 5 \<le> length w" using input_width by arith
  have output_width': "Suc base + 5 \<le> length (reflected_physical_word 2 w)"
    using output_width by arith
  have physical: "seed37_five_window (reflected_physical_word 2 w) (Suc base) =
      aperture_row ?v (hd ?u) False"
    using aperture_physical_left_window[OF dec positive input_width' output_width'] edge
    by (simp add: seed37_five_window_def)
  have image: "aperture_row ?v (hd ?u) False \<in> set (rail_five_pair_list 1 lefts rights)"
    using rail_five_pair_transfer[OF left right overlap, of 1] by simp
  show ?thesis using physical image by simp
qed

lemma seed196_3006_decimal:
  "reflected_decimal (reflected_physical_word 2 nested_origin)"
  using seed196_physical_decimal[of "Suc 3005"] by (simp only: funpow.simps(2) comp_apply)

lemma seed196_3006_widths:
  "160 \<le> length (reflected_physical_word 2 nested_origin)"
  "160 \<le> length (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))"
proof -
  show "160 \<le> length (reflected_physical_word 2 nested_origin)"
    using seed196_3005_stable nested_width by arith
  have growth: "length ((reflected_physical_word 2 ^^ (3005+1)) [6,9,1]) \<le>
      length ((reflected_physical_word 2 ^^ (3005+Suc 1)) [6,9,1])"
    using seed196_certified_growth[of 1] by arith
  have step: "length (reflected_physical_word 2 nested_origin) \<le>
      length (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))"
    proof -
      have index: "(3005::nat) + 1 = Suc 3005" by simp
      show ?thesis using growth
        by (simp only: add_Suc_right index funpow.simps(2) comp_apply)
    qed
  show "160 \<le> length (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))"
    using step seed196_3005_stable nested_width by arith
qed

lemma seed196_3006_prefix_zero:
  "take 150 (reflected_physical_word 2 (reflected_physical_word 2 nested_origin)) =
    aperture_row (take 150 (rev (reflected_physical_word 2 nested_origin))) 0 False"
  by (rule rail_left_zero_prefix[OF seed196_3006_decimal]; use seed196_3006_widths in arith)

lemma seed196_3006_first_window:
  "seed37_five_window (reflected_physical_word 2 (reflected_physical_word 2 nested_origin)) 150 \<in>
    set (map (\<lambda>v. aperture_row v
      (last (take 150 (rev (reflected_physical_word 2 nested_origin)))) False)
      (seed196_rup_first_bucket 0))"
proof -
  let ?w = "reflected_physical_word 2 nested_origin"
  have room: "150 \<le> length ?w" using seed196_3006_widths(1) by arith
  have prefix_len: "length (take 150 (rev ?w)) = 150" using room by simp
  have nonempty: "take 150 (rev ?w) \<noteq> []" using prefix_len by auto
  have prev: "(rev ?w) ! 149 = last (take 150 (rev ?w))"
    by (subst last_conv_nth[OF nonempty], subst prefix_len, simp add: nth_take)
  have positive: "0 < (150::nat)" by simp
  have input_width: "150 + 5 \<le> length ?w" using seed196_3006_widths(1) by arith
  have output_width: "150 + 5 \<le> length (reflected_physical_word 2 ?w)"
    using seed196_3006_widths(2) by arith
  have physical: "seed37_five_window (reflected_physical_word 2 ?w) 150 =
      aperture_row (seed37_five_window (rev ?w) 150)
        (last (take 150 (rev ?w))) False"
    using aperture_physical_left_window[OF seed196_3006_decimal positive input_width output_width] prev
    by (simp add: seed37_five_window_def)
  have member: "seed37_five_window (rev ?w) 150 \<in> set (seed196_rup_first_bucket 0)"
    using seed196_first_bucket_physical[of 0] by simp
  show ?thesis using physical member by auto
qed

lemma seed196_3006_joined_windows:
  assumes ix: "i < 5"
  shows "seed37_five_window (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))
      (Suc (150+i)) \<in>
    set (rail_five_pair_list 1 (seed196_rup_first_bucket i) (seed196_rup_first_bucket (Suc i)))"
proof -
  have input_width: "150+i+6 \<le> length (reflected_physical_word 2 nested_origin)"
    and output_width: "150+i+6 \<le> length (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))"
    using seed196_3006_widths ix by arith+
  have i6: "i < 6" and j6: "Suc i < 6" using ix by arith+
  have left: "seed37_five_window (rev (reflected_physical_word 2 nested_origin)) (150+i)
      \<in> set (seed196_rup_first_bucket i)"
    by (rule seed196_first_bucket_physical[OF i6])
  have right: "seed37_five_window (rev (reflected_physical_word 2 nested_origin)) (Suc (150+i))
      \<in> set (seed196_rup_first_bucket (Suc i))"
    using seed196_first_bucket_physical[OF j6] by (simp only: add_Suc_right)
  show ?thesis by (rule rail_left_joined_membership[OF seed196_3006_decimal input_width output_width left right])
qed

ML \<open>
  val checked = @{thms rail_left_zero_prefix seed196_rup_first_bucket_def
    seed196_first_bucket_physical rail_left_joined_membership seed196_3006_decimal
    seed196_3006_widths seed196_3006_prefix_zero seed196_3006_first_window
    seed196_3006_joined_windows};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted second physical cover image";
\<close>

end
