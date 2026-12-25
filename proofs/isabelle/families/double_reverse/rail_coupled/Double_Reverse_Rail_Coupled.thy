theory Double_Reverse_Rail_Coupled
  imports Double_Reverse_Seed196_RUP_Second_Image.Double_Reverse_Seed196_RUP_Second_Image
begin

text \<open>A coupled physical state keeps the exact prefix and each admitted
five-digit window in one oriented chart. The number of windows and cut are
parameters; no phase table, periodic driver or cover return is asserted.\<close>

definition rail_coupled :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat list list) \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "rail_coupled cut count buckets prefix chart \<longleftrightarrow>
    prefix = take cut chart \<and>
    (\<forall>i<count. seed37_five_window chart (cut+i) \<in> set (buckets i))"

definition rail_coupled_right_bucket :: "nat \<Rightarrow> (nat \<Rightarrow> nat list list) \<Rightarrow> nat \<Rightarrow> nat list list" where
  "rail_coupled_right_bucket count buckets i =
    (if Suc i < count then rail_five_pair_list 2 (buckets i) (buckets (Suc i))
     else concat (map (\<lambda>u. [aperture_row u 0 True, aperture_row u 5 True]) (buckets i)))"

definition rail_coupled_left_bucket :: "nat list \<Rightarrow> (nat \<Rightarrow> nat list list) \<Rightarrow> nat \<Rightarrow> nat list list" where
  "rail_coupled_left_bucket prefix buckets i =
    (if i = 0 then map (\<lambda>v. aperture_row v (last prefix) False) (buckets 0)
     else rail_five_pair_list 1 (buckets (i-1)) (buckets i))"

lemma rail_coupled_stable_right:
  assumes dec: "reflected_decimal w" and positive: "0 < count"
    and room: "cut + count + 4 < length w"
    and stable: "length (reflected_physical_word 2 w) = length w"
    and entry: "rail_coupled cut count buckets prefix w"
  shows "rail_coupled cut count (rail_coupled_right_bucket count buckets)
    (aperture_row prefix (5 * threshold5_digit (hd (seed37_five_window w cut))) True)
    (rev (reflected_physical_word 2 w))"
proof -
  have prefix: "prefix = take cut w" and member:
    "\<And>i. i < count \<Longrightarrow> seed37_five_window w (cut+i) \<in> set (buckets i)"
    using entry unfolding rail_coupled_def by auto
  have cut: "cut < length w" using room by arith
  have feedback: "w ! cut = hd (seed37_five_window w cut)"
    using cut by (simp add: seed37_five_window_def hd_take hd_drop_conv_nth)
  have prefix_step: "take cut (rev (reflected_physical_word 2 w)) =
      aperture_row prefix (5 * threshold5_digit (hd (seed37_five_window w cut))) True"
    using rail_right_prefix_feedback[OF dec cut stable] prefix feedback by simp
  have image: "seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
      set (rail_coupled_right_bucket count buckets i)" if ix: "i < count" for i
  proof (cases "Suc i < count")
    case True
    let ?u = "seed37_five_window w (cut+i)"
    let ?v = "seed37_five_window w (Suc (cut+i))"
    have left: "?u \<in> set (buckets i)" by (rule member[OF ix])
    have right: "?v \<in> set (buckets (Suc i))"
      using member[OF True] by (simp only: add_Suc_right)
    have overlap: "tl ?u = take 4 ?v" by (rule rail_five_windows_overlap)
    have joined: "aperture_row ?u (?v ! 4) True \<in>
        set (rail_five_pair_list 2 (buckets i) (buckets (Suc i)))"
      using rail_five_pair_transfer[OF left right overlap, of 2] by simp
    have fit: "cut+i+5 < length w" using room ix by arith
    have pos: "0 < (5::nat)" by simp
    have physical: "seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) =
        aperture_row ?u (?v ! 4) True"
      using rail_right_joined_window[OF dec fit pos stable]
      by (simp add: seed37_five_window_def)
    show ?thesis using joined physical True by (simp add: rail_coupled_right_bucket_def)
  next
    case False
    have last: "i+1 = count" using ix False by arith
    have fit: "cut+i+5 < length w" using room ix by arith
    have exterior: "seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
        set [aperture_row (seed37_five_window w (cut+i)) 0 True,
          aperture_row (seed37_five_window w (cut+i)) 5 True]"
      using rail_right_free_window[OF dec fit stable] by (simp add: seed37_five_window_def)
    show ?thesis using exterior member[OF ix] False
      by (auto simp: rail_coupled_right_bucket_def)
  qed
  show ?thesis unfolding rail_coupled_def
  proof (intro conjI)
    show "aperture_row prefix (5 * threshold5_digit (hd (seed37_five_window w cut))) True =
        take cut (rev (reflected_physical_word 2 w))" using prefix_step by simp
    show "\<forall>i<count. seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
        set (rail_coupled_right_bucket count buckets i)" by (intro allI impI; rule image)
  qed
qed

lemma rail_coupled_left:
  assumes dec: "reflected_decimal w" and positive: "0 < cut" "0 < count"
    and input_width: "cut + count + 4 \<le> length w"
    and output_width: "cut + count + 4 \<le> length (reflected_physical_word 2 w)"
    and entry: "rail_coupled cut count buckets prefix (rev w)"
  shows "rail_coupled cut count (rail_coupled_left_bucket prefix buckets)
    (aperture_row prefix 0 False) (reflected_physical_word 2 w)"
proof -
  have prefix: "prefix = take cut (rev w)" and member:
    "\<And>i. i < count \<Longrightarrow> seed37_five_window (rev w) (cut+i) \<in> set (buckets i)"
    using entry unfolding rail_coupled_def by auto
  have prefix_step: "take cut (reflected_physical_word 2 w) = aperture_row prefix 0 False"
    using rail_left_zero_prefix[OF dec] input_width output_width prefix by auto
  have image: "seed37_five_window (reflected_physical_word 2 w) (cut+i) \<in>
      set (rail_coupled_left_bucket prefix buckets i)" if ix: "i < count" for i
  proof (cases i)
    case 0
    have fit: "cut + 5 \<le> length w" and out: "cut + 5 \<le> length (reflected_physical_word 2 w)"
      using input_width output_width positive by arith+
    have prefix_len: "length prefix = cut" using prefix input_width by simp
    have nonempty: "prefix \<noteq> []" using prefix_len positive by auto
    have previous: "(rev w) ! (cut-1) = last prefix"
      using prefix prefix_len positive by (subst last_conv_nth[OF nonempty]) (simp add: nth_take)
    have physical: "seed37_five_window (reflected_physical_word 2 w) cut =
        aperture_row (seed37_five_window (rev w) cut) (last prefix) False"
      using aperture_physical_left_window[OF dec positive(1) fit out] previous
      by (simp add: seed37_five_window_def)
    show ?thesis using member[of 0] positive physical 0
      by (auto simp: rail_coupled_left_bucket_def)
  next
    case (Suc j)
    have j: "j < count" "Suc j < count" using ix Suc by arith+
    have fit: "cut+j+6 \<le> length w" and out: "cut+j+6 \<le> length (reflected_physical_word 2 w)"
      using input_width output_width ix Suc by arith+
    have left: "seed37_five_window (rev w) (cut+j) \<in> set (buckets j)" by (rule member[OF j(1)])
    have right: "seed37_five_window (rev w) (Suc (cut+j)) \<in> set (buckets (Suc j))"
      using member[OF j(2)] by (simp only: add_Suc_right)
    have physical: "seed37_five_window (reflected_physical_word 2 w) (Suc (cut+j)) \<in>
        set (rail_five_pair_list 1 (buckets j) (buckets (Suc j)))"
      by (rule rail_left_joined_membership[OF dec fit out left right])
    show ?thesis using physical Suc by (simp add: rail_coupled_left_bucket_def add_Suc_right)
  qed
  show ?thesis unfolding rail_coupled_def
  proof (intro conjI)
    show "aperture_row prefix 0 False = take cut (reflected_physical_word 2 w)"
      using prefix_step by simp
    show "\<forall>i<count. seed37_five_window (reflected_physical_word 2 w) (cut+i) \<in>
        set (rail_coupled_left_bucket prefix buckets i)" by (intro allI impI; rule image)
  qed
qed

lemma seed196_rup_anchor_coupled:
  "rail_coupled 150 6 (\<lambda>i. snd (rail_196_151_source_decoded_rows ! i))
    (take 150 nested_origin) nested_origin"
  using seed196_rup_anchor_window unfolding rail_coupled_def by blast

lemma seed196_rup_right_bucket:
  assumes "i < 6"
  shows "rail_coupled_right_bucket 6 (\<lambda>j. snd (rail_196_151_source_decoded_rows ! j)) i =
    seed196_rup_first_bucket i"
proof (cases "i < 5")
  case True
  have "Suc i < 6" using True by arith
  then show ?thesis using True
    by (simp add: rail_coupled_right_bucket_def seed196_rup_first_bucket_def)
next
  case False
  have "i = 5" using assms False by arith
  then show ?thesis by (simp add: rail_coupled_right_bucket_def seed196_rup_first_bucket_def)
qed

lemma seed196_rup_first_coupled:
  "rail_coupled 150 6 seed196_rup_first_bucket
    (aperture_row (take 150 nested_origin) 5 True)
    (rev (reflected_physical_word 2 nested_origin))"
proof -
  have room: "150+6+4 < length nested_origin" by (simp only: nested_width; arith)
  have positive: "0 < (6::nat)" by simp
  have cut: "150 < length nested_origin" using room by arith
  have feedback: "threshold5_digit (hd (seed37_five_window nested_origin 150)) = 1"
    using seed196_3005_feedback_bit cut
    by (simp add: seed37_five_window_def hd_take hd_drop_conv_nth)
  have physical: "rail_coupled 150 6
      (rail_coupled_right_bucket 6 (\<lambda>i. snd (rail_196_151_source_decoded_rows ! i)))
      (aperture_row (take 150 nested_origin) 5 True)
      (rev (reflected_physical_word 2 nested_origin))"
    using rail_coupled_stable_right[OF anchor_decimal positive room seed196_3005_stable
      seed196_rup_anchor_coupled] feedback by simp
  show ?thesis unfolding rail_coupled_def
  proof (intro conjI)
    show "aperture_row (take 150 nested_origin) 5 True =
        take 150 (rev (reflected_physical_word 2 nested_origin))"
      by (rule physical[unfolded rail_coupled_def, THEN conjunct1])
    show "\<forall>i<6. seed37_five_window (rev (reflected_physical_word 2 nested_origin)) (150+i)
        \<in> set (seed196_rup_first_bucket i)"
    proof (intro allI impI)
      fix i :: nat assume ix: "i < 6"
      note member = physical[unfolded rail_coupled_def, THEN conjunct2, rule_format, OF ix]
      show "seed37_five_window (rev (reflected_physical_word 2 nested_origin)) (150+i)
          \<in> set (seed196_rup_first_bucket i)"
        using member by (simp only: seed196_rup_right_bucket[OF ix])
    qed
  qed
qed

theorem seed196_rup_second_coupled:
  "rail_coupled 150 6
    (rail_coupled_left_bucket (aperture_row (take 150 nested_origin) 5 True) seed196_rup_first_bucket)
    (aperture_row (aperture_row (take 150 nested_origin) 5 True) 0 False)
    (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))"
proof -
  have cut: "0 < (150::nat)" and count: "0 < (6::nat)" by simp_all
  have input_width: "150+6+4 \<le> length (reflected_physical_word 2 nested_origin)"
    using seed196_3006_widths(1) by simp
  have output_width: "150+6+4 \<le> length (reflected_physical_word 2 (reflected_physical_word 2 nested_origin))"
    using seed196_3006_widths(2) by simp
  show ?thesis by (rule rail_coupled_left[OF seed196_3006_decimal cut count input_width output_width
    seed196_rup_first_coupled])
qed

ML \<open>
  val checked = @{thms rail_coupled_def rail_coupled_right_bucket_def rail_coupled_left_bucket_def
    rail_coupled_stable_right rail_coupled_left seed196_rup_anchor_coupled
    seed196_rup_right_bucket seed196_rup_first_coupled seed196_rup_second_coupled};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted coupled physical rail transfer";
\<close>

end
