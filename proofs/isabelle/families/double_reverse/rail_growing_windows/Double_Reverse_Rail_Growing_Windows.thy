theory Double_Reverse_Rail_Growing_Windows
  imports Double_Reverse_Rail_Growing_Prefix.Double_Reverse_Rail_Growing_Prefix
    Double_Reverse_Seed37_Five_Windows.Double_Reverse_Seed37_Five_Windows
begin

text \<open>The growing image uses the actual preceding prefix digit for its
first window. Later windows join adjacent source windows. Growth crops the
last output cell, so this step does not inspect a free far exterior.\<close>

definition rail_coupled_growing_bucket ::
  "nat list \<Rightarrow> (nat \<Rightarrow> nat list list) \<Rightarrow> nat \<Rightarrow> nat list list" where
  "rail_coupled_growing_bucket prefix buckets i =
    (if i = 0 then map (\<lambda>v. aperture_carry (last prefix) (hd v) #
      take 4 (aperture_row v 0 True)) (buckets 0)
     else rail_five_pair_list 2 (buckets (i-1)) (buckets i))"

lemma rail_growing_later_window:
  assumes dec: "reflected_decimal w" and cut: "0 < cut"
    and fit: "cut+i+6 \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
  shows "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+i)) =
    aperture_row (seed37_five_window w (cut+i))
      (seed37_five_window w (Suc (cut+i)) ! 4) True"
proof -
  let ?n = "cut+i+6"
  let ?source = "take ?n w"
  let ?row = "aperture_row ?source 0 True"
  have positive: "0 < ?n" using cut by arith
  have prefix: "take ?n (rev (reflected_physical_word 2 w)) =
      1 # take (?n-1) ?row"
    by (rule rail_growing_prefix[OF dec positive fit growing])
  have room: "cut+i+5 \<le> ?n-1" by arith
  have crop_room: "5 \<le> ?n - Suc (cut+i)" by arith
  have cropped: "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+i)) =
      seed37_five_window (take ?n (rev (reflected_physical_word 2 w))) (Suc (cut+i))"
    by (simp add: seed37_five_window_def drop_take min.absorb1[OF crop_room])
  have view: "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+i)) =
      seed37_five_window ?row (cut+i)"
    using cropped prefix room by (simp add: seed37_five_window_def drop_take min.absorb1)
  have fit_source: "cut+i+6 \<le> length ?source" using fit by simp
  have joined: "seed37_five_window ?row (cut+i) =
      aperture_row (seed37_five_window ?source (cut+i))
        (seed37_five_window ?source (Suc (cut+i)) ! 4) True"
    by (rule seed37_right_overlap_image[OF fit_source])
  have first: "seed37_five_window ?source (cut+i) = seed37_five_window w (cut+i)"
    by (simp add: seed37_five_window_def drop_take min.absorb1)
  have second: "seed37_five_window ?source (Suc (cut+i)) = seed37_five_window w (Suc (cut+i))"
    by (simp add: seed37_five_window_def drop_take min.absorb1)
  show ?thesis using view joined first second by simp
qed

lemma rail_coupled_growing_right:
  assumes dec: "reflected_decimal w" and positive: "0 < cut" "0 < count"
    and room: "cut+count+4 \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
    and entry: "rail_coupled cut count buckets prefix w"
  shows "rail_coupled cut count (rail_coupled_growing_bucket prefix buckets)
    (1 # take (cut-1) (aperture_row prefix 0 True))
    (rev (reflected_physical_word 2 w))"
proof -
  have prefix: "prefix = take cut w" and member:
    "\<And>i. i < count \<Longrightarrow> seed37_five_window w (cut+i) \<in> set (buckets i)"
    using entry unfolding rail_coupled_def by auto
  have cut_room: "cut \<le> length w" using room by arith
  have prefix_step: "take cut (rev (reflected_physical_word 2 w)) =
      1 # take (cut-1) (aperture_row prefix 0 True)"
    using rail_growing_prefix[OF dec positive(1) cut_room growing] prefix by simp
  have image: "seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
      set (rail_coupled_growing_bucket prefix buckets i)" if ix: "i < count" for i
  proof (cases i)
    case 0
    have fit: "cut+5 \<le> length w" using room positive by arith
    have physical: "seed37_five_window (rev (reflected_physical_word 2 w)) cut =
        aperture_carry (last prefix) (hd (seed37_five_window w cut)) #
          take 4 (aperture_row (seed37_five_window w cut) 0 True)"
      by (rule rail_growing_first_window[OF dec positive(1) fit growing prefix])
    show ?thesis using physical member[of 0] positive 0
      by (auto simp: rail_coupled_growing_bucket_def)
  next
    case (Suc j)
    have left_ix: "j < count" and right_ix: "Suc j < count" using ix Suc by arith+
    have fit: "cut+j+6 \<le> length w" using room ix Suc by arith
    let ?u = "seed37_five_window w (cut+j)"
    let ?v = "seed37_five_window w (Suc (cut+j))"
    have left: "?u \<in> set (buckets j)" by (rule member[OF left_ix])
    have right: "?v \<in> set (buckets (Suc j))"
      using member[OF right_ix] by (simp only: add_Suc_right)
    have overlap: "tl ?u = take 4 ?v" by (rule rail_five_windows_overlap)
    have joined: "aperture_row ?u (?v ! 4) True \<in>
        set (rail_five_pair_list 2 (buckets j) (buckets (Suc j)))"
      using rail_five_pair_transfer[OF left right overlap, of 2] by simp
    have physical: "seed37_five_window (rev (reflected_physical_word 2 w)) (Suc (cut+j)) =
        aperture_row ?u (?v ! 4) True"
      by (rule rail_growing_later_window[OF dec positive(1) fit growing])
    show ?thesis using joined physical Suc
      by (simp add: rail_coupled_growing_bucket_def add_Suc_right)
  qed
  show ?thesis unfolding rail_coupled_def
  proof (intro conjI)
    show "1 # take (cut-1) (aperture_row prefix 0 True) =
        take cut (rev (reflected_physical_word 2 w))" using prefix_step by simp
    show "\<forall>i<count. seed37_five_window (rev (reflected_physical_word 2 w)) (cut+i) \<in>
        set (rail_coupled_growing_bucket prefix buckets i)" by (intro allI impI; rule image)
  qed
qed

ML \<open>
  val checked = @{thms rail_coupled_growing_bucket_def rail_growing_later_window rail_coupled_growing_right};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted growing rail windows";
\<close>

end
