theory Double_Reverse_Seed196_RUP_Phase1
  imports Double_Reverse_Seed196_RUP_Entry.Double_Reverse_Seed196_RUP_Entry
    Double_Reverse_Seed196_Physical_Growth.Double_Reverse_Seed196_Physical_Growth
begin

text \<open>One stable, right-moving physical step in the units-first chart.
The external bit is an over-approximation of the actual source digit, not
an assertion that both choices occur. No return cover is assumed.\<close>

lemma rail_right_prefix_feedback:
  assumes dec: "reflected_decimal w" and room: "cut < length w"
    and stable: "length (reflected_physical_word 2 w) = length w"
  shows "take cut (rev (reflected_physical_word 2 w)) =
    aperture_row (take cut w) (5 * threshold5_digit (w ! cut)) True"
proof -
  have fit: "0 + cut < length w" using room by simp
  have physical: "take cut (drop 0 (rev (reflected_physical_word 2 w))) =
      aperture_row (take cut (drop 0 w)) (w ! (0+cut)) True"
    by (rule aperture_physical_right_window[OF dec fit stable])
  have normalize: "aperture_row (take cut w) (w ! cut) True =
      aperture_row (take cut w) (5 * threshold5_digit (w ! cut)) True"
    by (rule aperture_inlet_normalize)
  show ?thesis using physical normalize by simp
qed

lemma rail_right_joined_window:
  assumes dec: "reflected_decimal w" and room: "base + span < length w"
    and positive: "0 < span"
    and stable: "length (reflected_physical_word 2 w) = length w"
  shows "take span (drop base (rev (reflected_physical_word 2 w))) =
    aperture_row (take span (drop base w))
      ((take span (drop (Suc base) w)) ! (span - 1)) True"
proof -
  have index: "Suc base + (span - 1) = base + span" using positive by arith
  have inlet: "(take span (drop (Suc base) w)) ! (span - 1) = w ! (base + span)"
    using positive room by (simp add: nth_take nth_drop index)
  show ?thesis using aperture_physical_right_window[OF dec room stable] inlet by simp
qed

lemma rail_right_free_window:
  assumes dec: "reflected_decimal w" and room: "base + span < length w"
    and stable: "length (reflected_physical_word 2 w) = length w"
  shows "take span (drop base (rev (reflected_physical_word 2 w))) \<in>
    set [aperture_row (take span (drop base w)) 0 True,
         aperture_row (take span (drop base w)) 5 True]"
proof -
  have normalize: "aperture_row (take span (drop base w)) (w ! (base+span)) True =
      aperture_row (take span (drop base w)) (5 * threshold5_digit (w ! (base+span))) True"
    by (rule aperture_inlet_normalize)
  have exact: "take span (drop base (rev (reflected_physical_word 2 w))) =
      aperture_row (take span (drop base w)) (5 * threshold5_digit (w ! (base+span))) True"
    using aperture_physical_right_window[OF dec room stable] normalize by simp
  show ?thesis using exact by (auto simp: threshold5_digit_def split: if_splits)
qed

lemma seed196_3005_stable:
  "length (reflected_physical_word 2 nested_origin) = length nested_origin"
  using seed196_certified_growth[of 0]
  by (simp only: add_0 mod_0 nth_Cons_0 add.right_neutral add_Suc_right funpow.simps(2) comp_apply)

lemma seed196_3005_prefix_feedback:
  "take 150 (rev (reflected_physical_word 2 nested_origin)) =
    aperture_row (take 150 nested_origin) (5 * threshold5_digit (nested_origin ! 150)) True"
  by (rule rail_right_prefix_feedback[OF anchor_decimal _ seed196_3005_stable])
    (simp only: nested_width; arith)

lemma seed196_3005_feedback_bit:
  "threshold5_digit (nested_origin ! 150) = 1"
  using seed196_rup_physical_cut by (simp add: rail_digit_def threshold5_digit_def)

corollary seed196_3005_prefix_inlet:
  "take 150 (rev (reflected_physical_word 2 nested_origin)) =
    aperture_row (take 150 nested_origin) 5 True"
  using seed196_3005_prefix_feedback seed196_3005_feedback_bit by simp

lemma seed196_3005_joined_windows:
  assumes "i < 5"
  shows "take 5 (drop (150+i) (rev (reflected_physical_word 2 nested_origin))) =
    aperture_row (take 5 (drop (150+i) nested_origin))
      ((take 5 (drop (Suc (150+i)) nested_origin)) ! 4) True"
proof -
  have room: "150+i+5 < length nested_origin"
    using assms by (simp only: nested_width; arith)
  have pos: "0 < (5::nat)" by simp
  have last: "(5::nat)-1 = 4" by simp
  show ?thesis
    by (rule rail_right_joined_window[OF anchor_decimal room pos seed196_3005_stable, unfolded last])
qed

lemma seed196_3005_free_window:
  "take 5 (drop 155 (rev (reflected_physical_word 2 nested_origin))) \<in>
    set [aperture_row (take 5 (drop 155 nested_origin)) 0 True,
         aperture_row (take 5 (drop 155 nested_origin)) 5 True]"
  by (rule rail_right_free_window[OF anchor_decimal _ seed196_3005_stable])
    (simp only: nested_width; arith)

ML \<open>
  val checked = @{thms rail_right_prefix_feedback rail_right_joined_window rail_right_free_window
    seed196_3005_stable seed196_3005_prefix_feedback seed196_3005_feedback_bit
    seed196_3005_prefix_inlet seed196_3005_joined_windows
    seed196_3005_free_window};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted right-window physical source";
\<close>

end
