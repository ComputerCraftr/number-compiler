theory Double_Reverse_Reflected_Marker_Lift
  imports Double_Reverse_Selected_Width
    Double_Reverse_Temporal_Refinement.Double_Reverse_Reflected_Physical
    Double_Reverse_Temporal_Refinement.Double_Reverse_Parent_Relative_Border
begin

text \<open>The following even rail determines a reflected digit only when both
receiving carry equations belong to the same physical doubled word. A marker
at other positions alone does not provide these premises.\<close>

lemma double_reflection_local_lift:
  fixes digit carry following :: "nat"
  assumes digit: "digit < 10" and carry: "carry < 2"
    and seam: "following mod 2 = (2 * digit + carry) div 10"
  shows "((2 * digit + carry) mod 10) div 2 + 5 * (following mod 2) = digit"
    and "((2 * digit + carry) mod 10) mod 2 = carry"
proof -
  have digits: "digit = 0 \<or> digit = 1 \<or> digit = 2 \<or> digit = 3 \<or>
      digit = 4 \<or> digit = 5 \<or> digit = 6 \<or> digit = 7 \<or>
      digit = 8 \<or> digit = 9" using digit by arith
  have carries: "carry = 0 \<or> carry = 1" using carry by arith
  show "((2 * digit + carry) mod 10) div 2 + 5 * (following mod 2) = digit"
    using digits carries seam by auto
  show "((2 * digit + carry) mod 10) mod 2 = carry"
    using digits carries by auto
qed

definition reflected_from_even :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "reflected_from_even rail index = rail ! index div 2 + 5 * (rail ! Suc index mod 2)"

theorem double_reflection_ordered_lift:
  fixes rail reflected :: "nat list" and carry :: "nat \<Rightarrow> nat"
  assumes span: "start + count < length rail" "start + count \<le> length reflected"
    and digit: "\<And>i. start \<le> i \<Longrightarrow> i < start + count \<Longrightarrow> reflected ! i < 10"
    and inlet: "\<And>i. start \<le> i \<Longrightarrow> i < start + count \<Longrightarrow> carry i < 2"
    and digit_out: "\<And>i. start \<le> i \<Longrightarrow> i < start + count \<Longrightarrow>
      rail ! i = (2 * (reflected ! i) + carry i) mod 10"
    and seam: "\<And>i. start \<le> i \<Longrightarrow> i < start + count \<Longrightarrow>
      rail ! Suc i mod 2 = (2 * (reflected ! i) + carry i) div 10"
  shows "map (reflected_from_even rail) [start..<start+count] =
      map ((!) reflected) [start..<start+count]"
    and "\<And>i. start \<le> i \<Longrightarrow> i < start + count \<Longrightarrow> rail ! i mod 2 = carry i"
proof -
  have both: "reflected_from_even rail i = reflected ! i" "rail ! i mod 2 = carry i"
    if "start \<le> i" "i < start + count" for i
    using double_reflection_local_lift[OF digit[OF that] inlet[OF that] seam[OF that]]
      digit_out[OF that]
    by (simp_all add: reflected_from_even_def)
  show "map (reflected_from_even rail) [start..<start+count] =
      map ((!) reflected) [start..<start+count]"
    using both by (intro map_cong) auto
  show "\<And>i. start \<le> i \<Longrightarrow> i < start + count \<Longrightarrow> rail ! i mod 2 = carry i"
    using both by blast
qed


lemma reflected_digit_inverse:
  fixes current previous following :: "nat"
  assumes "current < 10" "previous < 10"
  shows "(2 * (current mod 5) + previous div 5) div 2 +
    5 * ((2 * (following mod 5) + current div 5) mod 2) = current"
    and "(2 * (current mod 5) + previous div 5) mod 2 = previous div 5"
proof -
  have current: "current = 0 \<or> current = 1 \<or> current = 2 \<or> current = 3 \<or>
      current = 4 \<or> current = 5 \<or> current = 6 \<or> current = 7 \<or>
      current = 8 \<or> current = 9" using assms(1) by arith
  have previous: "previous = 0 \<or> previous = 1 \<or> previous = 2 \<or>
      previous = 3 \<or> previous = 4 \<or> previous = 5 \<or> previous = 6 \<or>
      previous = 7 \<or> previous = 8 \<or> previous = 9" using assms(2) by arith
  show "(2 * (current mod 5) + previous div 5) div 2 +
    5 * ((2 * (following mod 5) + current div 5) mod 2) = current"
    using current previous by auto
  show "(2 * (current mod 5) + previous div 5) mod 2 = previous div 5"
    using current previous by auto
qed


text \<open>The padded multiplication is the exact source operation used by
\<^const>\<open>reflected_physical_word\<close>. These identities bind the incoming
and outgoing carries to the original reversed source. They do not establish
that a bounded marker determines future reflected source digits.\<close>

theorem double_reverse_padded_reflection_seams:
  fixes source :: "nat list" and index :: nat
  assumes digits: "reflected_decimal source"
  defines "inlet \<equiv> reflected_padded_source (rev source)"
    and "outlet \<equiv> reflected_padded_source (reflected_padded_multiply 2 (rev source))"
  shows "outlet index div 2 + 5 * (outlet (Suc index) mod 2) = inlet index"
    and "outlet index mod 2 = reflected_previous inlet index div 5"
    and "outlet (Suc index) mod 2 = inlet index div 5"
proof -
  have valid: "inlet j < 10" for j
    using digits nth_mem[of j "rev source"]
    by (auto simp: inlet_def reflected_padded_source_def list_all_iff)
  have prev: "reflected_previous inlet index < 10"
    using valid by (simp add: reflected_previous_def)
  have reflected: "reflected_decimal (rev source)" using digits
    by (simp add: list_all_iff)
  have col: "outlet j = reflected_M_digit 2 inlet j" for j
    unfolding outlet_def inlet_def
    by (rule reflected_padded_multiply_M_source) (use reflected in auto)
  have inv: "(2 * (inlet index mod 5) + reflected_previous inlet index div 5) div 2 +
      5 * ((2 * (inlet (Suc index) mod 5) + inlet index div 5) mod 2) = inlet index"
    "(2 * (inlet index mod 5) + reflected_previous inlet index div 5) mod 2 =
      reflected_previous inlet index div 5"
    using reflected_digit_inverse(1)[where following="inlet (Suc index)", OF valid[of index] prev]
      reflected_digit_inverse(2)[OF valid[of index] prev] by auto
  have col0: "outlet index = 2 * (inlet index mod 5) + reflected_previous inlet index div 5"
    by (simp add: col reflected_M_digit_def)
  have col1: "outlet (Suc index) = 2 * (inlet (Suc index) mod 5) + inlet index div 5"
    by (simp add: col reflected_M_digit_def reflected_previous_def)
  show "outlet index div 2 + 5 * (outlet (Suc index) mod 2) = inlet index"
    using inv(1) by (simp only: col0 col1)
  show "outlet index mod 2 = reflected_previous inlet index div 5"
    using inv(2) by (simp only: col0)
  show "outlet (Suc index) mod 2 = inlet index div 5"
    using reflected_digit_inverse(2)[OF valid[of "Suc index"] valid[of index]]
    by (simp only: col1)
qed


lemma double_reverse_padded_source_append_zero:
  "reflected_padded_source (word @ [0]) index = reflected_padded_source word index"
  by (auto simp: reflected_padded_source_def nth_append; arith)

lemma double_reverse_padded_source_trim_high:
  "reflected_padded_source (reflected_trim_high word) index =
    reflected_padded_source word index"
proof (induction word rule: rev_induct)
  case Nil
  then show ?case by (simp add: reflected_padded_source_def reflected_trim_high_def)
next
  case (snoc digit word)
  show ?case
  proof (cases "digit = 0")
    case True
    then show ?thesis using snoc.IH
      by (simp add: reflected_trim_high_def double_reverse_padded_source_append_zero)
  next
    case False
    then show ?thesis by (simp add: reflected_trim_high_def)
  qed
qed

corollary double_reverse_physical_reflection_seams:
  assumes "reflected_decimal source"
  defines "inlet \<equiv> reflected_padded_source (rev source)"
    and "outlet \<equiv> reflected_padded_source (reflected_physical_word 2 source)"
  shows "outlet index div 2 + 5 * (outlet (Suc index) mod 2) = inlet index"
    and "outlet index mod 2 = reflected_previous inlet index div 5"
    and "outlet (Suc index) mod 2 = inlet index div 5"
  using double_reverse_padded_reflection_seams[OF assms(1), of index]
  by (simp_all add: inlet_def outlet_def reflected_physical_word_def
      double_reverse_padded_source_trim_high)

corollary double_reverse_physical_ordered_lift:
  assumes "reflected_decimal source"
  shows "map (\<lambda>index. reflected_padded_source (reflected_physical_word 2 source) index div 2 +
      5 * (reflected_padded_source (reflected_physical_word 2 source) (Suc index) mod 2))
      [start..<start+count] = map (reflected_padded_source (rev source)) [start..<start+count]"
  using double_reverse_physical_reflection_seams(1)[OF assms]
  by (intro map_cong) auto


text \<open>The parent-successor substitution below requires the actual
successor cell and preserves the opposite threshold separately. The physical
source must still authenticate its quiet/growth phase and the selected
successor, including the next action. A marker match alone proves neither.\<close>


lemma double_reverse_parent_successor_relative_sweep:
  fixes parent :: "int \<Rightarrow> nat" and index :: int and quiet :: nat
  shows "double_reverse_relative_sweep (int quiet) parent (index - int quiet) =
    double_reverse_relative_cell (parent (index - 2)) (parent (index - 1)) (parent index)"
  by (simp add: double_reverse_relative_sweep_def algebra_simps)

lemma double_reverse_parent_successor_threshold:
  fixes successor a b c base difference :: "nat"
  assumes successor: "successor = double_reverse_relative_cell a b c"
  defines "base \<equiv> (4 * b + threshold5_digit (2 * (a mod 5) + threshold5_digit b)) mod 10"
    and "difference \<equiv> (successor + 10 - base) mod 10"
  shows "difference = 0 \<or> difference = 2"
    and "difference div 2 = threshold5_digit c"
    and "threshold5_digit (2 * (b mod 5) + difference div 2) =
      threshold5_digit (2 * (b mod 5) + threshold5_digit c)"
proof -
  have bound: "threshold5_digit c < 2" by (simp add: threshold5_digit_def)
  have selector: "(double_reverse_relative_cell a b c + 10 -
      double_reverse_shared_cell a b 0) mod 10 = 2 * threshold5_digit c"
    using double_reverse_shared_selector_residue[OF bound, where a=a and b=b]
    by (simp only: double_reverse_shared_cell_exact)
  have exact: "difference = 2 * threshold5_digit c"
    using selector successor
    by (simp add: difference_def base_def double_reverse_shared_cell_def algebra_simps)
  show "difference = 0 \<or> difference = 2"
    using exact by (simp add: threshold5_digit_def)
  show "difference div 2 = threshold5_digit c"
    by (simp add: exact)
  then show "threshold5_digit (2 * (b mod 5) + difference div 2) =
      threshold5_digit (2 * (b mod 5) + threshold5_digit c)" by simp
qed

theorem double_reverse_parent_successor_low_carry:
  fixes parent successor :: "nat list" and index quiet a b c base difference left_carry :: "nat"
  assumes index: "2 \<le> index" "index < length parent" "index - quiet < length successor"
    and phase: "quiet < 2"
    and cell: "successor ! (index - quiet) = double_reverse_relative_cell
      (parent ! (index - 2)) (parent ! (index - 1)) (parent ! index)"
  defines "a \<equiv> parent ! (index - 2)"
    and "b \<equiv> parent ! (index - 1)"
    and "c \<equiv> parent ! index"
    and "base \<equiv> (4 * b + threshold5_digit (2 * (a mod 5) + threshold5_digit b)) mod 10"
    and "difference \<equiv> (successor ! (index - quiet) + 10 - base) mod 10"
    and "left_carry \<equiv> (if quiet = 0 then threshold5_digit (2 * (a mod 5) + threshold5_digit b)
      else threshold5_digit (2 * (b mod 5) + threshold5_digit c))"
  shows "difference = 0 \<or> difference = 2"
    and "threshold5_digit c = difference div 2"
    and "quiet = 0 \<Longrightarrow> left_carry = threshold5_digit (2 * (a mod 5) + threshold5_digit b)"
    and "quiet = 1 \<Longrightarrow> left_carry = threshold5_digit (2 * (b mod 5) + difference div 2)"
proof -
  have local: "difference = 0 \<or> difference = 2"
    "difference div 2 = threshold5_digit c"
    "threshold5_digit (2 * (b mod 5) + difference div 2) =
      threshold5_digit (2 * (b mod 5) + threshold5_digit c)"
    using double_reverse_parent_successor_threshold[of "successor ! (index - quiet)" a b c]
      cell by (simp_all add: a_def b_def c_def base_def difference_def)
  show "difference = 0 \<or> difference = 2" using local by blast
  show "threshold5_digit c = difference div 2" using local by simp
  show "quiet = 0 \<Longrightarrow> left_carry = threshold5_digit (2 * (a mod 5) + threshold5_digit b)"
    by (simp add: left_carry_def)
  show "quiet = 1 \<Longrightarrow> left_carry = threshold5_digit (2 * (b mod 5) + difference div 2)"
    using local by (simp add: left_carry_def)
qed

text \<open>The source word is listed in the multiplication chart. The first
sweep has two leading zero digit positions and one leading carry position.
A retained width-w aperture reads first-sweep indices at most w+1. The
appended exterior digit's doubled part starts at w+2, while its threshold
may enter at w+1. These lemmas establish the two retained slices and connect
interior first-sweep cells to the registered double-reversal source law.\<close>

definition double_reverse_aperture_first_port :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "double_reverse_aperture_first_port xs i =
   (if 2 \<le> i \<and> i - 2 < length xs then 2 * (xs ! (i - 2)) mod 10 else 0) +
   (if 1 \<le> i \<and> i - 1 < length xs then threshold5_digit (xs ! (i - 1)) else 0)"

lemma double_reverse_aperture_exterior_equal:
  fixes xs :: "nat list" and a b i :: nat
  assumes "i \<le> length xs + 1" "threshold5_digit a = threshold5_digit b"
  shows "double_reverse_aperture_first_port (xs @ [a]) i = double_reverse_aperture_first_port (xs @ [b]) i"
  using assms by (auto simp: double_reverse_aperture_first_port_def nth_append split: if_splits; presburger)

theorem double_reverse_aperture_retained_slices:
  fixes xs :: "nat list" and a b quiet width :: nat
  assumes "length xs = width" "quiet \<le> 1"
    "threshold5_digit a = threshold5_digit b"
  shows "map (\<lambda>i. double_reverse_aperture_first_port (xs @ [a]) (quiet + i)) [0..<width] =
         map (\<lambda>i. double_reverse_aperture_first_port (xs @ [b]) (quiet + i)) [0..<width]"
    and "map (\<lambda>i. double_reverse_aperture_first_port (xs @ [a]) (quiet + 1 + i)) [0..<width] =
         map (\<lambda>i. double_reverse_aperture_first_port (xs @ [b]) (quiet + 1 + i)) [0..<width]"
proof -
  have bound: "\<And>i. i < width \<Longrightarrow> quiet + i \<le> length xs + 1"
    "\<And>i. i < width \<Longrightarrow> quiet + 1 + i \<le> length xs + 1" using assms by auto
  show "map (\<lambda>i. double_reverse_aperture_first_port (xs @ [a]) (quiet + i)) [0..<width] =
    map (\<lambda>i. double_reverse_aperture_first_port (xs @ [b]) (quiet + i)) [0..<width]"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set [0..<width]"
    then have "quiet + i \<le> length xs + 1" using bound(1) by simp
    then show "double_reverse_aperture_first_port (xs @ [a]) (quiet + i) = double_reverse_aperture_first_port (xs @ [b]) (quiet + i)"
      using assms(3) by (rule double_reverse_aperture_exterior_equal)
  qed
  show "map (\<lambda>i. double_reverse_aperture_first_port (xs @ [a]) (quiet + 1 + i)) [0..<width] =
    map (\<lambda>i. double_reverse_aperture_first_port (xs @ [b]) (quiet + 1 + i)) [0..<width]"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set [0..<width]"
    then have "quiet + 1 + i \<le> length xs + 1" using bound(2) by simp
    then show "double_reverse_aperture_first_port (xs @ [a]) (quiet + 1 + i) = double_reverse_aperture_first_port (xs @ [b]) (quiet + 1 + i)"
      using assms(3) by (rule double_reverse_aperture_exterior_equal)
  qed
qed

lemma double_reverse_aperture_source_cell:
  fixes xs :: "nat list" and i :: nat
  assumes "2 \<le> i" "i \<le> length xs" "xs ! (i - 2) < 10"
  shows "double_reverse_aperture_first_port xs i = double_reverse_first_pass_cell (xs ! (i - 1)) (xs ! (i - 2))"
proof -
  have digit: "xs ! (i - 2) = 0 \<or> xs ! (i - 2) = 1 \<or> xs ! (i - 2) = 2 \<or>
    xs ! (i - 2) = 3 \<or> xs ! (i - 2) = 4 \<or> xs ! (i - 2) = 5 \<or>
    xs ! (i - 2) = 6 \<or> xs ! (i - 2) = 7 \<or> xs ! (i - 2) = 8 \<or> xs ! (i - 2) = 9"
    using assms by arith
  show ?thesis using digit assms by (auto simp: double_reverse_aperture_first_port_def double_reverse_first_pass_cell_def threshold5_digit_def)
qed

definition double_reverse_aperture_output_port :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "double_reverse_aperture_output_port xs quiet i = (2 * double_reverse_aperture_first_port xs (quiet + 1 + i)) mod 10 +
     threshold5_digit (double_reverse_aperture_first_port xs (quiet + i))"

theorem double_reverse_aperture_threshold_classes:
  fixes xs :: "nat list" and a b quiet width :: nat
  assumes "length xs = width" "quiet \<le> 1"
    "threshold5_digit a = threshold5_digit b"
  shows "map (double_reverse_aperture_output_port (xs @ [a]) quiet) [0..<width] =
         map (double_reverse_aperture_output_port (xs @ [b]) quiet) [0..<width]"
proof (rule map_cong[OF refl])
  fix x assume "x \<in> set [0..<width]"
  then have bounds: "quiet + 1 + x \<le> length xs + 1"
    "quiet + x \<le> length xs + 1" using assms by auto
  have left: "double_reverse_aperture_first_port (xs @ [a]) (quiet + 1 + x) = double_reverse_aperture_first_port (xs @ [b]) (quiet + 1 + x)"
    by (rule double_reverse_aperture_exterior_equal[OF bounds(1) assms(3)])
  have right: "double_reverse_aperture_first_port (xs @ [a]) (quiet + x) = double_reverse_aperture_first_port (xs @ [b]) (quiet + x)"
    by (rule double_reverse_aperture_exterior_equal[OF bounds(2) assms(3)])
  show "double_reverse_aperture_output_port (xs @ [a]) quiet x = double_reverse_aperture_output_port (xs @ [b]) quiet x"
    by (simp only: double_reverse_aperture_output_port_def left right)
qed

lemma double_reverse_exterior_representative:
  fixes digit :: nat
  assumes "digit < 10"
  shows "threshold5_digit digit = threshold5_digit (if digit < 5 then 0 else 5)"
  using assms by (auto simp: threshold5_digit_def)

ML \<open>
  val checked = @{thms double_reflection_local_lift double_reflection_ordered_lift
    reflected_digit_inverse double_reverse_padded_reflection_seams
    double_reverse_padded_source_trim_high double_reverse_physical_reflection_seams
    double_reverse_physical_ordered_lift double_reverse_parent_successor_relative_sweep
    double_reverse_parent_successor_threshold
    double_reverse_parent_successor_low_carry
    double_reverse_aperture_exterior_equal double_reverse_aperture_retained_slices
    double_reverse_aperture_source_cell double_reverse_aperture_threshold_classes
    double_reverse_exterior_representative};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Oracle or skipped proof in reflected marker lift";
\<close>

end
