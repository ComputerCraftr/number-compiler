theory Comma_CRT_Selector_Coverage
  imports Comma_Cyclotomic_Clock.Comma_Cyclotomic_Clock
begin

text \<open>Each branch restricts one clock coordinate while preserving the other
coordinates. The union of child boxes is a union of complete products: separate
coordinatewise unions can introduce clocks that were never admitted.\<close>

type_synonym comma_crt_tuple = "nat \<times> nat \<times> nat \<times> nat"

definition comma_crt_axis :: "comma_crt_tuple \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_crt_axis C i = (case C of (a,b,c,d) \<Rightarrow>
    if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else 0)"

definition comma_crt_box :: "nat set list \<Rightarrow> comma_crt_tuple set" where
  "comma_crt_box masks =
    {C. length masks = 4 \<and> (\<forall>i<4. comma_crt_axis C i \<in> masks ! i)}"

definition comma_crt_child ::
    "nat set list \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> comma_crt_tuple set" where
  "comma_crt_child masks axis child = comma_crt_box (masks[axis := child])"

lemma comma_crt_partition_covers:
  assumes len: "length masks = 4" and axis: "axis < 4"
    and cover: "\<Union>children = masks ! axis"
  shows "comma_crt_box masks = (\<Union>child\<in>children. comma_crt_child masks axis child)"
  using assms
  unfolding comma_crt_box_def comma_crt_child_def
  by (auto simp: nth_list_update; blast)

lemma comma_crt_partition_disjoint:
  assumes axis: "axis < 4" and len: "length masks = 4" and separate: "left \<inter> right = {}"
  shows "comma_crt_child masks axis left \<inter> comma_crt_child masks axis right = {}"
  using assms unfolding comma_crt_child_def comma_crt_box_def
  by (auto simp: nth_list_update)

lemma comma_crt_child_other_axis:
  assumes "axis \<noteq> other"
  shows "(masks[axis := child]) ! other = masks ! other"
  using assms by (simp add: nth_list_update)

text \<open>Preimages of modular clock translation commute with the exact
union of product boxes. The shift is an integer, so negative transport is
covered by the same statement.\<close>

definition comma_crt_shifted_axis :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_crt_shifted_axis shift modulus value = nat ((int value + shift) mod int modulus)"

definition comma_crt_shifted_clock :: "int \<Rightarrow> comma_crt_tuple \<Rightarrow> comma_crt_tuple" where
  "comma_crt_shifted_clock shift C =
    (comma_crt_shifted_axis shift 4 (comma_crt_axis C 0),
     comma_crt_shifted_axis shift 3 (comma_crt_axis C 1),
     comma_crt_shifted_axis shift 7 (comma_crt_axis C 2),
     comma_crt_shifted_axis shift 11 (comma_crt_axis C 3))"

definition comma_crt_shifted_masks :: "int \<Rightarrow> nat set list \<Rightarrow> nat set list" where
  "comma_crt_shifted_masks shift masks =
    [{v. comma_crt_shifted_axis shift 4 v \<in> masks ! 0},
     {v. comma_crt_shifted_axis shift 3 v \<in> masks ! 1},
     {v. comma_crt_shifted_axis shift 7 v \<in> masks ! 2},
     {v. comma_crt_shifted_axis shift 11 v \<in> masks ! 3}]"

lemma comma_crt_all_four:
  fixes P :: "nat \<Rightarrow> bool"
  shows "(\<forall>i<4. P i) \<longleftrightarrow> (P 0 \<and> P 1 \<and> P 2 \<and> P 3)"
proof
  assume "\<forall>i<4. P i"
  then show "P 0 \<and> P 1 \<and> P 2 \<and> P 3" by auto
next
  assume four_values: "P 0 \<and> P 1 \<and> P 2 \<and> P 3"
  show "\<forall>i<4. P i"
  proof (intro allI impI)
    fix i :: nat
    assume "i < 4"
    then have "i=0 \<or> i=1 \<or> i=2 \<or> i=3" by arith
    with four_values show "P i" by auto
  qed
qed

lemma comma_crt_shift_box_axes:
  assumes "length masks = 4"
  shows "vimage (comma_crt_shifted_clock shift) (comma_crt_box masks) =
    comma_crt_box (comma_crt_shifted_masks shift masks)"
  using assms
  unfolding comma_crt_shifted_masks_def comma_crt_box_def
  by (auto simp: comma_crt_all_four comma_crt_shifted_clock_def
    comma_crt_axis_def split: prod.splits)

lemma comma_crt_shift_exact_union:
  "vimage (comma_crt_shifted_clock shift) (\<Union>box\<in>boxes. comma_crt_box box) =
    (\<Union>box\<in>boxes. vimage (comma_crt_shifted_clock shift) (comma_crt_box box))"
  by auto

lemma comma_crt_entry_order_axes:
  fixes T :: nat
  assumes "T \<in> {1,2,3,6,22,28}"
  shows "{d \<in> {4,3,7,11}. gcd T d > 1} - {4} \<in> {{},{3},{7},{11}}"
proof -
  have ground:
    "gcd (1::nat) 4 = 1"
    and "gcd (1::nat) 3 = 1"
    and "gcd (1::nat) 7 = 1"
    and "gcd (1::nat) 11 = 1"
    and "gcd (2::nat) 4 = 2"
    and "gcd (2::nat) 3 = 1"
    and "gcd (2::nat) 7 = 1"
    and "gcd (2::nat) 11 = 1"
    and "gcd (3::nat) 4 = 1"
    and "gcd (3::nat) 3 = 3"
    and "gcd (3::nat) 7 = 1"
    and "gcd (3::nat) 11 = 1"
    and "gcd (6::nat) 4 = 2"
    and "gcd (6::nat) 3 = 3"
    and "gcd (6::nat) 7 = 1"
    and "gcd (6::nat) 11 = 1"
    and "gcd (22::nat) 4 = 2"
    and "gcd (22::nat) 3 = 1"
    and "gcd (22::nat) 7 = 1"
    and "gcd (22::nat) 11 = 11"
    and "gcd (28::nat) 4 = 4"
    and "gcd (28::nat) 3 = 1"
    and "gcd (28::nat) 7 = 7"
    and "gcd (28::nat) 11 = 1"
    by (simp_all add: gcd_nat.simps)
  have one: "{d \<in> {4,3,7,11}. gcd (1::nat) d > 1} - {4} = {}"
    by (auto simp: ground; simp add: gcd_nat.simps)
  have two: "{d \<in> {4,3,7,11}. gcd (2::nat) d > 1} - {4} = {}"
    by (auto simp: ground; simp add: gcd_nat.simps)
  have three: "{d \<in> {4,3,7,11}. gcd (3::nat) d > 1} - {4} = {3}"
    by (auto simp: ground; simp add: gcd_nat.simps)
  have six: "{d \<in> {4,3,7,11}. gcd (6::nat) d > 1} - {4} = {3}"
    by (auto simp: ground; simp add: gcd_nat.simps)
  have twentytwo: "{d \<in> {4,3,7,11}. gcd (22::nat) d > 1} - {4} = {11}"
    by (auto simp: ground; simp add: gcd_nat.simps)
  have twentyeight: "{d \<in> {4,3,7,11}. gcd (28::nat) d > 1} - {4} = {7}"
    by (auto simp: ground; simp add: gcd_nat.simps)
  show ?thesis using assms
    by (elim insertE singletonE; simp only: one two three six twentytwo twentyeight; blast)
qed

definition comma_crt_entry_selector ::
    "nat \<Rightarrow> comma_cyclotomic_clock \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_crt_entry_selector P C shift =
    mod_exp (10::nat)
      (5 + ((comma_cyclotomic_phase C (comma_short_period P) shift + 919)
        mod comma_short_period P)) P"

theorem comma_crt_entry_selector_exact:
  assumes "P \<in> comma_cycle_displacements"
  shows "comma_crt_entry_selector P (comma_cyclotomic_clock_of r) shift =
    comma_power_residue P (r + shift)"
proof -
  have period: "comma_short_period P \<in> {1,2,3,6,22,28}"
    using assms by (auto simp: comma_cycle_displacements_def comma_short_period_def)
  show ?thesis
    using comma_cyclotomic_clock_projection[OF period, of r shift]
    by (simp add: comma_crt_entry_selector_def comma_power_residue_def
      mod_add_left_eq algebra_simps)
qed

theorem comma_crt_entry_headroom_exact:
  fixes f r delta offset :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
  defines "P \<equiv> comma_finite_period f (offset mod 10)"
    and "e \<equiv> comma_finite_guard_extra f"
  shows "comma_finite_headroom f r delta offset =
    1 + e + nat ((int (comma_crt_entry_selector P
      (comma_cyclotomic_clock_of r) delta) - int offset - int (1 + e)) mod int P)"
proof -
  have catalog: "P \<in> comma_cycle_displacements"
    unfolding P_def using comma_finite_period_in_catalog sector by auto
  have selector: "comma_crt_entry_selector P (comma_cyclotomic_clock_of r) delta =
    comma_power_residue P ((r + delta) mod 924)"
    using comma_crt_entry_selector_exact[OF catalog, of r delta]
      comma_power_residue_phase[OF catalog, of "r + delta"] by simp
  show ?thesis unfolding comma_finite_headroom_def P_def e_def
    using selector[unfolded P_def] by (simp add: Let_def)
qed

definition comma_crt_lane_zero :: "comma_cyclotomic_clock \<Rightarrow> bool" where
  "comma_crt_lane_zero C \<longleftrightarrow> comma_clock_mod4 C = 0 \<and>
    ((comma_clock_mod3 C = 0 \<and> comma_clock_mod7 C = 0) \<or>
     (comma_clock_mod3 C = 1 \<and> comma_clock_mod7 C = 1))"

definition comma_crt_lane_zero_mutant :: "comma_cyclotomic_clock \<Rightarrow> bool" where
  "comma_crt_lane_zero_mutant C \<longleftrightarrow> comma_clock_mod4 C = 0 \<and>
    comma_clock_mod3 C \<in> {0,1} \<and> comma_clock_mod7 C \<in> {0,1}"

lemma comma_crt_lane_union_counterexample:
  "\<not> comma_crt_lane_zero (comma_cyclotomic_clock_of 28) \<and>
    comma_crt_lane_zero_mutant (comma_cyclotomic_clock_of 28)"
  by (simp add: comma_crt_lane_zero_def comma_crt_lane_zero_mutant_def
    comma_cyclotomic_clock_of_def)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_crt_partition_covers comma_crt_partition_disjoint
      comma_crt_child_other_axis comma_crt_shift_box_axes comma_crt_shift_exact_union
      comma_crt_entry_order_axes comma_crt_entry_selector_exact
      comma_crt_entry_headroom_exact
      comma_crt_lane_union_counterexample})
    then () else error "CRT selector coverage depends on an oracle";
\<close>

end
