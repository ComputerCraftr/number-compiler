theory XOR_Reverse_Octal_Contact
  imports XOR_Reverse_Octal
begin

text \<open>
A window is written in high-word order, with the current digit at index
one. The digits 6 and 7 mark moving packets separated by at least five
columns. Odd digits mark
stationary packets, including a possible overlap with the mover. The
physical source guard keeps any two stationary packets at least four
columns apart. The first multiplication carries from lower window
indices to higher indices. The second multiplication carries in the
opposite direction.
\<close>

definition xor_contact_legal :: "nat list \<Rightarrow> bool" where
  "xor_contact_legal xs \<longleftrightarrow>
    length xs = 5 \<and>
    set xs \<subseteq> {0, 1, 6, 7} \<and>
    length (filter (\<lambda>x. x \<ge> 6) xs) \<le> 1 \<and>
    (\<not> odd (xs ! 0) \<or> \<not> odd (xs ! 1)) \<and>
    (\<not> odd (xs ! 0) \<or> \<not> odd (xs ! 2)) \<and>
    (\<not> odd (xs ! 0) \<or> \<not> odd (xs ! 3)) \<and>
    (\<not> odd (xs ! 1) \<or> \<not> odd (xs ! 2)) \<and>
    (\<not> odd (xs ! 1) \<or> \<not> odd (xs ! 3)) \<and>
    (\<not> odd (xs ! 1) \<or> \<not> odd (xs ! 4)) \<and>
    (\<not> odd (xs ! 2) \<or> \<not> odd (xs ! 3)) \<and>
    (\<not> odd (xs ! 2) \<or> \<not> odd (xs ! 4)) \<and>
    (\<not> odd (xs ! 3) \<or> \<not> odd (xs ! 4))"

definition xor_contact_first :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_contact_first previous digit =
    (3 * digit + (if previous \<ge> 6 then 2 else 0)) mod 8"

definition xor_contact_reverse_carry :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_contact_reverse_carry xs inlet =
    xor_oct_carry3 (xor_contact_first (xs ! 1) (xs ! 2))
      (xor_oct_carry3 (xor_contact_first (xs ! 2) (xs ! 3))
        (xor_oct_carry3 (xor_contact_first (xs ! 3) (xs ! 4)) inlet))"

definition xor_contact_output :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_contact_output xs inlet =
    (xs ! 1) XOR
      ((3 * xor_contact_first (xs ! 0) (xs ! 1) +
        xor_contact_reverse_carry xs inlet) mod 8)"

definition xor_contact_expected :: "nat list \<Rightarrow> nat" where
  "xor_contact_expected xs =
    ((xs ! 2) mod 2) XOR (if xs ! 0 \<ge> 6 then 6 else 0)"

definition xor_contact_window_check :: "nat list \<Rightarrow> bool" where
  "xor_contact_window_check xs \<longleftrightarrow>
    (\<forall>c \<in> {0,1,2}.
      xor_contact_reverse_carry xs c = xor_contact_reverse_carry xs 0 \<and>
      xor_contact_output xs c = xor_contact_expected xs)"

definition xor_contact_windows :: "nat list list" where
  "xor_contact_windows =
    [[0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0],
     [6, 0, 0, 0, 0],
     [7, 0, 0, 0, 0],
     [0, 1, 0, 0, 0],
     [6, 1, 0, 0, 0],
     [0, 6, 0, 0, 0],
     [1, 6, 0, 0, 0],
     [0, 7, 0, 0, 0],
     [0, 0, 1, 0, 0],
     [6, 0, 1, 0, 0],
     [0, 6, 1, 0, 0],
     [0, 0, 6, 0, 0],
     [1, 0, 6, 0, 0],
     [0, 1, 6, 0, 0],
     [0, 0, 7, 0, 0],
     [0, 0, 0, 1, 0],
     [6, 0, 0, 1, 0],
     [0, 6, 0, 1, 0],
     [0, 0, 6, 1, 0],
     [0, 0, 0, 6, 0],
     [1, 0, 0, 6, 0],
     [0, 1, 0, 6, 0],
     [0, 0, 1, 6, 0],
     [0, 0, 0, 7, 0],
     [0, 0, 0, 0, 1],
     [1, 0, 0, 0, 1],
     [6, 0, 0, 0, 1],
     [7, 0, 0, 0, 1],
     [0, 6, 0, 0, 1],
     [1, 6, 0, 0, 1],
     [0, 0, 6, 0, 1],
     [1, 0, 6, 0, 1],
     [0, 0, 0, 6, 1],
     [1, 0, 0, 6, 1],
     [0, 0, 0, 0, 6],
     [1, 0, 0, 0, 6],
     [0, 1, 0, 0, 6],
     [0, 0, 1, 0, 6],
     [0, 0, 0, 1, 6],
     [0, 0, 0, 0, 7],
     [1, 0, 0, 0, 7]]"

lemma xor_contact_all_five_digit_words:
  "\<forall>a\<in>{0,1,6,7}. \<forall>b\<in>{0,1,6,7}. \<forall>c\<in>{0,1,6,7}.
    \<forall>d\<in>{0,1,6,7}. \<forall>e\<in>{0,1,6,7}.
      xor_contact_legal [a,b,c,d,e] \<longrightarrow>
      [a,b,c,d,e] \<in> set xor_contact_windows"
  by (simp add: xor_contact_legal_def xor_contact_windows_def)

lemma xor_contact_legal_is_checked:
  assumes "xor_contact_legal xs"
  shows "xs \<in> set xor_contact_windows"
proof -
  have len: "length xs = 5" using assms unfolding xor_contact_legal_def by blast
  have two: "(2::nat) = Suc (Suc 0)" by arith
  have three: "(3::nat) = Suc (Suc (Suc 0))" by arith
  have four: "(4::nat) = Suc (Suc (Suc (Suc 0)))" by arith
  have xs: "xs = [xs ! 0, xs ! 1, xs ! 2, xs ! 3, xs ! 4]"
    using map_nth[of xs] len unfolding two three four by (simp add: upt_rec)
  define a where "a = xs ! 0"
  define b where "b = xs ! 1"
  define c where "c = xs ! 2"
  define d where "d = xs ! 3"
  define e where "e = xs ! 4"
  have row: "xs = [a,b,c,d,e]" using xs by (simp add: a_def b_def c_def d_def e_def)
  have "a \<in> {0,1,6,7} \<and> b \<in> {0,1,6,7} \<and> c \<in> {0,1,6,7} \<and>
      d \<in> {0,1,6,7} \<and> e \<in> {0,1,6,7}"
    using assms unfolding row xor_contact_legal_def by auto
  then show ?thesis using assms xor_contact_all_five_digit_words unfolding row by blast
qed

lemma xor_contact_mover_spacing:
  fixes left right pairs :: nat
  assumes "left + 5 \<le> right"
  shows "left + 2 * pairs + 5 \<le> right + 2 * pairs"
  using assms by arith

lemma xor_contact_five_columns_one_mover:
  fixes left right start :: nat
  assumes "left + 5 \<le> right" "start \<le> left" "right < start + 5"
  shows False
  using assms by arith

lemma xor_contact_finite_windows:
  "list_all xor_contact_window_check xor_contact_windows"
  by (simp add: xor_contact_windows_def xor_contact_window_check_def
      xor_contact_reverse_carry_def xor_contact_output_def xor_contact_expected_def
      xor_contact_first_def xor_oct_carry3_def)

theorem xor_contact_successor_window:
  assumes "xs \<in> set xor_contact_windows" "inlet < 3"
  shows "xor_contact_reverse_carry xs inlet = xor_contact_reverse_carry xs 0"
    and "xor_contact_output xs inlet = xor_contact_expected xs"
proof -
  have checked: "xor_contact_window_check xs"
    using xor_contact_finite_windows assms(1) by (auto simp: list_all_iff)
  have "inlet \<in> {0,1,2}" using assms(2) by auto
  then show "xor_contact_reverse_carry xs inlet = xor_contact_reverse_carry xs 0"
    and "xor_contact_output xs inlet = xor_contact_expected xs"
    using checked by (auto simp: xor_contact_window_check_def)
qed

theorem xor_contact_legal_successor:
  assumes "xor_contact_legal xs" "inlet < 3"
  shows "xor_contact_reverse_carry xs inlet = xor_contact_reverse_carry xs 0"
    and "xor_contact_output xs inlet = xor_contact_expected xs"
  using assms xor_contact_legal_is_checked xor_contact_successor_window by blast+

theorem xor_contact_clearance_for_intermediate_pairs:
  fixes width moving station pairs final :: nat
  assumes "pairs \<le> final"
    and "2 * station + 3 < width"
    and "2 * max (moving + 2 * final) station + 3 < width + final"
  shows "2 * max (moving + 2 * pairs) station + 3 < width + pairs"
proof -
  have station_clear: "2 * station + 3 < width + pairs" using assms by arith
  have moving_clear: "2 * (moving + 2 * pairs) + 3 < width + pairs"
    using assms by (simp add: max_def split: if_splits; arith)
  show ?thesis using station_clear moving_clear by (simp add: max_def split: if_splits)
qed

theorem xor_contact_all_movers_clear:
  fixes width moving last station pairs final :: nat
  assumes "pairs \<le> final" "moving \<le> last"
    and "2 * station + 3 < width"
    and "2 * max (last + 2 * final) station + 3 < width + final"
  shows "2 * max (moving + 2 * pairs) station + 3 < width + pairs"
proof -
  have farthest: "2 * max (last + 2 * pairs) station + 3 < width + pairs"
    using xor_contact_clearance_for_intermediate_pairs[OF assms(1,3,4)] .
  show ?thesis using farthest assms(2) by (auto simp: max_def split: if_splits; arith)
qed

ML \<open>
  val checked = @{thms xor_contact_legal_is_checked xor_contact_mover_spacing
    xor_contact_five_columns_one_mover xor_contact_finite_windows xor_contact_successor_window
    xor_contact_legal_successor xor_contact_clearance_for_intermediate_pairs
    xor_contact_all_movers_clear};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Octal contact depends on an untrusted proof";
\<close>

end
