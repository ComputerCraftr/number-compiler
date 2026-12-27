theory Five_Reverse_Wake_High_Reissue
  imports Five_Reverse_Ordered_Wake
begin

text \<open>A six-pair return inserts one wake word.  Its remaining clear
budget belongs to the actual physical successor, not to an assumed repeated
high face.\<close>

theorem five_wake_six_pair_source_reissue:
  fixes w suffix :: "nat list" and h k :: nat
  assumes dec: "reflected_decimal w"
    and source: "w = five_wake_issued 0 k h @ suffix"
    and budget: "6 \<le> h"
  shows "\<exists>tail. (five_point_two_word ^^ 6) w =
    five_wake_issued 0 (Suc k) (h-6) @ tail"
proof -
  have phase: "(0::nat) < 6" by simp
  note result = five_wake_issued_horizon[OF phase dec source budget]
  show ?thesis using result by simp
qed

text \<open>The high halo is taken from the current physical word.  Its
digits are in most-significant-first order; the incoming carry at position i
comes from the preceding high digit.  The hypothesis on its length is the
explicit retained-face obligation, not an assertion of a returning face.\<close>

theorem five_wake_second_lap_high_face:
  fixes w suffix current middle high :: "nat list" and h k t halo i :: nat
  assumes dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k h @ suffix"
    and budget: "12 \<le> h" and time: "t < 6"
    and positive: "0 < i" and retained: "i < halo"
      "halo \<le> length ((five_point_two_word ^^ (6+t)) w)"
  defines "current \<equiv> (five_point_two_word ^^ (6+t)) w"
    and "middle \<equiv> reflected_physical_word 5 current"
    and "high \<equiv> take halo (rev current)"
  shows "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (Suc k) (h-6) @ tail"
    "6 \<le> h-6"
    "fringe_cell middle (int i) =
      5 * (high ! i mod 2) + high ! (i-1) div 2"
    "five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1) =
      five_point_trim (5 * (high ! 0 mod 2))
        (5 * (high ! 1 mod 2) + high ! 0 div 2)"
    "int (length (five_point_two_word current)) = int (length current) + 2 -
      int (five_wake_trim (t mod 6)) -
      int (five_point_trim (reflected_padded_source middle 0)
        (reflected_padded_source middle 1))"
proof -
  show "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (Suc k) (h-6) @ tail"
    by (rule five_wake_six_pair_source_reissue[OF dec source]) (use budget in arith)
  show "6 \<le> h-6" using budget by arith
  have phase: "(0::nat) < 6" by simp
  have before: "6+t < h" using time budget by arith
  have retained_current: "halo \<le> length current"
    using retained(2) by (simp only: current_def)
  have halo_digit: "fringe_cell (rev current) (int q) = high ! q"
    if bound: "q < halo" for q :: nat
  proof -
    have in_word: "q < length current" using bound retained_current by arith
    have source_digit: "fringe_cell (rev current) (int q) = rev current ! q"
      using in_word by (simp add: fringe_cell_nat reflected_padded_source_def)
    have selected: "high ! q = rev current ! q"
      using bound unfolding high_def by simp
    show ?thesis using source_digit selected by simp
  qed
  have prev_halo: "i-1 < halo" using positive retained(1) by arith
  note high_i = halo_digit[OF retained(1)]
    and high_prev = halo_digit[OF prev_halo]
  have prev_index: "int (length current) - int i =
      int (length current) - 1 - int (i-1)"
    using positive by (simp; linarith)
  have face_i: "fringe_cell current (int (length current)-1-int i) = high ! i"
  proof -
    have "fringe_cell current (int (length current)-1-int i) = fringe_cell (rev current) (int i)"
      by (rule sym, rule fringe_cell_reversal)
    also have "... = high ! i" by (rule high_i)
    finally show ?thesis .
  qed
  have face_prev: "fringe_cell current (int (length current)-int i) = high ! (i-1)"
  proof -
    have "fringe_cell current (int (length current)-int i) =
        fringe_cell current (int (length current)-1-int (i-1))"
      by (simp only: prev_index)
    also have "... = fringe_cell (rev current) (int (i-1))"
      by (rule sym, rule fringe_cell_reversal)
    also have "... = high ! (i-1)" by (rule high_prev)
    finally show ?thesis .
  qed
  have jpos: "0 < (2::nat)" by simp
  have jcut: "2 \<le> 2 + five_wake_trim ((0+(6+t)) mod 6)" by simp
  note physical = five_wake_physical_ordered_faces[where p=0 and k=k and T=h
      and w=w and t="6+t" and j=2, OF phase dec canonical source before jpos jcut]
  have readout: "fringe_cell middle (int i) =
      5*(fringe_cell current (int (length current)-1-int i) mod 2) +
        fringe_cell current (int (length current)-int i) div 2"
    using physical(4)[where x="int i"] by (simp only: current_def middle_def)
  show "fringe_cell middle (int i) =
      5 * (high ! i mod 2) + high ! (i-1) div 2"
    using readout by (simp only: face_i face_prev)
  have two: "1 < halo" using positive retained by arith
  have zero_halo: "0 < halo" using two by arith
  note halo0 = halo_digit[OF zero_halo] and halo1 = halo_digit[OF two]
  have high0: "fringe_cell current (int (length current)-1) = high ! 0"
  proof -
    have "fringe_cell current (int (length current)-1) = fringe_cell (rev current) 0"
      using fringe_cell_reversal[where w=current and j=0] by simp
    also have "... = high ! 0" using halo0 by simp
    finally show ?thesis .
  qed
  have high1: "fringe_cell current (int (length current)-1-1) = high ! 1"
  proof -
    have "fringe_cell current (int (length current)-1-1) = fringe_cell (rev current) 1"
      using fringe_cell_reversal[where w=current and j=1] by simp
    also have "... = high ! 1" using halo1 by simp
    finally show ?thesis .
  qed
  have outside: "fringe_cell current (int (length current)) = 0"
    by (rule fringe_cell_outside) simp
  have middle_zero: "fringe_cell middle 0 = reflected_padded_source middle 0"
    by (simp add: fringe_cell_def)
  have middle_one: "fringe_cell middle 1 = reflected_padded_source middle 1"
    by (simp add: fringe_cell_def)
  have m0: "reflected_padded_source middle 0 = 5 * (high ! 0 mod 2)"
    using physical(4)[where x=0] high0 outside middle_zero
    by (simp only: current_def middle_def; simp)
  have m1: "reflected_padded_source middle 1 =
      5 * (high ! 1 mod 2) + high ! 0 div 2"
    using physical(4)[where x=1] high0 high1 middle_one
    by (simp only: current_def middle_def; simp)
  show "five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1) =
      five_point_trim (5 * (high ! 0 mod 2))
        (5 * (high ! 1 mod 2) + high ! 0 div 2)"
    by (simp only: m0 m1)
  show "int (length (five_point_two_word current)) = int (length current) + 2 -
      int (five_wake_trim (t mod 6)) -
      int (five_point_trim (reflected_padded_source middle 0)
        (reflected_padded_source middle 1))"
    using physical(5) by (simp add: current_def middle_def mod_add_left_eq)
qed

ML \<open>
  val checked = @{thms five_wake_six_pair_source_reissue five_wake_second_lap_high_face};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "five-reversal wake high reissue used an oracle";
\<close>

end
