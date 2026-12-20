theory Double_Reverse_Parent_Relative_Border
  imports Double_Reverse_Temporal_Core.Double_Reverse_Temporal_Refinement Shared_Carry_Dynamics.Ordered_Hermite_Word
begin

text \<open>A parent-relative seam retains the threshold of the child's next
inward digit and the threshold emitted at that digit after the local sweep.
These two bits are separate from the parity used to recover a reflected
digit. The laws below are local to the protected interior.\<close>

definition double_reverse_relative_cell :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "double_reverse_relative_cell a b c =
    (4*b + 2*threshold5_digit c +
      threshold5_digit (2*(a mod 5) + threshold5_digit b)) mod 10"

lemma double_reverse_relative_cell_refines_two_pass:
  assumes "a < 10" "b < 10" "c < 10"
  shows "double_reverse_relative_cell a b c = double_reverse_two_pass_cell c b a"
proof -
  have digits: "a = 0 \<or> a = 1 \<or> a = 2 \<or> a = 3 \<or> a = 4 \<or>
      a = 5 \<or> a = 6 \<or> a = 7 \<or> a = 8 \<or> a = 9"
    using assms(1) by arith
  have carry: "threshold5_digit b = 0 \<or> threshold5_digit b = 1"
    by (simp add: threshold5_digit_def)
  have reduction: "(2*a + threshold5_digit b) mod 10 =
      2*(a mod 5) + threshold5_digit b"
    using digits carry by auto
  show ?thesis
    using double_reverse_two_pass_cell_refines_kernel[of c b a] assms
    by (simp add: double_reverse_relative_cell_def double_reverse_t2_digit_def
        threshold5_digit_def[symmetric] reduction)
qed

definition double_reverse_relative_sweep :: "int \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "double_reverse_relative_sweep q row i =
    double_reverse_relative_cell (row (i+q-2)) (row (i+q-1)) (row (i+q))"

lemma double_reverse_relative_quiet_parent_receiving:
  "double_reverse_relative_sweep 1 row (-1) =
    double_reverse_relative_cell (row (-2)) (row (-1)) (row 0)"
  by (simp add: double_reverse_relative_sweep_def)

definition double_reverse_relative_four ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "double_reverse_relative_four a b c d e =
    double_reverse_relative_cell
      (double_reverse_relative_cell a b c)
      (double_reverse_relative_cell b c d)
      (double_reverse_relative_cell c d e)"

lemma double_reverse_relative_four_offsets:
  "double_reverse_relative_sweep (1-q) (double_reverse_relative_sweep q row) i =
    double_reverse_relative_four (row (i-3)) (row (i-2)) (row (i-1)) (row i) (row (i+1))"
  by (simp add: double_reverse_relative_sweep_def double_reverse_relative_four_def
      algebra_simps)

lemma double_reverse_relative_exterior_rep:
  "double_reverse_relative_cell a b e =
    double_reverse_relative_cell a b (5 * threshold5_digit e)"
  by (simp add: double_reverse_relative_cell_def threshold5_digit_def)

lemma double_reverse_relative_parent_guard:
  "double_reverse_relative_four a b c d x =
    double_reverse_relative_four a b c d (5 * threshold5_digit x)"
  unfolding double_reverse_relative_four_def
  by (metis double_reverse_relative_exterior_rep)

definition double_reverse_relative_rail ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "double_reverse_relative_rail b c d inward following =
    (let u = double_reverse_relative_cell b c d;
         v = (4*d + 2*inward + threshold5_digit (2*(c mod 5) + threshold5_digit d)) mod 10
     in (4*v + 2*following + threshold5_digit (2*(u mod 5) + threshold5_digit v)) mod 10)"

lemma double_reverse_relative_rail_refines_four:
  "double_reverse_relative_four b c d x e =
    double_reverse_relative_rail b c d (threshold5_digit x)
      (threshold5_digit (double_reverse_relative_cell d x e))"
  unfolding double_reverse_relative_four_def double_reverse_relative_rail_def Let_def
  by (simp only: double_reverse_relative_cell_def[of c d x]
      double_reverse_relative_cell_def[of "double_reverse_relative_cell b c d" _ _])

lemma double_reverse_relative_reflected_parity:
  "threshold5_digit 8 = threshold5_digit 9 \<and>
    (2::nat) div 2 + 5 * (8 mod 2) = 1 \<and>
    (2::nat) div 2 + 5 * (9 mod 2) = 6"
  by (simp add: threshold5_digit_def)

text \<open>In a protected no-growth sweep only the outermost selected
column asks for the inward threshold outside the shared band. The
following growth sweep reads that band's emitted digits, including
their carries and residues, in physical order.\<close>

definition double_reverse_shared_cell ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "double_reverse_shared_cell a b s =
    (4*b + threshold5_digit (2*(a mod 5) + threshold5_digit b) + 2*s) mod 10"

lemma double_reverse_shared_cell_exact:
  "double_reverse_shared_cell a b (threshold5_digit c) =
    double_reverse_relative_cell a b c"
  by (simp add: double_reverse_shared_cell_def double_reverse_relative_cell_def
      algebra_simps)

lemma double_reverse_shared_selector_residue:
  assumes "s < 2"
  shows "(double_reverse_shared_cell a b s + 10 -
    double_reverse_shared_cell a b 0) mod 10 = 2*s"
proof -
  have shift: "\<And>x::nat. (((x+2*s) mod 10) + 10 - x mod 10) mod 10 = 2*s"
  proof -
    fix x :: nat
    have residues: "x mod 10 = 0 \<or> x mod 10 = 1 \<or> x mod 10 = 2 \<or>
      x mod 10 = 3 \<or> x mod 10 = 4 \<or> x mod 10 = 5 \<or> x mod 10 = 6 \<or>
      x mod 10 = 7 \<or> x mod 10 = 8 \<or> x mod 10 = 9"
      by arith
    have bits: "s = 0 \<or> s = 1" using assms by arith
    have reduce: "(x+2*s) mod 10 = ((x mod 10)+2*s) mod 10"
      by (simp add: mod_add_left_eq)
    show "(((x+2*s) mod 10) + 10 - x mod 10) mod 10 = 2*s"
      unfolding reduce using residues bits by auto
  qed
  show ?thesis unfolding double_reverse_shared_cell_def
    using shift by simp
qed

lemma double_reverse_shared_quiet:
  "double_reverse_relative_sweep 1 row i =
    double_reverse_shared_cell (row (i-1)) (row i) (threshold5_digit (row (i+1)))"
  by (simp add: double_reverse_relative_sweep_def double_reverse_shared_cell_exact)

lemma double_reverse_shared_growth:
  "double_reverse_relative_sweep 0 row i =
    double_reverse_shared_cell (row (i-2)) (row (i-1)) (threshold5_digit (row i))"
  by (simp add: double_reverse_relative_sweep_def double_reverse_shared_cell_exact)

lemma double_reverse_shared_outer_threshold:
  assumes "\<And>j. j \<in> {i-1, i} \<Longrightarrow> row j = shadow j"
    and "threshold5_digit (row (i+1)) = threshold5_digit (shadow (i+1))"
  shows "double_reverse_relative_sweep 1 row i =
    double_reverse_relative_sweep 1 shadow i"
  using assms by (simp add: double_reverse_shared_quiet)

lemma double_reverse_shared_reset_keeps_digit:
  "map (\<lambda>(b,s). double_reverse_shared_cell 7 b s)
    [(3,0),(3,1),(5,0),(5,1)] = [2,4,1,3] \<and>
    map (\<lambda>(b,s). threshold5_digit (double_reverse_shared_cell 7 b s))
    [(3,0),(3,1),(5,0),(5,1)] = [0,0,0,0]"
  by (simp add: double_reverse_shared_cell_def threshold5_digit_def)

text \<open>The selected digit and the outgoing port are separate ordered
observations. Extrema contract a finite nonempty support only when the
observed values coincide at every demanded column.\<close>

lemma double_reverse_packed_decimal_lane:
  fixes d :: nat
  assumes "d < 10"
  shows "(d + 3) div 8 = threshold5_digit d"
    and "2 * (d - 5 * threshold5_digit d) = (2 * d) mod 10"
    and "d + 3 < 16"
    and "2 * (d - 5 * threshold5_digit d) < 10"
proof -
  have digits: "d=0 \<or> d=1 \<or> d=2 \<or> d=3 \<or> d=4 \<or>
    d=5 \<or> d=6 \<or> d=7 \<or> d=8 \<or> d=9"
    using assms by arith
  show "(d + 3) div 8 = threshold5_digit d"
    using digits by (elim disjE; simp add: threshold5_digit_def)
  show "2 * (d - 5 * threshold5_digit d) = (2 * d) mod 10"
    using digits by (elim disjE; simp add: threshold5_digit_def)
  show "d + 3 < 16" using assms by arith
  show "2 * (d - 5 * threshold5_digit d) < 10"
    using digits by (elim disjE; simp add: threshold5_digit_def)
qed

lemma double_reverse_positive_support_digit:
  fixes digit :: "'s \<Rightarrow> nat"
  assumes "finite states" "s \<in> states"
    "Min (digit ` states) = Max (digit ` states)"
  shows "digit s = Min (digit ` states)"
proof -
  have finite: "finite (digit ` states)" using assms(1) by simp
  have member: "digit s \<in> digit ` states" using assms(2) by simp
  have upper: "digit s \<le> Min (digit ` states)"
    using Max_ge[OF finite member] assms(3) by simp
  show ?thesis by (rule order_antisym[OF upper Min_le[OF finite member]])
qed

lemma double_reverse_ordered_support_hermite:
  fixes digit :: "nat \<Rightarrow> 's \<Rightarrow> nat"
  assumes "finite states" "s \<in> states"
    "\<And>j. j \<in> set columns \<Longrightarrow> Min (digit j ` states) = Max (digit j ` states)"
  shows "ordered_word_hermite (map (\<lambda>j. int (digit j s)) columns) =
    ordered_word_hermite (map (\<lambda>j. int (Min (digit j ` states))) columns)"
proof -
  have read: "map (\<lambda>j. int (digit j s)) columns =
      map (\<lambda>j. int (Min (digit j ` states))) columns"
  proof (rule map_cong)
    show "columns = columns" by simp
    fix j assume "j \<in> set columns"
    then have "digit j s = Min (digit j ` states)"
      by (intro double_reverse_positive_support_digit assms)
    then show "int (digit j s) = int (Min (digit j ` states))" by simp
  qed
  show ?thesis by (rule arg_cong[OF read])
qed

ML \<open>
  val checked = @{thms double_reverse_joined_border_digit_readout
    double_reverse_relative_quiet_parent_receiving
    double_reverse_relative_cell_refines_two_pass
    double_reverse_relative_four_offsets
    double_reverse_relative_exterior_rep
    double_reverse_relative_parent_guard
    double_reverse_relative_rail_refines_four
    double_reverse_relative_reflected_parity
    double_reverse_shared_cell_exact
    double_reverse_shared_selector_residue
    double_reverse_shared_quiet double_reverse_shared_growth
    double_reverse_shared_outer_threshold double_reverse_shared_reset_keeps_digit
    double_reverse_packed_decimal_lane
    double_reverse_positive_support_digit double_reverse_ordered_support_hermite};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Parent-relative border refinement depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "Parent-relative border refinement has skipped proofs" else ();
\<close>

end
