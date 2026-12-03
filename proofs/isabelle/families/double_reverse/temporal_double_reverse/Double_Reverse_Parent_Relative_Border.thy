theory Double_Reverse_Parent_Relative_Border
  imports Double_Reverse_Temporal_Refinement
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

ML \<open>
  val checked = @{thms double_reverse_joined_border_digit_readout
    double_reverse_relative_quiet_parent_receiving
    double_reverse_relative_cell_refines_two_pass
    double_reverse_relative_four_offsets
    double_reverse_relative_exterior_rep
    double_reverse_relative_parent_guard
    double_reverse_relative_rail_refines_four
    double_reverse_relative_reflected_parity};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Parent-relative border refinement depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "Parent-relative border refinement has skipped proofs" else ();
\<close>

end
