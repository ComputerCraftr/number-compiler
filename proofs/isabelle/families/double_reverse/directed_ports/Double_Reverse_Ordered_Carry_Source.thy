theory Double_Reverse_Ordered_Carry_Source
  imports Double_Reverse_Temporal_Core.Double_Reverse_Periodic_Ring_Action
    Double_Reverse_Temporal_Core.Double_Reverse_Group_Ring_Carry_Cut
begin

text \<open>A source-window transport for the ordered two-pass carry ports.
The premise matches the complete finite source row and supplies the causal
halo; a ring state or a parity sum alone does not issue this authority.\<close>

definition double_reverse_directed_carries :: "nat \<times> nat \<times> nat \<Rightarrow> nat \<times> nat" where
  "double_reverse_directed_carries triple =
    (let (left,center,right) = triple in
      (center div 5, ((2*right + center div 5) mod 10) div 5))"

fun double_reverse_packed_ordered_triples ::
    "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat) list" where
  "double_reverse_packed_ordered_triples 0 row i = []"
| "double_reverse_packed_ordered_triples (Suc steps) row i =
    (row ! (i+steps), row ! (i+steps+1), row ! (i+steps+2)) #
      double_reverse_packed_ordered_triples steps (double_reverse_packed_row_step row) i"

fun double_reverse_ring_ordered_triples ::
    "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat) list" where
  "double_reverse_ring_ordered_triples 0 word i = []"
| "double_reverse_ring_ordered_triples (Suc steps) word i =
    (double_reverse_ring_digit word (i+steps),
      double_reverse_ring_digit word (i+steps+1),
      double_reverse_ring_digit word (i+steps+2)) #
      double_reverse_ring_ordered_triples steps (double_reverse_ring_inward_step word) i"

lemma double_reverse_ordered_source_triples:
  assumes match: "double_reverse_row_matches_ring row motif"
      and decimal: "double_reverse_decimal_row row"
      and halo: "i + 2*steps < length row"
  shows "double_reverse_packed_ordered_triples steps row i =
    double_reverse_ring_ordered_triples steps motif i"
  using match decimal halo
proof (induction steps arbitrary: row motif i)
  case 0
  then show ?case by simp
next
  case (Suc steps)
  have child_match: "double_reverse_row_matches_ring
      (double_reverse_packed_row_step row) (double_reverse_ring_inward_step motif)"
    by (rule double_reverse_packed_row_step_matches_ring[OF Suc.prems(1,2)])
  have child_decimal: "double_reverse_decimal_row (double_reverse_packed_row_step row)"
    by (rule double_reverse_packed_row_step_decimal)
  have child_halo: "i + 2*steps < length (double_reverse_packed_row_step row)"
    using Suc.prems(3) by (simp add: double_reverse_packed_row_step_length; arith)
  have child: "double_reverse_packed_ordered_triples steps
      (double_reverse_packed_row_step row) i =
      double_reverse_ring_ordered_triples steps (double_reverse_ring_inward_step motif) i"
    by (rule Suc.IH[OF child_match child_decimal child_halo])
  have indices: "i+steps < length row" "i+steps+1 < length row" "i+steps+2 < length row"
    using Suc.prems(3) by arith+
  have matches: "row ! (i+steps) = double_reverse_ring_digit motif (i+steps)"
      "row ! (i+steps+1) = double_reverse_ring_digit motif (i+steps+1)"
      "row ! (i+steps+2) = double_reverse_ring_digit motif (i+steps+2)"
    using Suc.prems(1) indices by (auto simp: double_reverse_row_matches_ring_def)
  show ?case using child matches by simp
qed

theorem double_reverse_ordered_source_carries:
  assumes "double_reverse_row_matches_ring row motif"
      "double_reverse_decimal_row row" "i + 2*steps < length row"
  shows "map double_reverse_directed_carries (double_reverse_packed_ordered_triples steps row i) =
    map double_reverse_directed_carries (double_reverse_ring_ordered_triples steps motif i)"
  using double_reverse_ordered_source_triples[OF assms] by simp

lemma ordered_threshold_quotient:
  fixes d :: nat
  assumes digit: "d < 10"
  shows "d div 5 = threshold5_digit d"
proof -
  have scale: "2*d div 10 = d div 5"
    using div_mult_mult1[of "2::nat" d 5] by simp
  show ?thesis using decimal_double_digit_quotient[OF digit, of 0]
    by (simp add: scale threshold5_digit_def decimal_double_bit_def)
qed

lemma double_reverse_second_carry_from_two_pass:
  fixes center right :: nat
  assumes "center < 10"
  shows "((2*right + center div 5) mod 10) div 5 =
    threshold5_digit ((2*right + threshold5_digit center) mod 10)"
  by (simp only: ordered_threshold_quotient[OF assms]; rule ordered_threshold_quotient; simp)

lemma double_reverse_first_carry_from_cut:
  assumes "i < length source" "source ! i < 10"
  shows "double_reverse_cut_carry source i = source ! i div 5"
  by (simp add: double_reverse_cut_carry_def assms(1) ordered_threshold_quotient[OF assms(2)])

text \<open>When a complemented return frame is composed with a later block,
its parity observer must retain the later block's duration. A channel with
ceiling one has the duration twist; a channel with ceiling four does not.
These scalar laws do not authenticate a return frame or replace its ordered
port stream.\<close>

lemma ordered_port_one_ceiling_twist:
  fixes a b duration :: nat
  assumes "b \<le> duration"
  shows "(a + (duration-b)) mod 2 = (a+b+duration) mod 2"
proof -
  have eq: "a+b+duration = (a+(duration-b)) + b*2" using assms by arith
  show ?thesis by (simp only: eq; simp)
qed

lemma ordered_port_four_ceiling_twist:
  fixes a b duration :: nat
  assumes "b \<le> 4*duration"
  shows "(a + (4*duration-b)) mod 2 = (a+b) mod 2"
proof -
  have eq: "(a+(4*duration-b)) + b*2 = (a+b) + (2*duration)*2"
    using assms by arith
  have same: "((a+(4*duration-b)) + b*2) mod 2 = ((a+b) + (2*duration)*2) mod 2"
    by (simp only: eq)
  have even: "\<And>x y::nat. (x+y*2) mod 2 = x mod 2" by simp
  show ?thesis using same by (simp only: even)
qed

fun ordered_port_xor :: "bool list \<Rightarrow> bool" where
  "ordered_port_xor [] = False"
| "ordered_port_xor (x # xs) = (x \<noteq> ordered_port_xor xs)"

lemma ordered_port_xor_append:
  "ordered_port_xor (xs @ ys) = (ordered_port_xor xs \<noteq> ordered_port_xor ys)"
  by (induction xs) auto

ML \<open>
  val checked = @{thms ordered_threshold_quotient double_reverse_ordered_source_triples
    double_reverse_ordered_source_carries double_reverse_second_carry_from_two_pass
    double_reverse_first_carry_from_cut ordered_port_one_ceiling_twist
    ordered_port_four_ceiling_twist ordered_port_xor_append};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Ordered source carry transport depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped ordered source carry proof" else ();
\<close>
end
