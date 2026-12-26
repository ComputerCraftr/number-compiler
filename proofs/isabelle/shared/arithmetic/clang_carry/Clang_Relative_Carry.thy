theory Clang_Relative_Carry
  imports Clang_Source_Files Shared_Carry_Dynamics.Reflected_H_Cells
begin

clang_source_file "../../../../../src/number_compiler/kernels/native_reverse/relative_return.hpp"
  "05c27cff5c2365fcc51d6f7a5c792e77b2c0d95806c96d3260f301af0c4fde2e"
clang_source_file "../../../../../src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp"
  "b11e5abd098648c38c213cd8fe7dc42c87845146123f0b9681072ebb466b53a8"

text \<open>The following is the mathematical proposal corresponding to the
checked AST shape. It does not itself authenticate the AST, compilation
context, or call-site preconditions. All C++ intermediates require separate
signed-integer refinement before this can be a source-correctness theorem.\<close>

definition clang_relative_cell_nat :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "clang_relative_cell_nat multiplier left digit right =
    (let base = 10 div multiplier;
         left_intermediate = multiplier * (digit mod base) + left div base;
         right_intermediate = multiplier * (right mod base) + digit div base
     in multiplier * (left_intermediate mod base) + right_intermediate div base)"

lemma clang_relative_cell_bounds:
  fixes multiplier left digit right :: nat
  assumes multiplier: "multiplier = 2 \<or> multiplier = 5"
    and digits: "left < 10" "digit < 10" "right < 10"
  defines "base \<equiv> 10 div multiplier"
    and "a \<equiv> multiplier * (digit mod base) + left div base"
    and "b \<equiv> multiplier * (right mod base) + digit div base"
  shows "0 < base \<and> a < 10 \<and> b < 10 \<and>
    multiplier * (digit mod base) < 10 \<and>
    multiplier * (right mod base) < 10 \<and>
    multiplier * (a mod base) < 10 \<and>
    multiplier * (a mod base) + b div base < 10"
proof (cases "multiplier = 2")
  case True
  have q: "base = 5" using True by (simp add: base_def)
  have divs: "left div 5 < 2" "digit div 5 < 2"
    using digits by (simp_all add: div_less_iff_less_mult)
  have mods: "digit mod 5 < 5" "right mod 5 < 5" "a mod 5 < 5"
    by simp_all
  have aa: "a < 10" and bb: "b < 10"
    using divs mods True q by (simp_all only: a_def b_def True q; linarith)
  have bdiv: "b div 5 < 2" using bb by (simp add: div_less_iff_less_mult)
  show ?thesis using True q aa bb mods bdiv by (simp only: True q; linarith)
next
  case False
  then have five: "multiplier = 5" using multiplier by blast
  have q: "base = 2" using five by (simp add: base_def)
  have divs: "left div 2 < 5" "digit div 2 < 5"
    using digits by (simp_all add: div_less_iff_less_mult)
  have mods: "digit mod 2 < 2" "right mod 2 < 2" "a mod 2 < 2"
    by simp_all
  have aa: "a < 10" and bb: "b < 10"
    using divs mods five q by (simp_all only: a_def b_def five q; linarith)
  have bdiv: "b div 2 < 5" using bb by (simp add: div_less_iff_less_mult)
  show ?thesis using five q aa bb mods bdiv by (simp only: five q; linarith)
qed

definition clang_relative_cell_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "clang_relative_cell_int multiplier left digit right =
    (let base = 10 div multiplier;
         left_intermediate = multiplier * (digit mod base) + left div base;
         right_intermediate = multiplier * (right mod base) + digit div base
     in multiplier * (left_intermediate mod base) + right_intermediate div base)"

lemma clang_relative_cell_int_cast:
  "clang_relative_cell_int (int multiplier) (int left) (int digit) (int right) =
    int (clang_relative_cell_nat multiplier left digit right)"
  by (simp add: clang_relative_cell_int_def clang_relative_cell_nat_def
      of_nat_div of_nat_mod)

lemma clang_relative_cell_int_result_range:
  assumes "multiplier = 2 \<or> multiplier = 5"
    "left < 10" "digit < 10" "right < 10"
  shows "0 \<le> clang_relative_cell_int (int multiplier) (int left) (int digit) (int right)"
    "clang_relative_cell_int (int multiplier) (int left) (int digit) (int right) < 2147483648"
proof -
  have bound: "clang_relative_cell_nat multiplier left digit right < 10"
    using clang_relative_cell_bounds[OF assms]
    by (simp add: clang_relative_cell_nat_def Let_def)
  show "0 \<le> clang_relative_cell_int (int multiplier) (int left) (int digit) (int right)"
    by (simp add: clang_relative_cell_int_cast)
  show "clang_relative_cell_int (int multiplier) (int left) (int digit) (int right) < 2147483648"
    using bound by (simp add: clang_relative_cell_int_cast)
qed

lemma clang_relative_cell_refines_H_interior:
  assumes "2 \<le> i"
  shows "reflected_relative_two (clang_relative_cell_nat multiplier)
      (\<lambda>j. source (nat j)) (int i) = reflected_H_digit multiplier source i"
  using reflected_relative_two_checked_cell[OF assms]
  by (simp add: clang_relative_cell_nat_def)

ML \<open>
  val checked = @{thms clang_relative_cell_bounds clang_relative_cell_int_cast
    clang_relative_cell_int_result_range clang_relative_cell_refines_H_interior};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
