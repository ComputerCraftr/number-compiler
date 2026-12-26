theory Clang_Relative_Carry
  imports Clang_Imported_Relative_Cell
begin

external_file \<open>../../../../../src/number_compiler/kernels/native_reverse/relative_return.hpp\<close>
external_file \<open>../../../../../src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val root = Resources.master_directory thy +
      Path.explode "../../../../../src/number_compiler/kernels/native_reverse"
    fun check name limit expected =
      let
        val bytes = File_Stream.open_input (Bytes.read_stream (limit + 1)) (root + Path.basic name)
        val _ = if Bytes.size bytes <= limit then () else error "Clang source exceeds byte budget"
        val digest = Message_Digest.rep (SHA256.digest (Bytes.content bytes))
      in if digest = expected then () else error ("Clang source digest mismatch: " ^ name) end
    val _ = check "relative_return.hpp" 5000
      "0aa5420b4093f64b1ae419f86b2d12a5c5e5b6af4a8a6bdfd59498dc8b0ac61f"
    val _ = check "reflected_multiply_engine.cpp" 50000
      "252a0c505dbe69abc3aa3a12485a45ffd1fdb7d1d497aec8be34a472e096ea7c"
  in lthy end\<close>

text \<open>The imported integer definition is produced by the checked Clang
frontend. The source and compilation join is checked outside Isabelle; the
kernel checks the arithmetic refinement under the stated premises.\<close>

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
    and "a \<equiv> multiplier * (digit mod (10 div multiplier)) + left div (10 div multiplier)"
    and "b \<equiv> multiplier * (right mod (10 div multiplier)) + digit div (10 div multiplier)"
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
  have ab: "a = 2 * (digit mod 5) + left div 5"
    "b = 2 * (right mod 5) + digit div 5"
    using True by (simp_all add: a_def b_def)
  have aa: "a < 10" and bb: "b < 10"
    using divs mods ab by linarith+
  have bdiv: "b div 5 < 2" using bb by (simp add: div_less_iff_less_mult)
  have positive: "0 < base" using q by simp
  have first: "multiplier * (digit mod base) < 10"
    using mods(1) unfolding True q by linarith
  have second: "multiplier * (right mod base) < 10"
    using mods(2) unfolding True q by linarith
  have third: "multiplier * (a mod base) < 10"
    using mods(3) unfolding True q by linarith
  have fourth: "multiplier * (a mod base) + b div base < 10"
    using mods(3) bdiv unfolding True q by linarith
  show ?thesis
    by (rule conjI[OF positive conjI[OF aa conjI[OF bb
      conjI[OF first conjI[OF second conjI[OF third fourth]]]]]])
next
  case False
  then have five: "multiplier = 5" using multiplier by blast
  have q: "base = 2" using five by (simp add: base_def)
  have divs: "left div 2 < 5" "digit div 2 < 5"
    using digits by (simp_all add: div_less_iff_less_mult)
  have mods: "digit mod 2 < 2" "right mod 2 < 2" "a mod 2 < 2"
    by simp_all
  have ab: "a = 5 * (digit mod 2) + left div 2"
    "b = 5 * (right mod 2) + digit div 2"
    using five by (simp_all add: a_def b_def)
  have aa: "a < 10" and bb: "b < 10"
    using divs mods ab by linarith+
  have bdiv: "b div 2 < 5" using bb by (simp add: div_less_iff_less_mult)
  have positive: "0 < base" using q by simp
  have first: "multiplier * (digit mod base) < 10"
    using mods(1) unfolding five q by linarith
  have second: "multiplier * (right mod base) < 10"
    using mods(2) unfolding five q by linarith
  have third: "multiplier * (a mod base) < 10"
    using mods(3) unfolding five q by linarith
  have fourth: "multiplier * (a mod base) + b div base < 10"
    using mods(3) bdiv unfolding five q by linarith
  show ?thesis
    by (rule conjI[OF positive conjI[OF aa conjI[OF bb
      conjI[OF first conjI[OF second conjI[OF third fourth]]]]]])
qed

definition clang_relative_cell_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "clang_relative_cell_int multiplier left digit right =
    clang_imported_relative_cell multiplier (10 div multiplier) left digit right"

lemma clang_cxx_div_nat:
  "clang_cxx_div (int a) (int b) = int (a div b)"
  by (simp add: clang_cxx_div_def of_nat_div)

lemma clang_cxx_rem_nat:
  "clang_cxx_rem (int a) (int b) = int (a mod b)"
proof -
  have "(int a div int b) * int b + int a mod int b = int a"
    by (rule div_mult_mod_eq)
  then show ?thesis
    by (simp add: clang_cxx_rem_def clang_cxx_div_nat of_nat_div of_nat_mod; linarith)
qed

lemma clang_relative_cell_int_cast:
  "clang_relative_cell_int (int multiplier) (int left) (int digit) (int right) =
    int (clang_relative_cell_nat multiplier left digit right)"
proof -
  have radix: "(10::int) div int multiplier = int (10 div multiplier)"
    by (simp add: of_nat_div)
  show ?thesis
    by (simp only: clang_relative_cell_int_def clang_imported_relative_cell_def
        clang_relative_cell_nat_def Let_def radix clang_cxx_div_nat clang_cxx_rem_nat
        of_nat_mult[symmetric] of_nat_add[symmetric])
qed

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
proof -
  have gate: "clang_relative_cell_nat multiplier =
      (\<lambda>left middle right.
        let q = 10 div multiplier;
            x = multiplier * (middle mod q) + left div q;
            y = multiplier * (right mod q) + middle div q
        in multiplier * (x mod q) + y div q)"
    by (rule ext)+ (simp add: clang_relative_cell_nat_def Let_def)
  have actual: "reflected_relative_two
      (\<lambda>left middle right.
        let q = 10 div multiplier;
            x = multiplier * (middle mod q) + left div q;
            y = multiplier * (right mod q) + middle div q
        in multiplier * (x mod q) + y div q)
      (\<lambda>j. source (nat j)) (int i) = reflected_H_digit multiplier source i"
    by (rule reflected_relative_two_checked_cell[OF assms])
  show ?thesis using actual by (simp only: gate)
qed

lemma clang_dense_wave_remainder_two_interior:
  fixes multiplier position ticks :: nat
  assumes phase: "ticks mod 4 = 2"
    and index: "2 \<le> position" "position < length raw"
    and multiplier: "multiplier = 2 \<or> multiplier = 5"
    and digits: "raw ! (position - 2) < 10" "raw ! (position - 1) < 10"
      "raw ! position < 10"
  shows "clang_relative_cell_int (int multiplier) (int (raw ! (position - 2)))
      (int (raw ! (position - 1))) (int (raw ! position)) =
    int (reflected_H_digit multiplier ((!) raw) position)"
    "0 \<le> clang_relative_cell_int (int multiplier) (int (raw ! (position - 2)))
      (int (raw ! (position - 1))) (int (raw ! position))"
    "clang_relative_cell_int (int multiplier) (int (raw ! (position - 2)))
      (int (raw ! (position - 1))) (int (raw ! position)) < 2147483648"
proof -
  show "clang_relative_cell_int (int multiplier) (int (raw ! (position - 2)))
      (int (raw ! (position - 1))) (int (raw ! position)) =
    int (reflected_H_digit multiplier ((!) raw) position)"
    using reflected_H_two_tick_interior[OF index(1), of multiplier "(!) raw"]
    by (simp add: clang_relative_cell_int_cast clang_relative_cell_nat_def Let_def)
  show "0 \<le> clang_relative_cell_int (int multiplier) (int (raw ! (position - 2)))
      (int (raw ! (position - 1))) (int (raw ! position))"
    by (rule clang_relative_cell_int_result_range(1)[OF multiplier digits])
  show "clang_relative_cell_int (int multiplier) (int (raw ! (position - 2)))
      (int (raw ! (position - 1))) (int (raw ! position)) < 2147483648"
    by (rule clang_relative_cell_int_result_range(2)[OF multiplier digits])
qed

ML \<open>
  val checked = @{thms clang_relative_cell_bounds clang_relative_cell_int_cast
    clang_relative_cell_int_result_range clang_relative_cell_refines_H_interior
    clang_dense_wave_remainder_two_interior};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
