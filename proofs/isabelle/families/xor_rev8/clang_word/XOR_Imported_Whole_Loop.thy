theory XOR_Imported_Whole_Loop
  imports Main
begin

text \<open>The radix and capacity below are emitted from the checked typed
constructor and set_whole AST. This bounded projection does not establish C++
operational semantics or compiler correctness. The list models ordered stores;
None represents an attempted out-of-bounds store.\<close>

definition clang_xor_whole_radix :: nat where
  "clang_xor_whole_radix = 8"

definition clang_xor_whole_capacity :: nat where
  "clang_xor_whole_capacity = 5"

fun clang_xor_whole_run :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat list) option" where
  "clang_xor_whole_run 0 whole digits = Some (whole,digits)"
| "clang_xor_whole_run (Suc n) whole digits =
    (if \<not> (whole \<noteq> 0) then Some (0,digits)
     else if length digits < clang_xor_whole_capacity then
       clang_xor_whole_run n (whole div 8)
         (digits @ [whole mod 8])
     else None)"

lemma clang_xor_whole_run_residual:
  assumes "clang_xor_whole_run n whole digits = Some (remaining,result)"
  shows "remaining = whole div clang_xor_whole_radix ^ n"
  using assms
  by (induction n arbitrary: whole digits)
    (auto simp: clang_xor_whole_radix_def power_Suc div_mult2_eq mult.commute
      split: if_splits)

lemma clang_xor_whole_run_width:
  assumes "clang_xor_whole_run n whole digits = Some (remaining,result)"
  shows "length result \<le> length digits + n"
  using assms
proof (induction n arbitrary: whole digits)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "whole = 0")
    case True
    with Suc.prems show ?thesis by simp
  next
    case False
    have step: "clang_xor_whole_run n (whole div clang_xor_whole_radix)
        (digits @ [whole mod clang_xor_whole_radix]) = Some (remaining,result)"
      using False Suc.prems by (auto simp: clang_xor_whole_radix_def split: if_splits)
    from Suc.IH[OF step] show ?thesis by simp
  qed
qed

lemma clang_xor_whole_run_exists:
  assumes "length digits + n \<le> clang_xor_whole_capacity"
  shows "\<exists>remaining result. clang_xor_whole_run n whole digits = Some (remaining,result)"
  using assms
proof (induction n arbitrary: whole digits)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "whole = 0")
    case True
    then show ?thesis by simp
  next
    case False
    have room: "length digits < clang_xor_whole_capacity" using Suc.prems by arith
    have budget: "length (digits @ [whole mod clang_xor_whole_radix]) + n
        \<le> clang_xor_whole_capacity" using Suc.prems by simp
    obtain remaining result where run:
      "clang_xor_whole_run n (whole div clang_xor_whole_radix)
        (digits @ [whole mod clang_xor_whole_radix]) = Some (remaining,result)"
      using Suc.IH[OF budget] by blast
    show ?thesis using False room run by (simp add: clang_xor_whole_radix_def)
  qed
qed

lemma clang_xor_whole_five_residual:
  assumes "whole < clang_xor_whole_radix ^ clang_xor_whole_capacity"
    and "clang_xor_whole_run clang_xor_whole_capacity whole [] = Some (remaining,result)"
  shows "remaining = 0" "length result \<le> clang_xor_whole_capacity"
  using clang_xor_whole_run_residual[OF assms(2)]
    clang_xor_whole_run_width[OF assms(2)] assms(1)
  by (auto simp: div_less)

theorem clang_xor_whole_bounded_projection:
  assumes bound: "whole < clang_xor_whole_radix ^ clang_xor_whole_capacity"
  obtains result where
    "clang_xor_whole_run clang_xor_whole_capacity whole [] = Some (0,result)"
    "length result \<le> clang_xor_whole_capacity"
proof -
  have exists: "\<exists>remaining result.
      clang_xor_whole_run clang_xor_whole_capacity whole [] = Some (remaining,result)"
    by (rule clang_xor_whole_run_exists) simp
  obtain remaining result where run:
    "clang_xor_whole_run clang_xor_whole_capacity whole [] = Some (remaining,result)"
    using exists by blast
  have zero: "remaining = 0"
    by (rule clang_xor_whole_five_residual(1)[OF bound run])
  have width: "length result \<le> clang_xor_whole_capacity"
    by (rule clang_xor_whole_five_residual(2)[OF bound run])
  show thesis by (rule that[of result]) (use run zero width in simp_all)
qed

ML \<open>
  val checked = @{thms clang_xor_whole_run_residual clang_xor_whole_run_width
    clang_xor_whole_run_exists
    clang_xor_whole_five_residual clang_xor_whole_bounded_projection};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted XOR whole-loop projection";
\<close>
end
