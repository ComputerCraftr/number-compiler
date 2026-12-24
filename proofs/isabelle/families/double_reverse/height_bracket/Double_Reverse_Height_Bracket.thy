theory Double_Reverse_Height_Bracket
  imports Double_Reverse_Height_Inputs.Double_Reverse_Height_Inputs
begin

text \<open>A common finer bracket suffices for all four decimal floors.
Both strict inequalities use the same square and the successor identity.\<close>

lemma tighter_root:
  fixes n p q :: nat
  assumes "n*n=p" "10^2004=q" "p < 2*q" "2*q < p + 2*n + 1"
  shows "n^2 < 2*10^2004 \<and> 2*10^2004 < (n+1)^2"
proof -
  have "(n+1)^2 = p + 2*n + 1" unfolding power2_eq_square
    using assms(1) by (simp add: algebra_simps)
  then show ?thesis using assms by (simp only: power2_eq_square)
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val n = #2 (HOLogic.dest_number (#2 (HOLogic.dest_eq
      (HOLogic.dest_Trueprop (Thm.concl_of @{thm bracket_T_def})))))
    val sq = Height_Split_Product.prove ctxt (Height_Split_Product.empty ()) n n
    val _ = if null (Thm_Deps.all_oracles [sq]) andalso not (Thm_Deps.has_skip_proof [sq])
            then () else error "Untrusted source square"
  in snd (Local_Theory.note ((@{binding bracket_square}, []), [sq]) lthy) end\<close>

ML \<open>
  val checked = @{thms tighter_root bracket_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
