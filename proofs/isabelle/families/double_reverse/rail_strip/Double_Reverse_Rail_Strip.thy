theory Double_Reverse_Rail_Strip
  imports Double_Reverse_Cut_Guards.Double_Reverse_Chunk_Driver
begin

text \<open>Equal lengths certify that removing padding removed no physical
digit. This avoids another replay of the physical predecessor.\<close>

lemma strip_full_length:
  assumes "length (reflected_strip w) = length w"
  shows "reflected_strip w = w"
proof -
  have drop: "dropWhile P xs = xs" if "length (dropWhile P xs) = length xs"
    for P :: "nat \<Rightarrow> bool" and xs
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons x ys)
    have bound: "length (dropWhile P ys) \<le> length ys" by (rule length_dropWhile_le)
    show ?thesis using that bound by (auto simp: Cons split: if_splits)
  qed
  let ?h = "reflected_trim_high w"
  have lo: "length (reflected_strip w) \<le> length ?h"
    unfolding reflected_strip_def reflected_trim_low_def by (rule length_dropWhile_le)
  have hi: "length ?h \<le> length w"
    unfolding reflected_trim_high_def using length_dropWhile_le[of "(=) 0" "rev w"] by simp
  have h: "length ?h = length w" using lo hi assms by arith
  have top: "?h = w"
    unfolding reflected_trim_high_def
    using drop[of "(=) 0" "rev w"] h by (simp add: reflected_trim_high_def)
  show ?thesis unfolding reflected_strip_def reflected_trim_low_def
    using drop[of "(=) 0" "?h"] assms h top
    by (simp add: reflected_strip_def reflected_trim_low_def)
qed

ML \<open>
  val checked = @{thms strip_full_length};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail facts";
\<close>
end
