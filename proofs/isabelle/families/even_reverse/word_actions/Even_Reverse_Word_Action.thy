theory Even_Reverse_Word_Action
  imports Main
begin

text \<open>A repeated block whose incoming carry is fixed has the same
outgoing carry and emits the same block on each traversal. The concrete
radix and phase seam obligations remain separate.\<close>

fun emit_step :: "('s \<Rightarrow> 'a \<Rightarrow> 's \<times> 'b) \<Rightarrow> 's \<Rightarrow> 'a list \<Rightarrow> 's \<times> 'b list" where
  "emit_step f s [] = (s, [])"
| "emit_step f s (a # xs) = (let (t, b) = f s a; (u, bs) = emit_step f t xs in (u, b # bs))"

lemma emit_step_append:
  "emit_step f s (xs @ ys) =
    (let (t, outs) = emit_step f s xs; (u, bs) = emit_step f t ys in (u, outs @ bs))"
  by (induction xs arbitrary: s) (auto simp: Let_def split: prod.splits)

fun repeat_word :: "'a list \<Rightarrow> nat \<Rightarrow> 'a list" where
  "repeat_word xs 0 = []"
| "repeat_word xs (Suc n) = xs @ repeat_word xs n"

lemma emit_step_fixed_block:
  assumes "emit_step f s xs = (s, ys)"
  shows "emit_step f s (repeat_word xs n) = (s, repeat_word ys n)"
  using assms
  by (induction n) (auto simp: emit_step_append Let_def)


ML \<open>
  val checked = @{thms emit_step_append emit_step_fixed_block};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Even reversal theorem depends on an oracle or skipped proof";
\<close>

end
