theory Functional_Support_Contraction imports Main begin

text \<open>A checked deterministic source extension preserves exact support
  cardinality. The executable orientation and its bit-plane representation
  need independent refinement.\<close>

lemma functional_support_cardinality:
  fixes source :: "'a set" and extend :: "'a \<Rightarrow> 'b" and guard :: "'a \<Rightarrow> bool"
  assumes "finite source" "inj_on extend source"
  shows "card (extend ` {x \<in> source. guard x}) = card {x \<in> source. guard x}"
  by (rule card_image) (use assms(2) in \<open>auto simp: inj_on_def\<close>)

lemma functional_support_guard:
  fixes source :: "'a set" and extend :: "'a \<Rightarrow> 'b" and guard :: "'b \<Rightarrow> bool"
  shows "{y \<in> extend ` source. guard y} = extend ` {x \<in> source. guard (extend x)}"
  by auto

ML \<open>
  val checked = @{thms functional_support_cardinality functional_support_guard};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked) then ()
    else error "Functional support proof depends on an oracle";
\<close>
end
