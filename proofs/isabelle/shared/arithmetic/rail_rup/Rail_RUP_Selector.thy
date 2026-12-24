theory Rail_RUP_Selector
  imports Rail_RUP_Soundness
begin

text \<open>The same one-hot domain and negative pair clauses used by the
  finite miter. This theory assumes a relation between the supplied lists and
  the intended cover; it does not claim the Python producer is refined.\<close>

definition rup_domain :: "nat list \<Rightarrow> rup_db" where
  "rup_domain xs = map (\<lambda>x. (x, True)) xs #
    concat (map (\<lambda>x. map (\<lambda>y. [(x, False), (y, False)])
      (filter (\<lambda>y. x < y) xs)) xs)"

definition rup_forbidden_pairs :: "(nat \<times> nat) list \<Rightarrow> rup_db" where
  "rup_forbidden_pairs ps = map (\<lambda>(x,y). [(x,False),(y,False)]) ps"

lemma rup_domain_model:
  assumes member: "chosen \<in> set xs"
    and valuation: "\<And>x. x \<in> set xs \<Longrightarrow> v x \<longleftrightarrow> x = chosen"
  shows "rup_model v (rup_domain xs)"
  using assms unfolding rup_model_def rup_false_def rup_true_def rup_domain_def
  by auto

lemma rup_forbidden_pairs_model:
  assumes safe: "\<And>x y. (x,y) \<in> set ps \<Longrightarrow> \<not> (v x \<and> v y)"
  shows "rup_model v (rup_forbidden_pairs ps)"
proof (unfold rup_model_def, intro ballI)
  fix c
  assume "c \<in> set (rup_forbidden_pairs ps)"
  then obtain x y where xy: "(x,y) \<in> set ps" and clause: "c = [(x,False),(y,False)]"
    unfolding rup_forbidden_pairs_def by auto
  show "\<not> rup_false v c"
    using safe[OF xy] by (simp add: clause rup_false_def rup_true_def)
qed

lemma rup_two_selector_model:
  assumes a: "a \<in> set xs" and b: "b \<in> set ys"
    and xv: "\<And>x. x \<in> set xs \<Longrightarrow> v x \<longleftrightarrow> x = a"
    and yv: "\<And>y. y \<in> set ys \<Longrightarrow> v y \<longleftrightarrow> y = b"
    and typed: "\<And>x y. (x,y) \<in> set ps \<Longrightarrow> x \<in> set xs \<and> y \<in> set ys"
    and escape: "(a,b) \<notin> set ps"
    and fixed: "rup_model v fixed"
  shows "rup_model v (fixed @ rup_domain xs @ rup_domain ys @ rup_forbidden_pairs ps)"
proof -
  have safe: "\<And>x y. (x,y) \<in> set ps \<Longrightarrow> \<not> (v x \<and> v y)"
    using typed xv yv escape by blast
  show ?thesis
    using fixed rup_domain_model[OF a xv] rup_domain_model[OF b yv]
      rup_forbidden_pairs_model[OF safe]
    unfolding rup_model_def by auto
qed

theorem rup_refutation_excludes_selector:
  assumes checked: "rup_refutation (fixed @ rup_domain xs @ rup_domain ys @
      rup_forbidden_pairs ps) lines"
    and a: "a \<in> set xs" and b: "b \<in> set ys"
    and xv: "\<And>x. x \<in> set xs \<Longrightarrow> v x \<longleftrightarrow> x = a"
    and yv: "\<And>y. y \<in> set ys \<Longrightarrow> v y \<longleftrightarrow> y = b"
    and typed: "\<And>x y. (x,y) \<in> set ps \<Longrightarrow> x \<in> set xs \<and> y \<in> set ys"
    and fixed: "rup_model v fixed"
  shows "(a,b) \<in> set ps"
  using rup_refutation_sound[OF checked, of v]
    rup_two_selector_model[OF a b xv yv typed _ fixed] by blast

text \<open>This two-domain result does not yet identify imported bytes with
  generated HOL clauses, nor cover the complete nested selector miter or
  prove its connection to physical source, phase, or prefix feedback.\<close>

ML \<open>
 val checked = @{thms rup_domain_model rup_forbidden_pairs_model
   rup_two_selector_model rup_refutation_excludes_selector};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
