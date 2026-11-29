theory Comma_Future_Word_Elimination
  imports Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Elimination
begin

text \<open>Bounded words represent only the remaining vertices in an
elimination proof. They are proof-certificate state, not a rank or a semantic
source key.\<close>

lemma comma_future_unset_set_bit_nat:
  fixes n k :: nat
  assumes present: "bit n k"
  shows "unset_bit k n = n - 2 ^ k"
proof -
  have odd: "odd (n div 2 ^ k)"
    using present by (simp add: bit_iff_odd_drop_bit drop_bit_eq_div)
  have positive: "0 < n div 2 ^ k"
    by (rule odd_pos[OF odd])
  have bound: "2 ^ k \<le> n"
    using positive by (simp add: div_greater_zero_iff)
  have cast: "int (unset_bit k n) = int n - int (2 ^ k)"
    using present by (simp add: of_nat_unset_bit_eq Bit_Operations.unset_bit_eq bit_of_nat_iff_bit)
  have "int (unset_bit k n) = int (n - 2 ^ k)"
    using cast bound by (simp add: of_nat_diff)
  then show ?thesis by simp
qed

definition comma_future_word_member :: "nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_future_word_member words q \<longleftrightarrow>
    q div 64 < length words \<and> bit (words ! (q div 64)) (q mod 64)"

definition comma_future_word_vertices :: "nat list \<Rightarrow> nat set" where
  "comma_future_word_vertices words = {q. comma_future_word_member words q}"

definition comma_future_word_remove :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "comma_future_word_remove words q =
    (if q div 64 < length words then
       words[q div 64 := unset_bit (q mod 64) (words ! (q div 64))]
     else words)"

lemma comma_future_word_remove_vertices:
  "comma_future_word_vertices (comma_future_word_remove words q) =
    comma_future_word_vertices words - {q}"
proof -
  have same: "a = b" if "a div 64 = b div 64" "a mod 64 = b mod 64" for a b :: nat
    using that div_mult_mod_eq[of a 64] div_mult_mod_eq[of b 64] by metis
  show ?thesis
    by (auto simp: comma_future_word_vertices_def comma_future_word_member_def
      comma_future_word_remove_def nth_list_update bit_unset_bit_iff dest: same)
qed

lemma comma_future_word_list_update_one:
  "(x # xs)[1 := y] = x # xs[0 := y]"
  by (simp only: One_nat_def list_update_code)

lemma comma_future_word_list_update_numeral:
  "(x # xs)[numeral k := y] = x # xs[pred_numeral k := y]"
  by (subst numeral_eq_Suc) (simp only: list_update_code)

fun comma_future_word_check_prefix ::
    "(nat \<Rightarrow> nat list) \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option" where
  "comma_future_word_check_prefix children words [] = Some words"
| "comma_future_word_check_prefix children words (q # rest) =
    (if comma_future_word_member words q \<and>
        list_all (\<lambda>r. \<not> comma_future_word_member words r) (children q)
     then comma_future_word_check_prefix children (comma_future_word_remove words q) rest
     else None)"

lemma comma_future_word_check_prefix_step:
  assumes "comma_future_word_member words q"
    and "list_all (\<lambda>r. \<not> comma_future_word_member words r) (children q)"
    and "comma_future_word_remove words q = following"
  shows "comma_future_word_check_prefix children words (q # rest) =
    comma_future_word_check_prefix children following rest"
  using assms by simp

fun comma_future_elimination_prefix ::
    "('a \<times> 'a) set \<Rightarrow> 'a set \<Rightarrow> 'a list \<Rightarrow> 'a set \<Rightarrow> bool" where
  "comma_future_elimination_prefix edges before [] after = (before = after)"
| "comma_future_elimination_prefix edges before (q # rest) after =
    (q \<in> before \<and> (\<forall>r\<in>before. (r,q) \<notin> edges) \<and>
      comma_future_elimination_prefix edges (before - {q}) rest after)"

lemma comma_future_word_prefix_sound:
  assumes "comma_future_word_check_prefix children before order = Some after"
  shows "comma_future_elimination_prefix (comma_future_list_edges children vertices)
    (comma_future_word_vertices before) order (comma_future_word_vertices after)"
  using assms
proof (induction order arbitrary: before)
  case Nil
  then show ?case by simp
next
  case (Cons q order)
  have member: "comma_future_word_member before q"
    and children_clear: "list_all (\<lambda>r. \<not> comma_future_word_member before r) (children q)"
    and following: "comma_future_word_check_prefix children (comma_future_word_remove before q) order = Some after"
    using Cons.prems by (auto split: if_splits)
  have tail: "comma_future_elimination_prefix (comma_future_list_edges children vertices)
      (comma_future_word_vertices before - {q}) order (comma_future_word_vertices after)"
    using Cons.IH[OF following] by (simp only: comma_future_word_remove_vertices)
  show ?case using member children_clear tail
    by (auto simp: comma_future_list_edges_def comma_future_word_vertices_def list_all_iff)
qed

lemma comma_future_elimination_prefix_append:
  "comma_future_elimination_prefix edges before (first @ rest) after \<longleftrightarrow>
    (\<exists>middle. comma_future_elimination_prefix edges before first middle \<and>
      comma_future_elimination_prefix edges middle rest after)"
  by (induction first arbitrary: before) auto

lemma comma_future_elimination_prefix_empty:
  "comma_future_elimination_prefix edges before order {} \<longleftrightarrow>
    comma_future_eliminates edges before order"
  by (induction order arbitrary: before) auto

lemma comma_future_elimination_prefix_compose:
  assumes "comma_future_elimination_prefix edges before first middle"
    and "comma_future_elimination_prefix edges middle rest after"
  shows "comma_future_elimination_prefix edges before (first @ rest) after"
  using assms by (auto simp: comma_future_elimination_prefix_append)

lemma comma_future_word_vertices_all_zero:
  assumes "list_all (\<lambda>w. w=0) words"
  shows "comma_future_word_vertices words = {}"
  using assms
  by (auto simp: comma_future_word_vertices_def comma_future_word_member_def list_all_iff
      dest!: nth_mem)

lemma comma_future_elimination_prefix_acyclic:
  assumes "comma_future_elimination_prefix (comma_future_list_edges children vertices) vertices order {}"
  shows "acyclic (comma_future_list_edges children vertices)"
proof (rule comma_future_elimination_acyclic)
  show "comma_future_eliminates (comma_future_list_edges children vertices) vertices order"
    using assms by (simp only: comma_future_elimination_prefix_empty)
  show "comma_future_list_edges children vertices \<subseteq> vertices \<times> vertices"
    by (auto simp: comma_future_list_edges_def)
qed

ML \<open>
  val checked = @{thms comma_future_unset_set_bit_nat comma_future_word_remove_vertices
    comma_future_word_list_update_one comma_future_word_list_update_numeral
    comma_future_word_check_prefix_step comma_future_word_prefix_sound
    comma_future_elimination_prefix_append comma_future_elimination_prefix_empty
    comma_future_elimination_prefix_compose comma_future_word_vertices_all_zero
    comma_future_elimination_prefix_acyclic};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Word elimination used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Word elimination contains skipped proofs" else ();
\<close>

end
