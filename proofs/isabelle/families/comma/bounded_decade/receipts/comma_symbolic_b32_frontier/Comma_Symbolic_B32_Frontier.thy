theory Comma_Symbolic_B32_Frontier
  imports Comma_Symbolic_B32_Support_Union.Comma_Symbolic_B32_Support_Union
begin

unbundle bit_operations_syntax

datatype comma_source_fragment =
    Comma_Source_Goto comma_semantic_port_program nat nat
  | Comma_Source_Decided "(nat \<times> comma_guarded_decade) list"

fun comma_source_fragment_rows where
  "comma_source_fragment_rows (Comma_Source_Goto program shift support) =
    comma_guarded_bad_round_rows program shift support"
| "comma_source_fragment_rows (Comma_Source_Decided rows) = rows"

fun comma_source_insert where
  "comma_source_insert (Comma_Source_Decided rows) items = Comma_Source_Decided rows # items"
| "comma_source_insert (Comma_Source_Goto program shift support) [] =
    [Comma_Source_Goto program shift support]"
| "comma_source_insert (Comma_Source_Goto program shift support)
      (Comma_Source_Goto other other_shift other_support # rest) =
    (if program = other \<and> shift = other_shift
     then Comma_Source_Goto program shift (support OR other_support) # rest
     else Comma_Source_Goto other other_shift other_support #
       comma_source_insert (Comma_Source_Goto program shift support) rest)"
| "comma_source_insert (Comma_Source_Goto program shift support)
      (Comma_Source_Decided rows # rest) =
    Comma_Source_Decided rows # comma_source_insert (Comma_Source_Goto program shift support) rest"

definition comma_source_select where
  "comma_source_select phase out rows \<longleftrightarrow> (\<exists>g. (g,out) \<in> set rows \<and> bit g phase)"

lemma comma_source_select_append[simp]:
  "comma_source_select phase out (left @ right) =
    (comma_source_select phase out left \<or> comma_source_select phase out right)"
  by (auto simp: comma_source_select_def)

fun comma_source_fragment_select where
  "comma_source_fragment_select phase out (Comma_Source_Goto program shift support) =
    (bit support phase \<and> out = comma_guard_round_result
      (comma_semantic_phase_program_round phase program shift) \<and> comma_guarded_bad out)"
| "comma_source_fragment_select phase out (Comma_Source_Decided rows) = comma_source_select phase out rows"

lemma comma_source_fragment_select_exact:
  assumes "phase < 924"
  shows "comma_source_select phase out (comma_source_fragment_rows item) =
    comma_source_fragment_select phase out item"
  using assms by (cases item) (auto simp: comma_source_select_def comma_guarded_bad_round_rows_point)

lemma comma_source_insert_select:
  "(comma_source_fragment_select phase out item \<or>
    list_ex (comma_source_fragment_select phase out) items) =
   list_ex (comma_source_fragment_select phase out) (comma_source_insert item items)"
proof (induction items arbitrary: item)
  case Nil then show ?case by (cases item) simp_all
next
  case (Cons a items)
  show ?case by (cases item; cases a)
    (simp_all add: Cons.IH[symmetric] bit_or_iff conj_disj_distribR conj_disj_distribL
      disj_assoc disj_commute disj_left_commute split: if_splits)
qed

lemma comma_source_insert_phase_equiv:
  "comma_guarded_phase_equiv
    (comma_source_fragment_rows item @ concat (map comma_source_fragment_rows items))
    (concat (map comma_source_fragment_rows (comma_source_insert item items)))"
  unfolding comma_guarded_phase_equiv_def
proof (intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have select_nil [simp]: "\<not> comma_source_select phase out []"
    by (simp add: comma_source_select_def)
  have select_list: "comma_source_select phase out (concat (map comma_source_fragment_rows xs)) =
      list_ex (comma_source_fragment_select phase out) xs" for xs
    by (induction xs) (simp_all add: comma_source_fragment_select_exact[OF phase])
  show "(\<exists>g. (g,out) \<in> set (comma_source_fragment_rows item @ concat (map comma_source_fragment_rows items)) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (concat (map comma_source_fragment_rows (comma_source_insert item items))) \<and> bit g phase)"
    using comma_source_insert_select[of phase out item items]
    by (simp only: comma_source_select_def[symmetric] comma_source_select_append select_list
      comma_source_fragment_select_exact[OF phase])
qed

lemma comma_source_phase_refl:
  "comma_guarded_phase_equiv rows rows"
  by (simp add: comma_guarded_phase_equiv_def)

lemma comma_source_phase_sym:
  assumes "comma_guarded_phase_equiv left right"
  shows "comma_guarded_phase_equiv right left"
  using assms by (auto simp: comma_guarded_phase_equiv_def)

lemma comma_source_phase_from_eq:
  assumes "left = right"
  shows "comma_guarded_phase_equiv left right"
  using assms by (simp add: comma_guarded_phase_equiv_def)

lemma comma_source_phase_append2:
  assumes "comma_guarded_phase_equiv left left'" "comma_guarded_phase_equiv right right'"
  shows "comma_guarded_phase_equiv (left @ right) (left' @ right')"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have l: "comma_source_select phase out left = comma_source_select phase out left'"
    using assms(1) phase by (auto simp: comma_guarded_phase_equiv_def comma_source_select_def)
  have r: "comma_source_select phase out right = comma_source_select phase out right'"
    using assms(2) phase by (auto simp: comma_guarded_phase_equiv_def comma_source_select_def)
  show "(\<exists>g. (g,out) \<in> set (left @ right) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (left' @ right') \<and> bit g phase)"
    using l r by (simp only: comma_source_select_def[symmetric] comma_source_select_append)
qed

lemma comma_source_phase_append:
  assumes "comma_guarded_phase_equiv left right"
  shows "comma_guarded_phase_equiv (prefix @ left) (prefix @ right)"
  by (rule comma_source_phase_append2[OF comma_source_phase_refl assms])

lemma comma_source_phase_trans:
  assumes "comma_guarded_phase_equiv a b" "comma_guarded_phase_equiv b c"
  shows "comma_guarded_phase_equiv a c"
  using assms by (auto simp: comma_guarded_phase_equiv_def)

fun comma_source_group where
  "comma_source_group [] = []"
| "comma_source_group (item # items) = comma_source_insert item (comma_source_group items)"

lemma comma_source_group_phase_equiv:
  "comma_guarded_phase_equiv (concat (map comma_source_fragment_rows items))
    (concat (map comma_source_fragment_rows (comma_source_group items)))"
proof (induction items)
  case Nil then show ?case by (simp add: comma_guarded_phase_equiv_def)
next
  case (Cons item items)
  have tail: "comma_guarded_phase_equiv
      (comma_source_fragment_rows item @ concat (map comma_source_fragment_rows items))
      (comma_source_fragment_rows item @ concat (map comma_source_fragment_rows (comma_source_group items)))"
    using comma_source_phase_append[OF Cons.IH, of "comma_source_fragment_rows item"] .
  have insert: "comma_guarded_phase_equiv
      (comma_source_fragment_rows item @ concat (map comma_source_fragment_rows (comma_source_group items)))
      (concat (map comma_source_fragment_rows (comma_source_insert item (comma_source_group items))))"
    by (rule comma_source_insert_phase_equiv)
  show ?case using comma_source_phase_trans[OF tail insert] by simp
qed

ML \<open>
  val checked = @{thms comma_source_fragment_select_exact comma_source_insert_select
    comma_source_insert_phase_equiv comma_source_phase_refl comma_source_phase_sym comma_source_phase_from_eq
    comma_source_phase_append2 comma_source_phase_append comma_source_phase_trans
    comma_source_group_phase_equiv};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source frontier insertion"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "frontier uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "frontier skips proof" else ();
\<close>
end
