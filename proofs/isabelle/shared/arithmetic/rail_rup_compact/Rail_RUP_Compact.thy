theory Rail_RUP_Compact
  imports "Rail_RUP_Soundness.Rail_RUP_Soundness"
begin

text \<open>The selector consumes the complete initial database once, keeping
  only the strictly increasing one-based IDs. Invalid, repeated, descending,
  zero or out-of-range selections fail. Hints are remapped from the original
  proof; original additions are numbered after the complete initial database.\<close>

fun rup_select_from :: "nat \<Rightarrow> rup_db \<Rightarrow> nat list \<Rightarrow> rup_db option" where
  "rup_select_from n db [] = Some []"
| "rup_select_from n [] (i # ids) = None"
| "rup_select_from n (c # cs) (i # ids) =
    (if i < n then None
     else if i = n then map_option (Cons c) (rup_select_from (Suc n) cs ids)
     else rup_select_from (Suc n) cs (i # ids))"

fun rup_rank_from :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat option" where
  "rup_rank_from rank_value hint_id [] = None"
| "rup_rank_from rank_value hint_id (i # ids) =
    (if hint_id = i then Some rank_value
     else if hint_id < i then None else rup_rank_from (Suc rank_value) hint_id ids)"

definition rup_remap_hint :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "rup_remap_hint initial ids prior hint_id =
    (if hint_id = 0 then None
     else if hint_id \<le> initial then rup_rank_from 1 hint_id ids
     else if hint_id \<le> initial + prior then Some (length ids + (hint_id - initial))
     else None)"

fun rup_remap_hints :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list option" where
  "rup_remap_hints initial ids prior [] = Some []"
| "rup_remap_hints initial ids prior (h # hs) =
    (case rup_remap_hint initial ids prior h of None \<Rightarrow> None
     | Some h' \<Rightarrow> map_option (Cons h') (rup_remap_hints initial ids prior hs))"

fun rup_remap_lines :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> rup_line list \<Rightarrow> rup_line list option" where
  "rup_remap_lines initial ids prior [] = Some []"
| "rup_remap_lines initial ids prior ((c,hs) # rest) =
    (case rup_remap_hints initial ids prior hs of None \<Rightarrow> None
     | Some hs' \<Rightarrow> map_option (Cons (c,hs'))
         (rup_remap_lines initial ids (Suc prior) rest))"

definition rup_compact_check :: "rup_db \<Rightarrow> rup_line list \<Rightarrow> nat list \<Rightarrow> bool" where
  "rup_compact_check db lines ids =
    (case rup_select_from 1 db ids of None \<Rightarrow> False
     | Some compact_db \<Rightarrow>
       (case rup_remap_lines (length db) ids 0 lines of None \<Rightarrow> False
        | Some mapped \<Rightarrow> rup_refutation compact_db mapped))"

lemma rup_rank_from_member:
  assumes "rup_rank_from rank_value hint_id ids = Some position"
  shows "hint_id \<in> set ids"
  using assms by (induction ids arbitrary: rank_value) (auto split: if_splits)

lemma rup_remap_initial_present:
  assumes "hint_id \<le> initial" "rup_remap_hint initial ids prior hint_id = Some mapped"
  shows "hint_id \<in> set ids"
  using assms unfolding rup_remap_hint_def
  by (auto split: if_splits dest: rup_rank_from_member)

lemma rup_remap_forward_refused:
  assumes "initial + prior < hint_id"
  shows "rup_remap_hint initial ids prior hint_id = None"
  using assms unfolding rup_remap_hint_def by auto

lemma rup_select_from_subset:
  assumes "rup_select_from n db ids = Some compact_db"
  shows "set compact_db \<subseteq> set db"
  using assms
proof (induction db arbitrary: n ids compact_db)
  case Nil
  then show ?case by (cases ids) auto
next
  case (Cons c cs)
  note ih = Cons.IH and input = Cons.prems
  show ?case
  proof (cases ids)
    case Nil
    then show ?thesis using input by simp
  next
    case (Cons i rest)
    note ids = Cons
    show ?thesis
    proof (cases "i < n")
      case True
      then show ?thesis using input ids by simp
    next
      case False
      note not_less = False
      show ?thesis
      proof (cases "i = n")
        case True
        obtain tail where rec: "rup_select_from (Suc n) cs rest = Some tail"
          and out: "compact_db = c # tail"
          using input ids not_less True
          by (cases "rup_select_from (Suc n) cs rest") auto
        have "set tail \<subseteq> set cs" by (rule ih[OF rec])
        then show ?thesis using out by auto
      next
        case False
        have rec: "rup_select_from (Suc n) cs (i # rest) = Some compact_db"
          using input ids not_less False by simp
        have "set compact_db \<subseteq> set cs" by (rule ih[OF rec])
        then show ?thesis by auto
      qed
    qed
  qed
qed

lemma rup_model_subset:
  assumes "rup_model v db" "set compact_db \<subseteq> set db"
  shows "rup_model v compact_db"
  using assms unfolding rup_model_def by blast

theorem rup_compact_sound:
  assumes checked: "rup_compact_check db lines ids"
  shows "\<not> rup_model v db"
proof -
  obtain compact_db mapped where selected: "rup_select_from 1 db ids = Some compact_db"
    and remapped: "rup_remap_lines (length db) ids 0 lines = Some mapped"
    and checked_compact: "rup_refutation compact_db mapped"
    using checked unfolding rup_compact_check_def
    by (auto split: option.splits)
  have subset: "set compact_db \<subseteq> set db" by (rule rup_select_from_subset[OF selected])
  have "\<not> rup_model v compact_db" by (rule rup_refutation_sound[OF checked_compact])
  then show ?thesis using rup_model_subset[OF _ subset] by blast
qed

text \<open>The full input database and proof remain arguments. Successful
  checking implies unsatisfiability of the full database, but does not prove
  the database encodes a physical source. The mapping is deterministic and
  rejects missing or future IDs before the compact proof is checked.\<close>

definition rup_compact_example_db :: rup_db where
  "rup_compact_example_db = [[(9,True)]] @ rup_pair_example"

definition rup_compact_example_proof :: "rup_line list" where
  "rup_compact_example_proof = [([(1,False)],[4,5,3]), ([],[6,2])]"

lemma rup_compact_examples:
  "rup_compact_check rup_compact_example_db rup_compact_example_proof [2,3,4,5]"
  "\<not> rup_compact_check rup_compact_example_db rup_compact_example_proof [2,3,4]"
  "\<not> rup_compact_check rup_compact_example_db rup_compact_example_proof [2,4,3,5]"
  "\<not> rup_compact_check rup_compact_example_db [([(1,False)],[6]),([], [2])] [2,3,4,5]"
  "\<not> rup_compact_check rup_compact_example_db rup_compact_example_proof [0,2,3,4,5]"
  unfolding rup_compact_check_def rup_compact_example_db_def
    rup_compact_example_proof_def rup_pair_example_def rup_remap_hint_def
    rup_flip_def rup_remaining_def
  by code_simp+

ML \<open>
 val checked = @{thms rup_rank_from_member rup_remap_initial_present
   rup_remap_forward_refused rup_select_from_subset rup_model_subset
   rup_compact_sound rup_compact_examples};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
