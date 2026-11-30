theory Comma_Source_Bad_Guard
  imports Comma_Source_Dyadic_Levels
begin

text \<open>For a Boolean all-Stop judgment only, completed Stop rows can be
removed. Live and Invalid must both remain: Invalid is not a terminal and
continues to fail closed. This quotient does not provide terminal labels or
physical weights.\<close>

fun comma_guarded_bad :: "comma_guarded_decade \<Rightarrow> bool" where
  "comma_guarded_bad (Comma_Guarded_Live child) = True"
| "comma_guarded_bad (Comma_Guarded_Stop elapsed terminal) = False"
| "comma_guarded_bad Comma_Guarded_Invalid = True"

definition comma_guarded_bad_rows ::
    "(nat \<times> comma_guarded_decade) list \<Rightarrow> (nat \<times> comma_guarded_decade) list" where
  "comma_guarded_bad_rows rows = filter (\<lambda>(_,result). comma_guarded_bad result) rows"

lemma comma_guarded_bad_lift [simp]:
  "comma_guarded_bad (comma_guard_lift_stop n result) = comma_guarded_bad result"
  by (cases result) simp_all

lemma comma_guarded_bad_receiver:
  "comma_guarded_bad_rows (comma_guarded_receiver n incoming right) =
    comma_guarded_receiver n incoming (comma_guarded_bad_rows right)"
proof (induction right)
  case Nil then show ?case by (simp add: comma_guarded_bad_rows_def comma_guarded_receiver_def)
next
  case (Cons cell rows)
  obtain guard result where cell: "cell=(guard,result)" by (cases cell) auto
  show ?case using Cons.IH unfolding cell
    by (cases result) (auto simp: comma_guarded_bad_rows_def comma_guarded_receiver_def
      split: if_splits)
qed

lemma comma_guarded_bad_join:
  "comma_guarded_bad_rows (comma_guarded_decade_join n left right) =
    comma_guarded_decade_join n (comma_guarded_bad_rows left)
      (\<lambda>child. comma_guarded_bad_rows (right child))"
proof (induction left)
  case Nil then show ?case by (simp add: comma_guarded_bad_rows_def comma_guarded_decade_join_def)
next
  case (Cons cell rows)
  obtain guard result where cell: "cell=(guard,result)" by (cases cell) auto
  show ?case using Cons.IH unfolding cell
    by (cases result)
      (auto simp: comma_guarded_bad_rows_def comma_guarded_decade_join_def
        comma_guarded_bad_receiver[simplified comma_guarded_bad_rows_def])
qed

fun comma_guarded_bad_levels :: "nat \<Rightarrow> (nat \<times> comma_guarded_decade) list list" where
  "comma_guarded_bad_levels 0 = map (comma_guarded_bad_rows \<circ> comma_guarded_decade_atom) [0..<46]"
| "comma_guarded_bad_levels (Suc k) =
    (let level = comma_guarded_bad_levels k;
         receiving = (\<lambda>child. if child<length level then level!child else comma_guarded_invalid_rows)
     in map (\<lambda>left. comma_guarded_decade_join (2^k) left receiving) level)"

lemma comma_guarded_bad_levels_correspond:
  "comma_guarded_bad_levels k = map comma_guarded_bad_rows (comma_guarded_source_levels k)"
proof (induction k)
  case 0
  then show ?case by (simp add: map_map o_def)
next
  case (Suc k)
  let ?source = "comma_guarded_source_levels k"
  let ?bad = "map comma_guarded_bad_rows ?source"
  let ?source_receive = "\<lambda>child. if child<length ?source then ?source!child else comma_guarded_invalid_rows"
  let ?bad_receive = "\<lambda>child. if child<length ?bad then ?bad!child else comma_guarded_invalid_rows"
  have invalid: "comma_guarded_bad_rows comma_guarded_invalid_rows = comma_guarded_invalid_rows"
    by (simp add: comma_guarded_bad_rows_def comma_guarded_invalid_rows_def)
  have receive: "?bad_receive = (\<lambda>child. comma_guarded_bad_rows (?source_receive child))"
  proof (rule ext)
    fix child
    show "?bad_receive child = comma_guarded_bad_rows (?source_receive child)"
      by (cases "child<length ?source") (simp_all add: invalid nth_map)
  qed
  have mapped: "map (\<lambda>left. comma_guarded_decade_join (2^k) left ?bad_receive) ?bad =
    map comma_guarded_bad_rows
      (map (\<lambda>left. comma_guarded_decade_join (2^k) left ?source_receive) ?source)"
    unfolding map_map o_def
  proof (rule map_cong[OF refl])
    fix left
    assume "left \<in> set ?source"
    show "comma_guarded_decade_join (2^k) (comma_guarded_bad_rows left) ?bad_receive =
      comma_guarded_bad_rows (comma_guarded_decade_join (2^k) left ?source_receive)"
      unfolding receive by (rule comma_guarded_bad_join[symmetric])
  qed
  show ?case using Suc.IH mapped by (simp only: comma_guarded_bad_levels.simps
    comma_guarded_source_levels.simps Let_def)
qed

ML \<open>
  val checked = @{thms comma_guarded_bad_lift comma_guarded_bad_receiver comma_guarded_bad_join
    comma_guarded_bad_levels_correspond};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source bad-guard quotient" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths @ ["Comma_C1_", "comma_c1_", "comma_round_close"]) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in bad-guard quotient";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped bad-guard quotient" else ();
\<close>
end
