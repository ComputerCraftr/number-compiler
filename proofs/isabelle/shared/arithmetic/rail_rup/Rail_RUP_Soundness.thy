theory Rail_RUP_Soundness
  imports Main
begin

text \<open>Positive one-based prior-clause hints only. The database is in
  append order. A mark means the signed literal is false. The input to this
  checker is a parsed proof, not a DIMACS file or a physical orbit.\<close>

type_synonym rup_lit = "nat \<times> bool"
type_synonym rup_clause = "rup_lit list"
type_synonym rup_db = "rup_clause list"
type_synonym rup_line = "rup_clause \<times> nat list"

definition rup_true :: "(nat \<Rightarrow> bool) \<Rightarrow> rup_lit \<Rightarrow> bool" where
  "rup_true v l \<longleftrightarrow> v (fst l) = snd l"

definition rup_flip :: "rup_lit \<Rightarrow> rup_lit" where
  "rup_flip l = (fst l, \<not> snd l)"

definition rup_false :: "(nat \<Rightarrow> bool) \<Rightarrow> rup_clause \<Rightarrow> bool" where
  "rup_false v marks \<longleftrightarrow> (\<forall>l\<in>set marks. \<not> rup_true v l)"

definition rup_model :: "(nat \<Rightarrow> bool) \<Rightarrow> rup_db \<Rightarrow> bool" where
  "rup_model v db \<longleftrightarrow> (\<forall>c\<in>set db. \<not> rup_false v c)"

definition rup_remaining :: "rup_clause \<Rightarrow> rup_clause \<Rightarrow> rup_clause" where
  "rup_remaining marks c = filter (\<lambda>l. l \<notin> set marks) c"

fun rup_conflict :: "rup_db \<Rightarrow> rup_clause \<Rightarrow> nat list \<Rightarrow> bool" where
  "rup_conflict db marks [] = False"
| "rup_conflict db marks (i # hints) =
    (if i = 0 \<or> length db < i then False else
     let c = db ! (i - 1) in
       if list_ex (\<lambda>l. rup_flip l \<in> set marks) c then False else
       case rup_remaining marks c of
         [] \<Rightarrow> hints = []
       | [l] \<Rightarrow> rup_conflict db (rup_flip l # marks) hints
       | _ \<Rightarrow> False)"

lemma rup_live_literal:
  assumes model: "rup_model v db" and bound: "0 < i" "i \<le> length db"
    and marks: "rup_false v ms"
  obtains l where "l \<in> set (rup_remaining ms (db ! (i-1)))" "rup_true v l"
proof -
  have ix: "i-1 < length db" using bound by arith
  have clause: "db ! (i-1) \<in> set db" by (rule nth_mem[OF ix])
  have live: "\<not> rup_false v (db ! (i-1))"
    using clause model unfolding rup_model_def by blast
  obtain l where member: "l \<in> set (db ! (i-1))" and live_lit: "rup_true v l"
    using live unfolding rup_false_def by blast
  have unseen: "l \<notin> set ms" using marks live_lit unfolding rup_false_def by blast
  have retained: "l \<in> set (rup_remaining ms (db ! (i-1)))"
    using member unseen unfolding rup_remaining_def by simp
  show thesis by (rule that[OF retained live_lit])
qed

lemma rup_conflict_sound:
  assumes model: "rup_model v db" and marks: "rup_false v ms"
    and proof_ok: "rup_conflict db ms hints"
  shows False
  using marks proof_ok
proof (induction hints arbitrary: ms)
  case Nil
  then show ?case by simp
next
  case (Cons i hints)
  have bound: "0 < i" "i \<le> length db"
    using Cons.prems(2) by (auto split: if_splits)
  let ?rest = "rup_remaining ms (db ! (i-1))"
  obtain l where remaining: "l \<in> set ?rest" and live_lit: "rup_true v l"
    by (rule rup_live_literal[OF model bound Cons.prems(1)])
  have force: "rup_conflict db (rup_flip l # ms) hints"
    using Cons.prems(2) remaining
    by (auto simp: Let_def split: if_splits list.splits)
  have extended: "rup_false v (rup_flip l # ms)"
    using live_lit Cons.prems(1) by (simp add: rup_false_def rup_flip_def rup_true_def)
  show False by (rule Cons.IH[OF extended force])
qed

fun rup_refutation :: "rup_db \<Rightarrow> rup_line list \<Rightarrow> bool" where
  "rup_refutation db [] = False"
| "rup_refutation db ((c,hints) # rest) =
    (rup_conflict db c hints \<and>
     (if c = [] then rest = [] else rup_refutation (db @ [c]) rest))"

theorem rup_refutation_sound:
  assumes checked: "rup_refutation db lines"
  shows "\<not> rup_model v db"
  using checked
proof (induction lines arbitrary: db)
  case Nil
  then show ?case by simp
next
  case (Cons line lines)
  obtain c hints where line: "line = (c,hints)" by (cases line)
  have check: "rup_conflict db c hints" using Cons.prems by (simp add: line)
  show ?case
  proof
    assume model: "rup_model v db"
    have forced: "\<not> rup_false v c"
      by (rule notI, rule rup_conflict_sound[OF model _ check], assumption)
    have nonempty: "c \<noteq> []" using forced unfolding rup_false_def by auto
    have tail: "rup_refutation (db @ [c]) lines"
      using Cons.prems by (simp add: line nonempty)
    have next_model: "rup_model v (db @ [c])"
      using model forced by (simp add: rup_model_def)
    show False using Cons.IH[OF tail] next_model by contradiction
  qed
qed

text \<open>A single forbidden relation with two choices. Both negative
  implication clauses are needed to derive the blocker, followed by the
  conflict with the required relation. A stale forward hint is rejected.\<close>

definition rup_pair_example :: rup_db where
  "rup_pair_example = [[(1,True)], [(2,True),(3,True)],
     [(1,False),(2,False)],[(1,False),(3,False)]]"

lemma rup_pair_checks:
  "rup_refutation rup_pair_example [([(1,False)],[3,4,2]), ([],[5,1])]"
  "\<not> rup_refutation rup_pair_example [([(1,False)],[3,2]), ([],[5,1])]"
  "\<not> rup_refutation rup_pair_example [([(1,False)],[5,4,2]), ([],[5,1])]"
  by code_simp+

ML \<open>
 val checked = @{thms rup_live_literal rup_conflict_sound rup_refutation_sound rup_pair_checks};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
