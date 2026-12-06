theory Comma_Future_Cycle_Check
  imports Comma_Fast_Future_Check
begin

text \<open>A phase return alone loses multiples of 924. The retained selected-path relation preserves each terminal macro delta and
 sums them along the path. Positive literal weights and validity at every
 shifted exponent are established by the separate literal bridge.\<close>

inductive comma_surviving_delta_path ::
  "(comma_boundary_state \<Rightarrow> nat option) \<Rightarrow> nat \<Rightarrow>
    comma_boundary_state \<Rightarrow> comma_boundary_state \<Rightarrow> nat \<Rightarrow> bool"
  for rank where
  empty: "comma_surviving_delta_path rank 0 q q 0"
| step: "comma_macro_defined q \<Longrightarrow>
    comma_total_macro q = Comma_Fork_At a d \<Longrightarrow>
    target \<in> set (comma_total_children q) \<Longrightarrow> rank target = None \<Longrightarrow>
    comma_surviving_delta_path rank steps target final_state rest \<Longrightarrow>
    comma_surviving_delta_path rank (Suc steps) q final_state (d+rest)"

lemma comma_surviving_delta_path_append:
  assumes first: "comma_surviving_delta_path rank n q middle a"
    and second: "comma_surviving_delta_path rank m middle final_state b"
  shows "comma_surviving_delta_path rank (n+m) q final_state (a+b)"
  using first second
  by (induction rule: comma_surviving_delta_path.induct)
    (auto intro: comma_surviving_delta_path.intros simp: add.assoc)

corollary comma_surviving_cycle_repeats:
  assumes cycle: "comma_surviving_delta_path rank 314 q q 924"
  shows "comma_surviving_delta_path rank (k*314) q q (k*924)"
proof (induction k)
  case 0
  then show ?case by (simp add: comma_surviving_delta_path.empty)
next
  case (Suc k)
  have "comma_surviving_delta_path rank (k*314+314) q q (k*924+924)"
    by (rule comma_surviving_delta_path_append[OF Suc.IH cycle])
  then show ?case by (simp add: algebra_simps)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_surviving_delta_path_append comma_surviving_cycle_repeats})
    then () else error "Comma cycle checker depends on an oracle";
\<close>
end
