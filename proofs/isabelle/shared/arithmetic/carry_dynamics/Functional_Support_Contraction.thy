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

text \<open>In the adjacent-row unit chart, one selected bit adds either
  zero or the current power of five. Removing a decimal column keeps
  the carry below the next power. The two ordered point images are
  parameters of the receiver, so no equality of their states is assumed.\<close>

lemma adjacent_unit_carry:
  fixes c P :: nat and bit :: bool
  assumes "c < 5 * P"
  shows "(c + (if bit then 5 * P else 0)) div 10 < P"
  using assms by (cases bit; simp add: div_less_iff_less_mult; linarith)

lemma selected_bit_partition:
  fixes f :: "bool list \<Rightarrow> nat"
  assumes "finite suffixes"
  shows "sum f ((Cons False ` suffixes) \<union> (Cons True ` suffixes)) =
         sum (\<lambda>xs. f (False # xs)) suffixes + sum (\<lambda>xs. f (True # xs)) suffixes"
proof -
  have disjoint: "(Cons False ` suffixes) \<inter> (Cons True ` suffixes) = {}"
    by auto
  have inj: "inj_on (Cons b) suffixes" for b by (auto simp: inj_on_def)
  show ?thesis
    by (simp only: sum.union_disjoint[OF finite_imageI[OF assms] finite_imageI[OF assms] disjoint]
        sum.reindex[OF inj] comp_def)
qed

text \<open>An absorbing first hit in the first block precludes inspection
  of the second block. If absent, the second block takes the outgoing
  state of the first. The split preserves chronological inspection.\<close>

fun nc_first_port :: "('s \<Rightarrow> 'a \<Rightarrow> 's option) \<Rightarrow> 's \<Rightarrow> 'a list \<Rightarrow> nat option" where
  "nc_first_port step s [] = None"
| "nc_first_port step s (a # xs) = (case step s a of
      None \<Rightarrow> Some 0 | Some r \<Rightarrow> map_option Suc (nc_first_port step r xs))"

lemma first_port_absorbing:
  "nc_first_port step s xs = Some i \<Longrightarrow> nc_first_port step s (xs @ ys) = Some i"
  by (induction xs arbitrary: s i) (auto split: option.splits)

lemma first_port_handoff:
  assumes "foldl (\<lambda>r a. Option.bind r (\<lambda>x. step x a)) (Some s) xs = Some t"
  shows "nc_first_port step s (xs @ ys) =
         map_option ((+) (length xs)) (nc_first_port step t ys)"
  using assms
proof (induction xs arbitrary: s)
  case Nil
  then show ?case by (simp; cases "nc_first_port step t ys"; simp)
next
  case (Cons a xs)
  show ?case
  proof (cases "step s a")
    case None
    have "foldl (\<lambda>r b. Option.bind r (\<lambda>x. step x b)) None xs = None"
      by (induction xs) simp_all
    with None Cons.prems show ?thesis by simp
  next
    case (Some r)
    have eq: "foldl (\<lambda>z b. Option.bind z (\<lambda>x. step x b)) (Some r) xs = Some t"
      using Cons.prems Some by simp
    show ?thesis using Some Cons.IH[OF eq] by (cases "nc_first_port step t ys"; simp)
  qed
qed

ML \<open>
  val checked = @{thms functional_support_cardinality functional_support_guard
    adjacent_unit_carry selected_bit_partition first_port_absorbing first_port_handoff};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked) then ()
    else error "Functional support proof depends on an oracle";
\<close>
end
