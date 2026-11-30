theory Comma_Source_Dyadic_Levels
  imports Comma_Source_Guarded_Join
begin

unbundle bit_operations_syntax

definition comma_guarded_rows_exact ::
  "(nat \<times> comma_guarded_decade) list \<Rightarrow>
   (nat \<Rightarrow> comma_guarded_decade) \<Rightarrow> bool" where
  "comma_guarded_rows_exact rows action \<longleftrightarrow>
    (\<forall>phase<924. \<forall>out.
      (\<exists>g. (g,out) \<in> set rows \<and> bit g phase) = (out=action phase))"

definition comma_guarded_ordered_action ::
  "nat \<Rightarrow> (nat \<Rightarrow> comma_guarded_decade) \<Rightarrow>
    (nat \<Rightarrow> nat \<Rightarrow> comma_guarded_decade) \<Rightarrow>
    nat \<Rightarrow> comma_guarded_decade" where
  "comma_guarded_ordered_action n left right phase =
    (case left phase of
       Comma_Guarded_Live child \<Rightarrow> comma_guard_lift_stop n (right child ((phase+n) mod 924))
     | terminal \<Rightarrow> terminal)"

theorem comma_guarded_join_exact:
  assumes left: "comma_guarded_rows_exact rows action"
    and right: "\<And>child. comma_guarded_rows_exact (tables child) (next child)"
  shows "comma_guarded_rows_exact (comma_guarded_decade_join n rows tables)
    (comma_guarded_ordered_action n action next)"
  unfolding comma_guarded_rows_exact_def
proof (intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase<924"
  have lp: "(\<exists>g. (g,z) \<in> set rows \<and> bit g phase) = (z=action phase)" for z
    using left phase by (simp add: comma_guarded_rows_exact_def)
  have rp: "(\<exists>g. (g,z) \<in> set (tables child) \<and> bit g ((phase+n) mod 924)) =
      (z=next child ((phase+n) mod 924))" for child z
    using right[of child] by (simp add: comma_guarded_rows_exact_def)
  have live: "(\<exists>g child. (g,Comma_Guarded_Live child) \<in> set rows \<and> bit g phase \<and>
      (\<exists>h response. (h,response) \<in> set (tables child) \<and> bit h ((phase+n) mod 924) \<and>
        out=comma_guard_lift_stop n response)) =
    (\<exists>child. action phase=Comma_Guarded_Live child \<and>
      out=comma_guard_lift_stop n (next child ((phase+n) mod 924)))"
  proof
    assume "\<exists>g child. (g,Comma_Guarded_Live child) \<in> set rows \<and> bit g phase \<and>
      (\<exists>h response. (h,response) \<in> set (tables child) \<and> bit h ((phase+n) mod 924) \<and>
        out=comma_guard_lift_stop n response)"
    then obtain g child h response where L: "(g,Comma_Guarded_Live child) \<in> set rows" "bit g phase"
      and R: "(h,response) \<in> set (tables child)" "bit h ((phase+n) mod 924)"
      and result: "out=comma_guard_lift_stop n response" by blast
    have first: "Comma_Guarded_Live child=action phase" using lp[of "Comma_Guarded_Live child"] L by blast
    have second: "response=next child ((phase+n) mod 924)" using rp[where child=child and z=response] R by blast
    show "\<exists>child. action phase=Comma_Guarded_Live child \<and>
      out=comma_guard_lift_stop n (next child ((phase+n) mod 924))"
    proof (rule exI[of _ child])
      show "action phase=Comma_Guarded_Live child \<and>
        out=comma_guard_lift_stop n (next child ((phase+n) mod 924))"
        using first second result by simp
    qed
  next
    assume "\<exists>child. action phase=Comma_Guarded_Live child \<and>
      out=comma_guard_lift_stop n (next child ((phase+n) mod 924))"
    then obtain child where first: "action phase=Comma_Guarded_Live child"
      and result: "out=comma_guard_lift_stop n (next child ((phase+n) mod 924))" by blast
    have left_exists: "\<exists>g. (g,Comma_Guarded_Live child) \<in> set rows \<and> bit g phase"
      by (rule iffD2[OF lp[of "Comma_Guarded_Live child"] first[symmetric]])
    then obtain g where L: "(g,Comma_Guarded_Live child) \<in> set rows" "bit g phase" by blast
    let ?response = "next child ((phase+n) mod 924)"
    have right_exists: "\<exists>h. (h,?response) \<in> set (tables child) \<and> bit h ((phase+n) mod 924)"
      by (rule iffD2[OF rp[where child=child and z="?response"] refl])
    then obtain h where R: "(h,?response) \<in> set (tables child)" "bit h ((phase+n) mod 924)" by blast
    have receiver: "\<exists>h response. (h,response) \<in> set (tables child) \<and> bit h ((phase+n) mod 924) \<and>
      out=comma_guard_lift_stop n response"
      by (rule exI[of _ h], rule exI[of _ "next child ((phase+n) mod 924)"])
        (intro conjI R result)
    show "\<exists>g child. (g,Comma_Guarded_Live child) \<in> set rows \<and> bit g phase \<and>
      (\<exists>h response. (h,response) \<in> set (tables child) \<and> bit h ((phase+n) mod 924) \<and>
        out=comma_guard_lift_stop n response)"
      by (rule exI[of _ g], rule exI[of _ child]) (intro conjI L receiver)
  qed
  have terminal: "(\<exists>g. (g,out) \<in> set rows \<and> bit g phase \<and>
      (case out of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True)) =
    (out=action phase \<and> (case out of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True))"
    using lp[of out] by blast
  have expanded: "(\<exists>g. (g,out) \<in> set (comma_guarded_decade_join n rows tables) \<and> bit g phase) =
    ((\<exists>child. action phase=Comma_Guarded_Live child \<and>
        out=comma_guard_lift_stop n (next child ((phase+n) mod 924))) \<or>
      (out=action phase \<and> (case out of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True)))"
    using comma_guarded_join_point[OF phase, of out n rows tables]
    by (simp only: live terminal)
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_decade_join n rows tables) \<and> bit g phase) =
      (out=comma_guarded_ordered_action n action next phase)"
    unfolding expanded comma_guarded_ordered_action_def
    by (cases "action phase"; cases out) simp_all
qed


text \<open>Each level is one shared finite vector of source classes. A
foreign child is represented by an explicit Invalid row. Level k composes
an ordered span of 2^k decades.\<close>

definition comma_guarded_invalid_rows :: "(nat \<times> comma_guarded_decade) list" where
  "comma_guarded_invalid_rows = [(mask 924,Comma_Guarded_Invalid)]"

fun comma_guarded_source_levels :: "nat \<Rightarrow> (nat \<times> comma_guarded_decade) list list" where
  "comma_guarded_source_levels 0 = map comma_guarded_decade_atom [0..<46]"
| "comma_guarded_source_levels (Suc k) =
    (let level = comma_guarded_source_levels k;
         receiving = (\<lambda>child. if child<length level then level!child else comma_guarded_invalid_rows)
     in map (\<lambda>left. comma_guarded_decade_join (2^k) left receiving) level)"

lemma comma_guarded_source_level_size:
  "length (comma_guarded_source_levels k) = 46"
  by (induction k) (simp_all add: Let_def)

lemma comma_guarded_invalid_rows_exact:
  "comma_guarded_rows_exact comma_guarded_invalid_rows (\<lambda>_. Comma_Guarded_Invalid)"
  by (simp add: comma_guarded_rows_exact_def comma_guarded_invalid_rows_def bit_mask_iff)


fun comma_guarded_source_action :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> comma_guarded_decade" where
  "comma_guarded_source_action 0 cid phase =
    (if cid<46 then comma_guard_class_result (comma_semantic_phase_program_class_step phase cid)
      else Comma_Guarded_Invalid)"
| "comma_guarded_source_action (Suc k) cid phase =
    (if cid<46 then comma_guarded_ordered_action (2^k)
      (comma_guarded_source_action k cid) (comma_guarded_source_action k) phase
     else Comma_Guarded_Invalid)"

text \<open>The following invariant is the semantic bridge required before
any concrete level is evaluated: each issued class row refines the ordered
source action at every admitted phase. Concrete empty-live closure requires
a separate certificate.\<close>

theorem comma_guarded_source_levels_exact:
  assumes cid: "cid<46"
  shows "comma_guarded_rows_exact (comma_guarded_source_levels k ! cid)
    (comma_guarded_source_action k cid)"
  using cid
proof (induction k arbitrary: cid)
  case 0
  then show ?case
    by (auto simp: comma_guarded_rows_exact_def comma_guarded_decade_atom_point)
next
  case (Suc k)
  let ?level = "comma_guarded_source_levels k"
  let ?receiver = "\<lambda>child. if child<length ?level then ?level!child else comma_guarded_invalid_rows"
  have left: "comma_guarded_rows_exact (?level!cid) (comma_guarded_source_action k cid)"
    by (rule Suc.IH[OF Suc.prems])
  have right: "comma_guarded_rows_exact (?receiver child) (comma_guarded_source_action k child)" for child
  proof (cases "child<46")
    case True
    then show ?thesis using Suc.IH[OF True]
      by (simp add: comma_guarded_source_level_size)
  next
    case False
    have invalid: "comma_guarded_source_action k child = (\<lambda>_. Comma_Guarded_Invalid)"
      by (rule ext) (cases k; simp add: False)
    show ?thesis using False
      by (simp only: comma_guarded_source_level_size if_False invalid comma_guarded_invalid_rows_exact)
  qed
  have joined: "comma_guarded_rows_exact (comma_guarded_decade_join (2^k) (?level!cid) ?receiver)
      (comma_guarded_ordered_action (2^k) (comma_guarded_source_action k cid)
        (comma_guarded_source_action k))"
    by (rule comma_guarded_join_exact[OF left right])
  show ?case using joined Suc.prems
    by (simp add: Let_def comma_guarded_source_level_size)
qed

ML \<open>
  val checked = @{thms comma_guarded_join_exact comma_guarded_source_level_size
    comma_guarded_invalid_rows_exact comma_guarded_source_levels_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source ordered guarded join" Comma_Proof_Dependency_Audit.symbolic_release_paths checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in ordered join";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped ordered join" else ();
\<close>
end
