theory Comma_Symbolic_B32_First_Stop
  imports Comma_Symbolic_B32_Dyadic
begin

text \<open>A prefix consumes only Live actions. Its exponent phase advances
with each crossing, while physical durations come from the source writer.\<close>

fun comma_guarded_source_prefix :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "comma_guarded_source_prefix 0 cid phase = Some cid"
| "comma_guarded_source_prefix (Suc n) cid phase =
    (case comma_guarded_source_action 0 cid phase of
      Comma_Guarded_Live child \<Rightarrow> comma_guarded_source_prefix n child ((phase+1) mod 924)
    | _ \<Rightarrow> None)"

lemma comma_guarded_phase_add:
  "(((phase + n) mod 924) + m) mod 924 = ((phase + (n+m)) mod 924 :: nat)"
  by (simp only: mod_add_left_eq add.assoc)

lemma comma_guarded_phase_suc_add:
  "(Suc phase mod 924 + n) mod 924 = (phase + Suc n) mod 924"
  by (simp only: Suc_eq_plus1[of phase] Suc_eq_plus1_left[of n] comma_guarded_phase_add)

lemma comma_guarded_source_prefix_append:
  assumes phase: "phase<924"
  shows "comma_guarded_source_prefix (n+m) cid phase =
    (case comma_guarded_source_prefix n cid phase of None \<Rightarrow> None
      | Some child \<Rightarrow> comma_guarded_source_prefix m child ((phase+n) mod 924))"
  using phase
proof (induction n arbitrary: cid phase)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
    by (cases "comma_guarded_source_action 0 cid phase"; simp add: Suc.IH;
      subst comma_guarded_phase_suc_add; rule refl)
qed

lemma comma_guarded_leaf_stop_zero:
  "comma_guarded_source_action 0 cid phase = Comma_Guarded_Stop elapsed terminal
    \<Longrightarrow> elapsed = 0"
  by (cases "comma_semantic_phase_program_class_step phase cid")
    (auto split: if_splits)

lemma comma_guarded_source_prefix_exact:
  assumes phase: "phase<924"
  shows "(case comma_guarded_source_action k cid phase of
    Comma_Guarded_Live child \<Rightarrow> comma_guarded_source_prefix (2^k) cid phase = Some child
    | Comma_Guarded_Stop elapsed terminal \<Rightarrow>
        elapsed < 2^k \<and> (\<exists>c. comma_guarded_source_prefix elapsed cid phase = Some c
          \<and> comma_guarded_source_action 0 c ((phase+elapsed) mod 924) = Comma_Guarded_Stop 0 terminal)
    | Comma_Guarded_Invalid \<Rightarrow> True)"
  using phase
proof (induction k arbitrary: cid phase)
  case 0
  show ?case
  proof (cases "comma_guarded_source_action 0 cid phase")
    case (Comma_Guarded_Live child)
    then show ?thesis by (simp only: comma_guarded_decade.case power_0 One_nat_def
      comma_guarded_source_prefix.simps)
  next
    case (Comma_Guarded_Stop elapsed terminal)
    have elapsed: "elapsed=0" by (rule comma_guarded_leaf_stop_zero[OF Comma_Guarded_Stop])
    have same_phase: "phase mod 924 = phase" using "0.prems" by simp
    have reached: "\<exists>c. comma_guarded_source_prefix elapsed cid phase = Some c
      \<and> comma_guarded_source_action 0 c ((phase+elapsed) mod 924) = Comma_Guarded_Stop 0 terminal"
      using Comma_Guarded_Stop elapsed same_phase
      by (intro exI[of _ cid]) (simp only: comma_guarded_source_prefix.simps add_0_right)
    show ?thesis using reached elapsed Comma_Guarded_Stop
      by (simp only: comma_guarded_decade.case power_0 zero_less_one HOL.simp_thms)
  next
    case Comma_Guarded_Invalid
    then show ?thesis by (simp only: comma_guarded_decade.case)
  qed
next
  case (Suc k)
  let ?n = "2^k"
  let ?shift = "(phase + ?n) mod 924"
  have size: "(2::nat)^Suc k = ?n + ?n" by (simp add: mult_2 mult_2_right)
  show ?case
  proof (cases "cid<46")
    case True
    note step = comma_guarded_source_action.simps(2) if_True comma_guarded_ordered_action_def
    note left = Suc.IH[OF Suc.prems, of cid]
    have bound: "?shift < 924" by simp
    show ?thesis
    proof (cases "comma_guarded_source_action k cid phase")
      case (Comma_Guarded_Live child)
      note left_live = Comma_Guarded_Live
      have prefix: "comma_guarded_source_prefix ?n cid phase = Some child"
        using left Comma_Guarded_Live by simp
      have append: "comma_guarded_source_prefix (?n+m) cid phase =
        comma_guarded_source_prefix m child ?shift" for m
        using comma_guarded_source_prefix_append[OF Suc.prems, of ?n m cid] prefix by simp
      note right = Suc.IH[OF bound, of child]
      show ?thesis
      proof (cases "comma_guarded_source_action k child ?shift")
        case (Comma_Guarded_Live target)
        then show ?thesis using right True prefix
          by (simp only: step Comma_Guarded_Live left_live
            comma_guard_lift_stop.simps comma_guarded_decade.case size append)
      next
        case (Comma_Guarded_Stop elapsed terminal)
        have less: "elapsed < ?n"
          and reached: "\<exists>c. comma_guarded_source_prefix elapsed child ?shift = Some c
            \<and> comma_guarded_source_action 0 c ((?shift+elapsed) mod 924) = Comma_Guarded_Stop 0 terminal"
          using right Comma_Guarded_Stop by simp_all
        have total: "?n+elapsed < ?n+?n" using less by simp
        show ?thesis using True Comma_Guarded_Live Comma_Guarded_Stop total reached
          by (simp only: step comma_guarded_decade.case comma_guard_lift_stop.simps
            size append comma_guarded_phase_add total HOL.simp_thms)
      next
        case Comma_Guarded_Invalid
        then show ?thesis using True Comma_Guarded_Live by (simp add: step)
      qed
    next
      case (Comma_Guarded_Stop elapsed terminal)
      have less: "elapsed < ?n" using left Comma_Guarded_Stop by simp
      have total: "elapsed < (2::nat)^Suc k" using less size by linarith
      show ?thesis using left True Comma_Guarded_Stop total by (simp add: step)
    next
      case Comma_Guarded_Invalid
      then show ?thesis using True by (simp add: step)
    qed
  next
    case False
    then show ?thesis by simp
  qed
qed

theorem comma_sparse_level_exact_first_stop:
  assumes seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_bad_levels 0)"
    and closed: "comma_sparse_levels 5 seeds = replicate 46 []"
    and cid: "cid<46" and phase: "phase<924"
  obtains elapsed terminal c where
    "comma_guarded_source_action 5 cid phase = Comma_Guarded_Stop elapsed terminal"
    "elapsed < 32"
    "comma_guarded_source_prefix elapsed cid phase = Some c"
    "comma_guarded_source_action 0 c ((phase+elapsed) mod 924) = Comma_Guarded_Stop 0 terminal"
proof -
  obtain elapsed terminal where stop:
    "comma_guarded_source_action 5 cid phase = Comma_Guarded_Stop elapsed terminal"
    using comma_sparse_level_closes[OF seed closed cid phase] by blast
  have span_size: "(2::nat)^5 = 32" by simp
  have reached: "elapsed < 32 \<and> (\<exists>c. comma_guarded_source_prefix elapsed cid phase = Some c
    \<and> comma_guarded_source_action 0 c ((phase+elapsed) mod 924) = Comma_Guarded_Stop 0 terminal)"
    using comma_guarded_source_prefix_exact[OF phase, of 5 cid]
    by (simp only: stop comma_guarded_decade.case span_size)
  then show thesis using that[OF stop] by blast
qed

ML \<open>
  val checked = @{thms comma_guarded_source_prefix_exact comma_sparse_level_exact_first_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse B32 first terminal"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Oracle or skipped proof in sparse B32 first terminal";
\<close>

end
