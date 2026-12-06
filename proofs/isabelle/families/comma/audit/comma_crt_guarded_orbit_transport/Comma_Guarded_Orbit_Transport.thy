theory Comma_Guarded_Orbit_Transport
  imports Comma_Source_Guarded_Join.Comma_Source_Dyadic_Levels
begin

text \<open>The source port action and the decade word have the same ordered
composition. Their Stop count measures crossings. Physical elapsed weight
belongs to the separate source writer.\<close>

fun comma_guarded_word_result :: "comma_word_result \<Rightarrow> comma_guarded_decade" where
  "comma_guarded_word_result (Comma_Word_Live child) = Comma_Guarded_Live child"
| "comma_guarded_word_result (Comma_Word_Stop crossings terminal) = Comma_Guarded_Stop crossings terminal"
| "comma_guarded_word_result Comma_Word_Invalid = Comma_Guarded_Invalid"

lemma comma_guarded_word_then:
  "comma_guarded_word_result (comma_word_then n A B phase cid) =
    comma_guarded_ordered_action n (\<lambda>r. comma_guarded_word_result (A r cid))
      (\<lambda>i r. comma_guarded_word_result (B r i)) phase"
  by (cases "A phase cid")
    (simp_all add: comma_word_then_def comma_guarded_ordered_action_def
      split: comma_word_result.splits)

lemma comma_guarded_sector_projection:
  assumes "comma_sector_base_admitted result"
  shows "comma_guard_round_result result =
    comma_guarded_word_result (comma_sector_base_project result)"
proof (cases result)
  case (Comma_Round_Cross target)
  show ?thesis
    using assms Comma_Round_Cross
    by (cases target) (auto simp: comma_guard_round_result_def)
qed (use assms in \<open>simp_all add: comma_guard_round_result_def\<close>)

lemma comma_guarded_source_orbit_base:
  assumes phase: "r<924" and index: "i<46"
  shows "comma_guarded_source_action 0 i r = comma_guarded_word_result (comma_orbit_word 0 r i)"
proof -
  let ?x = "comma_offset_representatives!i"
  let ?result = "comma_decisive_endpoint_round r (Comma_Entry 1 0 ?x)"
  have representative: "?x\<le>90" "comma_offset_orbit ?x=i"
    by (rule comma_orbit_representative_index[OF index])+
  have action: "comma_semantic_phase_program_class_step r i =
    comma_phase_classify_decade_control comma_offset_orbit (comma_decade_decode r ?result)"
    using comma_direct_program_source_action[OF phase representative(1)] representative(2) by simp
  have source: "comma_guarded_source_action 0 i r = comma_guard_round_result ?result"
    using comma_guard_round_result_phase[of ?result r]
    by (simp only: comma_guarded_source_action.simps(1) index if_True action)
  have word: "comma_orbit_word 0 r i = comma_sector_base_project ?result"
    using comma_decisive_B1_refines_orbit_word[OF phase index]
    by (simp add: comma_decisive_B1_def comma_decisive_B1_source_def phase index)
  have admitted: "comma_sector_base_admitted ?result"
    by (rule comma_decisive_endpoint_result_admitted[OF representative(1)])
  show ?thesis unfolding source word by (rule comma_guarded_sector_projection[OF admitted])
qed

theorem comma_guarded_source_orbit:
  assumes "r<924"
  shows "comma_guarded_source_action k i r = comma_guarded_word_result (comma_orbit_word k r i)"
  using assms
proof (induction k arbitrary: i r)
  case 0
  show ?case
  proof (cases "i<46")
    case True
    show ?thesis by (rule comma_guarded_source_orbit_base[OF "0.prems" True])
  next
    case False
    then show ?thesis by (simp add: comma_orbit_word_def)
  qed
next
  case (Suc k)
  show ?case
  proof (cases "i<46")
    case True
    have left: "comma_guarded_source_action k i r =
      comma_guarded_word_result (comma_orbit_word k r i)"
      by (rule Suc.IH[OF Suc.prems])
    have right: "comma_guarded_source_action k j ((r+2^k) mod 924) =
      comma_guarded_word_result (comma_orbit_word k ((r+2^k) mod 924) j)" for j
      by (rule Suc.IH) simp
    show ?thesis
      unfolding comma_orbit_word_square[OF Suc.prems True] comma_guarded_word_then
      by (simp only: comma_guarded_source_action.simps(2) True if_True
        comma_guarded_ordered_action_def left right)
  next
    case False
    then show ?thesis by (simp add: comma_orbit_word_def)
  qed
qed

ML \<open>
  val checked = @{thms comma_guarded_word_then comma_guarded_source_orbit};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "guarded orbit action transport" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Guarded orbit action depends on an oracle or skip";
\<close>

end
