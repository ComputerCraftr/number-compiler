theory Comma_Powered_Boundary
  imports Comma_Decade_Blocks.Comma_Decade_Blocks
    Comma_Decade_Summary_Transport.Comma_Decade_Summary_Transport
    Comma_Semantic_Boundary.Comma_Semantic_Boundary
begin

declare comma_decade_block_power.simps [simp del]

text \<open>The executable interface has no outer search budget. A crossing
consumes one guarded lookup from the checked B5 phase layer.
The executable consumer never invokes the recursive block-power specification.
Live and invalid summaries fail closed until the concrete all-state layer
theorem establishes completeness. The selected result is bound to semantic
round closure and the complete terminal summary.\<close>

fun comma_powered_boundary_resume ::
  "(nat \<Rightarrow> comma_decade_block_result list) \<Rightarrow> nat \<Rightarrow> comma_round_result \<Rightarrow> comma_finite_outcome option" where
  "comma_powered_boundary_resume layers r (Comma_Round_Fork a d)=Some (Comma_Fork_At a d)"
| "comma_powered_boundary_resume layers r (Comma_Round_Landmine d)=Some (Comma_Landmine_At d)"
| "comma_powered_boundary_resume layers r (Comma_Round_Cross (Comma_Entry f d x))=
    (let s=Comma_Decade ((r+d) mod 924) x in
      if f=1 \<and> comma_decade_admitted s then
        case comma_decade_layer_lookup (layers ((r+d) mod 924)) x of
          Comma_Block_Stop h terminal \<Rightarrow> Some (comma_summary_outcome (h+d) terminal)
        | _ \<Rightarrow> None
      else None)"
| "comma_powered_boundary_resume layers r (Comma_Round_Cross (Comma_Near f d h))=None"
| "comma_powered_boundary_resume layers r Comma_Round_Invalid=None"

definition comma_powered_total_boundary ::
  "(nat \<Rightarrow> comma_decade_block_result list) \<Rightarrow>
   comma_boundary_state \<Rightarrow> comma_finite_outcome option" where
  "comma_powered_total_boundary layers q =
    (if comma_boundary_valid q then
      comma_powered_boundary_resume layers (snd (snd q))
        (snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q))))
     else None)"

lemma comma_powered_boundary_resume_semantic:
  assumes checked: "\<And>phase. phase<924 \<Longrightarrow>
      comma_decade_layer_correct 5 phase (layers phase)"
    and close: "comma_round_close r source=(n,t,event)"
    and computed: "comma_powered_boundary_resume layers r event=Some outcome"
  shows "comma_semantic_round_outcome r source outcome"
proof (cases event)
  case (Comma_Round_Fork a d)
  then show ?thesis using close computed
    by (simp add: comma_semantic_round_outcome_def)
next
  case (Comma_Round_Landmine d)
  then show ?thesis using close computed
    by (simp add: comma_semantic_round_outcome_def)
next
  case (Comma_Round_Cross target)
  obtain d x h terminal where target: "target=Comma_Entry 1 d x"
    and admitted: "comma_decade_admitted (Comma_Decade ((r+d) mod 924) x)"
    and lookup: "comma_decade_layer_lookup (layers ((r+d) mod 924)) x=
      Comma_Block_Stop h terminal"
    and outcome: "outcome=comma_summary_outcome (h+d) terminal"
    using computed by (cases target;
      auto simp: Comma_Round_Cross Let_def split: if_splits comma_decade_block_result.splits)
  have width: "x<91" using admitted by simp
  have correct: "comma_decade_layer_correct 5 ((r+d) mod 924) (layers ((r+d) mod 924))"
    by (rule checked) simp
  have stop: "comma_decade_block_power 5 (Comma_Decade ((r+d) mod 924) x)=
      Comma_Block_Stop h terminal"
    using comma_decade_layer_lookup_correct[OF correct width] lookup by simp
  have summary: "comma_decade_exact_summary (Comma_Decade ((r+d) mod 924) x) h terminal"
    by (rule comma_decade_block_power_stop(2)[OF stop])
  show ?thesis
    using close Comma_Round_Cross target admitted summary outcome
    by (auto simp: comma_semantic_round_outcome_def)
next
  case Comma_Round_Invalid
  then show ?thesis using computed by simp
qed

theorem comma_powered_total_boundary_semantic:
  assumes checked: "\<And>phase. phase<924 \<Longrightarrow>
      comma_decade_layer_correct 5 phase (layers phase)"
    and computed: "comma_powered_total_boundary layers q=Some outcome"
  shows "comma_boundary_summary_semantics q outcome"
proof -
  have valid: "comma_boundary_valid q"
    using computed by (auto simp: comma_powered_total_boundary_def split: if_splits)
  obtain kind a r where q: "q=(kind,a,r)" by (cases q) auto
  let ?source = "comma_finite_initial q"
  have admitted: "comma_round_admitted ?source"
    using valid by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)
  obtain n t event where close: "comma_round_close r ?source=(n,t,event)"
    by (cases "comma_round_close r ?source") auto
  have phase_key: "snd (snd q)=r" by (simp only: q snd_conv)
  have resume: "comma_powered_boundary_resume layers r event=Some outcome"
    using computed by (simp only: comma_powered_total_boundary_def valid if_True
      phase_key close prod.sel)
  have semantic: "comma_semantic_round_outcome r ?source outcome"
    by (rule comma_powered_boundary_resume_semantic[OF checked close resume])
  show ?thesis using semantic valid by (simp add: comma_boundary_summary_semantics_iff q)
qed

theorem comma_powered_total_boundary_complete:
  assumes checked: "\<And>phase. phase<924 \<Longrightarrow>
      comma_decade_layer_correct 5 phase (layers phase)"
    and complete: "\<And>phase. phase<924 \<Longrightarrow>
      comma_decade_layer_complete 26 (layers phase)"
    and valid: "comma_boundary_valid q"
  shows "\<exists>outcome. comma_powered_total_boundary layers q=Some outcome \<and>
    comma_boundary_summary_semantics q outcome"
proof -
  obtain kind a r where q: "q=(kind,a,r)" by (cases q) auto
  let ?source = "comma_finite_initial q"
  have admitted: "comma_round_admitted ?source" and delta: "comma_round_delta ?source=0"
    using valid by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)+
  obtain n t event where close: "comma_round_close r ?source=(n,t,event)"
    by (cases "comma_round_close r ?source") auto
  have resume: "\<exists>outcome. comma_powered_boundary_resume layers r event=Some outcome"
  proof (cases event)
    case (Comma_Round_Cross target)
    obtain x where x: "x\<le>90" "target=Comma_Entry 1 1 x"
      using comma_round_close_crossing_phase[of r ?source n t target]
        close Comma_Round_Cross admitted delta by auto
    have state: "comma_decade_admitted (Comma_Decade ((r+1) mod 924) x)"
      using x by simp
    have width: "x<91" using x(1) by arith
    have correct: "comma_decade_layer_correct 5 ((r+1) mod 924) (layers ((r+1) mod 924))"
      by (rule checked) simp
    have complete_layer: "comma_decade_layer_complete 26 (layers ((r+1) mod 924))"
      by (rule complete) simp
    obtain h terminal where stop:
      "comma_decade_block_power 5 (Comma_Decade ((r+1) mod 924) x)=Comma_Block_Stop h terminal"
      using comma_decade_layer_complete_sound[OF correct complete_layer width] by blast
    have lookup: "comma_decade_layer_lookup (layers ((r+1) mod 924)) x=Comma_Block_Stop h terminal"
      using comma_decade_layer_lookup_correct[OF correct width] stop by simp
    show ?thesis
      by (simp only: Comma_Round_Cross x(2) comma_powered_boundary_resume.simps
        Let_def state lookup HOL.simp_thms if_True comma_decade_block_result.case; blast)
  next
    case Comma_Round_Invalid
    then show ?thesis using comma_round_close_admitted(2)[OF close admitted] by simp
  qed simp_all
  have phase_key: "snd (snd q)=r" by (simp only: q snd_conv)
  obtain outcome where computed: "comma_powered_total_boundary layers q=Some outcome"
    using resume by (auto simp only: comma_powered_total_boundary_def valid if_True phase_key close prod.sel)
  show ?thesis using computed comma_powered_total_boundary_semantic[OF checked computed] by blast
qed

text \<open>Completeness above remains conditional on the concrete B5 layer
check over all admitted states. It is not a checked future-branch certificate,
a literal-weight construction, or permission to remove production admission.\<close>

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "semantic powered boundary"
    @{thms comma_powered_boundary_resume_semantic comma_powered_total_boundary_semantic
      comma_powered_total_boundary_complete};
\<close>
end
