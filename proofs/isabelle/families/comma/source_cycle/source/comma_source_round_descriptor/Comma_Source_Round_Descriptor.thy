theory Comma_Source_Round_Descriptor
  imports Comma_Symbolic_First_Sector_Writer.Comma_Symbolic_Round_Cut
begin

text \<open>A round descriptor is an ordered, finite tree of sector cuts and
one-step sector changes. It carries chart positions, not exponent countdowns
or a stream replay. Each sector primitive is the existing exact grouped
Entry/Near writer; consumers must still implement those primitives exactly.\<close>

datatype comma_round_descriptor =
    Comma_Descriptor_Stop comma_finite_position
  | Comma_Descriptor_Cross comma_finite_position comma_finite_position
  | Comma_Descriptor_Next comma_finite_position comma_finite_position comma_round_descriptor

fun comma_descriptor_duration :: "nat \<Rightarrow> comma_round_descriptor \<Rightarrow> nat" where
  "comma_descriptor_duration p (Comma_Descriptor_Stop source) = comma_symbolic_sector_duration p source"
| "comma_descriptor_duration p (Comma_Descriptor_Cross source successor) = Suc (comma_symbolic_sector_duration p source)"
| "comma_descriptor_duration p (Comma_Descriptor_Next source successor tail) =
    Suc (comma_symbolic_sector_duration p source) + comma_descriptor_duration p tail"

fun comma_descriptor_point :: "nat \<Rightarrow> comma_round_descriptor \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_descriptor_point p (Comma_Descriptor_Stop source) j = comma_symbolic_sector_point p source j"
| "comma_descriptor_point p (Comma_Descriptor_Cross source successor) j =
    (if j \<le> comma_symbolic_sector_duration p source then comma_symbolic_sector_point p source j
     else comma_chart_value p successor)"
| "comma_descriptor_point p (Comma_Descriptor_Next source successor tail) j =
    (if j \<le> comma_symbolic_sector_duration p source then comma_symbolic_sector_point p source j
     else comma_descriptor_point p tail (j - Suc (comma_symbolic_sector_duration p source)))"

function comma_source_round_descriptor :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_round_descriptor" where
  "comma_source_round_descriptor p source =
    (if comma_round_admitted source then
      (let (target,event) = comma_decisive_endpoint_packet (p mod 924) source in
      case event of Comma_Next successor \<Rightarrow>
        if comma_round_crossing target successor then Comma_Descriptor_Cross source successor
        else Comma_Descriptor_Next source successor (comma_source_round_descriptor p successor)
      | _ \<Rightarrow> Comma_Descriptor_Stop source)
     else Comma_Descriptor_Stop source)"
  by pat_completeness auto
termination
  apply (relation "measure (\<lambda>(p,source). 9-comma_sector_number source)")
   apply simp
  apply (clarsimp simp: Let_def comma_decisive_endpoint_packet_def split: prod.splits)
  by (metis comma_decisive_endpoint_successor_decreases mod_mod_trivial)

declare comma_source_round_descriptor.simps [simp del]

theorem comma_source_round_descriptor_exact:
  assumes admitted: "comma_round_admitted source"
  shows "comma_descriptor_duration p (comma_source_round_descriptor p source) =
      fst (comma_symbolic_round_receipt p source) \<and>
    (\<forall>j. comma_descriptor_point p (comma_source_round_descriptor p source) j =
      comma_symbolic_round_point p source j)"
  using admitted
proof (induction p source rule: comma_source_round_descriptor.induct[case_names step])
  case (step p source)
  obtain target event where packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,event)"
    by (cases "comma_decisive_endpoint_packet (p mod 924) source") auto
  have target_admitted: "comma_round_admitted target"
    using comma_decisive_packet_target_admitted[OF step.prems, of "p mod 924"] packet by simp
  show ?case
  proof (cases event)
    case (Comma_Next successor)
    have finite: "comma_finite_step (p mod 924) target = Comma_Next successor"
      using packet Comma_Next by (auto simp: comma_decisive_endpoint_packet_def Let_def comma_fast_step_correct)
    have successor: "comma_round_admitted successor"
      by (rule comma_round_next_admitted[OF target_admitted finite])
    show ?thesis
    proof (cases "comma_round_crossing target successor")
      case True
      show ?thesis using step.prems packet Comma_Next True
        by (subst comma_source_round_descriptor.simps;
            subst comma_source_round_descriptor.simps;
            subst comma_symbolic_round_receipt.simps;
            subst comma_symbolic_round_point.simps;
            auto simp: Let_def)
    next
      case False
      have tail: "comma_descriptor_duration p (comma_source_round_descriptor p successor) =
          fst (comma_symbolic_round_receipt p successor) \<and>
        (\<forall>j. comma_descriptor_point p (comma_source_round_descriptor p successor) j =
          comma_symbolic_round_point p successor j)"
        using step.IH step.prems packet Comma_Next False successor by (auto simp: Let_def)
      show ?thesis using step.prems packet Comma_Next False tail
        by (subst comma_source_round_descriptor.simps;
            subst comma_source_round_descriptor.simps;
            subst comma_symbolic_round_receipt.simps;
            subst comma_symbolic_round_point.simps;
            auto simp: Let_def split: prod.splits)
    qed
  qed (use step.prems packet in
    \<open>subst comma_source_round_descriptor.simps;
      subst comma_source_round_descriptor.simps;
      subst comma_symbolic_round_receipt.simps;
      subst comma_symbolic_round_point.simps; auto simp: Let_def\<close>)+
qed


lemma comma_source_round_descriptor_phase_congruent:
  assumes "p mod 924 = q mod 924"
  shows "comma_source_round_descriptor p source = comma_source_round_descriptor q source"
  using assms
proof (induction p source arbitrary: q rule: comma_source_round_descriptor.induct[case_names step])
  case (step p source)
  show ?case
    using step
    by (subst comma_source_round_descriptor.simps;
        subst comma_source_round_descriptor.simps;
        auto simp: Let_def split: prod.splits comma_finite_move.splits if_splits)
qed

corollary comma_source_round_descriptor_cut:
  assumes admitted: "comma_round_admitted source" and exponent: "5 \<le> p"
    and bound: "j \<le> comma_descriptor_duration p (comma_source_round_descriptor p source)"
  shows "comma_literal_path j (comma_chart_value p source)
      (comma_descriptor_point p (comma_source_round_descriptor p source) j) \<and>
    comma_literal_path (comma_descriptor_duration p (comma_source_round_descriptor p source)-j)
      (comma_descriptor_point p (comma_source_round_descriptor p source) j)
      (comma_chart_value p (fst (snd (comma_symbolic_round_receipt p source))))"
  using comma_symbolic_round_cut_exact[OF admitted exponent] comma_source_round_descriptor_exact[OF admitted] bound by simp

ML \<open>
  val checked = @{thms comma_source_round_descriptor_exact comma_source_round_descriptor_cut
    comma_source_round_descriptor_phase_congruent};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source round descriptor"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
