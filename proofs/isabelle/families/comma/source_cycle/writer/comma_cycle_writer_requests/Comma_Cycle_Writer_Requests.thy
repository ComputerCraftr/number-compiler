theory Comma_Cycle_Writer_Requests
  imports Comma_Symbolic_Source_Live_Cycle_Assembly.Comma_Symbolic_Source_Live_Cycle_Assembly
    Comma_Source_Round_Descriptor.Comma_Source_Round_Descriptor
begin

text \<open>The supplied crossing count is the exact count in a proved point
trace, used only to project its finite sequence of real round requests. It is
not a semantic key, a search budget, or an authority for a stop.\<close>

fun comma_point_round_requests :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_finite_position) list" where
  "comma_point_round_requests phase source 0 = [(phase,source)]"
| "comma_point_round_requests phase source (Suc n) =
    ((phase,source) # (case comma_decisive_endpoint_round phase source of
       Comma_Round_Cross child \<Rightarrow> (case child of Comma_Entry f delta x \<Rightarrow>
         if f=1 \<and> delta=1 then
           comma_point_round_requests ((phase+1) mod 924) (Comma_Entry 1 0 x) n else []
         | _ \<Rightarrow> [])
     | _ \<Rightarrow> []))"

lemma comma_point_round_requests_bounded:
  "length (comma_point_round_requests phase source n) \<le> Suc n"
  by (induction n arbitrary: phase source) (auto split: comma_round_result.splits comma_finite_position.splits if_splits)

lemma comma_point_trace_round_requests_complete:
  assumes "comma_source_point_trace phase source n terminal"
  shows "length (comma_point_round_requests phase source n) = Suc n"
  using assms by (induction rule: comma_source_point_trace.induct) auto


lemma comma_point_trace_round_requests_admitted:
  assumes trace: "comma_source_point_trace phase source n terminal"
    and admitted: "comma_round_admitted source"
  shows "list_all (\<lambda>(r,pos). r < 924 \<and> comma_round_admitted pos)
    (comma_point_round_requests phase source n)"
  using trace admitted
  by (induction rule: comma_source_point_trace.induct) auto

fun comma_descriptor_sector_requests :: "comma_round_descriptor \<Rightarrow> comma_finite_position list" where
  "comma_descriptor_sector_requests (Comma_Descriptor_Stop source) = [source]"
| "comma_descriptor_sector_requests (Comma_Descriptor_Cross source successor) = [source]"
| "comma_descriptor_sector_requests (Comma_Descriptor_Next source successor tail) =
    source # comma_descriptor_sector_requests tail"

definition comma_point_sector_requests :: "nat \<times> comma_finite_position \<Rightarrow> (nat \<times> comma_finite_position) list" where
  "comma_point_sector_requests request = (case request of (phase,source) \<Rightarrow>
    map (Pair phase) (comma_descriptor_sector_requests (comma_source_round_descriptor (phase+924) source)))"


lemma comma_point_sector_requests_phase_transport:
  assumes "phase < 924" "p mod 924 = phase"
  shows "comma_point_sector_requests (phase,source) =
    map (Pair phase) (comma_descriptor_sector_requests (comma_source_round_descriptor p source))"
proof -
  have congruent: "comma_source_round_descriptor (phase+924) source = comma_source_round_descriptor p source"
    by (rule comma_source_round_descriptor_phase_congruent) (use assms in simp)
  show ?thesis by (simp only: comma_point_sector_requests_def prod.case congruent)
qed

definition comma_cycle_round_requests :: "comma_point_cycle_proposal \<Rightarrow> (nat \<times> comma_finite_position) list" where
  "comma_cycle_round_requests rows = concat (map (\<lambda>(q,crossings,digit).
    comma_point_round_requests (snd (snd q)) (comma_finite_initial q) crossings) rows)"

definition comma_cycle_sector_requests :: "comma_point_cycle_proposal \<Rightarrow> (nat \<times> comma_finite_position) list" where
  "comma_cycle_sector_requests rows = concat (map comma_point_sector_requests (comma_cycle_round_requests rows))"

lemma comma_cycle_round_requests_bounded:
  "length (comma_cycle_round_requests rows) \<le> length rows + sum_list (map (\<lambda>(q,n,digit). n) rows)"
  unfolding comma_cycle_round_requests_def
proof (induction rows)
  case Nil
  then show ?case by simp
next
  case (Cons row rows)
  obtain q n digit where row: "row = (q,n,digit)" by (cases row) auto
  have bound: "length (comma_point_round_requests (snd (snd q)) (comma_finite_initial q) n) \<le> Suc n"
    by (rule comma_point_round_requests_bounded)
  show ?case using Cons.IH bound by (simp only: row list.map concat.simps length_append
    length_Cons sum_list.Cons prod.case; arith)
qed

lemma comma_actual_cycle_round_requests_bounded:
  "length (comma_cycle_round_requests comma_source_live_cycle_candidate) \<le> 1238"
  using comma_cycle_round_requests_bounded[of comma_source_live_cycle_candidate]
    comma_source_live_cycle_candidate_shape by simp

lemma comma_actual_cycle_point_trace_requests_complete:
  assumes member: "(row,following) \<in> set (zip comma_source_live_cycle_candidate
      (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
  obtains q n digit where "row = (q,n,digit)"
    "comma_source_point_trace (snd (snd q)) (comma_finite_initial q) n (Comma_Terminal_Fork digit)"
    "length (comma_point_round_requests (snd (snd q)) (comma_finite_initial q) n) = Suc n"
proof -
  obtain q n digit where row: "row=(q,n,digit)" by (cases row) auto
  have step: "comma_point_cycle_step row following"
    using comma_source_live_cycle_checked member
    by (auto simp: comma_point_cycle_trace_obligations_def list_all_iff)
  have trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q) n (Comma_Terminal_Fork digit)"
    using step row by (simp add: comma_point_cycle_step_def Let_def)
  show thesis by (rule that[OF row trace comma_point_trace_round_requests_complete[OF trace]])
qed

ML \<open>
  val checked = @{thms comma_point_round_requests_bounded comma_point_trace_round_requests_complete
    comma_point_trace_round_requests_admitted
    comma_point_sector_requests_phase_transport comma_cycle_round_requests_bounded comma_actual_cycle_round_requests_bounded
    comma_actual_cycle_point_trace_requests_complete};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle writer requests"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
