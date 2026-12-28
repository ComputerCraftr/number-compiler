theory Comma_Symbolic_Source_Live_Cycle_Candidate
  imports Comma_Symbolic_Source_Point_Trace.Comma_Symbolic_Source_Point_Trace
begin

text \<open>This is an untrusted candidate generated from the finite source graph. The arithmetic checks below do not certify any source action,
edge, closed set, or infinite continuation. Source point traces must be
proved independently for each listed entry.\<close>

type_synonym comma_point_cycle_proposal = "(comma_boundary_state \<times> nat \<times> nat) list"

text \<open>Executable proposal controls are a serialization of the existing
source functions. Their output is untrusted; the independent source-point
issuer checks the resulting 314 edges.\<close>

fun comma_cycle_encode_position :: "comma_finite_position \<Rightarrow> integer list" where
  "comma_cycle_encode_position (Comma_Entry f delta x) =
    [0,integer_of_nat f,integer_of_nat delta,integer_of_nat x]"
| "comma_cycle_encode_position (Comma_Near f delta x) =
    [1,integer_of_nat f,integer_of_nat delta,integer_of_nat x]"

definition comma_cycle_proposal_initial :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list" where
  "comma_cycle_proposal_initial kind digit phase =
    comma_cycle_encode_position (comma_finite_initial
      (if kind = 0 then Comma_N else Comma_Z,nat_of_integer digit,nat_of_integer phase))"

definition comma_cycle_proposal_move ::
  "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list" where
  "comma_cycle_proposal_move phase tag f delta x =
    (let source = (if tag=0 then Comma_Entry (nat_of_integer f) (nat_of_integer delta) (nat_of_integer x)
      else Comma_Near (nat_of_integer f) (nat_of_integer delta) (nat_of_integer x)) in
     case comma_fast_step (nat_of_integer phase) source of
       Comma_Next target \<Rightarrow> (if comma_round_crossing source target then 1 else 0) #
         comma_cycle_encode_position target
     | Comma_Fork digit terminal_shift \<Rightarrow> [2,integer_of_nat digit,integer_of_nat terminal_shift]
     | Comma_Landmine terminal_shift \<Rightarrow> [3,integer_of_nat terminal_shift]
     | Comma_Invalid \<Rightarrow> [4])"

ML_file "cycle_graph_proposal.ML"
local_setup \<open>Comma_Source_Cycle_Graph.issue\<close>

definition comma_point_cycle_step ::
    "(comma_boundary_state \<times> nat \<times> nat) \<Rightarrow> (comma_boundary_state \<times> nat \<times> nat) \<Rightarrow> bool" where
  "comma_point_cycle_step row following \<longleftrightarrow>
    (let (q,crossings,digit) = row; (next,_,_) = following in
      comma_source_point_trace (snd (snd q)) (comma_finite_initial q) crossings (Comma_Terminal_Fork digit) \<and>
      comma_boundary_valid q \<and> comma_boundary_valid next \<and>
      (fst next = Comma_N \<or> fst next = Comma_Z) \<and>
      fst (snd next) = digit \<and> snd (snd next) = (snd (snd q)+crossings) mod 924)"

definition comma_point_cycle_trace_obligations :: "comma_point_cycle_proposal \<Rightarrow> bool" where
  "comma_point_cycle_trace_obligations rows \<longleftrightarrow> rows \<noteq> [] \<and>
    list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip rows (tl rows @ [hd rows]))"

lemma comma_point_cycle_pairs_nil:
  "list_all (\<lambda>(row,following). comma_point_cycle_step row following) []"
  by simp

lemma comma_point_cycle_pairs_cons:
  assumes "comma_point_cycle_step row following"
    and "list_all (\<lambda>(row,following). comma_point_cycle_step row following) rest"
  shows "list_all (\<lambda>(row,following). comma_point_cycle_step row following) ((row,following)#rest)"
  using assms by simp

lemma comma_point_cycle_obligations_from_pairs:
  assumes "rows \<noteq> []" "pairs = zip rows (tl rows @ [hd rows])"
    "list_all (\<lambda>(row,following). comma_point_cycle_step row following) pairs"
  shows "comma_point_cycle_trace_obligations rows"
  using assms by (simp add: comma_point_cycle_trace_obligations_def)

lemma comma_source_live_cycle_candidate_shape:
  "length comma_source_live_cycle_candidate = 314"
  "hd comma_source_live_cycle_candidate = ((Comma_N,2,10),2,7)"
  "sum_list (map (\<lambda>(_,crossings,_). crossings) comma_source_live_cycle_candidate) = 924"
  by (simp_all add: comma_source_live_cycle_candidate_def)

ML \<open>
  val checked = @{thms comma_source_live_cycle_candidate_shape comma_point_cycle_pairs_nil
    comma_point_cycle_pairs_cons comma_point_cycle_obligations_from_pairs};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Untrusted source cycle proposal shape"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
