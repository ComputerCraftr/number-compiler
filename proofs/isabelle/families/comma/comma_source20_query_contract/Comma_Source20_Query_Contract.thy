theory Comma_Source20_Query_Contract
  imports Comma_Marker_Stream_Unique.Comma_Marker_Stream_Unique
    Comma_Symbolic_Source_Cycle_Witness.Comma_Symbolic_Source_Cycle_Witness
    Comma_Source_Action_Writer_Bridge.Comma_Source_Round_Writer
begin

text \<open>The exact index is a literal edge count: index zero is 20. The
unique stream and weighted prefix below specify a query result; they do not
by themselves admit a runtime artifact or prove an implementation correct.\<close>

definition comma_source20_stream :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "comma_source20_stream stream \<longleftrightarrow>
    stream 0=20 \<and> (\<forall>i. comma_child (stream i) (stream (Suc i)))"

definition comma_source20_exact_query :: "nat \<Rightarrow> nat" where
  "comma_source20_exact_query index = (THE result. \<exists>stream. comma_source20_stream stream \<and> stream index=result)"

lemma comma_source20_stream_exists:
  "\<exists>stream. comma_source20_stream stream"
proof -
  have live: "comma_literal_unbounded 20"
    by (rule comma_literal_unbounded_prefix[OF comma_source20_symbolic_north_literal_path
      comma_source20_north_source_live])
  show ?thesis using comma_literal_unbounded_infinite_path[OF live]
    by (auto simp: comma_source20_stream_def)
qed

lemma comma_source20_exact_query_stream:
  assumes "comma_source20_stream stream"
  shows "comma_source20_exact_query index = stream index"
unfolding comma_source20_exact_query_def
proof (rule the_equality)
  show "\<exists>path. comma_source20_stream path \<and> path index = stream index"
    using assms by blast
next
  fix result assume "\<exists>path. comma_source20_stream path \<and> path index=result"
  then obtain path where path: "comma_source20_stream path" "path index=result" by blast
  have "path index=stream index"
    by (rule comma_source20_actual_infinite_streams_unique)
      (use path assms in \<open>auto simp: comma_source20_stream_def\<close>)
  then show "result=stream index" using path by simp
qed

theorem comma_source20_exact_query_contract:
  shows "\<exists>!result. \<exists>stream. comma_source20_stream stream \<and> stream index=result"
    and "\<exists>stream. comma_source20_stream stream \<and> stream index=comma_source20_exact_query index"
proof -
  obtain stream where stream: "comma_source20_stream stream" using comma_source20_stream_exists by blast
  have unique: "result=stream index" if "\<exists>path. comma_source20_stream path \<and> path index=result" for result
    using that stream comma_source20_actual_infinite_streams_unique by (auto simp: comma_source20_stream_def)
  show "\<exists>!result. \<exists>stream. comma_source20_stream stream \<and> stream index=result"
  proof (rule ex1I[where a="stream index"])
    show "\<exists>path. comma_source20_stream path \<and> path index=stream index"
      by (rule exI[where x=stream]) (use stream in simp)
    show "result=stream index" if "\<exists>path. comma_source20_stream path \<and> path index=result" for result
      by (rule unique[OF that])
  qed
  have exact: "stream index = comma_source20_exact_query index"
    using comma_source20_exact_query_stream[OF stream, of index] by (rule sym)
  show "\<exists>stream. comma_source20_stream stream \<and> stream index=comma_source20_exact_query index"
    by (rule exI[where x=stream]) (use stream exact in simp)
qed

theorem comma_source20_exact_query_is_stream:
  "comma_source20_stream comma_source20_exact_query"
proof -
  obtain stream where stream: "comma_source20_stream stream" using comma_source20_stream_exists by blast
  have equal: "comma_source20_exact_query i = stream i" for i
    by (rule comma_source20_exact_query_stream[OF stream])
  show ?thesis using stream by (simp add: comma_source20_stream_def equal)
qed

lemma comma_literal_path_extend_infinite:
  assumes prefix: "comma_literal_path n initial target"
    and tail_initial: "tail 0=target"
    and tail_edges: "\<And>i. comma_child (tail i) (tail (Suc i))"
  shows "\<exists>stream. stream 0=initial \<and> stream n=target \<and>
    (\<forall>i. comma_child (stream i) (stream (Suc i)))"
  using prefix tail_initial tail_edges
proof (induction arbitrary: tail rule: comma_literal_path.induct)
  case (zero k)
  show ?case by (rule exI[where x=tail]) (use zero.prems in auto)
next
  case (step k successor n target)
  obtain rest where initial: "rest 0=successor" and endpoint: "rest n=target"
    and edges: "\<And>i. comma_child (rest i) (rest (Suc i))"
    using step.IH step.prems by blast
  let ?stream = "\<lambda>i. case i of 0 \<Rightarrow> k | Suc j \<Rightarrow> rest j"
  have edge: "comma_child (?stream i) (?stream (Suc i))" for i
    using step.hyps(1) initial edges by (cases i) auto
  show ?case by (rule exI[where x="?stream"]) (use endpoint edge in auto)
qed

theorem comma_source20_query_checked_live_prefix:
  assumes path: "comma_literal_path index 20 result" and live: "comma_literal_unbounded result"
  shows "comma_source20_exact_query index=result"
proof -
  obtain tail where tail: "tail 0=result" "\<And>i. comma_child (tail i) (tail (Suc i))"
    using comma_literal_unbounded_infinite_path[OF live] by blast
  obtain stream where stream: "stream 0=20" "stream index=result"
    "\<And>i. comma_child (stream i) (stream (Suc i))"
    using comma_literal_path_extend_infinite[OF path tail] by blast
  have "comma_source20_stream stream" using stream by (simp add: comma_source20_stream_def)
  then show ?thesis using comma_source20_exact_query_stream[of stream index] stream by simp
qed

lemma comma_source20_query_prefix_path:
  assumes bound: "index \<le> 412987858" and path: "comma_literal_path index 20 result"
  shows "comma_source20_exact_query index=result"
proof -
  obtain stream where stream: "comma_source20_stream stream" using comma_source20_stream_exists by blast
  obtain middle where unique: "comma_unique_literal_path index 20 middle"
    using comma_unique_literal_path_prefix[OF comma_source20_symbolic_prelude_unique bound] by blast
  have candidate: "result=middle" by (rule comma_unique_literal_path_endpoint[OF unique path])
  have actual: "comma_literal_path index 20 (stream index)"
    using stream comma_infinite_literal_prefix[where path=stream and n=index]
    by (auto simp: comma_source20_stream_def)
  have "stream index=middle" by (rule comma_unique_literal_path_endpoint[OF unique actual])
  with candidate comma_source20_exact_query_stream[OF stream, of index] show ?thesis by simp
qed

theorem comma_source20_query_first_fork:
  "comma_source20_exact_query 0 = 20"
  "comma_source20_exact_query 412987858 = 19999999918"
  "comma_source20_exact_query 412987859 = 19999999999"
proof -
  obtain stream where stream: "comma_source20_stream stream" using comma_source20_stream_exists by blast
  show "comma_source20_exact_query 0 = 20"
    using stream comma_source20_exact_query_stream[OF stream, of 0] by (simp add: comma_source20_stream_def)
  show "comma_source20_exact_query 412987858 = 19999999918"
    by (rule comma_source20_query_prefix_path) (use comma_unique_literal_path_literal[OF comma_source20_symbolic_prelude_unique] in auto)
  have "stream 412987859 = 19999999999"
    by (rule comma_source20_symbolic_first_choice) (use stream comma_source20_zero2_marker_rejected in \<open>auto simp: comma_source20_stream_def\<close>)
  then show "comma_source20_exact_query 412987859 = 19999999999"
    using comma_source20_exact_query_stream[OF stream, of 412987859] by simp
qed

lemma comma_unique_path_before_endpoint_single_child:
  assumes unique: "comma_unique_literal_path steps initial endpoint"
    and bound: "index < steps" and prefix: "comma_literal_path index initial result"
  shows "\<exists>!child. comma_child result child"
  using unique bound prefix
proof (induction arbitrary: index result rule: comma_unique_literal_path.induct)
  case (zero k)
  then show ?case by simp
next
  case (step k successor steps endpoint)
  show ?case
  proof (cases index)
    case 0
    have result: "result=k" using step.prems(2) 0 by (cases rule: comma_literal_path.cases) auto
    have edge: "comma_child k successor" using step.hyps(1)[where v=successor] by simp
    have only: "\<And>c. comma_child k c \<Longrightarrow> c=successor" using step.hyps(1) by simp
    show ?thesis unfolding result
      apply (rule ex1I[where a=successor])
       apply (rule edge)
      by (rule only)
  next
    case (Suc j)
    obtain first where first: "comma_child k first" "comma_literal_path j first result"
      using step.prems(2) Suc by (cases rule: comma_literal_path.cases) auto
    have "first=successor" using step.hyps(1) first(1) by blast
    moreover have "j < steps" using step.prems(1) Suc by simp
    ultimately show ?thesis using step.IH first(2) by blast
  qed
qed

theorem comma_source20_first_fork_exact:
  shows "\<And>i. i < 412987858 \<Longrightarrow> \<exists>!child. comma_child (comma_source20_exact_query i) child"
    and "comma_child (comma_source20_exact_query 412987858) child \<longleftrightarrow>
      child=19999999999 \<or> child=20000000000"
proof -
  fix i :: nat assume bound: "i < 412987858"
  obtain stream where stream: "comma_source20_stream stream" using comma_source20_stream_exists by blast
  have path: "comma_literal_path i 20 (stream i)"
    using stream comma_infinite_literal_prefix[where path=stream and n=i]
    by (auto simp: comma_source20_stream_def)
  have "\<exists>!child. comma_child (stream i) child"
    by (rule comma_unique_path_before_endpoint_single_child[OF comma_source20_symbolic_prelude_unique bound path])
  then show "\<exists>!child. comma_child (comma_source20_exact_query i) child"
    using comma_source20_exact_query_stream[OF stream, of i] by simp
next
  show "comma_child (comma_source20_exact_query 412987858) child \<longleftrightarrow>
      child=19999999999 \<or> child=20000000000"
    by (simp add: comma_source20_query_first_fork comma_source20_first_fork_children)
qed

theorem comma_source20_weighted_writer_query:
  assumes sound: "comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted writer"
    and state: "comma_source_writer_admitted state"
    and source: "comma_source_writer_value state = comma_source20_exact_query base"
    and unique: "comma_unique_literal_path (comma_writer_duration writer state)
      (comma_source_writer_value state) endpoint"
    and cut: "i \<le> comma_writer_duration writer state"
  shows "comma_source20_exact_query (base+i) = comma_writer_point writer state i"
    and "comma_literal_path (comma_writer_duration writer state-i)
      (comma_writer_point writer state i) (comma_source_writer_value (comma_writer_advance writer state))"
proof -
  obtain stream where stream: "comma_source20_stream stream" using comma_source20_stream_exists by blast
  let ?tail = "\<lambda>j. stream (base+j)"
  have initial: "?tail 0 = comma_source_writer_value state"
    using comma_source20_exact_query_stream[OF stream, of base] source by simp
  have tail_edges: "comma_child (?tail j) (?tail (Suc j))" for j
    using stream by (auto simp: comma_source20_stream_def)
  have actual: "comma_literal_path i (comma_source_writer_value state) (?tail i)"
    using comma_infinite_literal_prefix[where path="?tail" and n=i, OF tail_edges] initial by simp
  obtain middle where prefix: "comma_unique_literal_path i (comma_source_writer_value state) middle"
    using comma_unique_literal_path_prefix[OF unique cut] by blast
  note cuts = comma_symbolic_writer_checked_cut[OF sound state cut]
  have computed: "comma_writer_point writer state i = middle"
    by (rule comma_unique_literal_path_endpoint[OF prefix cuts(1)])
  have streamed: "?tail i = middle"
    by (rule comma_unique_literal_path_endpoint[OF prefix actual])
  show "comma_source20_exact_query (base+i) = comma_writer_point writer state i"
    using comma_source20_exact_query_stream[OF stream, of "base+i"] computed streamed by simp
  show "comma_literal_path (comma_writer_duration writer state-i)
      (comma_writer_point writer state i) (comma_source_writer_value (comma_writer_advance writer state))"
    by (rule cuts(2))
qed

theorem comma_source20_checked_weighted_prefix_query:
  assumes sound: "comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted writer"
    and state: "comma_source_writer_admitted state"
    and prefix: "comma_literal_path base 20 (comma_source_writer_value state)"
    and future: "comma_literal_unbounded (comma_source_writer_value (comma_writer_advance writer state))"
    and cut: "i \<le> comma_writer_duration writer state"
  shows "comma_source20_exact_query (base+i) = comma_writer_point writer state i"
    and "comma_literal_path (comma_writer_duration writer state-i)
      (comma_writer_point writer state i) (comma_source_writer_value (comma_writer_advance writer state))"
proof -
  note cuts = comma_symbolic_writer_checked_cut[OF sound state cut]
  have path: "comma_literal_path (base+i) 20 (comma_writer_point writer state i)"
    by (rule comma_literal_path_append[OF prefix cuts(1)])
  have live: "comma_literal_unbounded (comma_writer_point writer state i)"
    by (rule comma_literal_unbounded_prefix[OF cuts(2) future])
  show "comma_source20_exact_query (base+i) = comma_writer_point writer state i"
    by (rule comma_source20_query_checked_live_prefix[OF path live])
  show "comma_literal_path (comma_writer_duration writer state-i)
      (comma_writer_point writer state i) (comma_source_writer_value (comma_writer_advance writer state))"
    by (rule cuts(2))
qed

definition comma_source20_one_based_query :: "nat \<Rightarrow> nat" where
  "comma_source20_one_based_query index = comma_source20_exact_query (index-1)"

lemma comma_source20_one_based_indices:
  "comma_source20_one_based_query 1 = 20"
  "comma_source20_one_based_query 412987859 = 19999999918"
  "comma_source20_one_based_query 412987860 = 19999999999"
  by (simp_all add: comma_source20_one_based_query_def comma_source20_query_first_fork)

ML \<open>
  val checked = @{thms comma_source20_stream_exists comma_source20_exact_query_stream
    comma_source20_exact_query_contract comma_source20_exact_query_is_stream comma_literal_path_extend_infinite
    comma_source20_query_checked_live_prefix comma_source20_query_prefix_path
    comma_source20_query_first_fork comma_unique_path_before_endpoint_single_child
    comma_source20_first_fork_exact comma_source20_weighted_writer_query
    comma_source20_checked_weighted_prefix_query comma_source20_one_based_indices};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source20 query contract"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
