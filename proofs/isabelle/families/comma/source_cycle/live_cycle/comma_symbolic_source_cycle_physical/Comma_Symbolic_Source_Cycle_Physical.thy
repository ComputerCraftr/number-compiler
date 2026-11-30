theory Comma_Symbolic_Source_Cycle_Physical
  imports Comma_Symbolic_Source_Live_Cycle_Candidate.Comma_Symbolic_Source_Live_Cycle_Candidate
    Comma_Symbolic_Source_Point_Unique.Comma_Symbolic_Source_Point_Unique
begin

text \<open>Only checked source trace obligations license this physical
construction. The candidate list itself has no liveness authority.\<close>

lemma comma_point_cycle_step_physical:
  assumes step: "comma_point_cycle_step (q,n,digit) (following,m,digit_next)"
    and exponent: "5 \<le> p" and phase: "snd (snd q) = p mod 924"
  obtains duration where
    "0 < duration"
    "comma_literal_path duration (comma_boundary_value q p) (comma_boundary_value following (p+n))"
    "comma_boundary_valid following"
    "snd (snd following) = (p+n) mod 924"
proof -
  obtain kind a r where q: "q = (kind,a,r)" by (cases q; auto)
  obtain next_kind next_a next_r where following: "following = (next_kind,next_a,next_r)" by (cases following; auto)
  have valid: "comma_boundary_valid q" and target: "comma_boundary_valid following"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q) n (Comma_Terminal_Fork digit)"
    and next_digit: "next_a = digit" and next_phase: "next_r = (r+n) mod 924"
    using step by (auto simp: comma_point_cycle_step_def Let_def q following)
  obtain first endpoint where path: "comma_unique_literal_path first (comma_boundary_value q p) endpoint"
    and children: "\<And>v. comma_child endpoint v \<longleftrightarrow>
      (v = comma_near_boundary digit (p+n) \<or> v = comma_zero_boundary digit (p+n))"
  proof (rule comma_source_point_boundary_terminal[OF valid exponent phase trace])
    fix first endpoint
    assume path: "comma_unique_literal_path first (comma_boundary_value q p) endpoint"
      and receipt: "\<And>v. comma_child endpoint v \<longleftrightarrow>
        (case Comma_Terminal_Fork digit of Comma_Terminal_Fork a \<Rightarrow>
          v = comma_near_boundary a (p+n) \<or> v = comma_zero_boundary a (p+n)
        | Comma_Terminal_Landmine \<Rightarrow> False)"
    have children: "comma_child endpoint v \<longleftrightarrow>
      (v = comma_near_boundary digit (p+n) \<or> v = comma_zero_boundary digit (p+n))" for v
      using receipt[of v] by simp
    show thesis by (rule that[OF path children])
  qed
  have edge: "comma_child endpoint (comma_boundary_value following (p+n))"
    using children[of "comma_boundary_value following (p+n)"] next_digit
    by (cases next_kind) (simp_all add: following comma_boundary_value_def
      comma_near_boundary_def comma_zero_boundary_def)
  have literal: "comma_literal_path (Suc first) (comma_boundary_value q p) (comma_boundary_value following (p+n))"
    by (rule comma_literal_path_snoc[OF comma_unique_literal_path_literal[OF path] edge])
  have target_phase: "snd (snd following) = (p+n) mod 924"
    using next_phase phase by (simp add: q following mod_add_left_eq)
  show thesis by (rule that[of "Suc first"]) (use literal target target_phase in auto)
qed

lemma comma_point_cycle_zip_successor:
  assumes nonempty: "rows \<noteq> []" and member: "row \<in> set rows"
  obtains following where "following \<in> set rows" "(row,following) \<in> set (zip rows (tl rows @ [hd rows]))"
proof -
  obtain i where i: "i < length rows" "rows ! i = row"
    using member by (auto simp: in_set_conv_nth)
  let ?j = "Suc i mod length rows"
  have positive: "0 < length rows" using nonempty by simp
  have j: "?j < length rows" using positive by simp
  have len: "length (tl rows @ [hd rows]) = length rows" using nonempty by simp
  have selected: "(tl rows @ [hd rows]) ! i = rows ! ?j"
  proof (cases "Suc i < length rows")
    case True
    then have "i < length (tl rows)" using nonempty by simp
    with True show ?thesis by (simp add: nth_append nth_tl)
  next
    case False
    have last: "Suc i = length rows" using i False by arith
    have index: "i = length (tl rows)" using nonempty last by simp
    have zero: "?j = 0" using last positive by simp
    have hd: "hd rows = rows ! 0" by (rule hd_conv_nth[OF nonempty])
    show ?thesis using index zero hd by (simp add: nth_append)
  qed
  have zip_bound: "i < length (zip rows (tl rows @ [hd rows]))" using i len by simp
  have zip_nth: "zip rows (tl rows @ [hd rows]) ! i = (row,rows ! ?j)"
    using i len selected by (simp add: nth_zip)
  have pair: "(row,rows ! ?j) \<in> set (zip rows (tl rows @ [hd rows]))"
    using nth_mem[OF zip_bound] zip_nth by simp
  have following: "rows ! ?j \<in> set rows" using j by (simp add: nth_mem)
  show thesis by (rule that[OF following pair])
qed

theorem comma_point_cycle_trace_unbounded:
  assumes checked: "comma_point_cycle_trace_obligations rows"
    and member: "(q,n,digit) \<in> set rows"
    and exponent: "5 \<le> p" and phase: "snd (snd q) = p mod 924"
  shows "comma_literal_unbounded (comma_boundary_value q p)"
proof -
  have nonempty: "rows \<noteq> []" and all:
    "list_all (\<lambda>(row,following). comma_point_cycle_step row following) (zip rows (tl rows @ [hd rows]))"
    using checked by (simp_all add: comma_point_cycle_trace_obligations_def)
  have paths: "\<exists>duration\<ge>bound. \<exists>target_value.
      comma_literal_path duration (comma_boundary_value q p) target_value"
    if member: "(q,n,digit) \<in> set rows" and exponent: "5 \<le> p"
      and phase: "snd (snd q) = p mod 924" for q n digit p bound
    using member exponent phase
  proof (induction bound arbitrary: q n digit p)
    case 0
    show ?case by (auto intro: comma_literal_path.zero)
  next
    case (Suc bound)
    obtain following where next_member: "following \<in> set rows"
      and pair: "((q,n,digit),following) \<in> set (zip rows (tl rows @ [hd rows]))"
      by (rule comma_point_cycle_zip_successor[OF nonempty Suc.prems(1)]) blast
    obtain q' n' digit' where following: "following = (q',n',digit')" by (cases following; auto)
    have step: "comma_point_cycle_step (q,n,digit) (q',n',digit')"
      using all pair by (auto simp: list_all_iff following)
    obtain first where positive: "0 < first"
      and head: "comma_literal_path first (comma_boundary_value q p) (comma_boundary_value q' (p+n))"
      and next_phase: "snd (snd q') = (p+n) mod 924"
      using comma_point_cycle_step_physical[OF step Suc.prems(2,3)] by blast
    have next_exp: "5 \<le> p+n" using Suc.prems(2) by simp
    obtain rest target_value where length: "bound \<le> rest"
      and tail: "comma_literal_path rest (comma_boundary_value q' (p+n)) target_value"
      using Suc.IH[OF _ next_exp next_phase] next_member following by blast
    have "Suc bound \<le> first+rest" using length positive by arith
    then show ?case using comma_literal_path_append[OF head tail] by blast
  qed
  show ?thesis unfolding comma_literal_unbounded_def by (intro allI; rule paths[OF member exponent phase])
qed

theorem comma_source20_live_from_checked_cycle:
  assumes checked: "comma_point_cycle_trace_obligations comma_source_live_cycle_candidate"
  shows "comma_literal_unbounded 19999999999"
proof -
  have nonempty: "comma_source_live_cycle_candidate \<noteq> []"
    using comma_source_live_cycle_candidate_shape(1) by auto
  have member: "((Comma_N,2,10),2,7) \<in> set comma_source_live_cycle_candidate"
    using hd_in_set[OF nonempty] comma_source_live_cycle_candidate_shape(2) by simp
  note alive = comma_point_cycle_trace_unbounded[OF checked member, where p=10]
  show ?thesis using alive by (simp add: comma_boundary_value_def comma_near_boundary_def)
qed

ML \<open>
  val checked = @{thms comma_point_cycle_step_physical comma_point_cycle_zip_successor
    comma_point_cycle_trace_unbounded comma_source20_live_from_checked_cycle};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Checked physical source cycle"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
