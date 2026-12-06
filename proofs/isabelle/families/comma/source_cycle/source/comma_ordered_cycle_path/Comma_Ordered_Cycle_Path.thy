theory Comma_Ordered_Cycle_Path
  imports Comma_Source20_Query_Contract.Comma_Source20_Query_Contract
begin

definition row_state where "row_state row = fst row"
definition row_cross where "row_cross row = fst (snd row)"

lemma checked_cycle_nth_edge:
  assumes checked: "comma_point_cycle_trace_obligations rows"
      and index: "i < length rows"
  shows "comma_point_cycle_step (rows ! i) (rows ! (Suc i mod length rows))"
proof -
  have ne: "rows \<noteq> []" and all:
    "list_all (\<lambda>(x,y). comma_point_cycle_step x y) (zip rows (tl rows @ [hd rows]))"
    using checked by (auto simp: comma_point_cycle_trace_obligations_def)
  have length_tail: "length (tl rows @ [hd rows]) = length rows" using ne by simp
  have nth_tail: "(tl rows @ [hd rows]) ! i = rows ! (Suc i mod length rows)"
  proof (cases "Suc i < length rows")
    case True
    then have "i < length (tl rows)" using ne by simp
    with True show ?thesis by (simp add: nth_append nth_tl)
  next
    case False
    have last: "Suc i = length rows" using index False by arith
    have idx: "i = length (tl rows)" using ne last by simp
    have zero: "Suc i mod length rows = 0" using last by simp
    have head: "hd rows = rows ! 0" by (rule hd_conv_nth[OF ne])
    show ?thesis using idx zero head by (simp add: nth_append)
  qed
  have member: "(rows ! i, (tl rows @ [hd rows]) ! i) \<in> set (zip rows (tl rows @ [hd rows]))"
    using index length_tail by (metis length_zip min.idem nth_mem nth_zip)
  show ?thesis using all member nth_tail by (auto simp: list_all_iff)
qed

lemma checked_cycle_ordered_prefix:
  assumes checked: "comma_point_cycle_trace_obligations rows"
    and nonempty: "rows \<noteq> []"
    and count: "j \<le> length rows"
    and exponent: "5 \<le> p"
    and phase: "snd (snd (row_state (hd rows))) = p mod 924"
  shows "\<exists>duration. comma_literal_path duration (comma_boundary_value (row_state (hd rows)) p)
     (comma_boundary_value (row_state (rows ! (j mod length rows)))
       (p + sum_list (map row_cross (take j rows)))) \<and>
     snd (snd (row_state (rows ! (j mod length rows)))) =
       (p + sum_list (map row_cross (take j rows))) mod 924"
  using count
proof (induction j)
  case 0
  have len: "0 < length rows" using nonempty by simp
  show ?case using phase len nonempty
    by (simp add: hd_conv_nth; meson comma_literal_path.zero)
next
  case (Suc j)
  have index: "j < length rows" using Suc.prems(1) by simp
  obtain duration where path:
    "comma_literal_path duration (comma_boundary_value (row_state (hd rows)) p)
      (comma_boundary_value (row_state (rows ! (j mod length rows)))
        (p + sum_list (map row_cross (take j rows))))"
    and curr_phase: "snd (snd (row_state (rows ! (j mod length rows)))) =
      (p + sum_list (map row_cross (take j rows))) mod 924"
    using Suc.IH Suc.prems by auto
  obtain q n d where row: "rows ! j = (q,n,d)" by (cases "rows ! j"; auto)
  obtain q' n' d' where following: "rows ! (Suc j mod length rows) = (q',n',d')"
    by (cases "rows ! (Suc j mod length rows)"; auto)
  have edge: "comma_point_cycle_step (q,n,d) (q',n',d')"
    using checked_cycle_nth_edge[OF checked index] row following by simp
  have exp: "5 \<le> p + sum_list (map row_cross (take j rows))" using exponent by simp
  have ph: "snd (snd q) = (p + sum_list (map row_cross (take j rows))) mod 924"
    using curr_phase index row by (simp add: row_state_def)
  obtain step where step:
    "comma_literal_path step (comma_boundary_value q (p + sum_list (map row_cross (take j rows))))
       (comma_boundary_value q' ((p + sum_list (map row_cross (take j rows))) + n))"
    and ph': "snd (snd q') = ((p + sum_list (map row_cross (take j rows))) + n) mod 924"
    using comma_point_cycle_step_physical[OF edge exp ph] by blast
  have sums: "sum_list (map row_cross (take (Suc j) rows)) = sum_list (map row_cross (take j rows)) + n"
    using index row by (simp add: take_Suc_conv_app_nth row_cross_def)
  have path_q: "comma_literal_path duration (comma_boundary_value (row_state (hd rows)) p)
      (comma_boundary_value q (p + sum_list (map row_cross (take j rows))))"
    using path index row by (simp add: row_state_def)
  note joined = comma_literal_path_append[OF path_q step]
  show ?case using joined ph' following sums
    by (simp add: row_state_def add.assoc; blast)
qed

lemma concrete_cycle_shape:
  "row_state (hd comma_source_live_cycle_candidate) = (Comma_N,2,10)"
  "row_state (comma_source_live_cycle_candidate ! 313) = (Comma_Z,8,1)"
  "sum_list (map row_cross (take 313 comma_source_live_cycle_candidate)) = 915"
  "sum_list (map row_cross comma_source_live_cycle_candidate) = 924"
  by (simp_all add: comma_source_live_cycle_candidate_def row_state_def row_cross_def)

lemma concrete_cycle_prefix:
  assumes exponent: "5 \<le> p" and phase: "p mod 924 = 10"
  shows "\<exists>duration. comma_literal_path duration (comma_boundary_value (Comma_N,2,10) p)
      (comma_boundary_value (Comma_Z,8,1) (p+915))"
proof -
  have ne: "comma_source_live_cycle_candidate \<noteq> []"
    using comma_source_live_cycle_candidate_shape(1) by auto
  have cnt: "313 \<le> length comma_source_live_cycle_candidate"
    using comma_source_live_cycle_candidate_shape(1) by simp
  have ph: "snd (snd (row_state (hd comma_source_live_cycle_candidate))) = p mod 924"
    using concrete_cycle_shape(1) phase by simp
  have bound: "313 mod length comma_source_live_cycle_candidate = 313"
    using comma_source_live_cycle_candidate_shape(1) by simp
  have extracted: "\<exists>duration. comma_literal_path duration
      (comma_boundary_value (row_state (hd comma_source_live_cycle_candidate)) p)
      (comma_boundary_value (row_state (comma_source_live_cycle_candidate ! (313 mod length comma_source_live_cycle_candidate)))
        (p + sum_list (map row_cross (take 313 comma_source_live_cycle_candidate))))"
    using checked_cycle_ordered_prefix[OF comma_source_live_cycle_checked ne cnt exponent ph] by blast
  show ?thesis using extracted
    by (simp only: concrete_cycle_shape(1) bound concrete_cycle_shape(2) concrete_cycle_shape(3))
qed

lemma concrete_cycle_wrap:
  assumes exponent: "5 \<le> p" and phase: "p mod 924 = 10"
  shows "\<exists>duration. comma_literal_path duration (comma_boundary_value (Comma_N,2,10) p)
      (comma_boundary_value (Comma_N,2,10) (p+924))"
proof -
  have ne: "comma_source_live_cycle_candidate \<noteq> []"
    using comma_source_live_cycle_candidate_shape(1) by auto
  have ph: "snd (snd (row_state (hd comma_source_live_cycle_candidate))) = p mod 924"
    using concrete_cycle_shape(1) phase by simp
  note ordered = checked_cycle_ordered_prefix[OF comma_source_live_cycle_checked ne order_refl exponent ph]
  show ?thesis using ordered ne concrete_cycle_shape
    by (simp add: hd_conv_nth)
qed

lemma concrete_cycle_repeat:
  assumes "5 \<le> p" "p mod 924 = 10"
  shows "\<exists>duration. comma_literal_path duration (comma_boundary_value (Comma_N,2,10) p)
      (comma_boundary_value (Comma_N,2,10) (p+924*k))"
proof (induction k)
  case 0
  show ?case by (auto intro: comma_literal_path.zero)
next
  case (Suc k)
  obtain a where a: "comma_literal_path a (comma_boundary_value (Comma_N,2,10) p)
    (comma_boundary_value (Comma_N,2,10) (p+924*k))" using Suc.IH by blast
  have exp: "5 \<le> p+924*k" using assms by simp
  have ph: "(p+924*k) mod 924 = 10" using assms by simp
  obtain b where b: "comma_literal_path b (comma_boundary_value (Comma_N,2,10) (p+924*k))
    (comma_boundary_value (Comma_N,2,10) ((p+924*k)+924))"
    using concrete_cycle_wrap[OF exp ph] by blast
  show ?case using comma_literal_path_append[OF a b] by (simp add: algebra_simps; blast)
qed

theorem source20_reaches_every_Z8_phase1:
  "\<exists>duration. comma_literal_path duration 20
      (comma_boundary_value (Comma_Z,8,1) (925+924*k))"
proof -
  obtain a where a: "comma_literal_path a (comma_boundary_value (Comma_N,2,10) 10)
    (comma_boundary_value (Comma_N,2,10) (10+924*k))"
    using concrete_cycle_repeat[of 10 k] by (auto)
  have exp: "5 \<le> 10+924*k" by simp
  have ph: "(10+924*k) mod 924 = 10" by simp
  obtain b where b: "comma_literal_path b (comma_boundary_value (Comma_N,2,10) (10+924*k))
    (comma_boundary_value (Comma_Z,8,1) ((10+924*k)+915))"
    using concrete_cycle_prefix[OF exp ph] by blast
  have start: "comma_literal_path 412987859 20 (comma_boundary_value (Comma_N,2,10) 10)"
    using comma_source20_symbolic_north_literal_path
    by (simp add: comma_boundary_value_def comma_near_boundary_def)
  note tail = comma_literal_path_append[OF a b]
  note whole = comma_literal_path_append[OF start tail]
  show ?thesis using whole by (simp add: algebra_simps; blast)
qed

lemma concrete_Z8_live:
  assumes "5 \<le> p" "p mod 924 = 1"
  shows "comma_literal_unbounded (comma_boundary_value (Comma_Z,8,1) p)"
proof -
  have member: "((Comma_Z,8,1),9,2) \<in> set comma_source_live_cycle_candidate"
    by (simp add: comma_source_live_cycle_candidate_def)
  show ?thesis
    using comma_point_cycle_trace_unbounded[OF comma_source_live_cycle_checked member assms(1)] assms(2)
    by simp
qed

theorem source20_checked_query_reaches_Z8:
  "\<exists>index. comma_source20_exact_query index = comma_boundary_value (Comma_Z,8,1) (925+924*k)"
proof -
  obtain index where path: "comma_literal_path index 20 (comma_boundary_value (Comma_Z,8,1) (925+924*k))"
    using source20_reaches_every_Z8_phase1 by blast
  have live: "comma_literal_unbounded (comma_boundary_value (Comma_Z,8,1) (925+924*k))"
    by (rule concrete_Z8_live) simp_all
  show ?thesis using comma_source20_query_checked_live_prefix[OF path live] by blast
qed

ML \<open>
  val checked = @{thms checked_cycle_nth_edge checked_cycle_ordered_prefix
    concrete_cycle_shape concrete_cycle_prefix concrete_cycle_wrap concrete_cycle_repeat
    source20_reaches_every_Z8_phase1 concrete_Z8_live source20_checked_query_reaches_Z8};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Comma ordered cycle path used an untrusted proof";
\<close>

end
