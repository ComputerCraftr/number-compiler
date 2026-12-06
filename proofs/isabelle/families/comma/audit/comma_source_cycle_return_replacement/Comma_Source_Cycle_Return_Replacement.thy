theory Comma_Source_Cycle_Return_Replacement
  imports Comma_Source_Entry_Release.Comma_Ordered_Cycle_Path
begin

text \<open>A physical return bound follows from the checked ordered source
cycle and positive literal duration of each checked edge. No legacy return
trace or finite-run executor supplies the source authority.\<close>

lemma comma_checked_cycle_ordered_prefix_bounded:
  assumes checked: "comma_point_cycle_trace_obligations rows"
    and nonempty: "rows \<noteq> []"
    and count: "j \<le> length rows"
    and exponent: "5 \<le> p"
    and phase: "snd (snd (row_state (hd rows))) = p mod 924"
  shows "\<exists>duration\<ge>j. comma_literal_path duration (comma_boundary_value (row_state (hd rows)) p)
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
  obtain duration where lower: "j\<le>duration" and path:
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
  obtain step where positive: "0<step" and step:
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
  have bound: "Suc j \<le> duration+step" using lower positive by arith
  show ?case using joined ph' following sums bound
    by (simp add: row_state_def add.assoc; blast)
qed


lemma comma_source_cycle_wrap_bounded:
  assumes exponent: "5 \<le> p" and phase: "p mod 924 = 10"
  shows "\<exists>duration\<ge>314. comma_literal_path duration
    (comma_boundary_value (Comma_N,2,10) p)
    (comma_boundary_value (Comma_N,2,10) (p+924))"
proof -
  have ne: "comma_source_live_cycle_candidate \<noteq> []"
    using comma_source_live_cycle_candidate_shape(1) by auto
  have ph: "snd (snd (row_state (hd comma_source_live_cycle_candidate))) = p mod 924"
    using concrete_cycle_shape(1) phase by simp
  note ordered = comma_checked_cycle_ordered_prefix_bounded
    [OF comma_source_live_cycle_checked ne order_refl exponent ph]
  show ?thesis using ordered ne concrete_cycle_shape comma_source_live_cycle_candidate_shape(1)
    by (auto simp add: hd_conv_nth)
qed

theorem comma_source_cycle_ray_returns_bounded:
  "\<exists>weight\<ge>k*314. comma_literal_path weight
    (comma_boundary_value (Comma_N,2,10) 10)
    (comma_boundary_value (Comma_N,2,10) (10+k*924))"
proof (induction k)
  case 0
  then show ?case by (auto intro: comma_literal_path.zero)
next
  case (Suc k)
  obtain a where lower: "k*314\<le>a" and path:
    "comma_literal_path a (comma_boundary_value (Comma_N,2,10) 10)
      (comma_boundary_value (Comma_N,2,10) (10+k*924))"
    using Suc.IH by blast
  have exp: "5\<le>10+k*924" by simp
  have phase: "(10+k*924) mod 924=10" by simp
  obtain b where bound: "314\<le>b" and tail:
    "comma_literal_path b (comma_boundary_value (Comma_N,2,10) (10+k*924))
      (comma_boundary_value (Comma_N,2,10) ((10+k*924)+924))"
    using comma_source_cycle_wrap_bounded[OF exp phase] by blast
  have joined: "comma_literal_path (a+b) (comma_boundary_value (Comma_N,2,10) 10)
      (comma_boundary_value (Comma_N,2,10) (10+Suc k*924))"
    using comma_literal_path_append[OF path tail] by (simp add: algebra_simps)
  have "Suc k*314\<le>a+b" using lower bound by (simp add: algebra_simps; arith)
  then show ?case using joined by blast
qed

ML \<open>
  val checked = @{thms comma_checked_cycle_ordered_prefix_bounded
    comma_source_cycle_wrap_bounded comma_source_cycle_ray_returns_bounded};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued bounded cycle return"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
