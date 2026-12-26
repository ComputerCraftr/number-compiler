theory Double_Reverse_Seed196_Anchor_Lift
  imports Double_Reverse_Seed196_Terminal_Cover.Double_Reverse_Seed196_Terminal_Cover
    Double_Reverse_Seed196_Five_Projection.Double_Reverse_Seed196_Five_Projection
begin

text \<open>Projection generally loses correlations. The inverse below is
valid only when every compatible pair of projected neighbours reconstructs
a five-cell word admitted by the corresponding original bucket.\<close>

definition rail5_local_join_complete where
  "rail5_local_join_complete buckets \<longleftrightarrow>
    list_all (\<lambda>i. \<forall>u \<in> rail5_project4 buckets ! i.
      \<forall>v \<in> rail5_project4 buckets ! Suc i.
        tl u = take 3 v \<longrightarrow> u @ [last v] \<in> buckets ! i) [0..<13]"

lemma rail5_project4_cover_inverse:
  assumes complete: "rail5_local_join_complete buckets"
    and admitted: "xs \<in> seed196_cover (rail5_project4 buckets)"
  shows "xs \<in> rail5_cover17 buckets"
proof -
  have len: "length xs = 17" and windows:
    "\<And>i. i < 14 \<Longrightarrow> take 4 (drop i xs) \<in> rail5_project4 buckets ! i"
    using admitted unfolding seed196_cover_def by auto
  have compatible: "\<And>i u v. i < 13 \<Longrightarrow>
      u \<in> rail5_project4 buckets ! i \<Longrightarrow>
      v \<in> rail5_project4 buckets ! Suc i \<Longrightarrow>
      tl u = take 3 v \<Longrightarrow> u @ [last v] \<in> buckets ! i"
    using complete unfolding rail5_local_join_complete_def list_all_iff by auto
  have five: "take 5 (drop i xs) \<in> buckets ! i" if ix: "i < 13" for i
  proof -
    let ?u = "take 4 (drop i xs)"
    let ?v = "take 4 (drop (Suc i) xs)"
    have next_ix: "Suc i < 14" using ix by arith
    have left: "?u \<in> rail5_project4 buckets ! i"
      by (rule windows) (use ix in arith)
    have right: "?v \<in> rail5_project4 buckets ! Suc i"
      by (rule windows[OF next_ix])
    have overlap: "tl ?u = take 3 ?v"
      by (rule rail4_overlap)
    have enough: "4 < length (drop i xs)" using len ix by simp
    have tail_len: "length ?v = 4" using len ix by simp
    have right_ne: "?v \<noteq> []" using tail_len by auto
    have fit_i: "i \<le> length xs" and fit_next: "Suc i \<le> length xs"
      using len ix by arith+
    have three: "(3::nat) < 4" by simp
    have shift: "Suc i + 3 = i+4" by arith
    have four_minus_one: "(4::nat) - 1 = 3" by simp
    have last: "last ?v = xs ! (i+4)"
      by (simp only: last_conv_nth[OF right_ne] tail_len four_minus_one
        nth_take[OF three] nth_drop[OF fit_next] shift)
    have fifth: "drop i xs ! 4 = xs ! (i+4)" by (rule nth_drop[OF fit_i])
    have slice: "take 5 (drop i xs) = ?u @ [last ?v]"
      using take_Suc_conv_app_nth[OF enough] last fifth by (simp add: numeral_eq_Suc)
    show ?thesis using compatible[OF ix left right overlap] by (simp only: slice)
  qed
  show ?thesis using len five unfolding rail5_cover17_def by blast
qed

lemma rail196_152_anchor_projection:
  "rail5_project4 rail196_152_anchor5 = seed196_anchor"
  unfolding rail5_project4_def rail196_152_anchor5_def
    rail_196_152_source_decoded_rows_def rail_decode_rows_def
    rail_196_152_source_rows_def rail_shared_anchor_rows_def
    rail_196_152_source_anchor_def rail_196_152_source_entry_def
    rail_196_152_source_image_def rail_196_152_source_words_def seed196_anchor_def
  by (simp add: image_insert image_empty insert_commute)

lemma rail196_152_anchor_local_joins:
  "rail5_local_join_complete rail196_152_anchor5"
  unfolding rail5_local_join_complete_def rail5_project4_def rail196_152_anchor5_def
    rail_196_152_source_decoded_rows_def rail_decode_rows_def
    rail_196_152_source_rows_def rail_shared_anchor_rows_def
    rail_196_152_source_anchor_def rail_196_152_source_entry_def
    rail_196_152_source_image_def rail_196_152_source_words_def
  by (simp add: upt_rec image_insert image_empty)

lemma rail4_componentwise_trans:
  assumes "rail4_componentwise A B" "rail4_componentwise B C"
  shows "rail4_componentwise A C"
  using assms unfolding rail4_componentwise_def by blast

text \<open>The Boolean closure of the four-window run forgets its
terminal buckets. Recover the endpoint from the checked midpoint, then
compare it with the independent five-window image after projection.\<close>

lemma rail196_152_terminal_projection:
  "rail4_iterate 192 = rail5_project4 rail196_152_return5"
proof -
  have size: "(192::nat) = 96 + 96" by simp
  have terminal: "(case rail4_run 192 0 rail4_initial of None \<Rightarrow> False
      | Some V \<Rightarrow> map set V = rail5_project4 rail196_152_return5)"
    apply (subst size)
    apply (subst rail4_run_split)
    apply (simp only: rail4_midpoint Option.bind.simps)
    apply (tactic \<open>CONVERSION (Conv.top_sweep_conv
      (fn ctxt => fn ct => case Thm.term_of ct of
        Const (@{const_name rail4_run}, _) $ _ $ _ $ _ => Code_Simp.dynamic_conv ctxt ct
      | _ => Conv.no_conv ct) @{context}) 1\<close>)
    unfolding rail5_project4_def rail196_152_return5_def
      rail_196_152_source_decoded_rows_def rail_decode_rows_def
      rail_196_152_source_rows_def rail_shared_anchor_rows_def
      rail_196_152_source_anchor_def rail_196_152_source_entry_def
      rail_196_152_source_image_def rail_196_152_source_words_def
    by (simp add: image_insert image_empty insert_commute)
  obtain V where run: "rail4_run 192 0 rail4_initial = Some V"
    and eq: "map set V = rail4_iterate 192"
    using rail4_terminal_retained by blast
  show ?thesis using terminal by (simp only: run option.case eq)
qed

lemma rail196_152_return_local_joins:
  "rail5_local_join_complete rail196_152_return5"
  unfolding rail5_local_join_complete_def rail5_project4_def rail196_152_return5_def
    rail_196_152_source_decoded_rows_def rail_decode_rows_def
    rail_196_152_source_rows_def rail_shared_anchor_rows_def
    rail_196_152_source_anchor_def rail_196_152_source_entry_def
    rail_196_152_source_image_def rail_196_152_source_words_def
  by (simp add: upt_rec image_insert image_empty)

lemma rail4_positive_lap_in_terminal:
  "rail4_componentwise (rail4_iterate (192 * Suc k)) (rail4_iterate 192)"
proof (induction k)
  case 0 then show ?case by (simp add: rail4_componentwise_def)
next
  case (Suc k)
  have step: "rail4_componentwise (rail4_iterate (192 + 192 * Suc k))
      (rail4_iterate (192 * Suc k))" by (rule rail4_phase_transport)
  have index: "192 * Suc (Suc k) = 192 + 192 * Suc k" by (simp add: algebra_simps)
  show ?case unfolding index by (rule rail4_componentwise_trans[OF step Suc.IH])
qed

theorem seed196_152_physical_return_lift:
  "take 17 (seed196_152_aperture (seed196_152_row (192 * Suc k)) 0)
     \<in> rail5_cover17 rail196_152_return5"
proof -
  have reachable: "take 17 (seed196_152_aperture (seed196_152_row (192 * Suc k)) 0)
      \<in> seed196_cover (rail4_iterate (192 * Suc k))"
    using seed196_cover_reachable[of "192 * Suc k"] by blast
  show ?thesis
    apply (rule rail5_project4_cover_inverse[OF rail196_152_return_local_joins])
    using reachable rail4_positive_lap_in_terminal[of k]
    unfolding rail4_componentwise_def seed196_cover_def
      rail196_152_terminal_projection by blast
qed

text \<open>Every positive lap lands in the checked terminal image. Transport
that image to the anchor through the RUP inclusion, without assuming
a five-window cover for any intermediate phase.\<close>

lemma rail4_cycle_in_anchor:
  "rail4_componentwise (rail4_iterate (192*k)) seed196_anchor"
proof (cases k)
  case 0 then show ?thesis by (simp add: rail4_componentwise_def)
next
  case (Suc n)
  have wrap: "rail4_componentwise (rail4_iterate 192) seed196_anchor"
    unfolding rail196_152_terminal_projection rail196_152_anchor_projection[symmetric]
      rail4_componentwise_def
    using rail196_152_rup_projected_inclusion by blast
  show ?thesis unfolding Suc
    by (rule rail4_componentwise_trans[OF rail4_positive_lap_in_terminal wrap])
qed

theorem seed196_152_physical_anchor_lift:
  "take 17 (seed196_152_aperture (seed196_152_row (192*k)) 0) \<in>
    rail5_cover17 rail196_152_anchor5"
proof -
  have reachable: "take 17 (seed196_152_aperture (seed196_152_row (192*k)) 0) \<in>
      seed196_cover (rail4_iterate (192*k))"
    using seed196_cover_reachable[of "192*k"] by blast
  have physical: "take 17 (seed196_152_aperture (seed196_152_row (192*k)) 0) \<in>
      seed196_cover (rail5_project4 rail196_152_anchor5)"
    using reachable rail4_cycle_in_anchor[of k]
    unfolding rail4_componentwise_def seed196_cover_def rail196_152_anchor_projection by blast
  show ?thesis by (rule rail5_project4_cover_inverse[OF rail196_152_anchor_local_joins physical])
qed

corollary seed196_152_physical_anchor_rows:
  assumes "i < 13"
  shows "take 5 (drop i (take 17 (seed196_152_aperture
      (seed196_152_row (192*k)) 0))) \<in> rail196_152_anchor5 ! i"
  using seed196_152_physical_anchor_lift[of k] assms unfolding rail5_cover17_def by blast

ML \<open>
  val checked = @{thms rail5_project4_cover_inverse rail196_152_anchor_projection
    rail196_152_anchor_local_joins rail4_componentwise_trans
    rail4_positive_lap_in_terminal rail4_cycle_in_anchor
    seed196_152_physical_anchor_lift seed196_152_physical_anchor_rows
    rail196_152_terminal_projection rail196_152_return_local_joins
    seed196_152_physical_return_lift};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 196 anchor lift";
\<close>

end
