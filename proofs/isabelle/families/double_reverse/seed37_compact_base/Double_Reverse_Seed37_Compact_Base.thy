theory Double_Reverse_Seed37_Compact_Base
  imports Double_Reverse_Seed37_RUP_Entry.Double_Reverse_Seed37_RUP_Entry
    Double_Reverse_Seed37_Rail_Schedule.Double_Reverse_Seed37_Rail_Schedule
    Double_Reverse_Rail_Compact_Lap.Double_Reverse_Rail_Compact_Lap
begin

text \<open>The initial prefix and all 17 ordered windows are the actual
cut-188 checkpoint. The finite lap remains an explicit executable obligation;
no unexamined feedback or return is assumed to have been checked.\<close>

definition rail_188_compact_initial :: rail_compact_state where
  "rail_188_compact_initial =
    (hd (fst (rail_37_188_source_decoded_rows ! 34)),
      map (\<lambda>i. snd (rail_37_188_source_decoded_rows ! i)) [0..<17])"

lemma rail_188_compact_physical_entry:
  "rail_coupled 187 17 (snd (rail_compact_view rail_188_compact_initial))
    (fst (rail_compact_view rail_188_compact_initial)) (rev (seed37_rail_word 0))"
  using rail_188_source_coupled_entry
  unfolding rail_compact_view_def rail_188_compact_initial_def rail_coupled_def seed37_five_window_def
  by (simp add: nth_map)

lemma rail_188_first_physical_source_step:
  "rail_coupled 187 17
    (snd (rail_source_step 187 17 False False (rail_compact_view rail_188_compact_initial)))
    (fst (rail_source_step 187 17 False False (rail_compact_view rail_188_compact_initial)))
    (seed37_rail_word 1)"
proof -
  have room: "187 + 17 + 4 < length (seed37_rail_word n)" for n
    by (rule seed37_rail_room) simp
  have step: "seed37_rail_word 1 = reflected_physical_word 2 (seed37_rail_word 0)"
    using seed37_rail_physical[of 0] by simp
  have fit: "187 + 17 + 4 < length (reflected_physical_word 2 (seed37_rail_word 0))"
    using room[of 1] by (simp only: step)
  have pos: "0 < (187::nat)" "0 < (17::nat)" by simp_all
  note physical = rail_coupled_left[OF seed37_rail_decimal[of 0] pos(1) pos(2)
    less_imp_le[OF room[of 0]] less_imp_le[OF fit] rail_188_compact_physical_entry]
  show ?thesis using physical by (simp only: step rail_source_step_def Let_def if_False fst_conv snd_conv)
qed

theorem rail_188_compact_source_laps:
  assumes finished: "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow 0 1152
      rail_188_compact_initial = Some terminal"
    and wrap: "fst terminal = fst rail_188_compact_initial"
    and cover: "list_all (\<lambda>i. set (snd terminal ! i) \<subseteq>
      set (snd rail_188_compact_initial ! i)) [0..<17]"
  shows "rail_coupled 187 17
    (snd (rail_compact_view (the (rail_compact_run 187 17 seed37_rail_right seed37_rail_grow
      0 (n mod 1152) rail_188_compact_initial))))
    (fst (rail_compact_view (the (rail_compact_run 187 17 seed37_rail_right seed37_rail_grow
      0 (n mod 1152) rail_188_compact_initial))))
    (if seed37_rail_right (n mod 1152) then seed37_rail_word n else rev (seed37_rail_word n))"
proof (rule rail_compact_laps[where cut=187 and count=17 and period=1152
      and right=seed37_rail_right and grow=seed37_rail_grow
      and word="\<lambda>j. seed37_rail_word j" and initial=rail_188_compact_initial])
  show "0 < (187::nat)" "0 < (17::nat)" "0 < (1152::nat)" by simp_all
  show "\<And>j. seed37_rail_word (Suc j) = reflected_physical_word 2 (seed37_rail_word j)"
    by (rule seed37_rail_physical)
  show "\<And>j. reflected_decimal (seed37_rail_word j)" by (rule seed37_rail_decimal)
  show "\<And>j. 187 + 17 + 4 < length (seed37_rail_word j)"
    by (rule seed37_rail_room) simp
  show "\<And>j. seed37_rail_right (j mod 1152) \<Longrightarrow>
    length (seed37_rail_word (Suc j)) =
      (if seed37_rail_grow (j mod 1152) then Suc (length (seed37_rail_word j))
       else length (seed37_rail_word j))"
    by (rule seed37_rail_width)
  show "rail_coupled 187 17 (snd (rail_compact_view rail_188_compact_initial))
    (fst (rail_compact_view rail_188_compact_initial))
    (if seed37_rail_right 0 then seed37_rail_word 0 else rev (seed37_rail_word 0))"
    using rail_188_compact_physical_entry by (simp add: seed37_rail_right_def)
  show "\<And>j. j < 1152 \<Longrightarrow> seed37_rail_right (Suc j mod 1152) = (\<not> seed37_rail_right j)"
    by (rule seed37_rail_flip)
  show "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow 0 1152
    rail_188_compact_initial = Some terminal" by (rule finished)
  show "fst terminal = fst rail_188_compact_initial" by (rule wrap)
  show "list_all (\<lambda>i. set (snd terminal ! i) \<subseteq> set (snd rail_188_compact_initial ! i)) [0..<17]"
    by (rule cover)
qed

text \<open>Each bounded conversion starts from the preceding kernel-checked
state. The ML shape checks impose resource limits only; they do not authorize
a state, a feedback bit, or a terminal inclusion.\<close>

lemma aperture_row_ordered_zip [code]:
  "aperture_row ds inlet right =
    map (\<lambda>(d,e). aperture_carry d e)
      (zip ds (if right then tl ds @ [inlet] else inlet # ds))"
proof (rule nth_equalityI)
  let ?neighbours = "if right then tl ds @ [inlet] else inlet # ds"
  have size: "length ds \<le> length ?neighbours" by (cases right; simp)
  show "length (aperture_row ds inlet right) =
      length (map (\<lambda>(d,e). aperture_carry d e) (zip ds ?neighbours))"
    using size by (simp add: aperture_row_def min_def)
  fix i assume index: "i < length (aperture_row ds inlet right)"
  then have bound: "i < length ds" by (simp add: aperture_row_def)
  have paired: "i < length ?neighbours" using size bound by arith
  have neighbour: "?neighbours ! i =
      (if right then (if Suc i < length ds then ds ! Suc i else inlet)
       else (if i = 0 then inlet else ds ! (i-1)))"
  proof (cases right)
    case False
    then show ?thesis by (simp add: nth_Cons')
  next
    case True
    note facing = True
    show ?thesis
    proof (cases "Suc i < length ds")
      case True
      then have interior: "i < length (tl ds)" by simp
      show ?thesis using facing True interior by (simp add: nth_append nth_tl)
    next
      case False
      then have last: "i = length (tl ds)" using bound by (simp; arith)
      have endpoint: "(tl ds @ [inlet]) ! i = inlet"
        by (subst last, rule nth_append_length)
      show ?thesis using facing False endpoint by simp
    qed
  qed
  have on_range: "i < length [0..<length ds]" using bound by simp
  have position: "[0..<length ds] ! i = i" using bound by simp
  have on_zip: "i < length (zip ds ?neighbours)" using bound paired by simp
  show "aperture_row ds inlet right ! i =
      map (\<lambda>(d,e). aperture_carry d e) (zip ds ?neighbours) ! i"
    by (simp only: aperture_row_def nth_map[OF on_range] position
      nth_map[OF on_zip] nth_zip[OF bound paired] case_prod_conv neighbour)
qed

text \<open>Grouping equal outgoing inlet digits before applying the right
row action preserves the exact last-occurrence order after deduplication.\<close>

lemma rail_remdups_append_left:
  "remdups (remdups xs @ ys) = remdups (xs @ ys)"
  by (induction xs) auto

lemma rail_remdups_append_congr:
  assumes left: "remdups xs = remdups ys" and right: "remdups us = remdups vs"
  shows "remdups (xs @ us) = remdups (ys @ vs)"
proof -
  have first: "remdups (xs @ us) = remdups (remdups xs @ remdups us)"
    by (simp only: rail_remdups_append_left remdups_append2)
  have second: "remdups (ys @ vs) = remdups (remdups ys @ remdups vs)"
    by (simp only: rail_remdups_append_left remdups_append2)
  show ?thesis using first second left right by simp
qed

lemma rail_five_pair_grouped_right:
  "remdups (rail_five_pair_list 2 left right) =
    remdups (concat (map (\<lambda>u. map (\<lambda>d. aperture_row u d True)
      (remdups (map (\<lambda>v. v ! 4) (filter (\<lambda>v. tl u = take 4 v) right)))) left))"
proof -
  let ?old = "\<lambda>u. map (\<lambda>v. aperture_row u (v ! 4) True)
    (filter (\<lambda>v. tl u = take 4 v) right)"
  let ?new = "\<lambda>u. map (\<lambda>d. aperture_row u d True)
    (remdups (map (\<lambda>v. v ! 4) (filter (\<lambda>v. tl u = take 4 v) right)))"
  have group: "remdups (?old u) = remdups (?new u)" for u
    by (simp only: remdups_map_remdups map_map o_def)
  have lifted: "remdups (concat (map ?old xs)) = remdups (concat (map ?new xs))" for xs
  proof (induction xs)
    case Nil then show ?case by simp
  next
    case (Cons u us)
    show ?case using rail_remdups_append_congr[OF group[of u] Cons.IH]
      by (simp only: list.map concat.simps)
  qed
  show ?thesis using lifted[of left] by (simp only: rail_five_pair_list_def; simp)
qed

definition rail_grouped_right_bucket :: "nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "rail_grouped_right_bucket left right =
    remdups (concat (map (\<lambda>u. map (\<lambda>d. aperture_row u d True)
      (remdups (map (\<lambda>v. v ! 4) (filter (\<lambda>v. tl u = take 4 v) right)))) left))"

lemma rail_grouped_right_bucket_exact:
  "rail_grouped_right_bucket left right = remdups (rail_five_pair_list 2 left right)"
  using rail_five_pair_grouped_right[of left right]
  by (simp only: rail_grouped_right_bucket_def)

text \<open>The stable-right case uses the same compact prefix, terminal
bucket and feedback test. Only the already-deduplicated interior buckets are
evaluated through their ordered inlet digits. Other cases retain the original
source action.\<close>

lemma rail_compact_step_grouped_right [code]:
  "rail_compact_step cut count right grow s =
    (if right \<and> \<not> grow then
      (aperture_row (fst s) (5 * threshold5_digit (hd (hd (snd s ! 0)))) True,
       map (\<lambda>i. if Suc i < count then
         rail_grouped_right_bucket (snd s ! i) (snd s ! Suc i)
       else remdups (concat (map (\<lambda>u. [aperture_row u 0 True,
         aperture_row u 5 True]) (snd s ! i)))) [0..<count])
     else (let result = rail_source_step cut count right grow (rail_compact_view s)
       in (fst result, map (remdups \<circ> snd result) [0..<count])))"
  by (cases right; cases grow;
      simp add: rail_compact_step_def rail_compact_view_def rail_source_step_def
        rail_coupled_right_bucket_def rail_grouped_right_bucket_def rail_five_pair_grouped_right Let_def comp_def)

lemma rail_188_compact_run_join:
  assumes first: "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow
      0 m rail_188_compact_initial = Some middle"
    and second: "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow
      (0+m) n middle = Some terminal"
  shows "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow
      0 (m+n) rail_188_compact_initial = Some terminal"
  using first second by (simp only: rail_compact_run_add Option.bind.simps)

ML_file "seed37_compact_checkpoint.ML"

ML \<open>
  val checked = @{thms rail_188_compact_physical_entry rail_188_first_physical_source_step
    rail_188_compact_source_laps aperture_row_ordered_zip rail_five_pair_grouped_right
    rail_grouped_right_bucket_exact rail_compact_step_grouped_right rail_188_compact_run_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact source base";
\<close>
end
