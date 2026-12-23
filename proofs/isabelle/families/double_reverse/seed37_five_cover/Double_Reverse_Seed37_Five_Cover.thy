theory Double_Reverse_Seed37_Five_Cover
  imports Double_Reverse_Seed37_Five_Growth.Double_Reverse_Seed37_Five_Growth
begin

text \<open>The executable overlap image covers both possible exterior
inlets. This proves a single transition only. It leaves construction and
closure of the source-linked 1152-phase driver explicit.\<close>

theorem seed37_cover_step:
  assumes src: "length cover = 17" and admitted: "seed37_five_admits (map set cover) xs"
  shows "seed37_five_admits (map set (seed37_cover_list p edge cover))
    (seed37_five_step p edge xs b)"
proof -
  have size: "length xs = 21" using admitted unfolding seed37_five_admits_def by simp
  have source: "seed37_five_window xs i \<in> set (cover ! i)" if "i < 17" for i
    using admitted that src unfolding seed37_five_admits_def by (simp add: nth_map)
  have pair: "seed37_five_window xs i \<in> set (cover ! i) \<and>
      seed37_five_window xs (Suc i) \<in> set (cover ! Suc i) \<and>
      tl (seed37_five_window xs i) = take 4 (seed37_five_window xs (Suc i))"
    if "i < 16" for i by (rule seed37_admitted_adjacent[OF admitted that])
  have emitted: "seed37_five_window (seed37_five_step p edge xs b) j \<in>
      set (seed37_cover_list p edge cover ! j)" if ix: "j < 17" for j
  proof (cases "p mod 4 = 2")
    case phase2: True
    show ?thesis
    proof (cases "j = 16")
      case True
      have local: "aperture_row (seed37_five_window xs 16) (if b then 5 else 0) True \<in>
          set (seed37_cover_list p edge cover ! 16)"
        by (rule seed37_local_right_boundary[OF src phase2 source[of 16]]) simp
      have row: "seed37_five_window (seed37_five_step p edge xs b) 16 =
          aperture_row (seed37_five_window xs 16) (if b then 5 else 0) True"
        using seed37_right_exterior_image[of 16 xs "if b then 5 else 0"] size phase2
        by (simp add: seed37_five_step_def)
      show ?thesis using local row True by simp
    next
      case False
      have small: "j < 16" using False ix by arith
      note both = pair[OF small]
      note local = seed37_local_pair_transfer[OF src small both[THEN conjunct1]
        both[THEN conjunct2, THEN conjunct1] both[THEN conjunct2, THEN conjunct2], of p edge]
      have row: "seed37_five_window (seed37_five_step p edge xs b) j =
          aperture_row (seed37_five_window xs j) (seed37_five_window xs (Suc j) ! 4) True"
        using seed37_right_overlap_image[of j xs "if b then 5 else 0"] size small phase2
        by (simp add: seed37_five_step_def)
      show ?thesis using local row phase2 by simp
    qed
  next
    case not2: False
    show ?thesis
    proof (cases j)
      case 0
      show ?thesis
      proof (cases "p mod 4 = 0")
        case True
        note local = seed37_local_growth_boundary[OF src True source[of 0], of edge]
        show ?thesis using local seed37_growth_first_window[OF True size, of edge b] 0 by simp
      next
        case not0: False
        note local = seed37_local_left_boundary[OF src not0 not2 source[of 0], of edge]
        note row = seed37_left_boundary_image[of xs edge]
        show ?thesis using local row size not0 not2 0 by (simp add: seed37_five_step_def)
      qed
    next
      case (Suc i)
      have small: "i < 16" using ix Suc by arith
      note both = pair[OF small]
      note local = seed37_local_pair_transfer[OF src small both[THEN conjunct1]
        both[THEN conjunct2, THEN conjunct1] both[THEN conjunct2, THEN conjunct2], of p edge]
      show ?thesis
      proof (cases "p mod 4 = 0")
        case True
        note row = seed37_growth_interior_window[OF True size, of i edge b]
        show ?thesis using row local True not2 Suc ix by simp
      next
        case not0: False
        note row = seed37_left_overlap_image[of i xs edge]
        show ?thesis using row local size small not0 not2 Suc by (simp add: seed37_five_step_def)
      qed
    qed
  qed
  show ?thesis using emitted seed37_five_step_length[OF size, of p edge b]
    unfolding seed37_five_admits_def seed37_cover_list_def by (simp add: nth_map)
qed

ML \<open>
 val checked = @{thms seed37_cover_step};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted seed 37 cover transition";
\<close>
end
