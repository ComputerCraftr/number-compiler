theory Double_Reverse_Ordered_Rotor_Source
  imports Double_Reverse_Ordered_Temporal_Seams.Double_Reverse_Ordered_Temporal_Seams
begin

text \<open>The two-cell five-reverse rotor is an interior response, not a
certificate for either physical fringe. Source agreement is required over
each complete causal interval before applying it to an issued source.\<close>

definition reflected_five_rotor :: "int \<Rightarrow> nat" where
  "reflected_five_rotor position = (if even position then 15 else 84)"

lemma reflected_five_rotor_step:
  "reflected_H_cell 5 (reflected_five_rotor (position - 1))
      (reflected_five_rotor position) = reflected_five_rotor (position + 1)"
  by (cases "even position")
    (simp_all add: reflected_five_rotor_def reflected_H_cell_def
      reflected_H_pair_def reflected_H_pair_parts_def Let_def)

lemma reflected_five_rotor_nonidentity:
  "reflected_five_rotor 0 \<noteq> reflected_five_rotor 1"
  by (simp add: reflected_five_rotor_def)

lemma reflected_five_rotor_iter:
  "reflected_cell_iter 5 ticks reflected_five_rotor position =
    reflected_five_rotor (position + int ticks)"
proof (induction ticks arbitrary: position)
  case 0
  then show ?case by simp
next
  case (Suc ticks)
  have shift: "position - 1 + int ticks = (position + int ticks) - 1" by simp
  show ?case
    by (simp only: reflected_cell_iter.simps Suc.IH shift reflected_five_rotor_step
        of_nat_Suc; simp)
qed

lemma reflected_cell_iter_interval_cong:
  fixes position :: int
  assumes agreement: "\<And>j. position - int ticks \<le> j \<Longrightarrow> j \<le> position \<Longrightarrow>
      source j = other j"
  shows "reflected_cell_iter multiplier ticks source position =
    reflected_cell_iter multiplier ticks other position"
  using agreement
proof (induction ticks arbitrary: position)
  case 0
  then show ?case by simp
next
  case (Suc ticks)
  have left: "reflected_cell_iter multiplier ticks source (position - 1) =
      reflected_cell_iter multiplier ticks other (position - 1)"
  proof (rule Suc.IH)
    fix j :: int
    assume "position - 1 - int ticks \<le> j" "j \<le> position - 1"
    then show "source j = other j" by (rule Suc.prems) auto
  qed
  have right: "reflected_cell_iter multiplier ticks source position =
      reflected_cell_iter multiplier ticks other position"
  proof (rule Suc.IH)
    fix j :: int
    assume "position - int ticks \<le> j" "j \<le> position"
    then show "source j = other j" by (rule Suc.prems) auto
  qed
  show ?case by (simp only: reflected_cell_iter.simps left right)
qed

theorem reflected_five_rotor_source_faces:
  fixes left right :: "nat \<Rightarrow> int"
  assumes left_halo: "\<And>j. left ticks - int ticks \<le> j \<Longrightarrow> j \<le> left ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
    and right_halo: "\<And>j. right ticks - int ticks \<le> j \<Longrightarrow> j \<le> right ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
  shows "reflected_temporal_faces 5 (reflected_cell_at (double_reverse_source_slp_word source))
      phase left right ticks =
    ((phase + ticks) mod 2, reflected_five_rotor (left ticks + int ticks),
      reflected_five_rotor (right ticks + int ticks))"
  using reflected_cell_iter_interval_cong[OF left_halo]
    reflected_cell_iter_interval_cong[OF right_halo]
  by (simp only: reflected_temporal_faces_def reflected_five_rotor_iter)

theorem reflected_five_rotor_source_faces_join:
  fixes left right :: "nat \<Rightarrow> int"
  assumes left_halo: "\<And>j. left ticks - int ticks \<le> j \<Longrightarrow> j \<le> left ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
    and right_halo: "\<And>j. right ticks - int ticks \<le> j \<Longrightarrow> j \<le> right ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
  shows "reflected_temporal_join split
      (reflected_temporal_faces 5 (reflected_cell_at (double_reverse_source_slp_word source))
        phase left right)
      (reflected_temporal_faces 5
        (reflected_cell_iter 5 split (reflected_cell_at (double_reverse_source_slp_word source)))
        ((phase + split) mod 2) (\<lambda>t. left (split + t)) (\<lambda>t. right (split + t))) ticks =
    ((phase + ticks) mod 2, reflected_five_rotor (left ticks + int ticks),
      reflected_five_rotor (right ticks + int ticks))"
  by (simp only: reflected_temporal_faces_join
      reflected_five_rotor_source_faces[OF left_halo right_halo])

text \<open>The source halo hypotheses remain explicit. The cyclic interior
does not supply an exterior temporal stream, a physical crop, or a work bound
for the native fringe sweep.\<close>

ML \<open>
  val checked = @{thms reflected_five_rotor_step reflected_five_rotor_nonidentity
    reflected_five_rotor_iter reflected_cell_iter_interval_cong
    reflected_five_rotor_source_faces reflected_five_rotor_source_faces_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Untrusted ordered rotor source proof";
\<close>

end
