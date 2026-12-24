theory Double_Reverse_Ordered_Temporal_Seams
  imports Double_Reverse_Temporal_Refinement.Double_Reverse_Reflected_SLP_Blocks
begin

text \<open>The ordered response is a function of local time, not an
enumerated tape.  The two position functions name the physical cells at the
two sides of the crop.  They may move independently as the crop changes.\<close>

definition reflected_temporal_faces ::
  "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow>
    (nat \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat" where
  "reflected_temporal_faces m source phase left right t =
    ((phase + t) mod 2, reflected_cell_iter m t source (left t),
      reflected_cell_iter m t source (right t))"

definition reflected_temporal_join ::
  "nat \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "reflected_temporal_join split first second t =
    (if t < split then first t else second (t - split))"

lemma reflected_cell_iter_add:
  "reflected_cell_iter m (a + b) source position =
    reflected_cell_iter m b (reflected_cell_iter m a source) position"
  by (induction b arbitrary: position) (simp_all add: add_Suc_right)

theorem reflected_temporal_faces_join:
  "reflected_temporal_join split
      (reflected_temporal_faces m source phase left right)
      (reflected_temporal_faces m (reflected_cell_iter m split source)
        ((phase + split) mod 2) (\<lambda>t. left (split + t))
        (\<lambda>t. right (split + t))) t =
    reflected_temporal_faces m source phase left right t"
proof (cases "t < split")
  case True
  show ?thesis by (simp only: reflected_temporal_join_def if_P[OF True])
next
  case False
  have clock: "split + (t - split) = t" using False by arith
  have phase_eq: "((phase + split) mod 2 + (t - split)) mod 2 = (phase + t) mod 2"
    by (simp only: mod_add_left_eq add.assoc clock)
  have stage: "\<And>p. reflected_cell_iter m (t - split) (reflected_cell_iter m split source) p = reflected_cell_iter m t source p"
    using reflected_cell_iter_add[of m split "t - split" source] by (simp only: clock)
  show ?thesis
    by (simp only: reflected_temporal_join_def if_not_P[OF False]
      reflected_temporal_faces_def clock phase_eq stage)
qed

theorem reflected_temporal_faces_endpoint:
  "reflected_temporal_faces m (reflected_cell_at cells) phase left right t =
    ((phase + t) mod 2,
      reflected_cell_iter m t (reflected_cell_at cells) (left t),
      reflected_cell_iter m t (reflected_cell_at cells) (right t))"
  by (simp add: reflected_temporal_faces_def)

theorem reflected_temporal_faces_stage_endpoint:
  "reflected_temporal_faces m
      (reflected_cell_at (double_reverse_source_slp_word source)) phase
      (\<lambda>t. int (left t)) (\<lambda>t. int (right t)) (2^order) =
    ((phase + 2^order) mod 2,
      reflected_slp_stage_cell m order source (left (2^order)),
      reflected_slp_stage_cell m order source (right (2^order)))"
  by (simp only: reflected_temporal_faces_def reflected_slp_stage_cell_exact)

text \<open>These laws specify both ordered faces and the phase at each local
time. They do not bound the work needed to construct a compressed response,
nor identify a particular decimal crop or authenticate a Python source.\<close>

ML \<open>
  val checked = @{thms reflected_cell_iter_add reflected_temporal_faces_join
    reflected_temporal_faces_endpoint reflected_temporal_faces_stage_endpoint};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Untrusted ordered temporal seam proof";
\<close>

end
