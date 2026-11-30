theory Comma_M204_MDD_Vector_Algebra
  imports Comma_Symbolic_Future_MDD_Mask_Sparse_Parent.Comma_M204_MDD_Mask_Sparse_Parent
begin

unbundle bit_operations_syntax

text \<open>Pointwise mask unions can be composed as whole aligned vectors.
The functions and labels remain arbitrary; this theorem admits no proposed
table or source data.\<close>

lemma comma_mdd_mask_union_functions:
  fixes fs :: "('a \<Rightarrow> nat) list"
  shows "comma_mask_union (map (\<lambda>f. f x) fs) =
    foldr (\<lambda>f acc. f x OR acc) fs 0"
  by (induction fs) simp_all

lemma comma_mdd_mask_union_vectors:
  fixes fs :: "('a \<Rightarrow> nat) list"
  shows "map (\<lambda>x. comma_mask_union (map (\<lambda>f. f x) fs)) xs =
    foldr (\<lambda>f acc. map2 (\<lambda>a b. a OR b) (map f xs) acc) fs (replicate (length xs) 0)"
proof -
  have vector_fold: "map (\<lambda>x. foldr (\<lambda>f acc. f x OR acc) fs 0) xs =
      foldr (\<lambda>f acc. map2 (\<lambda>a b. a OR b) (map f xs) acc) fs (replicate (length xs) 0)"
  proof (induction fs)
    case Nil
    then show ?case by (simp only: foldr.simps id_apply map_replicate_const)
  next
    case (Cons a fs)
    have distribute: "map (\<lambda>x. a x OR foldr (\<lambda>f acc. f x OR acc) fs 0) xs =
        map2 (\<lambda>a b. a OR b) (map a xs) (map (\<lambda>x. foldr (\<lambda>f acc. f x OR acc) fs 0) xs)"
      by (simp only: map2_map_map)
    show ?case by (simp only: foldr.simps comp_apply distribute Cons.IH)
  qed
  show ?thesis by (simp only: comma_mdd_mask_union_functions vector_fold)
qed

definition comma_mdd_parent_slot_functions ::
  "nat \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> (nat \<times> nat) list) \<Rightarrow> (nat \<Rightarrow> nat) list" where
  "comma_mdd_parent_slot_functions period children child_rows =
    map (\<lambda>(slot,child) cid. comma_phase_class period 0 slot AND
      comma_mdd_sparse_mask_lookup (child_rows child) cid)
      (zip [0..<length children] children)"

lemma comma_mdd_parent_pointwise_slots:
  "comma_mdd_branch_class_mask period children
      (\<lambda>child cid. comma_mdd_sparse_mask_lookup (child_rows child) cid) cid =
    comma_mask_union (map (\<lambda>f. f cid) (comma_mdd_parent_slot_functions period children child_rows))"
  by (simp add: comma_mdd_branch_class_mask_def comma_indexed_phase_union_def
      comma_mdd_parent_slot_functions_def zip_map2 map_map split_def
      comma_mdd_phase_mask_residue comp_def)

lemma comma_mdd_pair_labels_map:
  "map (\<lambda>x. (x, f x)) xs = zip xs (map f xs)"
  by (induction xs) simp_all

theorem comma_mdd_sparse_parent_vectors:
  "comma_mdd_sparse_parent period children labels child_rows =
    zip labels (foldr (\<lambda>f acc. map2 (\<lambda>a b. a OR b) (map f labels) acc)
      (comma_mdd_parent_slot_functions period children child_rows)
      (replicate (length labels) 0))"
  unfolding comma_mdd_sparse_parent_def
  by (simp only: comma_mdd_parent_pointwise_slots comma_mdd_pair_labels_map
      comma_mdd_mask_union_vectors)

lemma comma_mdd_guarded_lookup_vector:
  "map (\<lambda>cid. guard AND comma_mdd_sparse_mask_lookup rows cid) labels =
    map (\<lambda>bits. guard AND bits) (map (comma_mdd_sparse_mask_lookup rows) labels)"
  by (simp only: map_map comp_def)

lemma comma_mdd_sparse_parent_slot_vectors:
  assumes "slots = zip [0..<length children] children"
  shows "comma_mdd_sparse_parent period children labels child_rows =
    zip labels (foldr (\<lambda>(slot,child) acc. map2 (\<lambda>a b. a OR b)
      (map (\<lambda>cid. comma_phase_class period 0 slot AND
        comma_mdd_sparse_mask_lookup (child_rows child) cid) labels) acc)
      slots (replicate (length labels) 0))"
  using comma_mdd_sparse_parent_vectors[of period children labels child_rows] assms
  by (simp add: comma_mdd_parent_slot_functions_def foldr_map split_def comp_def)

lemma comma_mdd_vector_4716_structure:
  "comma_mdd_sparse_parent 11 [0,5,1,78,11,1,1,1,304,1,1] [0,1,5,11,78,304] child_rows =
    zip [0,1,5,11,78,304]
      (foldr (\<lambda>f acc. map2 (\<lambda>a b. a OR b) (map f [0,1,5,11,78,304]) acc)
        (comma_mdd_parent_slot_functions 11 [0,5,1,78,11,1,1,1,304,1,1] child_rows)
        (replicate (length ([0,1,5,11,78,304] :: nat list)) 0))"
  by (rule comma_mdd_sparse_parent_vectors)

ML \<open>
  val checked = @{thms comma_mdd_mask_union_functions comma_mdd_mask_union_vectors
    comma_mdd_parent_pointwise_slots comma_mdd_sparse_parent_vectors
    comma_mdd_guarded_lookup_vector comma_mdd_sparse_parent_slot_vectors
    comma_mdd_vector_4716_structure};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "MDD mask vector algebra" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "MDD mask vector algebra"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
