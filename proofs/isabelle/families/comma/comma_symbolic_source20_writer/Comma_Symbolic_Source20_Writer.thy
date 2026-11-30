theory Comma_Symbolic_Source20_Writer
  imports Comma_Symbolic_Future_Writer.Comma_Symbolic_Future_Writer
    Comma_Symbolic_Global_Root.Comma_Symbolic_Global_Root
begin

context comma_symbolic_future_writer
begin

text \<open>The concrete prelude is unique through its first fork. The North
continuation uses the rank-free writer, conditional on its actual live source;
the Zero alternative is excluded by its physical unboundedness premise.\<close>

theorem comma_source20_writer_integration:
  fixes left right :: "nat \<Rightarrow> nat"
  assumes admitted: "admitted q" and live: "class_of q \<in> live"
    and north: "physical q = 19999999999"
    and zero_dead: "\<not> comma_literal_unbounded 20000000000"
    and left_initial: "left 0 = 20" and right_initial: "right 0 = 20"
    and left_edges: "\<And>j. comma_child (left j) (left (Suc j))"
    and right_edges: "\<And>j. comma_child (right j) (right (Suc j))"
  shows "i \<le> 412987858 \<Longrightarrow> left i = right i"
    and "comma_symbolic_future_nth q n = left (412987859+n)"
proof -
  show "left i = right i" if bound: "i \<le> 412987858"
  proof -
    obtain middle where unique: "comma_unique_literal_path i 20 middle"
      using comma_unique_literal_path_prefix[OF comma_source20_symbolic_prelude_unique bound] by blast
    have left_path: "comma_literal_path i 20 (left i)"
      using comma_infinite_literal_prefix[where path=left and n=i, OF left_edges] left_initial by simp
    have right_path: "comma_literal_path i 20 (right i)"
      using comma_infinite_literal_prefix[where path=right and n=i, OF right_edges] right_initial by simp
    show ?thesis using comma_unique_literal_path_endpoint[OF unique left_path]
      comma_unique_literal_path_endpoint[OF unique right_path] by simp
  qed
  have choice: "left 412987859 = 19999999999"
    by (rule comma_source20_symbolic_first_choice[OF left_initial left_edges zero_dead])
  have initial: "(\<lambda>j. left (412987859+j)) 0 = physical q"
    using choice north by simp
  have edges: "comma_child ((\<lambda>j. left (412987859+j)) j)
      ((\<lambda>j. left (412987859+j)) (Suc j))" for j
    using left_edges[of "412987859+j"] by (simp only: add_Suc_right)
  show "comma_symbolic_future_nth q n = left (412987859+n)"
    using comma_symbolic_writer_exact[OF admitted live initial edges, of n] .
qed

theorem comma_source20_writer_global_root:
  fixes root :: nat
  assumes admitted: "admitted q" and live: "class_of q \<in> live"
    and north: "physical q = 19999999999"
    and root: "root \<in> comma_decimal_roots"
    and entries: "\<And>x. x \<le> 90 \<Longrightarrow> comma_literal_unbounded (100000+x) \<Longrightarrow>
      x = 3 \<or> x = 34 \<or> x = 75"
  shows "comma_literal_unbounded root \<longleftrightarrow> root = 20"
proof -
  have north_live: "comma_literal_unbounded 19999999999"
    using iffD1[OF writer_physical_liveness[OF admitted] live] north by simp
  have genuine_entries: "x = 3 \<or> x = 34 \<or> x = 75"
    if "x \<le> 90" "x < 10*((x+9) mod 10)+1" "comma_literal_unbounded (100000+x)" for x
    by (rule entries[OF that(1,3)])
  show ?thesis
    by (rule comma_symbolic_global_root_from_first_entries[where root=root, OF root genuine_entries north_live])
qed

end

ML \<open>
  val checked = @{thms comma_symbolic_future_writer.comma_source20_writer_integration
    comma_symbolic_future_writer.comma_source20_writer_global_root};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source20 prelude and symbolic writer" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 prelude and symbolic writer"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
