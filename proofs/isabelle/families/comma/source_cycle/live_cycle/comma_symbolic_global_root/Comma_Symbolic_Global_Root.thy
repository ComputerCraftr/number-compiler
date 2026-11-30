theory Comma_Symbolic_Global_Root
  imports Comma_Source20_Symbolic_Unique.Comma_Source20_Symbolic_Unique
    Comma_Decimal_Root_Pure.Comma_Decimal_Root_Pure
begin

text \<open>The root argument needs only the finite source-entry filter and
the live North child of the source-20 fork. Root identity is preserved by the
literal path, independently of any future class measure.\<close>

theorem comma_symbolic_global_root_from_first_entries:
  fixes root :: nat
  assumes root: "root \<in> comma_decimal_roots"
    and entries: "\<And>x. x \<le> 90 \<Longrightarrow> x < 10*((x+9) mod 10)+1 \<Longrightarrow>
      comma_literal_unbounded (100000+x) \<Longrightarrow>
      x = 3 \<or> x = 34 \<or> x = 75"
    and north: "comma_literal_unbounded 19999999999"
  shows "comma_literal_unbounded root \<longleftrightarrow> root = 20"
proof
  assume unbounded: "comma_literal_unbounded root"
  then obtain path :: "nat \<Rightarrow> nat" where initial: "path 0 = root"
    and edges: "\<And>j. comma_child (path j) (path (Suc j))"
    using comma_literal_unbounded_infinite_path by blast
  obtain m x where x: "x \<le> 90" and genuine: "x < 10*((x+9) mod 10)+1"
    and entry: "path m = 100000+x"
    and prefix: "comma_literal_path m root (path m)"
    using comma_infinite_root_first_p5_entry[OF root initial edges] by blast
  have tail_edges: "comma_child (path (m+j)) (path (m+Suc j))" for j
    using edges[of "m+j"] by (simp only: add_Suc_right)
  have start: "(\<lambda>j. path (m+j)) 0 = 100000+x" using entry by simp
  have tail: "comma_literal_unbounded (100000+x)"
    by (rule comma_literal_infinite_path_unbounded[OF start tail_edges])
  have target_root: "comma_decimal_root_of (path m) = 20"
    using comma_p5_open_entries_have_root20[OF entries[OF x genuine tail]] entry by simp
  have same: "comma_decimal_root_of (path m) = comma_decimal_root_of root"
    by (rule comma_decimal_root_of_literal_path[OF prefix])
      (use comma_decimal_root_properties[OF root] in auto)
  have source_root: "comma_decimal_root_of root = root"
    by (rule comma_decimal_root_of_root)
      (use comma_decimal_root_properties[OF root] in auto)
  show "root = 20" using target_root same source_root by simp
next
  assume "root = 20"
  then show "comma_literal_unbounded root"
    using comma_literal_unbounded_prefix[OF comma_source20_symbolic_north_literal_path north] by simp
qed

ML \<open>
  val checked = @{thms comma_symbolic_global_root_from_first_entries};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Literal root selection from source entry filter" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Literal root selection"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
