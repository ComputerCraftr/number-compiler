theory Comma_Symbolic_Weighted_Sector
  imports Comma_Weighted_Round.Comma_Weighted_Round
    Comma_Same_Scale_No_Merge.Comma_Same_Scale_No_Merge
    Comma_Symbolic_First_Sector_Writer.Comma_Symbolic_Sector_Action
begin

text \<open>The literal child relation can fork, but every target has at most
one predecessor and every edge increases the value. Two physical paths
between fixed endpoints therefore have equal duration.\<close>

lemma comma_literal_same_endpoint_duration:
  assumes left: "comma_literal_path n source target"
    and right: "comma_literal_path m source target"
  shows "n = m"
proof -
  have bound: "j \<le> i" if a: "comma_literal_path i source target"
    and b: "comma_literal_path j source target" for i j
  proof (rule ccontr)
    assume "\<not> j \<le> i"
    then have lt: "i < j" by simp
    have loop: "comma_literal_path (j-i) source source"
      by (rule comma_literal_paths_common_target_share_suffix[OF a b less_imp_le[OF lt]])
    obtain child where edge: "comma_child source child"
      and rest: "comma_literal_path (j-i-1) child source"
      using loop by (cases rule: comma_literal_path.cases) (use lt in auto)
    have "child \<le> source" by (rule comma_literal_path_nondecreasing[OF rest])
    then show False using comma_child_strict_growth[OF edge] by simp
  qed
  show ?thesis by (rule antisym[OF bound[OF right left] bound[OF left right]])
qed

lemma comma_symbolic_weighted_sector_target:
  assumes admitted: "comma_round_admitted source"
  shows "germ_target (comma_sector_weighted_germ r source) =
    comma_decisive_sector_target r source"
proof -
  show ?thesis
    by (simp only: comma_decisive_sector_target_refines_fast[OF admitted]
        comma_fast_sector_target_correct comma_fast_sector_refines[OF admitted]
        comma_sector_weighted_germ_fields(2) snd_conv)
qed

lemma comma_symbolic_weighted_sector_duration:
  assumes admitted: "comma_round_admitted source" and exponent: "5 \<le> p"
  shows "comma_symbolic_sector_duration p source =
    comma_weight_evaluate p
      (germ_weight (comma_sector_weighted_germ (p mod 924) source))"
proof -
  let ?r = "p mod 924"
  let ?G = "comma_sector_weighted_germ ?r source"
  let ?t = "comma_decisive_sector_target ?r source"
  let ?d = "comma_symbolic_sector_duration p source"
  have weighted: "comma_round_weighted_prefix p ?r (germ_controls ?G)
      source ?t (comma_weight_evaluate p (germ_weight ?G))"
    using conjunct1[OF comma_sector_weighted_germ_refines[of p ?r source,
        unfolded comma_weighted_germ_source_refines_def]]
    by (simp only: comma_sector_weighted_germ_fields(1)
        comma_symbolic_weighted_sector_target[OF admitted])
  have phase: "?r mod 924 = p mod 924" by simp
  have cut: "0 \<le> ?d" by simp
  note paths = comma_symbolic_sector_cut_exact[OF admitted exponent cut]
  have physical: "comma_literal_path ?d (comma_chart_value p source) (comma_chart_value p ?t)"
    using comma_literal_path_append[OF conjunct1[OF paths] conjunct2[OF paths]] by simp
  show ?thesis
    by (rule comma_literal_same_endpoint_duration[OF physical
        comma_round_weighted_prefix_literal[OF weighted phase exponent admitted]])
qed

ML \<open>
  val checked = @{thms comma_literal_same_endpoint_duration
    comma_symbolic_weighted_sector_target comma_symbolic_weighted_sector_duration};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Symbolic weighted sector bridge" checked;
\<close>
end
