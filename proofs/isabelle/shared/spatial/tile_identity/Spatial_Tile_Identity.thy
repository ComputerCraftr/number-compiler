theory Spatial_Tile_Identity
  imports Main
begin

text \<open>Spatial content retains its ordered tree and alphabet. Source and
execution authority are caller concerns. The structural key below models the
exact comparison, independently of any digest used as a lookup hint.\<close>

datatype 'a spatial_tree = SpatialLeaf 'a | SpatialPair "'a spatial_tree" "'a spatial_tree"

fun spatial_word :: "'a spatial_tree \<Rightarrow> 'a list" where
  "spatial_word (SpatialLeaf symbol) = [symbol]"
| "spatial_word (SpatialPair left right) = spatial_word left @ spatial_word right"

fun spatial_reverse :: "'a spatial_tree \<Rightarrow> 'a spatial_tree" where
  "spatial_reverse (SpatialLeaf symbol) = SpatialLeaf symbol"
| "spatial_reverse (SpatialPair left right) =
    SpatialPair (spatial_reverse right) (spatial_reverse left)"

lemma spatial_reverse_involutive [simp]:
  "spatial_reverse (spatial_reverse tree) = tree"
  by (induction tree) simp_all

lemma spatial_reverse_word:
  "spatial_word (spatial_reverse tree) = rev (spatial_word tree)"
  by (induction tree) simp_all

definition spatial_key :: "'domain \<Rightarrow> 'a spatial_tree \<Rightarrow> 'domain \<times> 'a spatial_tree" where
  "spatial_key domain tree = (domain, tree)"

theorem spatial_key_exact:
  "spatial_key left_domain left = spatial_key right_domain right \<longleftrightarrow>
    left_domain = right_domain \<and> left = right"
  by (simp add: spatial_key_def)

definition spatial_view :: "bool \<Rightarrow> 'a spatial_tree \<Rightarrow> 'a spatial_tree" where
  "spatial_view reflected tree = (if reflected then spatial_reverse tree else tree)"

theorem spatial_view_recover:
  "spatial_view reflected (spatial_view reflected tree) = tree"
  by (cases reflected) (simp_all add: spatial_view_def)

lemma spatial_view_compose:
  "spatial_view second (spatial_view first tree) = spatial_view (first \<noteq> second) tree"
  by (cases first; cases second) (simp_all add: spatial_view_def)

ML \<open>
  val checked = @{thms spatial_key_exact spatial_reverse_word spatial_view_recover
    spatial_view_compose};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Spatial tile identity used an untrusted proof";
\<close>

end
