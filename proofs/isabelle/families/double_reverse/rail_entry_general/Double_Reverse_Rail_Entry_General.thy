theory Double_Reverse_Rail_Entry_General
  imports Main
begin

text \<open>Transport an ordered singleton entry through already checked
componentwise inclusion. This is independent of the seed, rail orientation,
window width and source of the inclusion theorem.\<close>

lemma rail_entry_windows_covered:
  fixes rows :: "('a list list \<times> 'a list list) list" and aperture :: "'a list"
  assumes included: "\<forall>j<length rows. set (fst (rows ! j)) \<subseteq> set (snd (rows ! j))"
    and entries: "map fst (take count rows) =
      map (\<lambda>j. [take width (drop j aperture)]) [0..<count]"
    and room: "count \<le> length rows" and index: "i < count"
  shows "take width (drop i aperture) \<in> set (snd (rows ! i))"
proof -
  have bound: "i < length rows" using index room by arith
  have entry: "fst (rows ! i) = [take width (drop i aperture)]"
    using arg_cong[OF entries, of "\<lambda>xs. xs ! i"] index room
    by (simp add: nth_map nth_take)
  show ?thesis using included[rule_format, OF bound] entry by auto
qed

ML \<open>
  val checked = @{thms rail_entry_windows_covered};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail entry transfer";
\<close>

end
