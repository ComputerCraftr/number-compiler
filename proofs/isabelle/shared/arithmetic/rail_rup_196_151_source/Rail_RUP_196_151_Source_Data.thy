theory Rail_RUP_196_151_Source_Data
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

text \<open>Untrusted finite source witness. The external source
  reconstruction is not itself an Isabelle source or orbit theorem.\<close>

definition rail_196_151_source_words :: "nat list list" where
  "rail_196_151_source_words = [
  [0,0,9,7,1],
  [0,0,9,7,9],
  [0,9,7,1,1],
  [0,9,7,1,9],
  [0,9,7,9,4],
  [1,3,5,5,3],
  [2,1,3,5,5],
  [2,4,5,7,3,4,4,0,9,2,9,5,4,5,0,8,9,3,6,2,8,4,2,6,5,8,1,3,0,1,3,5,7,3,9,3,4,4,5,2,3,6,3,3,8,4,9,2,1,3,7,7,3,0,5,4,8,9,0,1,7,3,3,6,6,3,2,1,6,7,0,2,4,3,2,1,9,4,0,7,3,7,0,5,0,9,3,6,8,7,3,7,7,0,0,8,3,5,9,9,4,0,2,1,9,3,4,9,5,4,9,3,4,8,4,1,5,8,1,2,6,8,7,0,9,5,2,9,3,2,8,2,0,1,7,2,8,5,8,3,9,1,6,0,7,2,0,2,3,2],
  [3,2,1,3,5],
  [3,5,5,3,5],
  [6,0,0,9,7],
  [7,1,1,1,4],
  [7,1,1,9,1],
  [7,1,1,9,3],
  [7,1,9,2,5],
  [7,1,9,2,7],
  [7,6,0,0,9],
  [7,9,3,2,1],
  [7,9,4,2,1],
  [7,9,4,2,3],
  [7,9,4,4,3],
  [7,9,4,4,5],
  [9,3,2,1,3],
  [9,7,1,1,1],
  [9,7,1,1,9],
  [9,7,1,9,2],
  [9,7,9,4,2],
  [9,7,9,4,4]]"

definition rail_196_151_source_anchor :: "nat list list" where
  "rail_196_151_source_anchor = [[16,17],[10,22],[0,1,8],[2,3,4,6],[5,23,24,25,26,27],[9,11,12,13,14,15,18,19,20,21]]"

definition rail_196_151_source_entry :: "nat list list" where
  "rail_196_151_source_entry = [[17],[22],[8],[6],[5],[9]]"

definition rail_196_151_source_image :: "nat list list" where
  "rail_196_151_source_image = [[16],[10],[0,1],[2,3,4],[23,24,25,26,27],[11,12,13,14,15,18,19,20,21]]"

definition rail_196_151_source_prefix_source :: "nat list" where
  "rail_196_151_source_prefix_source = [7]"

definition rail_196_151_source_prefix_target :: "nat list" where
  "rail_196_151_source_prefix_target = [7]"

definition rail_196_151_source_rows :: "(nat list \<times> nat list) list" where
  "rail_196_151_source_rows = rail_shared_anchor_rows rail_196_151_source_anchor rail_196_151_source_entry
    rail_196_151_source_image (rail_196_151_source_prefix_source, rail_196_151_source_prefix_target)"

lemma rail_196_151_source_row_lengths:
  "length rail_196_151_source_entry = length rail_196_151_source_anchor \<and>
    length rail_196_151_source_image = length rail_196_151_source_anchor"
  unfolding rail_196_151_source_anchor_def rail_196_151_source_entry_def rail_196_151_source_image_def by simp

ML \<open>
 val checked = @{thms rail_196_151_source_words_def rail_196_151_source_rows_def rail_196_151_source_row_lengths};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
