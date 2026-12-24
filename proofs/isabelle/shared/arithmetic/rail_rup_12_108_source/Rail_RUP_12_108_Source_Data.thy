theory Rail_RUP_12_108_Source_Data
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

text \<open>Untrusted finite source witness. The external source
  reconstruction is not itself an Isabelle source or orbit theorem.\<close>

definition rail_12_108_source_words :: "nat list list" where
  "rail_12_108_source_words = [
  [0,2,5,9,0],
  [0,8,1,2,6],
  [1,0,2,5,9],
  [1,2,6,5,7],
  [1,3,8,8,4],
  [1,3,9,2,4],
  [1,3,9,2,9],
  [1,7,7,8,1,2,3,3,6,1,1,1,8,8,0,9,6,7,6,4,3,0,6,0,3,6,4,7,9,6,9,3,9,8,1,3,1,1,5,5,0,3,6,2,9,5,6,0,5,1,2,2,2,9,2,5,7,6,6,4,8,7,7,4,4,4,3,2,2,9,8,4,7,8,1,8,6,3,9,6,3,0,2,4,9,2,4,4,9,0,0,8,1,2,1,4,3,1,3,5,1,9,4,1,2,9,1],
  [2,5,5,8,5],
  [2,5,9,0,8],
  [2,6,5,7,5],
  [3,8,8,4,0],
  [3,8,8,4,4],
  [3,9,2,4,7],
  [3,9,2,9,4],
  [3,9,2,9,5],
  [5,1,0,2,5],
  [5,1,3,8,8],
  [5,1,3,9,2],
  [5,2,5,5,8],
  [5,5,2,5,5],
  [5,5,8,5,1],
  [5,8,5,1,3],
  [5,9,0,8,1],
  [8,1,2,6,5],
  [8,5,1,3,8],
  [8,5,1,3,9],
  [8,8,4,0,0],
  [8,8,4,0,4],
  [8,8,4,4,4],
  [8,8,4,4,5],
  [9,0,8,1,2],
  [9,2,4,7,3],
  [9,2,4,7,7],
  [9,2,9,4,0],
  [9,2,9,4,1],
  [9,2,9,5,6],
  [9,2,9,5,7]]"

definition rail_12_108_source_anchor :: "nat list list" where
  "rail_12_108_source_anchor = [[16,20],[2,19],[0,8],[9,21],[22,23],[25,26,31],[1,17,18],[4,5,6,24],[3,11,12,13,14,15],[10,27,28,29,30,32,33,34,35,36,37]]"

definition rail_12_108_source_entry :: "nat list list" where
  "rail_12_108_source_entry = [[16],[2],[0],[9],[23],[31],[1],[24],[3],[10]]"

definition rail_12_108_source_image :: "nat list list" where
  "rail_12_108_source_image = [[20],[19],[8],[21],[22],[25,26],[17,18],[4,5,6],[11,12,13,14,15],[27,28,29,30,32,33,34,35,36,37]]"

definition rail_12_108_source_prefix_source :: "nat list" where
  "rail_12_108_source_prefix_source = [7]"

definition rail_12_108_source_prefix_target :: "nat list" where
  "rail_12_108_source_prefix_target = [7]"

definition rail_12_108_source_rows :: "(nat list \<times> nat list) list" where
  "rail_12_108_source_rows = rail_shared_anchor_rows rail_12_108_source_anchor rail_12_108_source_entry
    rail_12_108_source_image (rail_12_108_source_prefix_source, rail_12_108_source_prefix_target)"

lemma rail_12_108_source_row_lengths:
  "length rail_12_108_source_entry = length rail_12_108_source_anchor \<and>
    length rail_12_108_source_image = length rail_12_108_source_anchor"
  unfolding rail_12_108_source_anchor_def rail_12_108_source_entry_def rail_12_108_source_image_def by simp

ML \<open>
 val checked = @{thms rail_12_108_source_words_def rail_12_108_source_rows_def rail_12_108_source_row_lengths};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
