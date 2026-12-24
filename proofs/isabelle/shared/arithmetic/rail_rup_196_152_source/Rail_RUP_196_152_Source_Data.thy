theory Rail_RUP_196_152_Source_Data
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

text \<open>Untrusted finite source witness. The external source
  reconstruction is not itself an Isabelle source or orbit theorem.\<close>

definition rail_196_152_source_words :: "nat list list" where
  "rail_196_152_source_words = [
  [0,0,0,4,9],
  [0,0,4,9,8],
  [0,0,4,9,9],
  [0,4,9,8,5],
  [0,4,9,9,3],
  [0,5,0,3,0],
  [0,5,0,6,8],
  [0,5,0,7,2],
  [0,7,2,9,3],
  [0,8,7,6,5],
  [0,8,7,6,9],
  [0,9,4,4,5],
  [1,7,7,8,1,2,2,9,5,3,2,4,1,1,6,8,0,2,3,2,5,5,9,7,9,9,0,9,9,2,7,7,4,3,7,1,5,1,3,2,3,0,4,2,8,4,8,3,3,2,3,3,9,0,4,1,0,8,8,4,3,0,7,0,3,4,6,3,0,1,9,7,7,2,1,9,6,2,2,6,2,8,9,4,0,7,4,2,4,7,8,1,3,9,1,7,6,7,8,7,0,3,1,2,7,9,8,3,0,2,3,0,3,2,0,7,2,9,6,8,6,8,5,8,1,4,0,2,2,0,0,6,9,6,3,4,6,3,9,0,0,3,5,8,2,5,4,6,4,3,8],
  [1,9,4,2,4],
  [2,1,9,4,2],
  [2,9,3,7,5],
  [3,0,0,0,4],
  [3,0,9,4,4],
  [3,2,1,9,4],
  [3,4,0,5,0],
  [3,4,0,8,7],
  [3,7,5,3,0],
  [4,0,5,0,3],
  [4,0,5,0,6],
  [4,0,5,0,7],
  [4,0,8,7,6],
  [4,2,4,4,2],
  [4,2,4,4,3],
  [4,2,4,5,8],
  [4,3,4,0,5],
  [4,3,4,0,8],
  [4,6,0,7,2],
  [4,9,8,5,4],
  [4,9,9,3,2],
  [5,3,0,0,0],
  [5,3,0,9,4],
  [5,4,3,4,0],
  [5,7,4,6,0],
  [6,0,7,2,9],
  [7,2,9,3,7],
  [7,4,6,0,7],
  [7,5,3,0,9],
  [8,5,4,3,4],
  [9,3,2,1,9],
  [9,3,7,5,3],
  [9,4,2,4,4],
  [9,4,2,4,5],
  [9,8,5,4,3],
  [9,9,3,2,1]]"

definition rail_196_152_source_anchor :: "nat list list" where
  "rail_196_152_source_anchor = [[34,37],[16,40],[0,31],[1,2,38],[3,4,8],[32,33,39],[15,47,48],[42,43,44],[18,21,36],[14,29,30,41],[13,19,20,35],[17,22,23,24,25,45,46],[5,6,7,9,10,11,26,27,28]]"

definition rail_196_152_source_entry :: "nat list list" where
  "rail_196_152_source_entry = [[37],[40],[31],[38],[8],[39],[15],[44],[21],[41],[35],[17],[11]]"

definition rail_196_152_source_image :: "nat list list" where
  "rail_196_152_source_image = [[34],[16],[0],[1,2],[3,4],[32,33],[47,48],[42,43],[18,36],[14,29,30],[13,19,20],[22,23,24,25,45,46],[5,6,7,9,10,26,27,28]]"

definition rail_196_152_source_prefix_source :: "nat list" where
  "rail_196_152_source_prefix_source = [12]"

definition rail_196_152_source_prefix_target :: "nat list" where
  "rail_196_152_source_prefix_target = [12]"

definition rail_196_152_source_rows :: "(nat list \<times> nat list) list" where
  "rail_196_152_source_rows = rail_shared_anchor_rows rail_196_152_source_anchor rail_196_152_source_entry
    rail_196_152_source_image (rail_196_152_source_prefix_source, rail_196_152_source_prefix_target)"

lemma rail_196_152_source_row_lengths:
  "length rail_196_152_source_entry = length rail_196_152_source_anchor \<and>
    length rail_196_152_source_image = length rail_196_152_source_anchor"
  unfolding rail_196_152_source_anchor_def rail_196_152_source_entry_def rail_196_152_source_image_def by simp

ML \<open>
 val checked = @{thms rail_196_152_source_words_def rail_196_152_source_rows_def rail_196_152_source_row_lengths};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
