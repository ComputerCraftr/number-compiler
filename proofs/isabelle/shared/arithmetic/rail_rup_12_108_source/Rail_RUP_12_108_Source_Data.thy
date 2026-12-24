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

definition rail_12_108_source_rows :: "(nat list \<times> nat list) list" where
  "rail_12_108_source_rows = [
  ([16],[16,20]),
  ([2],[2,19]),
  ([0],[0,8]),
  ([9],[9,21]),
  ([23],[22,23]),
  ([31],[25,26,31]),
  ([1],[1,17,18]),
  ([24],[4,5,6,24]),
  ([3],[3,11,12,13,14,15]),
  ([10],[10,27,28,29,30,32,33,34,35,36,37]),
  ([20],[16,20]),
  ([19],[2,19]),
  ([8],[0,8]),
  ([21],[9,21]),
  ([22],[22,23]),
  ([25,26],[25,26,31]),
  ([17,18],[1,17,18]),
  ([4,5,6],[4,5,6,24]),
  ([11,12,13,14,15],[3,11,12,13,14,15]),
  ([27,28,29,30,32,33,34,35,36,37],[10,27,28,29,30,32,33,34,35,36,37]),
  ([7],[7])]"

definition rail_12_108_source_bits :: "bool list" where
  "rail_12_108_source_bits = [
    False,True,False,True,True,False,True,True,False,True,False,True,True,False,False,True,False,False,False,True,False,False,True,True,False,False,True,True,False,False,False,True,
    True,False,True,True,False,False,False,True,True,True,True,True,False,True,False,True,True,True,False,True,True,True,True,False,False,True,False,True,True,True,False,False,
    False,False,False,True,True,False,False,False,True,True,True,False,False,True,False,True,True,True,True,False,False,False,True,False,True,False,True,False,True,False,False,False,
    False,True,True,True,False,False,True,False,True,True,True,True,True,False,False,True,False,True,True,False,True,False,True,True,True,True,False,False,True,True,True,True,
    False,False,False,False,False,False,False,False,True,True,True,False,True,False,False,False,False,True,False,False,False,False,True,True,False,False,True,False,True,True,True,False,
    True,False,False,False,False,False,False,False,True,False,True,True,False,False,False,True,False,True,True,False,True,True,False,True,False,True,False,False,False,True,False,True,
    True,False,True,False,True,True,True,False,True,False,False,False,True,False,False,True,True,False,False,False,True,False,True,True,True,False,True,True,True,False,True,False,
    False,True,False,False,True,True,True,True,True,False,True,False,False,True,True,True,True,False,True,True,True,False,False,False,False,True,False,True,True,False,False,False]"

ML \<open>
 val checked = @{thms rail_12_108_source_words_def rail_12_108_source_rows_def rail_12_108_source_bits_def};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
