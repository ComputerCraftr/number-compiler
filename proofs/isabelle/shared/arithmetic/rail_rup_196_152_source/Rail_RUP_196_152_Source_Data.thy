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

definition rail_196_152_source_rows :: "(nat list \<times> nat list) list" where
  "rail_196_152_source_rows = [
  ([37],[34,37]),
  ([40],[16,40]),
  ([31],[0,31]),
  ([38],[1,2,38]),
  ([8],[3,4,8]),
  ([39],[32,33,39]),
  ([15],[15,47,48]),
  ([44],[42,43,44]),
  ([21],[18,21,36]),
  ([41],[14,29,30,41]),
  ([35],[13,19,20,35]),
  ([17],[17,22,23,24,25,45,46]),
  ([11],[5,6,7,9,10,11,26,27,28]),
  ([34],[34,37]),
  ([16],[16,40]),
  ([0],[0,31]),
  ([1,2],[1,2,38]),
  ([3,4],[3,4,8]),
  ([32,33],[32,33,39]),
  ([47,48],[15,47,48]),
  ([42,43],[42,43,44]),
  ([18,36],[18,21,36]),
  ([14,29,30],[14,29,30,41]),
  ([13,19,20],[13,19,20,35]),
  ([22,23,24,25,45,46],[17,22,23,24,25,45,46]),
  ([5,6,7,9,10,26,27,28],[5,6,7,9,10,11,26,27,28]),
  ([12],[12])]"

definition rail_196_152_source_bits :: "bool list" where
  "rail_196_152_source_bits = [
    True,True,False,False,True,True,True,False,False,True,False,False,False,False,True,True,False,True,True,False,False,True,True,True,True,True,False,True,True,False,True,False,
    False,False,True,False,False,True,True,True,True,False,True,False,False,True,False,False,True,False,False,True,False,True,False,True,False,False,True,False,False,True,True,False,
    False,False,False,False,True,True,True,True,False,True,False,True,False,True,False,True,True,False,False,False,False,True,True,False,True,True,False,True,True,True,True,True,
    False,True,False,True,True,True,False,True,False,False,True,True,False,True,True,False,True,False,True,True,False,False,False,True,False,False,False,True,True,True,False,True,
    False,True,False,False,False,True,True,True,False,False,False,False,True,False,True,False,True,False,True,False,False,True,False,True,False,False,False,False,False,False,True,True,
    False,True,True,False,False,False,False,False,True,True,True,True,False,True,True,False,False,True,True,True,False,False,False,False,True,False,True,False,False,False,True,True,
    False,False,False,True,True,True,False,False,False,True,True,False,True,False,True,True,False,False,True,True,True,True,True,True,False,True,False,False,True,True,False,True,
    True,False,True,False,False,False,True,False,False,True,False,False,False,True,True,False,False,True,False,True,False,False,True,False,False,True,True,False,False,False,True,False]"

ML \<open>
 val checked = @{thms rail_196_152_source_words_def rail_196_152_source_rows_def rail_196_152_source_bits_def};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
