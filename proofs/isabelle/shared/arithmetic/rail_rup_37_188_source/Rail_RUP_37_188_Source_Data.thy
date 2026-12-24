theory Rail_RUP_37_188_Source_Data
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

text \<open>Untrusted finite source witness. The external source
  reconstruction is not itself an Isabelle source or orbit theorem.\<close>

definition rail_37_188_source_words :: "nat list list" where
  "rail_37_188_source_words = [
  [0,0,4,8,8],
  [0,4,8,8,9],
  [0,5,1,8,2],
  [1,1,2,4,7],
  [1,1,2,5,1],
  [1,1,2,8,8],
  [1,2,1,1,2],
  [1,2,1,6,2],
  [1,2,4,7,0],
  [1,2,4,7,4],
  [1,2,4,7,5],
  [1,2,5,1,4],
  [1,2,5,1,5],
  [1,2,8,8,0],
  [1,2,8,8,1],
  [1,3,6,9,0],
  [1,6,2,7,0],
  [1,7,6,7,6,5,9,1,2,2,8,3,9,6,6,2,4,4,6,5,6,4,8,4,2,6,9,5,1,9,4,9,3,0,2,7,7,5,5,0,0,1,8,6,4,3,8,6,5,3,1,6,7,2,6,5,0,0,8,2,5,2,3,1,4,7,9,3,2,1,8,0,1,6,2,7,1,1,0,1,2,9,5,6,4,6,3,0,8,5,4,5,0,2,5,9,7,0,8,5,1,5,0,8,7,1,4,4,0,0,1,2,9,8,7,6,3,7,5,0,7,7,6,6,4,5,9,5,8,9,4,4,7,9,7,5,5,8,5,2,8,5,6,0,6,7,1,9,9,3,7,7,8,1,6,9,3,5,8,3,3,8,5,7,0,7,0,8,1,5,1,4,0,8,7,5,4,7,2,2,1,0,4,1,0,4,7],
  [1,7,8,4,5],
  [1,8,2,4,6],
  [2,1,1,2,4],
  [2,1,1,2,5],
  [2,1,1,2,8],
  [2,1,6,2,7],
  [2,4,6,8,1],
  [2,7,0,0,4],
  [3,1,2,1,6],
  [3,6,9,0,5],
  [4,5,3,1,2],
  [4,6,8,1,2],
  [5,1,8,2,4],
  [5,3,1,2,1],
  [5,7,1,7,8],
  [6,2,7,0,0],
  [6,8,1,2,1],
  [6,9,0,5,1],
  [7,0,0,4,8],
  [7,1,7,8,4],
  [7,8,4,5,3],
  [8,1,2,1,1],
  [8,2,4,6,8],
  [8,4,5,3,1],
  [9,0,5,1,8],
  [9,1,3,6,9],
  [9,5,7,1,7]]"

definition rail_37_188_source_rows :: "(nat list \<times> nat list) list" where
  "rail_37_188_source_rows = [
  ([44],[43,44]),
  ([32],[15,32]),
  ([37],[27,37]),
  ([18],[18,35]),
  ([38],[38,42]),
  ([41],[2,41]),
  ([28],[28,30]),
  ([31],[19,31]),
  ([26],[26,40]),
  ([7],[7,24]),
  ([23],[23,29]),
  ([16],[16,34]),
  ([33],[33,39]),
  ([25],[6,25]),
  ([36],[20,21,22,36]),
  ([0],[0,3,4,5]),
  ([1],[1,8,9,10,11,12,13,14]),
  ([43],[43,44]),
  ([15],[15,32]),
  ([27],[27,37]),
  ([35],[18,35]),
  ([42],[38,42]),
  ([2],[2,41]),
  ([30],[28,30]),
  ([19],[19,31]),
  ([40],[26,40]),
  ([24],[7,24]),
  ([29],[23,29]),
  ([34],[16,34]),
  ([39],[33,39]),
  ([6],[6,25]),
  ([20,21,22],[20,21,22,36]),
  ([3,4,5],[0,3,4,5]),
  ([8,9,10,11,12,13,14],[1,8,9,10,11,12,13,14]),
  ([17],[17])]"

definition rail_37_188_source_bits :: "bool list" where
  "rail_37_188_source_bits = [
    False,False,False,True,True,True,True,False,False,True,False,True,True,False,False,False,False,True,True,False,True,True,False,False,True,True,False,False,True,False,True,True,
    False,False,False,True,True,True,True,False,True,False,False,True,False,True,True,False,False,False,True,True,False,False,False,False,True,True,True,True,False,True,False,False,
    True,False,True,False,True,True,False,True,False,True,False,True,True,True,True,False,True,False,True,True,False,False,True,True,False,False,True,True,False,False,True,False,
    False,False,False,True,True,False,False,False,True,False,False,False,True,True,False,True,False,False,False,True,False,False,True,False,False,True,False,True,False,True,False,True,
    True,True,True,True,False,False,True,True,False,False,True,True,True,False,False,False,True,True,False,False,False,True,False,True,False,False,True,True,True,True,False,False,
    False,True,True,True,False,False,False,True,True,False,True,False,True,False,True,False,False,True,True,True,False,False,True,True,True,False,True,True,False,True,True,True,
    True,False,False,False,False,False,False,False,False,False,True,False,True,False,False,True,True,False,True,True,False,False,False,True,False,False,False,False,False,False,False,False,
    True,True,False,True,True,True,True,True,False,False,False,False,False,False,False,True,True,False,True,False,False,False,True,False,True,True,True,True,True,True,True,False]"

ML \<open>
 val checked = @{thms rail_37_188_source_words_def rail_37_188_source_rows_def rail_37_188_source_bits_def};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
