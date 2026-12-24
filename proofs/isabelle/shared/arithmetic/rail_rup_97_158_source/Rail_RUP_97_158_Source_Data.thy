theory Rail_RUP_97_158_Source_Data
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

text \<open>Untrusted finite source witness. The external source
  reconstruction is not itself an Isabelle source or orbit theorem.\<close>

definition rail_97_158_source_words :: "nat list list" where
  "rail_97_158_source_words = [
  [1,1,7,9,1],
  [1,4,5,3,1],
  [1,4,8,0,6],
  [1,4,8,0,7],
  [1,4,8,1,0],
  [1,4,8,1,1],
  [1,4,8,1,4],
  [1,4,8,1,5],
  [1,7,3,0,2,9,5,5,8,6,6,2,3,5,0,3,0,7,1,4,6,0,4,4,1,5,1,2,4,4,2,4,7,8,3,6,5,7,1,9,7,4,7,2,1,5,4,7,1,0,1,1,4,6,7,7,9,3,2,2,1,2,8,5,6,8,2,1,4,2,6,3,7,3,0,8,0,1,5,3,7,2,6,0,0,5,3,1,8,1,1,6,6,5,4,9,1,2,9,3,5,0,9,4,1,0,0,3,8,7,9,7,1,7,4,1,0,9,7,9,7,1,5,2,0,8,2,5,3,4,5,6,4,1,2,6,3,5,6,1,1,5,8,1,4,9,8,5,9,1,3,0,5,5,1,3,7],
  [1,7,9,1,4],
  [1,8,2,1,4],
  [1,8,4,7,6],
  [2,1,4,8,0],
  [2,1,4,8,1],
  [2,3,9,1,8],
  [3,1,8,2,1],
  [3,2,3,9,1],
  [3,9,1,8,4],
  [4,5,3,1,8],
  [4,7,6,5,9],
  [5,1,1,7,9],
  [5,3,1,8,2],
  [5,3,2,3,9],
  [5,5,3,2,3],
  [5,9,5,4,0],
  [6,5,9,5,4],
  [7,6,5,9,5],
  [7,9,1,4,5],
  [8,2,1,4,8],
  [8,4,7,6,5],
  [9,1,4,5,3],
  [9,1,8,4,7],
  [9,5,4,0,4]]"

definition rail_97_158_source_rows :: "(nat list \<times> nat list) list" where
  "rail_97_158_source_rows = [
  ([23],[20,23]),
  ([22],[0,22]),
  ([16],[9,16]),
  ([14],[14,27]),
  ([17],[17,30]),
  ([31],[1,31]),
  ([11],[11,18]),
  ([29],[21,29]),
  ([19],[15,19]),
  ([26],[10,26]),
  ([25],[25,28]),
  ([24],[12,13,24]),
  ([32],[2,3,4,5,6,7,32]),
  ([20],[20,23]),
  ([0],[0,22]),
  ([9],[9,16]),
  ([27],[14,27]),
  ([30],[17,30]),
  ([1],[1,31]),
  ([18],[11,18]),
  ([21],[21,29]),
  ([15],[15,19]),
  ([10],[10,26]),
  ([28],[25,28]),
  ([12,13],[12,13,24]),
  ([2,3,4,5,6,7],[2,3,4,5,6,7,32]),
  ([8],[8])]"

definition rail_97_158_source_bits :: "bool list" where
  "rail_97_158_source_bits = [
    False,True,False,True,True,True,True,True,False,False,False,True,True,False,True,False,False,False,False,True,False,True,False,False,True,True,True,True,False,True,False,True,
    True,False,False,True,True,False,True,True,False,True,True,True,False,True,True,True,True,True,False,True,True,True,True,True,False,True,True,True,False,False,False,False,
    True,False,True,False,True,True,False,False,True,False,False,False,True,False,False,True,False,False,True,False,False,False,True,True,False,True,False,False,False,False,False,True,
    True,True,False,True,False,True,True,True,False,False,True,True,True,True,True,False,True,False,True,False,False,True,False,False,True,True,False,False,False,False,True,True,
    False,True,True,False,False,True,True,True,False,False,True,False,False,True,False,True,False,True,False,True,True,True,False,True,False,True,True,True,False,False,False,False,
    True,True,False,False,True,True,False,True,True,False,True,False,False,False,False,False,True,True,True,True,True,True,False,True,False,True,True,False,True,False,True,True,
    False,False,False,False,False,False,True,True,False,False,False,False,True,True,False,False,False,False,True,True,True,False,False,False,True,False,False,False,False,True,False,True,
    False,True,True,False,False,True,False,True,True,True,False,False,False,False,True,True,True,False,True,True,False,True,True,True,True,False,True,False,False,True,True,False]"

ML \<open>
 val checked = @{thms rail_97_158_source_words_def rail_97_158_source_rows_def rail_97_158_source_bits_def};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
