theory Rail_RUP_97_157_Source_Data
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

text \<open>Untrusted finite source witness. The external source
  reconstruction is not itself an Isabelle source or orbit theorem.\<close>

definition rail_97_157_source_words :: "nat list list" where
  "rail_97_157_source_words = [
  [0,4,0,8,6],
  [0,4,5,6,1],
  [0,8,6,4,0],
  [0,8,6,4,1],
  [1,7,3,0,2,9,5,5,8,6,6,2,3,5,0,3,0,7,1,8,6,7,3,9,0,6,9,3,2,5,1,0,3,9,7,5,4,5,1,0,6,8,5,1,6,6,8,3,6,1,8,3,1,8,4,4,8,3,0,1,8,1,4,3,0,5,6,2,5,2,1,1,7,3,2,2,4,0,5,8,0,0,8,3,2,8,8,9,4,9,9,2,8,3,5,1,9,5,9,9,6,8,2,2,4,3,2,9,7,1,5,7,5,5,2,6,8,3,7,7,1,2,4,6,2,7,3,9,9,4,5,4,7,5,3,6,8,0,4,0,2,8,5,0,8,8,3,7,3,8,0,8,1,1,3,7],
  [3,3,9,8,4],
  [3,8,7,3,3],
  [3,9,8,4,7],
  [4,0,8,6,4],
  [4,5,6,1,4],
  [5,6,1,4,0],
  [5,6,1,4,4],
  [6,1,4,0,4],
  [6,1,4,0,5],
  [6,1,4,0,8],
  [6,1,4,4,0],
  [6,1,4,4,1],
  [6,1,4,4,4],
  [6,1,4,4,5],
  [7,0,4,0,8],
  [7,0,4,5,6],
  [7,3,3,9,8],
  [8,6,4,0,9],
  [8,6,4,1,2],
  [8,6,4,1,3],
  [8,7,3,3,9],
  [9,3,8,7,3],
  [9,7,0,4,0],
  [9,7,0,4,5]]"

definition rail_97_157_source_rows :: "(nat list \<times> nat list) list" where
  "rail_97_157_source_rows = [
  ([26],[26,27,28]),
  ([6],[6,19,20]),
  ([25],[0,1,25]),
  ([21],[8,9,21]),
  ([5],[2,3,5,10,11]),
  ([7],[7,12,13,14,15,16,17,18,22,23,24]),
  ([27,28],[26,27,28]),
  ([19,20],[6,19,20]),
  ([0,1],[0,1,25]),
  ([8,9],[8,9,21]),
  ([2,3,10,11],[2,3,5,10,11]),
  ([12,13,14,15,16,17,18,22,23,24],[7,12,13,14,15,16,17,18,22,23,24]),
  ([4],[4])]"

definition rail_97_157_source_bits :: "bool list" where
  "rail_97_157_source_bits = [
    True,True,False,True,True,False,True,True,True,False,False,False,True,True,False,True,False,True,False,False,False,True,False,False,False,False,False,True,False,False,False,False,
    True,True,False,False,False,True,True,False,False,True,True,False,False,False,False,False,False,True,False,True,True,False,False,True,True,True,True,False,True,False,True,False,
    False,True,True,True,False,False,True,True,True,False,False,True,False,False,False,False,False,True,True,False,False,True,True,True,True,True,False,False,False,True,False,False,
    True,False,True,True,False,False,True,True,True,True,True,True,False,False,True,False,True,True,True,False,False,True,False,False,False,False,False,True,True,True,True,False,
    True,False,True,True,False,True,True,False,True,True,False,False,False,True,False,False,True,False,False,True,True,False,True,False,True,True,False,False,True,False,True,False,
    True,False,True,False,False,True,True,False,False,False,True,True,False,True,False,True,True,False,False,False,True,True,False,False,True,True,False,True,True,True,True,True,
    True,True,False,True,False,True,True,False,True,True,False,True,False,False,True,True,False,False,False,True,True,True,False,True,False,False,False,True,False,True,False,False,
    False,False,True,False,True,True,False,True,False,False,True,False,False,True,False,False,True,True,True,False,False,False,True,False,True,False,True,False,True,True,False,True]"

ML \<open>
 val checked = @{thms rail_97_157_source_words_def rail_97_157_source_rows_def rail_97_157_source_bits_def};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
