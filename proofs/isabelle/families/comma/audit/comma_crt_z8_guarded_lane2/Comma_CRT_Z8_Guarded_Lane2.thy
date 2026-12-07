theory Comma_CRT_Z8_Guarded_Lane2
  imports Comma_CRT_Z8_Guarded_Lane1.Comma_CRT_Z8_Guarded_Lane1
begin

ML_file "crt_z8_remaining_lanes.ML"
local_setup \<open>Comma_CRT_Z8_Remaining_Lanes.issue "z8_lane2" 4\<close>

end
