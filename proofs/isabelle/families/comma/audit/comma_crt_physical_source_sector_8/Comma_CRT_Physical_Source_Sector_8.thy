theory Comma_CRT_Physical_Source_Sector_8
  imports Comma_CRT_Physical_Source_Closure.Comma_CRT_Physical_Source_Closure
begin

text \<open>The sector-eight actions consume the complete receiving chart
receipts already issued by sector nine.\<close>

local_setup \<open>Comma_CRT_Physical_Source_Closure.publish 8\<close>

end
