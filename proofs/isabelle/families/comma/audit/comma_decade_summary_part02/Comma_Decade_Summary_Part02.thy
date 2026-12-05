theory Comma_Decade_Summary_Part02
  imports Comma_Decade_Summary_Part01.Comma_Decade_Summary_Part01
begin

text \<open>Check the complete half-open phase range [154,231) with the
shared kernel. The phase is authenticated for every offset.\<close>

local_setup \<open>fn lthy =>
  let
    val engine = Comma_Decade_Summary_Kernel.make lthy
    val checked = Comma_Decade_Summary_Kernel.range_block lthy engine (154,231)
  in #2 (Local_Theory.note
    ((Binding.name "comma_decade_summary_part_02_checked", []), [checked]) lthy) end\<close>

ML \<open>
  val checked = @{thms comma_decade_summary_part_02_checked};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Decade summary phase block has untrusted dependencies";
\<close>

end
