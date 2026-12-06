theory Comma_CRT_Source_Output_Transport
  imports Comma_CRT_Source_Head_Projection.Comma_CRT_Source_Head_Projection
begin

text \<open>A checked raw head reader and a registered source projection
agree on their exact physical control. This transports a verified output
without opening the registered control table.\<close>

lemma comma_crt_transport_verified_output:
  assumes projected: "comma_crt_projected_head_readout summary control old (kind,digit,p)"
    and physical: "read (comma_summary_clock_of (p mod 924)) =
      Some (comma_crt_chart_projection p
        (comma_summary_chart_control p (comma_finite_initial (kind,digit,p))))"
    and readout: "new kind digit (comma_summary_clock_of p) =
      (case read (comma_summary_clock_of p) of None \<Rightarrow> None
        | Some action \<Rightarrow> comma_crt_boundary_summary summary (comma_summary_clock_of p) action)"
  shows "comma_crt_projected_head_readout summary control new (kind,digit,p)"
  using assms by (auto simp: comma_crt_projected_head_readout_def comma_summary_clock_924)

end
