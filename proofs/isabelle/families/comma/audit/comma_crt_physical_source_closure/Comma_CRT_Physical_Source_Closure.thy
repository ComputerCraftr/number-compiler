theory Comma_CRT_Physical_Source_Closure
  imports Comma_CRT_Future_All_Heads.Comma_CRT_Future_All_Heads
    Comma_Fast_Control.Comma_Fast_Kernel
begin

text \<open>Complete physical chart receipts are shared at ordered source joins.
The source chart and its checked guard authorize each receiving reader.\<close>

lemma comma_crt_near_closed_control:
  assumes admitted: "comma_round_admitted (Comma_Near f 0 h)"
    and computed: "comma_near_closed_germ f h = (steps,t)"
  shows "comma_summary_chart_control crt_phase (Comma_Near f 0 h) =
    comma_summary_chart_control crt_phase (Comma_Near f 0 t)"
proof -
  have fast: "comma_fast_sector crt_phase (Comma_Near f 0 h) = (steps,Comma_Near f 0 t)"
    using computed by simp
  have sector: "comma_sector_control crt_phase (Comma_Near f 0 h) = (steps,Comma_Near f 0 t)"
    using comma_fast_sector_refines[OF admitted, of crt_phase] fast by simp
  obtain n tail event where tail: "comma_round_close crt_phase (Comma_Near f 0 t) = (n,tail,event)"
    by (cases "comma_round_close crt_phase (Comma_Near f 0 t)") auto
  have first: "comma_round_close crt_phase (Comma_Near f 0 h) = (steps+n,tail,event)"
    using comma_sector_control_expand[OF sector] tail by simp
  show ?thesis by (simp only: comma_summary_chart_control_refines first tail snd_conv)
qed

ML_file "crt_physical_source_closure.ML"

local_setup \<open>fn lthy =>
  let
    val (proofs,updated) = Comma_CRT_Physical_Source_Closure.publish 9 lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_9_source_receipts",[]),proofs) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_9_source_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector 9 source closure" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Physical source closure used an oracle or skipped proof";
\<close>

end
