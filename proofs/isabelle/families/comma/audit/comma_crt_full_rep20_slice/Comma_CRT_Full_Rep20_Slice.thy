theory Comma_CRT_Full_Rep20_Slice
  imports Comma_CRT_Full_Rep20_Source.Comma_CRT_Full_Rep20_Source
    Comma_CRT_Full_Rep20_Recurrence.Comma_CRT_Full_Rep20_Recurrence
begin

text \<open>This one source-bound slice retains the full declared receiving
scope. Its other representatives still require their own checked receipts.\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing registered CRT arena")
    val {control,summary,roots,...} = arena
    val root = (case find_first (fn (r: Comma_CRT_Guard_Batch.root) => #offset r = 20) roots of
      SOME r => r | NONE => error "Missing representative 20")
    val _ = if #guards root = [[15,7,127,2047]] then () else error "Representative 20 guard changed"
    val representative = Goal.prove ctxt [] [] @{prop "20 \<in> set comma_offset_representatives"}
      (fn {context,...} => SOLVED' (simp_tac
        (context |> Simplifier.add_simps @{thms comma_offset_representatives_def})) 1)
    val receipt: Comma_CRT_Guard_Batch.receipt =
      {offset=20,guards= #guards root,representative=representative,
        source = @{thms comma_crt_full_rep20_source},recurrence = @{thms comma_crt_full_rep20_recurrence}}
    val consumer = Comma_CRT_Receipt_Interface.prepare ctxt control summary roots
    val checked = (case #group consumer [receipt] of
      [{checked,...}] => checked | _ => error "Representative 20 slice is missing")
    val restored = #restore consumer 20 checked
    val _ = if Thm.prop_of (#checked restored) aconv Thm.prop_of checked then ()
      else error "Representative 20 slice changed during receipt restoration"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_full_rep20_slice",[]),[checked]) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_full_rep20_slice};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT representative 20 slice" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative 20 slice depends on an oracle or skip";
\<close>
end
