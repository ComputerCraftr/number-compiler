theory Comma_CRT_Full_Rep30_Slice
  imports Comma_CRT_Full_Rep30_Source.Comma_CRT_Full_Rep30_Source
    Comma_CRT_Full_Rep30_Recurrence.Comma_CRT_Full_Rep30_Recurrence
begin

text \<open>This one source-bound slice retains the full declared receiving
scope. Its other representatives still require their own checked receipts.\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing registered CRT arena")
    val {control,summary,roots,...} = arena
    val root = (case find_first (fn (r: Comma_CRT_Guard_Batch.root) => #offset r = 30) roots of
      SOME r => r | NONE => error "Missing representative 30")
    val _ = if #guards root = [[15,7,127,2047]] then () else error "Representative 30 guard changed"
    val representative = Goal.prove ctxt [] [] @{prop "30 \<in> set comma_offset_representatives"}
      (fn {context,...} => SOLVED' (simp_tac
        (context |> Simplifier.add_simps @{thms comma_offset_representatives_def})) 1)
    val receipt: Comma_CRT_Guard_Batch.receipt =
      {offset=30,guards= #guards root,representative=representative,
        source = @{thms comma_crt_full_rep30_source},recurrence = @{thms comma_crt_full_rep30_recurrence}}
    val consumer = Comma_CRT_Receipt_Interface.prepare ctxt control summary roots
    val checked = (case #group consumer [receipt] of
      [{checked,...}] => checked | _ => error "Representative 30 slice is missing")
    val restored = #restore consumer 30 checked
    val _ = if Thm.prop_of (#checked restored) aconv Thm.prop_of checked then ()
      else error "Representative 30 slice changed during receipt restoration"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_full_rep30_slice",[]),[checked]) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_full_rep30_slice};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT representative 30 slice" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative 30 slice depends on an oracle or skip";
\<close>
end
