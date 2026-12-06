theory Comma_CRT_Rep35_Publisher
  imports Comma_CRT_Arena_Publisher.Comma_CRT_Arena_Publisher
begin

text \<open>Explicitly pinned, untrusted candidate graphs for a bounded proof
experiment. Source and recurrence are certified in independent sessions.\<close>
external_file \<open>../../../../../../../comma-crt-shared-input/control.xml\<close>
external_file \<open>../../../../../../../comma-crt-shared-input/summary.xml\<close>

local_setup \<open>fn lthy =>
  let
    val dir = Resources.master_directory (Proof_Context.theory_of lthy) +
      Path.explode "../../../../../../../comma-crt-shared-input"
    val control = Comma_CRT_Arena_Publisher.read_pinned 5000000 (dir + Path.basic "control.xml")
      "94859531b27e8561ebfbcba20645a2c0ed160bcf445ae58a345b27875f7c7be3"
    val summary = Comma_CRT_Arena_Publisher.read_pinned 5000000 (dir + Path.basic "summary.xml")
      "a571df6b6223d5885bd230232cd53c748f45375dabdc205ed1afdadc311ad819"
    val (_,coordinates) = Comma_CRT_Arena_Publisher.document Comma_CRT_Proposals.Control control
    val guards = map (fn (offset,_) => (offset,[[15,7,127,2047]])) coordinates
    val published = Comma_CRT_Arena_Registration.publish lthy 10000 46 control summary guards
    val ctxt = Local_Theory.target_of published
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing CRT representative coverage")
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_rep35_published_representatives",[]),[#representatives arena]) published) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_rep35_published_representatives};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative coverage depends on an oracle or skipped proof";
\<close>

end
