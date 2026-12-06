theory Comma_CRT_Real_Heads_Source
  imports Comma_CRT_Guarded_Verifier.Comma_CRT_Guarded_Verifier
begin

text \<open>These inert components come from the source and head fields of a
structural proposal. The digests bind the input transport; only the guarded
source-partition theorems below authenticate physical responses.\<close>

external_file \<open>../../../../../../../comma-head-source-input/source.xml\<close>
external_file \<open>../../../../../../../comma-head-source-input/heads.xml\<close>
external_file \<open>../../../../../../../comma-head-source-input/outcomes.xml\<close>
external_file \<open>../../../../../../../comma-head-source-input/classes.xml\<close>

ML \<open>
structure Comma_CRT_Real_Head_Inputs =
struct
  type inputs = {digests: string list, proposal: Comma_CRT_Proposals.value}
  structure Data = Theory_Data
  (
    type T = inputs option
    val empty = NONE
    fun merge (first: T,second: T) =
      (case (first,second) of
        (NONE,right) => right
      | (left,NONE) => left
      | (SOME left,SOME right) =>
          if #digests left = #digests right then SOME left
          else error "Cannot mix different CRT source-head inputs")
  )
  fun require thy =
    (case Data.get thy of SOME input => input | NONE => error "Missing CRT source-head inputs")
  fun publish input = Data.map (fn NONE => SOME input
    | SOME _ => error "CRT source-head inputs already bound")
end
\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val started = Time.now ()
    val dir = Resources.master_directory (Proof_Context.theory_of ctxt) +
      Path.explode "../../../../../../../comma-head-source-input"
    fun input filename max_bytes expected =
      let
        val bytes = File_Stream.open_input (Bytes.read_stream (max_bytes+1)) (dir + Path.basic filename)
        val _ = if Bytes.size bytes <= max_bytes then () else error "CRT head component exceeds byte budget"
        val text = Bytes.content bytes
        val _ = if Message_Digest.rep (SHA256.digest text) = expected then ()
          else error "CRT head component digest mismatch"
      in Comma_CRT_Proposals.decode (XML.parse text) end
    val digests = ["475cfad2418c1c133375f63f7fecfafebed34f08f4bf545af783397b1a743d4f",
      "c4f03983382a81dd171caa56ae7fc33b35cb8d85531298de49e07d7b445fd9f6",
      "4a9fbbd7e5c8cb78114183e158e5443b2c98dc6f44701ab4f3a6810abacf2083",
      "d31d480a13c13c1743f4ea7b2f189ef688ce9c7e0692811ec4ac721b25f1b2b5"]
    val components = map (fn ((filename,bound),digest) => input filename bound digest)
      ([("source.xml",5000000),("heads.xml",100000),("outcomes.xml",5000000),("classes.xml",5000000)] ~~ digests)
    val (source,heads,outcomes,classes) = (case components of
        [source,heads,outcomes,classes] => (source,heads,outcomes,classes)
      | _ => error "Unexpected CRT source-head component layout")
    val proposal = Comma_CRT_Proposals.Object (Symtab.make
      [("source_control",source),("readers",heads),("nodes",outcomes),("classes",classes),
       ("schema",Comma_CRT_Proposals.String "comma-crt-boundary-future-proposal-v1"),
       ("domains",Comma_CRT_Proposals.Items (map Comma_CRT_Proposals.Number [4,3,7,11]))])
    val entry = Comma_CRT_Entry_Guard.prepare ctxt
    val adapter = Comma_CRT_Boundary_Head_Adapter.prepare ctxt entry 10000 proposal
    val setup_ms = Time.toMilliseconds (Time.- (Time.now (),started))
    val guard = [4,2,8,1024]
    val north = Comma_CRT_Source_Partition.North
    val zero = Comma_CRT_Source_Partition.Zero
    fun issue side digit =
      let
        val t = Time.now ()
        val result = #issue adapter 250 guard side digit
        val work = #source_work result
        val _ = writeln ("CRT real head " ^ Int.toString digit ^
          " issued=" ^ Int.toString (#issued result) ^ " splits=" ^ Int.toString (#splits result) ^
          " near=" ^ Int.toString (#near_issued work) ^ " segments=" ^ Int.toString (#segment_issued work) ^
          " selectors=" ^ Int.toString (#selector_issued work) ^
          " elapsed_ms=" ^ LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (),t))))
      in result end
    val n3 = issue north 3
    val z5 = issue zero 5
    val _ = writeln ("CRT real head setup_ms=" ^ LargeInt.toString setup_ms ^
      " control_nodes=" ^ Int.toString (Inttab.size (#graph adapter)))
    fun refuse label action =
      (case Exn.capture action () of Exn.Exn (ERROR _) => ()
        | _ => error ("CRT real head accepted " ^ label))
    val _ = refuse "an empty guard" (fn () => #issue adapter 250 [0,2,8,1024] north 3)
    val _ = refuse "an out-of-domain guard" (fn () => #issue adapter 250 [16,2,8,1024] zero 5)
    val local_ctxt = #context adapter
    val wrong = #boundary (Comma_CRT_Source_Partition.prepare local_ctxt entry (#graph adapter))
    val _ = refuse "the N3 reader at the Z5 source" (fn () =>
      wrong 250 (#control (#head n3)) guard zero 5)
    val _ = refuse "the Z5 reader at the N3 source" (fn () =>
      wrong 250 (#control (#head z5)) guard north 3)
    val proofs = map (Assumption.export local_ctxt ctxt) [#proof n3,#proof z5]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "real CRT physical heads" proofs
    val _ = if null (Thm_Deps.all_oracles proofs) andalso not (Thm_Deps.has_skip_proof proofs)
      then () else error "CRT physical heads depend on an oracle or skip"
    val published = Local_Theory.background_theory
      (Comma_CRT_Real_Head_Inputs.publish {digests=digests,proposal=proposal}) lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_real_heads_source",[]),proofs) published) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_real_heads_source};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "real CRT physical heads" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT physical heads depend on an oracle or skip";
\<close>
end
