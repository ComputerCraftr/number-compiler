theory Comma_CRT_Physical_Final_Head_Receivers_Low
  imports Comma_CRT_Physical_Lower_Heads.Comma_CRT_Physical_Lower_Heads
begin

ML \<open>
  val comma_crt_sector_one_heads = [(Comma_CRT_Source_Partition.North,2)];
  fun comma_sector_one_partition thy =
    let
      val {mux,...} = Comma_CRT_Physical_Head_Scope.plan thy comma_crt_sector_one_heads
      fun lower (Comma_CRT_Source_Charts.Entry (6,0,residue)) = residue < 40
        | lower _ = error "Sector-one receiving scope contains a foreign source chart"
      val (low,high) = List.partition lower mux
      val _ = if not (null low) andalso not (null high) andalso
          length mux = length (distinct (op =) mux) andalso
          length low + length high = length mux andalso
          forall (fn x => not (member (op =) high x)) low
        then () else error "Sector-one receiving source partition is empty or non-disjoint"
    in {all=mux,low=low,high=high} end;
  val comma_sector_one_initial = comma_sector_one_partition @{theory};
\<close>

local_setup \<open>fn lthy =>
  let
    val (facts,scope) = Comma_CRT_Entry_Mux.check "comma_sector_one_receiving_low"
      (#low comma_sector_one_initial) lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_one_low_links", []),facts) scope) end
\<close>

ML \<open>
  val comma_sector_one_low_snapshot = Comma_CRT_Entry_Mux.Links.get @{theory};
  val checked = @{thms comma_crt_sector_one_low_links};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "sector-one low links" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-one low links depend on an oracle or skipped proof";
\<close>

end
