theory Double_Reverse_Seed12_Closure
  imports Double_Reverse_Overlap_Checker.Double_Reverse_Overlap_Checker
          Double_Reverse_Seed12_Entry.Double_Reverse_Seed12_Entry
begin

local_setup \<open>fn lthy =>
  let
    val (near, far) = Guard_Generation.from_literal_config
      576 false false 121 12 @{thm seed12_788_literal}
    val (chain, left, right) = Guard_Chain.prove_config 108 false
      (Local_Theory.target_of lthy) 576 near far
    val (_, l1) = Local_Theory.note ((@{binding cut108_chain}, []), [chain]) lthy
    val (_, l2) = Local_Theory.note ((@{binding cut108_near_closes}, []), [left]) l1
    val (_, l3) = Local_Theory.note ((@{binding cut108_far_closes}, []), [right]) l2
  in l3 end
\<close>

ML \<open>
  val checked = @{thms cut108_chain cut108_near_closes cut108_far_closes};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed12_Closure facts";
\<close>
end
