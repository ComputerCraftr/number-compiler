theory Double_Reverse_Seed1_Closure
  imports Double_Reverse_Overlap_Checker.Double_Reverse_Overlap_Checker
          Double_Reverse_Seed1_Entry.Double_Reverse_Seed1_Entry
begin

local_setup \<open>fn lthy =>
  let
    val (near, far) = Guard_Generation.from_literal_config
      576 false false 122 12 @{thm seed1_tick_2224_literal}
    val (chain, left, right) = Guard_Chain.prove_config 109 false
      (Local_Theory.target_of lthy) 576 near far
    val (_, l1) = Local_Theory.note ((@{binding cut109_chain}, []), [chain]) lthy
    val (_, l2) = Local_Theory.note ((@{binding cut109_near_closes}, []), [left]) l1
    val (_, l3) = Local_Theory.note ((@{binding cut109_far_closes}, []), [right]) l2
  in l3 end
\<close>

ML \<open>
  val checked = @{thms cut109_chain cut109_near_closes cut109_far_closes};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed1_Closure facts";
\<close>
end
