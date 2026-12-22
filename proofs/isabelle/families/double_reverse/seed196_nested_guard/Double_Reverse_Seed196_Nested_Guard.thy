theory Double_Reverse_Seed196_Nested_Guard
  imports Double_Reverse_Overlap_Checker.Double_Reverse_Overlap_Checker
    Double_Reverse_Seed196_Nested_Entry.Double_Reverse_Seed196_Nested_Entry
begin

text \<open>This checks the 384-step finite overlap chain and its two
edge inclusions. Physical edge admission remains a separate obligation.\<close>
local_setup \<open>fn lthy =>
  let
    val (near, far) = Guard_Generation.from_literal_config
      384 true false 161 12 @{thm seed196_tick_3005_half_step}
    val (chain, left, right) = Guard_Chain.prove_config 151 true
      (Local_Theory.target_of lthy) 384 near far
    val (_, l1) = Local_Theory.note ((@{binding cut151_chain}, []), [chain]) lthy
    val (_, l2) = Local_Theory.note ((@{binding cut151_near_closes}, []), [left]) l1
    val (_, l3) = Local_Theory.note ((@{binding cut151_far_closes}, []), [right]) l2
  in l3 end
\<close>

ML \<open>
  val checked = @{thms cut151_chain cut151_near_closes cut151_far_closes};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed196_Nested_Guard facts";
\<close>
end
